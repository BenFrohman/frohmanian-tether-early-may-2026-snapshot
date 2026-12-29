#!/usr/bin/env python3
"""Generate a declaration-by-declaration comparison with the pinned historical tag."""
import argparse, bisect, hashlib, json, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "historical" / "v2026.05.28-historical"
PIN = "b54ec8fe893db8edb4799d2eb4c97c28f948837c"

MODIFIERS = {"public","private","protected","noncomputable","unsafe","partial","nonrec","scoped","local","meta"}
KINDS = {"theorem","lemma","def","abbrev","structure","inductive","class","axiom","opaque","instance"}

def norm(s):
    return " ".join(s.split())

def strip(s):
    out = list(s)
    i = depth = 0
    string = False
    def blank(j):
        if s[j] != "\n":
            out[j] = " "
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                depth += 1; blank(i); blank(i+1); i += 2
            elif s.startswith("-/", i):
                depth -= 1; blank(i); blank(i+1); i += 2
            else:
                blank(i); i += 1
        elif string:
            if s[i] == "\\":
                i += 2; continue
            if s[i] == '"':
                string = False
            i += 1
        elif s.startswith("/-", i):
            depth = 1; blank(i); blank(i+1); i += 2
        elif s.startswith("--", i):
            while i < len(s) and s[i] != "\n":
                blank(i); i += 1
        else:
            if s[i] == '"':
                string = True
            i += 1
    return "".join(out)

DECL = re.compile(
 r"^(?:[ \t]*(?:@\[[^\]\n]*\][ \t]*))*"
 r"(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)[ \t]+)*"
 r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque|instance)\b"
 r"[ \t]*(?P<name>(?!(?:where|extends)\b)[^\s:({\[⦃]+)?", re.M)

NOTATION = re.compile(r"^(?:(?:public|private|protected|scoped|local)[ \t]+)*(?P<kind>notation|notation3|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|export|attribute)\b(?P<rest>.*)$", re.M)

def declaration_lines(code):
    return list(DECL.finditer(code))

def binder_parts(s):
    parts = []
    stack = []
    start = 0
    for i,c in enumerate(s):
        if c in "([{⦃":
            if not stack: start=i
            stack.append(c)
        elif c in ")]}⦄" and stack:
            stack.pop()
            if not stack:
                parts.append(s[start:i+1])
    hyps=[]
    for p in parts:
        if ":" in p:
            lhs,rhs=p[1:].split(":",1)
            if any(re.match(r"_?h(?:$|[A-Z_0-9]|[A-Z])", n) or n.startswith("h") and len(n)>1 for n in lhs.split()) or re.search(r"Hypothesis|Assumption",rhs):
                hyps.append(norm(p))
        if p.startswith("[") and p[1:] not in hyps:
            hyps.append(norm(p))
    return hyps

def split_arrows(s):
    out=[]; depth=0; start=0
    for i,c in enumerate(s):
        if c in "([{⟨⦃": depth+=1
        elif c in ")]}⟩⦄": depth=max(0,depth-1)
        elif c=="→" and depth==0:
            # Keep later quantified inner arrows too; collect below.
            pass
    # Record every arrow antecedent, including those inside existential/universal expressions.
    # Each segment begins after the previous logical delimiter.
    start=0
    for i,c in enumerate(s):
        if c=="→":
            seg=norm(s[start:i])
            if seg: out.append(seg)
            start=i+1
        elif c in "∧∨":
            start=i+1
    return out

def parse(text,path):
    code=strip(text)
    lines=code.splitlines(keepends=True)
    offsets=[0]
    for l in lines: offsets.append(offsets[-1]+len(l))
    matches=sorted(declaration_lines(code)+list(NOTATION.finditer(code)),key=lambda m:m.start())

    # Namespace context at each line.
    stack=[]
    context={}
    for n,line in enumerate(lines,1):
        m=re.match(r"^(namespace|section|end)\b[ \t]*([^\s]*)",line)
        if m:
            typ,name=m.groups()
            if typ in ("namespace","section"):
                stack.append({"type":typ,"name":name,"vars":[]})
            elif stack:
                stack.pop()
        if re.match(r"^(?:(?:public|private|protected|noncomputable)[ \t]+)*(variable|universe)s?\b",line):
            if not stack:
                stack.append({"type":"root","name":"","vars":[]})
            stack[-1]["vars"].append(norm(line))
        context[n]=( ".".join(x["name"] for x in stack if x["type"]=="namespace" and x["name"]),
                     [v for x in stack for v in x["vars"]] )

    result=[]
    for idx,m in enumerate(matches):
        kind=m.group("kind")
        line=bisect.bisect_right(offsets,m.start("kind"))
        ns,variables=context[line]
        end=matches[idx+1].start() if idx+1<len(matches) else len(text)
        # Stop before a subsequent top-level command.
        for n in range(line+1,len(lines)+1):
            off=offsets[n-1]
            if off>=end: break
            l=code[off:offsets[n]]
            if l.strip() and not l[0].isspace() and not l.startswith("|"):
                end=off; break

        if kind in KINDS:
            name=m.group("name") or "<anonymous>"
            universe=""
            if ".{" in name:
                name,universe=name.split(".{",1)
                universe=".{"+universe
            depth=0; se=end; i=m.end()
            while i<end:
                c=code[i]
                if c in "([{⦃⟨": depth+=1
                elif c in ")]}⦄⟩": depth=max(0,depth-1)
                elif depth==0:
                    if code.startswith(":=",i):
                        if kind in ("theorem", "lemma"):
                            before = code[m.end():i]
                            if len(re.findall(r"\b(?:let|have)\b", before)) > before.count(":="):
                                i += 2
                                continue
                        se=i; break
                    if kind in ("structure","inductive","class") and code.startswith("where",i) and (i==0 or not (code[i-1].isalnum() or code[i-1]=="_")) and (i+5>=len(code) or not (code[i+5].isalnum() or code[i+5]=="_")):
                        se=i; break
                    if c=="\n":
                        nxt=code[i+1:end].lstrip(" \t")
                        if nxt.startswith("|"):
                            se=i; break
                i+=1
            raw=text[m.start("kind"):se].rstrip()
            sig=norm(strip(raw))
            full=name[len("_root_."):] if name.startswith("_root_.") else (ns+"."+name if ns else name)
            if name=="<anonymous>":
                full=ns+".<anonymous:"+kind+">:"+path
        else:
            name=kind+": "+norm(m.group("rest"))
            full=(ns+"." if ns else "")+name
            raw=text[m.start("kind"):end].rstrip()
            sig=norm(strip(raw))

        body=norm(strip(text[m.start("kind"):end]))
        isdef=kind not in ("theorem","lemma")
        result.append(dict(file=path,line=line,kind=kind,name=name,full=full,
            signature=sig,hypotheses=binder_parts(sig),antecedents=split_arrows(sig),
            variables=variables,definition=body if isdef else None,
            raw=raw))
    return result

def gitbytes(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args])

def load_current():
    # Git tracks working files; include untracked files not ignored.
    names=gitbytes(ROOT,"ls-files","--cached","--others","--exclude-standard","-z").decode().split("\0")
    result=[]
    for f in sorted(set(names)):
        if f.endswith(".lean") and not f.startswith(("historical/",".lake/")) and (ROOT/f).is_file():
            p=ROOT/f
            result.extend(parse(p.read_text(),f))
    return result

def compare(old,new):
    remaining=list(range(len(new)))
    pairs={}
    used=set()
    def keymatch(a,b,mode):
        if mode==0: return a["file"]==b["file"] and a["full"]==b["full"] and (a["kind"] in KINDS or a["signature"]==b["signature"])
        if mode==1: return a["full"]==b["full"] and a["kind"] in KINDS
        if mode==2: return a["name"]==b["name"] and a["kind"] in KINDS and b["kind"] in KINDS and a["name"]!="<anonymous>"
        return False
    indexes=[{}, {}, {}]
    for j,b in enumerate(new):
        for mode,k in enumerate(((b["file"],b["full"]),(b["full"],),(b["name"],))):
            indexes[mode].setdefault(k,[]).append(j)
    for mode in range(3):
        for i,a in enumerate(old):
            if i in pairs: continue
            k=((a["file"],a["full"]),(a["full"],),(a["name"],))[mode]
            for j in indexes[mode].get(k,[]):
                if j not in used and keymatch(a,new[j],mode):
                    pairs[i]=j; used.add(j); break
    rows=[]
    for i,a in enumerate(old):
        b=new[pairs[i]] if i in pairs else None
        ch=[]
        if b is None: ch=["missing"]
        else:
            if a["full"]!=b["full"]: ch.append("name")
            if a["file"]!=b["file"]: ch.append("file")
            if a["kind"]!=b["kind"]: ch.append("kind")
            if a["signature"]!=b["signature"]: ch.append("statement/hypotheses")
            if a["variables"]!=b["variables"]: ch.append("context variables")
            if a["definition"] is not None and b["definition"] is not None and a["definition"]!=b["definition"]:
                ch.append("definition body")
        rows.append(dict(original=a,current=b,changes=ch))
    for j,b in enumerate(new):
        if j not in used: rows.append(dict(original=None,current=b,changes=["added"]))
    return rows

def loc(d):
    return d["file"]+":"+str(d["line"]) if d else "—"

def esc(s):
    return s.replace("&","&amp;").replace("<","&lt;").replace(">","&gt;").replace("|","&#124;")

def cell(d):
    if not d: return "—"
    parts=[d["signature"]]
    if d["hypotheses"]: parts.append("Hypothesis binders: "+" ; ".join(d["hypotheses"]))
    if d["variables"]: parts.append("Context: "+" ; ".join(d["variables"]))
    if d["definition"] and d["definition"]!=d["signature"]:
        parts.append("Definition: "+d["definition"])
    return esc(" ‖ ".join(parts))

def render(title,rows):
    c=Counter()
    for r in rows:
        ch=r["changes"]
        c["unchanged" if not ch else ch[0] if ch in (["added"],["missing"]) else "changed"]+=1
    summary=", ".join(k+": "+str(c[k]) for k in ("unchanged","changed","missing","added"))
    out=["# "+title,"",summary,"",
      "| Declaration | Original file:line | Current file:line | Difference | Original statement and hypotheses | Current statement and hypotheses |",
      "|---|---|---|---|---|---|"]
    for r in rows:
        a,b=r["original"],r["current"]
        name=(a or b)["full"]
        if a and b and a["full"]!=b["full"]:
            name+=" → "+b["full"]
        out.append("| "+" | ".join([esc(name),loc(a),loc(b),", ".join(r["changes"]) or "unchanged",cell(a),cell(b)])+" |")
    return "\n".join(out)+"\n",dict(c)

def git_ref_content(ref):
    names=gitbytes(ROOT,"ls-tree","-r","--name-only",ref).decode().splitlines()
    out=[]
    for f in names:
        if f.endswith(".lean") and not f.startswith("historical/"):
            out.extend(parse(gitbytes(ROOT,"show",ref+":"+f).decode(),f))
    return out

SCAFFOLDS=[
 ("NS_Millennium_Proof/Modules/Uniqueness.lean",76,125),
 ("historical/previous_implementations/complete_implementation_2026-05-28/ForMathlib/NS/Tether.lean",553,644),
]

def scaffold_report(new):
    manifest=json.loads((ARCHIVE/"manifest.json").read_text())
    out=["# Original Step 1–5 scaffold","",
         "The following blocks are copied word for word from "+manifest["repository"]+" at "+manifest["tag"]+".",""]
    fence=chr(96)*3
    for f,start,end in SCAFFOLDS:
        text=(ARCHIVE/(f+".txt")).read_text()
        lines=text.splitlines(keepends=True)
        out += ["## "+f+":"+str(start)+"-"+str(end),"",fence+"lean","".join(lines[start-1:end]).rstrip(),fence,""]
    out += ["## Corresponding current declarations",""]
    for d in new:
        if re.match(r"(?i)^step[1-5](?:_|[A-Z])",d["name"]) or "uniqueness" in d["name"].lower():
            out += ["### "+d["full"]+" — "+loc(d),"",fence+"lean",d["definition"] or d["signature"],fence,""]
    out += [
      "## Step 5 attribution","",
      "OUR ASSUMPTION, NOT BEN'S ORIGINAL STEP 5: "
      "Step5HigherOrder B := ∃ c : ℝ, ∀ ω F G, B ω F G = c * TetherKernel ω F G.",
      "",
      "Ben's original Step 5 says that any correction of degree at least four cannot cancel the quadratic stretching term "
      "without leaving an unabsorbable remainder or introducing solution-dependent constants, and that any non-projected "
      "quadratic term violates (C2). See the verbatim quotation above for his exact wording. "
      "The separate historical statement of uniqueness is equality of B and TetherKernel, not uniqueness up to scale.",
      ""
    ]
    return "\n".join(out)

def verify_archive():
    manifest=json.loads((ARCHIVE/"manifest.json").read_text())
    if manifest["commit"]!=PIN:
        raise SystemExit("FAIL: historical commit differs from pinned commit")
    for f,m in manifest["files"].items():
        p=ARCHIVE/(f+".txt")
        if not p.is_file():
            raise SystemExit("FAIL: missing historical copy: "+f)
        data=p.read_bytes()
        blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        if blob!=m["git_blob"] or hashlib.sha256(data).hexdigest()!=m["sha256"]:
            raise SystemExit("FAIL: historical copy modified: "+f)
    digest=hashlib.sha256(json.dumps(manifest["files"],sort_keys=True,ensure_ascii=False).encode()).hexdigest()
    if manifest.get("manifest_sha256")!=digest:
        raise SystemExit("FAIL: manifest contents changed")
    return manifest

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--ref",help="Git revision to compare; default is the working tree")
    ap.add_argument("--out-dir",type=Path,default=ROOT/"verbatim-diff")
    ap.add_argument("--check",action="store_true",help="fail if committed reports are stale")
    ap.add_argument("--verify-restoration",action="store_true")
    args=ap.parse_args()
    manifest=verify_archive()
    current=git_ref_content(args.ref) if args.ref else load_current()

    primary=[]; complete=[]
    prefix="historical/previous_implementations/complete_implementation_2026-05-28/"
    for f in manifest["files"]:
        if not f.endswith(".lean") or f=="lakefile.lean" or f==prefix+"lakefile.lean":
            continue
        ds=parse((ARCHIVE/(f+".txt")).read_text(),f)
        if f.startswith(prefix): complete.extend(ds)
        elif not f.startswith("historical/"): primary.extend(ds)

    extra=[]
    for f in manifest["files"]:
        if f.endswith(".lean") and f.startswith("historical/") and not f.startswith("historical/previous_implementations/complete_implementation_2026-05-28/"):
            extra.extend(parse((ARCHIVE/(f+".txt")).read_text(),f))

    rows=compare(primary,current)
    # Compare the separate complete implementation independently; don't repeat additions there.
    other=[r for r in compare(complete,current) if r["original"] is not None]

    extra_rows=[r for r in compare(extra,current) if r["original"] is not None]
    header=("Source: "+manifest["repository"]+", tag "+manifest["tag"]+", commit "+manifest["commit"]+".\n\n"
            "Comments and whitespace are ignored. Hypotheses inside each statement remain in the statement itself. "
            "Definition bodies are included because changing a definition can change the meaning of an unchanged signature.\n\n")
    primary_text,c1=render("Declarations in the historical tag",rows)
    other_text,c2=render("Separate complete May 28 implementation",other)
    files={
      "declarations.md": header+primary_text,
      "complete-implementation.md":header+other_text,
      "scaffold.md":scaffold_report(current),
      "other-historical.md":header+render("Other historical Lean documents",extra_rows)[0],
    }
    failed=False
    for name,text in files.items():
        p=args.out_dir/name
        if args.check:
            if not p.is_file() or p.read_text()!=text:
                print("FAIL: report is missing or stale: "+str(p))
                failed=True
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_text(text)

    lockpath=args.out_dir/"restoration.json"
    if args.verify_restoration:
        lock=json.loads((ROOT/"verbatim-diff"/"restoration.json").read_text())
        byname=defaultdict(list)
        for d in current:
            byname[d["full"]].append(d)
        for entry in lock["exact"]:
            ds=[d for d in byname[entry["name"]] if d["file"]==entry["file"]]
            if len(ds)!=1:
                print("FAIL: required original declaration missing or duplicated: "+entry["name"])
                failed=True
                continue
            d=ds[0]
            raw_expected=entry["signature"]
            if entry["exact_text"]:
                same=d["raw"]==raw_expected and d["kind"]==entry["kind"]
            else:
                same=d["signature"]==norm(strip(raw_expected))
            if not same:
                print("FAIL: original statement changed: "+entry["name"]+" at "+loc(d))
                failed=True

        observed={}
        for r in rows:
            a=r["original"]
            if a:
                observed[loc(a)+":"+a["full"]]={
                    "changes":r["changes"],
                    "current_name":r["current"]["full"] if r["current"] else None,
                    "current_signature":r["current"]["signature"] if r["current"] else None,
                    "current_definition":r["current"]["definition"] if r["current"] else None,
                }
        expected=lock["declarations"]
        for k in sorted(set(observed)|set(expected)):
            if observed.get(k)!=expected.get(k):
                print("FAIL: difference from recorded historical comparison: "+k)
                failed=True

    print("Historical copies verified:",len(manifest["files"]))
    print("Primary:",json.dumps(c1,sort_keys=True))
    print("Complete implementation:",json.dumps(c2,sort_keys=True))
    return 1 if failed else 0

if __name__=="__main__":
    sys.exit(main())
