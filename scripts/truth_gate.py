#!/usr/bin/env python3
"""Verify the draft semantics lock. See TRUTH_GATE.md."""
import hashlib, json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

def fail(msg):
    print("TRUTH GATE FAIL:", msg)
    sys.exit(1)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(name):
    p = ROOT / name
    if not p.is_file():
        fail(f"missing {name}")
    return p.read_text(encoding="utf-8")

def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

def declaration(code, kind, name):
    m = re.search(rf"(?m)^def {name} : Prop :=.*?(?=^def |^theorem |^end |\Z)" if kind == "def"
                  else rf"(?m)^theorem {name}\b.*?(?=^def |^theorem |^end |\Z)", code, re.S)
    if not m:
        fail(f"missing {kind} {name}")
    return m.group(0).strip()

def quotes(text):
    return re.findall(r"BEGIN VERBATIM QUOTE (\d+) \([^\n]+\)\n(.*?)\nEND VERBATIM QUOTE \1", text, re.S)

def current():
    sem = read("Semantics.lean")
    code = strip_comments(sem)
    formal = declaration(code, "def", "formal_claim")
    paper = declaration(code, "def", "paper_claim")
    corr = declaration(code, "theorem", "intended_correspondence")
    if re.search(r"\b(formal_claim|intended_correspondence|frohmanian_symplectic_tether_theorem|frohmanian_tether_theorem|frohmanian_symplectic_tether_conditional_theorem|frohmanian_tether_conditional_theorem)\b", paper):
        fail("paper_claim references the formal claim or main theorem")
    if paper.split(":=", 1)[1].strip() == formal.split(":=", 1)[1].strip():
        fail("paper_claim duplicates formal_claim")
    if re.search(r"\b(Iff\.rfl|rfl)\b", corr):
        fail("intended_correspondence uses a reflexive proof")
    paper_path = "paper/Frohmanian_Symplectic_Tether_Conditional_Reduction.tex"
    source = read(paper_path)
    psha = sha((ROOT / paper_path).read_bytes())
    if f"Paper SHA-256: {psha}" not in sem:
        fail("missing or mismatched paper SHA-256 in Semantics.lean")
    qs = quotes(sem)
    if len(qs) != 3 or any(not q.strip() or q not in source for _, q in qs):
        fail("missing or mismatched verbatim paper quotation")
    files = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "*.lean"],
                                    cwd=ROOT, text=True).splitlines()
    for f in sorted(set(files)):
        c = strip_comments(read(f))
        if re.search(r"\b(sorry|sorryAx|admit|native_decide|Lean\.trustCompiler)\b", c) or re.search(
                r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected)\s+)*axiom\b", c):
            fail(f"forbidden proof construct or axiom in {f}")
    return {
        "formal_claim_sha256": sha(formal.encode()),
        "paper_claim_sha256": sha(paper.encode()),
        "semantics_file_sha256": sha(sem.encode()),
        "paper": paper_path,
        "paper_sha256": psha,
        "toolchain": read("lean-toolchain").strip(),
    }

def main():
    now = current()
    lockpath = ROOT / "truth-gate.lock.json"
    if "--write-draft" in sys.argv:
        if lockpath.exists():
            old = json.loads(lockpath.read_text())
            if old.get("status") != "PENDING AUTHOR APPROVAL":
                fail("refusing to replace an approved lock")
        now.update({
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
            "commit_role": "base commit from which this draft transcription was prepared",
            "status": "PENDING AUTHOR APPROVAL",
            "approver": None,
        })
        lockpath.write_text(json.dumps(now, indent=2) + "\n", encoding="utf-8")
    lock = json.loads(read("truth-gate.lock.json"))
    for k, v in now.items():
        if k == "commit" or k == "commit_role" or k == "status" or k == "approver":
            continue
        if lock.get(k) != v:
            fail(f"lock mismatch: {k}")
    for k in ("commit", "status", "approver"):
        if k not in lock:
            fail(f"lock missing {k}")
    if lock["status"] == "PENDING AUTHOR APPROVAL":
        if lock["approver"] is not None:
            fail("pending lock must not name an approver")
    elif lock["status"] != "APPROVED" or not lock["approver"]:
        fail("invalid approval status")
    print("TRUTH GATE static checks passed; status:", lock["status"])

if __name__ == "__main__":
    main()
