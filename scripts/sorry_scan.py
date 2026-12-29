#!/usr/bin/env python3
import pathlib, re, subprocess, sys

files = sorted(subprocess.check_output(['git', 'ls-files', '*.lean'], text=True).splitlines())
hits = []
for f in files:
    text = pathlib.Path(f).read_text(encoding='utf-8')
    out = []
    i, depth, n = 0, 0, len(text)
    while i < n:
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif text[i:i+2] == '-/' and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == '\n':
                out.append('\n')
            i += 1
    stripped = ''.join(out)
    for ln, line in enumerate(stripped.splitlines(), 1):
        code = line.split('--')[0]
        if re.search(r'\b(sorry|admit|native_decide)\b', code) or re.search(r'^\s*(?:public\s+|private\s+)?axiom\b', code):
            hits.append(f"{f}:{ln}: {code.strip()}")

print(f"scanned {len(files)} tracked .lean files; hits: {len(hits)}")
for h in hits:
    print("FAIL:", h)
if hits:
    sys.exit(1)
