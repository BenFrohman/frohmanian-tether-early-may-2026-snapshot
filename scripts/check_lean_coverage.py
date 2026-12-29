#!/usr/bin/env python3
import pathlib, subprocess, sys
files = sorted(subprocess.check_output(['git', 'ls-files', '*.lean'], text=True).splitlines())
built = []
missing = []
for f in files:
    if f in ('lakefile.lean', 'scripts/SemanticsCheck.lean'):
        continue
    mod = f[:-5].replace('/', '.')
    olean = pathlib.Path('.lake/build/lib/lean') / (f[:-5] + '.olean')
    if olean.exists():
        built.append(mod)
    else:
        missing.append(f)
pathlib.Path('cert-out').mkdir(exist_ok=True)
pathlib.Path('cert-out/modules.txt').write_text('\n'.join(built) + '\n')
print('tracked lean files: ' + str(len(files)))
print('build-graph modules with oleans: ' + str(len(built)))
for m in built:
    print('built: ' + m)
print('not in lake build graph: lakefile.lean')
print('standalone audit script: scripts/SemanticsCheck.lean (run directly by scripts/verify-lock.sh)')
if missing:
    print('MISSING OLEANS:')
    print('\n'.join(missing))
    sys.exit(1)
print('coverage: every lake-built module has an olean')
