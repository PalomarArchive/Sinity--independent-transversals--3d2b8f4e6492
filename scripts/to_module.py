"""Turn plain Lean files into Lean modules, as done for this repository.

Usage: python3 -I -B scripts/to_module.py FILE.lean ...
Adds the `module` header, makes every import public and exposes all
declarations with `@[expose] public section`. Files that already start with
`module` are left unchanged.
"""
import sys
from pathlib import Path

for name in sys.argv[1:]:
    path = Path(name)
    text = path.read_text()
    if text.startswith('module'):
        continue
    lines = text.split('\n')
    last = max([i for i, l in enumerate(lines) if l.startswith('import ')] or [-1])
    for i in range(last + 1):
        if lines[i].startswith('import '):
            lines[i] = 'public ' + lines[i]
    lines.insert(last + 1, '\n@[expose] public section')
    path.write_text('module\n\n' + '\n'.join(lines))
