#!/usr/bin/env python3
"""Source checks of task 0.6 (plan Section 7.4, Stage 0).

1. No file under SafeAgents/ imports `Trial.` or `wip.`.
2. Every file under SafeAgents/ is reachable from the root file SafeAgents.lean
   (a file that is not reachable is never built).
3. No file under SafeAgents/Core/ imports GameTheory or the responsibility library
   (import rule of plan Section 7.3).
Exit code 1 if a check fails.
"""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(.+)$')


def imports(path):
    out = []
    for line in path.read_text(encoding='utf-8').splitlines():
        m = IMPORT.match(line)
        if m:
            out += m.group(1).split()
    return out


def module_of(path):
    return '.'.join(path.relative_to(ROOT).with_suffix('').parts)


def main():
    files = sorted((ROOT / 'SafeAgents').rglob('*.lean'))
    errors = []
    for f in files:
        for imp in imports(f):
            if imp.startswith(('Trial.', 'wip.')) or imp in ('Trial', 'wip'):
                errors.append(f'{f.relative_to(ROOT)}: imports {imp}')
            if module_of(f).startswith('SafeAgents.Core.') and \
                    imp.split('.')[0] in ('GameTheory', 'Responsibility'):
                errors.append(f'{f.relative_to(ROOT)}: Core file imports {imp}')
    reached, todo = set(), ['SafeAgents']
    while todo:
        m = todo.pop()
        if m in reached:
            continue
        reached.add(m)
        p = ROOT / (m.replace('.', '/') + '.lean')
        if p.exists():
            todo += [i for i in imports(p) if i.startswith('SafeAgents')]
    for f in files:
        if module_of(f) not in reached:
            errors.append(f'{f.relative_to(ROOT)}: not reachable from SafeAgents.lean')
    for e in errors:
        print(e)
    print('check_sources: ' + ('FAILED' if errors else f'ok ({len(files)} files)'))
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
