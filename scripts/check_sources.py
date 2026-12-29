#!/usr/bin/env python3
"""Source checks of task 0.6 (plan Section 7.4, Stage 0).

1. Neither the root file SafeAgents.lean nor any file under SafeAgents/ imports `Trial.` or `wip.`.
2. Every file under SafeAgents/ is reachable from the root file SafeAgents.lean
   (a file that is not reachable is never built).
3. No file under SafeAgents/Core/ imports GameTheory, the responsibility library or
   RevealingGoals (import rule of plan Section 7.3).
4. Imports go downwards only (plan Section 7.3, decision 17). The layers are in `LAYERS` below. A
   file imports modules of its own folder and of lower layers only, never of another folder of its
   own layer; the root file SafeAgents.lean imports any. A folder of SafeAgents/ that is not in this
   list is reported, so that a new folder gets its layer here.
5. No file under SafeAgents/ imports GameTheory, so that the default build compiles nothing of it.
   (The package `fixed-point-theorems`, which GameTheory brings with it, may be imported.)
6. The numbers of entries in the introduction of `notes/readings.md` are right: how many entries say
   `In Lean`, `In Lean, in part`, `Not in Lean`, and how many say none of these.
Exit code 1 if a check fails.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# The layer of each folder of SafeAgents/ (check 4): a file may import its own folder and folders of
# lower layers.
LAYERS = {
    'Core': 0,
    'Axiomatics': 1, 'Models': 1, 'Bridges': 1, 'Aspiration': 1, 'Resp': 1,
    'Mind': 2, 'Power': 2,
    'Steer': 3, 'AxiomPool': 3, 'Measurable': 3, 'Analyst': 3,
    'GoalFree': 4, 'Levels': 4, 'CIRL': 4, 'Rules': 4,
    'Examples': 5,
}


def strip_comments(text):
    """Remove Lean comments: `--` to the end of the line, and nested `/- ... -/` blocks."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def imports(path):
    """The modules named in the file's header: the `import` commands before the first other
    command, comments excluded (Lean accepts imports only there)."""
    toks = strip_comments(path.read_text(encoding='utf-8')).split()
    out, i = [], 0
    if toks[:1] == ['module']:
        i = 1
    while i < len(toks):
        if toks[i] == 'public' and i + 1 < len(toks) and toks[i + 1] == 'import':
            i += 1
        if toks[i] == 'meta' and i + 1 < len(toks) and toks[i + 1] == 'import':
            i += 1
        if toks[i] != 'import':
            break
        i += 1
        if i < len(toks) and toks[i] == 'all':
            i += 1
        if i < len(toks):
            out.append(toks[i])
        i += 1
    return out


def module_of(path):
    return '.'.join(path.relative_to(ROOT).with_suffix('').parts)


def library_of(module):
    """The library folder of a module of SafeAgents (`SafeAgents.Power.Metrics` and the root file
    `SafeAgents.Power` are in `Power`); None for the root file SafeAgents.lean."""
    parts = module.split('.')
    return parts[1] if len(parts) > 1 else None


def readings_errors():
    """Check 6. An entry of `notes/readings.md` begins with a bold title at the start of a line and
    ends before the next entry or heading."""
    text = (ROOT / 'notes' / 'readings.md').read_text(encoding='utf-8')
    entries = [re.split(r'^#', e, flags=re.M)[0]
               for e in re.split(r'^(?=\*\*)', text, flags=re.M)[1:]]
    marks = ['*In Lean:*', '*In Lean, in part:*', '*Not in Lean:*']
    found = [sum(m in e for e in entries) for m in marks]
    found.append(sum(all(m not in e for m in marks) for e in entries))
    intro = ' '.join(text.split('\n## ')[0].split())
    stated = re.search(
        r'\((\d+) entries\).*?\((\d+)\).*?\((\d+)\)\. The other (\d+) entries', intro)
    if stated is None:
        return ['notes/readings.md: the introduction does not state the numbers of entries']
    if [int(n) for n in stated.groups()] != found:
        return [f'notes/readings.md: the introduction states {[int(n) for n in stated.groups()]} '
                f'entries (in Lean, in part, not, others), the text has {found}']
    return []


def main():
    files = sorted((ROOT / 'SafeAgents').rglob('*.lean'))
    errors = readings_errors()
    for f in [ROOT / 'SafeAgents.lean'] + files:
        own = library_of(module_of(f))
        if own is not None and own not in LAYERS:
            errors.append(f'{f.relative_to(ROOT)}: library {own} has no layer in LAYERS')
        for imp in imports(f):
            if imp.startswith(('Trial.', 'wip.')) or imp in ('Trial', 'wip'):
                errors.append(f'{f.relative_to(ROOT)}: imports {imp}')
            if module_of(f).startswith('SafeAgents.Core.') and \
                    imp.split('.')[0] in ('GameTheory', 'Responsibility', 'RevealingGoals'):
                errors.append(f'{f.relative_to(ROOT)}: Core file imports {imp}')
            if imp.split('.')[0] == 'GameTheory':
                errors.append(f'{f.relative_to(ROOT)}: imports {imp}')
            if own not in LAYERS or imp.split('.')[0] != 'SafeAgents':
                continue
            lib = library_of(imp)
            if lib not in LAYERS:
                errors.append(f'{f.relative_to(ROOT)}: imports {imp}, of no known library')
            elif lib != own and LAYERS[lib] >= LAYERS[own]:
                errors.append(f'{f.relative_to(ROOT)}: imports {imp} ({own} may not import {lib})')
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
