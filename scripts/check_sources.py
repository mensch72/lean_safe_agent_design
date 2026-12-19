#!/usr/bin/env python3
"""Source checks of task 0.6 (plan Section 7.4, Stage 0).

1. Neither the root file SafeAgents.lean nor any file under SafeAgents/ imports `Trial.` or `wip.`.
2. Every file under SafeAgents/ is reachable from the root file SafeAgents.lean
   (a file that is not reachable is never built).
3. No file under SafeAgents/Core/ imports GameTheory, the responsibility library or
   RevealingGoals (import rule of plan Section 7.3).
4. Layer rules (plan task 2.18, Section 7.3): a file under SafeAgents/Core/ imports only Mathlib
   and SafeAgents.Core.*; a file under SafeAgents/Models/ imports no strand library and nothing
   of Rules/, Examples/ or Bridges/; a file of a strand library (Power, Steerability, CIRL,
   ActiveInference) imports no other strand library and nothing of Rules/ or Examples/.
Exit code 1 if a check fails.
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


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


STRANDS = ('Power', 'Steerability', 'CIRL', 'ActiveInference')


def layer_error(mod, imp):
    """The layer rule (check 4) that the import `imp` of the module `mod` breaks, or None."""
    parts = mod.split('.')
    if len(parts) < 3 or parts[0] != 'SafeAgents':
        return None
    lib = parts[1]
    ip = imp.split('.')
    sub = ip[1] if ip[0] == 'SafeAgents' and len(ip) > 1 else None
    if lib == 'Core' and not (ip[0] == 'Mathlib' or sub == 'Core'):
        return f'Core file imports {imp}'
    if lib == 'Models' and sub in STRANDS + ('Rules', 'Examples', 'Bridges'):
        return f'Models file imports {imp}'
    if lib in STRANDS and sub in tuple(s for s in STRANDS if s != lib) + ('Rules', 'Examples'):
        return f'{lib} file imports {imp}'
    return None


def main():
    files = sorted((ROOT / 'SafeAgents').rglob('*.lean'))
    errors = []
    for f in [ROOT / 'SafeAgents.lean'] + files:
        for imp in imports(f):
            if imp.startswith(('Trial.', 'wip.')) or imp in ('Trial', 'wip'):
                errors.append(f'{f.relative_to(ROOT)}: imports {imp}')
            if module_of(f).startswith('SafeAgents.Core.') and \
                    imp.split('.')[0] in ('GameTheory', 'Responsibility', 'RevealingGoals'):
                errors.append(f'{f.relative_to(ROOT)}: Core file imports {imp}')
            err = layer_error(module_of(f), imp)
            if err:
                errors.append(f'{f.relative_to(ROOT)}: {err}')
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
