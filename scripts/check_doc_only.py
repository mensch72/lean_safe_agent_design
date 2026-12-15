#!/usr/bin/env python3
"""Check that Lean files differ from a base commit in comments and docstrings only.

Used for the retrofit of ruling 102 (`DECISIONS.md`): docstrings change, code does not.  For each
Lean file that differs from the base (default `HEAD`), both versions are reduced to their code
tokens: comments (`--` to the end of the line, `/- … -/` nested, docstrings `/-- … -/`, module
docstrings `/-! … -/`) are removed, string literals are kept whole, and the rest is split at
whitespace.  The file passes if the token sequences are equal.  Exit code 1 if any file fails.

Usage: `scripts/check_doc_only.py [--base REV] [FILE ...]` (default: every changed `.lean` file).
"""

import argparse
import subprocess
import sys


def code_tokens(text):
    """The code of a Lean source as a list of tokens, without comments."""
    out = []
    i, n = 0, len(text)
    buf = []
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            buf.append(' ')
        elif text.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif text.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            buf.append(' ')
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            buf.append(text[i:j + 1])
            i = j + 1
        else:
            buf.append(c)
            i += 1
    out = ''.join(buf).split()
    return out


def changed_files(base):
    res = subprocess.run(['git', 'diff', '--name-only', base, '--', '*.lean'],
                         capture_output=True, text=True, check=True)
    return [f for f in res.stdout.split() if f]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--base', default='HEAD')
    ap.add_argument('files', nargs='*')
    args = ap.parse_args()
    files = args.files or changed_files(args.base)
    bad = 0
    for f in files:
        old = subprocess.run(['git', 'show', f'{args.base}:{f}'], capture_output=True, text=True)
        if old.returncode != 0:
            print(f'NEW  {f} (not in {args.base}; not checked)')
            continue
        new = open(f, encoding='utf-8').read()
        a, b = code_tokens(old.stdout), code_tokens(new)
        if a == b:
            print(f'ok   {f}')
        else:
            bad += 1
            k = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
            print(f'CODE {f}: first difference at token {k}: '
                  f'{" ".join(a[k:k + 6])!r} -> {" ".join(b[k:k + 6])!r}')
    print(f'check_doc_only: {len(files)} file(s), {bad} with code changes')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
