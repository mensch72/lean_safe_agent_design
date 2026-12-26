#!/usr/bin/env python3
"""List the arguments that have no entry in the argument list of their docstring (ruling 102).

Reads the declaration dump in `tools/browser/out/` (`decls.json` or `decls.json.gz`, the newer
one), written by `tools/browser/build.py` from the compiled libraries, and prints per file the
declarations with arguments that the convention asks an entry for and that have none (every
argument of a declaration, implicit, instance and section variables included; the arguments of a
constructor after the parameters; every field of a structure, which needs a docstring of its own;
not what Lean writes itself inside a structure or an inductive type: `X.ext`, projections, derived
instances),
and the entries that do not fit the convention. The docstrings are parsed by `build.py` (`roles`);
this script only reports.

If Lean files have changed since the dump was made, the last line says so: the counts are then those
of the older state. Exit code 0; with `--strict`, 1 if an argument lacks an entry or an entry does
not fit; 2 if the dump is missing or was made before the arguments were recorded.

    python3 scripts/check_argdocs.py [--file PREFIX ...] [--counts] [--strict]
"""

import argparse
import sys
from pathlib import Path

import declsfile

REPO = Path(__file__).resolve().parent.parent


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--decls", help="the dump to read, plain or packed")
    ap.add_argument("--file", action="append", metavar="PREFIX",
                    help="only files whose path starts with PREFIX (may be repeated)")
    ap.add_argument("--counts", action="store_true", help="one line per file, no names")
    ap.add_argument("--strict", action="store_true", help="exit code 1 if anything is listed")
    args = ap.parse_args()

    path = declsfile.find(REPO, args.decls)
    if not path.is_file():
        print(f"check_argdocs: {path} not found; run tools/browser/build.py first", file=sys.stderr)
        return 2
    dump = declsfile.load(path)
    decls = dump["decls"]
    if not any("argNeed" in d for d in decls):
        print(f"check_argdocs: {path} has no argument records; run tools/browser/build.py again",
              file=sys.stderr)
        return 2
    files = {}
    for d in decls:
        if args.file and not any(d["file"].startswith(p) for p in args.file):
            continue
        files.setdefault(d["file"], []).append(d)

    total_need = total_miss = total_issues = n_decls = 0
    for f in sorted(files):
        ds = sorted(files[f], key=lambda d: d.get("line", 0))
        need = sum(d.get("argNeed", 0) for d in ds)
        gaps = [d for d in ds if d.get("argMissing")]
        issues = [d for d in ds if d.get("argIssues")]
        miss = sum(len(d["argMissing"]) for d in gaps)
        total_need += need
        total_miss += miss
        total_issues += sum(len(d["argIssues"]) for d in issues)
        n_decls += len(gaps)
        if not gaps and not issues:
            continue
        print(f"{f}: {miss} of {need} arguments without an entry")
        if args.counts:
            continue
        for d in gaps:
            print(f"  {d.get('line', '?')} {d['name']}: {', '.join(d['argMissing'])}")
        for d in issues:
            for x in d["argIssues"]:
                print(f"  {d.get('line', '?')} {d['name']}: does not fit: {x}")
    print(f"total: {total_miss} of {total_need} arguments without an entry, in {n_decls} "
          f"declarations; {total_issues} entries that do not fit")
    old = declsfile.changed(REPO, dump["meta"])
    if old:
        print(f"note: {len(old)} Lean files have changed since this dump was made "
              f"({dump['meta'].get('commit', '?')}), {old[0]} among them; "
              "tools/browser/build.py makes a new one")
    return 1 if args.strict and (total_miss or total_issues) else 0


if __name__ == "__main__":
    sys.exit(main())
