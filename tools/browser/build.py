#!/usr/bin/env python3
"""Build the declaration browser from the compiled library.

Run from anywhere, after `lake build`:

    tools/browser/build.py

It finds the compiled modules of the library, runs `Dump.lean` on them (one Lean process) and
writes, into `tools/browser/out/`:

    decls.json   one record per declaration; also read by `scripts/check_cites.py`
    index.html   a self-contained page (data embedded; opens from disk)
    summary.md   counts, statements over concrete scalars, added axioms and `sorry`

See `README.md` in this folder for the options, the cost and the known limits.
"""

import argparse
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# ---- Configuration -------------------------------------------------------------------------

# Repository and branch for the source links: <REPO_URL>/blob/<branch>/<file>#L<line>.
# The branch is read from git; FALLBACK_BRANCH is used outside a git checkout or on a detached
# HEAD. `--branch` overrides both.
REPO_URL = "https://github.com/mensch72/lean_safe_agent_design"
FALLBACK_BRANCH = "main"

LIBRARY = "SafeAgents"          # Lake library whose modules are dumped
ROOT_NAMESPACE = "SafeAgents"   # only declarations under this namespace are listed
STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TYPE_CAP = 4000                 # characters of a pretty-printed type that are kept
MIN_FREE_GB = 3.0               # do not start Lean with less available memory than this

# --------------------------------------------------------------------------------------------

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
OLEAN_DIR = REPO / ".lake" / "build" / "lib" / "lean"


def fail(message):
    """Stop with exit code 2: nothing was written."""
    print(f"build.py: {message}", file=sys.stderr)
    sys.exit(2)


def git(*args):
    """Output of a git command in the repository, or None if it fails."""
    try:
        r = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True, check=True)
        return r.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def current_branch():
    branch = git("rev-parse", "--abbrev-ref", "HEAD")
    return branch if branch and branch != "HEAD" else FALLBACK_BRANCH


def module_of(path, base):
    return ".".join(path.relative_to(base).with_suffix("").parts)


def find_modules(library, from_source):
    """Modules of a library, with warnings about missing sources and modules that are not compiled."""
    warnings = []
    built = {}
    for p in [OLEAN_DIR / f"{library}.olean", *sorted((OLEAN_DIR / library).rglob("*.olean"))]:
        if p.is_file():
            built[module_of(p, OLEAN_DIR)] = p
    sources = {}
    for p in [REPO / f"{library}.lean", *sorted((REPO / library).rglob("*.lean"))]:
        if p.is_file():
            sources[module_of(p, REPO)] = p
    modules = []
    for m in sorted(sources if from_source else built):
        if m not in sources:
            warnings.append(f"{m}: compiled module without source file; skipped (stale build output)")
        elif m not in built:
            warnings.append(f"{m}: not compiled; skipped (run `lake build`)")
        else:
            modules.append(m)
    if not from_source:
        for m in sorted(set(sources) - set(built)):
            warnings.append(f"{m}: source file without compiled module; not in the dump "
                            "(not imported by the root file, or not built)")
    return modules, warnings


def available_gb():
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 1024 / 1024
    except OSError:
        pass
    return None


def lean_environment():
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    env.setdefault("LEAN_NUM_THREADS", "1")
    return env


def not_current(modules):
    """The modules whose compiled form is not current, according to Lake (it compares content
    hashes of the sources and of everything they import; `--no-build` compiles nothing)."""
    cmd = ["lake", "build", "--no-build", *("+" + m for m in modules)]
    try:
        r = subprocess.run(cmd, cwd=REPO, env=lean_environment(), capture_output=True, text=True)
    except OSError as e:
        fail(f"cannot run lake ({e})")
    if r.returncode == 0:
        return []
    lines = (r.stdout + r.stderr).splitlines()
    if r.returncode != 3:               # 3 is Lake's code for "a build would be needed"
        fail(f"lake could not check the build (exit code {r.returncode}): " + " | ".join(lines[-3:]))
    return [line[2:].strip() for line in lines if line.startswith("- ")] or ["(not named by lake)"]


def run_dump(modules, raw_path, root, cap):
    """Run Dump.lean in one Lean process. Returns (seconds, peak memory in MB)."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write("\n".join(modules) + "\n")
        module_file = f.name
    cmd = ["lake", "env", "lean", "--run", str(HERE / "Dump.lean"), str(raw_path),
           "--root", root, "--cap", str(cap), "--modules", module_file]
    start = time.time()
    try:
        r = subprocess.run(cmd, cwd=REPO, env=lean_environment())
    except OSError as e:
        fail(f"cannot run lake ({e})")
    finally:
        os.unlink(module_file)
    seconds = time.time() - start
    if r.returncode != 0:
        fail(f"the dump failed with exit code {r.returncode}")
    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    return seconds, peak_mb


def enrich(decls):
    """Sort the records and add `usedBy` and `scalarsVia` (the declarations in the statement
    through which a concrete scalar type enters it)."""
    decls.sort(key=lambda d: (d["file"], d.get("line", 0), d["name"]))
    by_name = {}
    for d in decls:
        by_name.setdefault(d["name"], d)
    used_by = {}
    for d in decls:
        for u in set(d["usesType"]) | set(d["usesBody"]):
            used_by.setdefault(u, []).append(d["name"])
    for d in decls:
        d["usedBy"] = sorted(set(used_by.get(d["name"], [])))

    # A statement can mention a concrete scalar type through another declaration, for example
    # through `abbrev Scalar := ℚ` or a constant of type ℚ. `brings[n]` says that referring to `n`
    # brings such a type in: its own type or definition mentions one, or its type or (for
    # definitions, not for proofs) its body refers to a declaration that does. It is computed
    # backwards from the declarations that mention a scalar type themselves.
    def behind(d):
        return d["usesType"] if d["kind"] == "theorem" else d["usesType"] + d["usesBody"]

    referrers = {}
    for d in decls:
        for n in behind(d):
            referrers.setdefault(n, []).append(d["name"])
    brings = set()
    todo = [d["name"] for d in decls if d["scalars"] or d.get("scalarsBody")]
    while todo:
        n = todo.pop()
        if n not in brings:
            brings.add(n)
            todo.extend(referrers.get(n, []))
    for d in decls:
        d["scalarsVia"] = sorted(n for n in set(d["usesType"]) if n in brings and n != d["name"])
    return decls


def compact(d):
    """Drop empty fields; they are the majority and the page treats a missing field as empty."""
    return {k: v for k, v in d.items() if v not in ([], "", None, False)}


def cite(d):
    where = f"{d['file']}:{d['line']}" if d.get("line") else d["file"]
    return f"`{d['name']}` (`{where}`)"


def write_summary(path, meta, decls, generated, warnings):
    kinds = {}
    files = {}
    for d in decls:
        kinds[d["kind"]] = kinds.get(d["kind"], 0) + 1
        f = files.setdefault(d["file"], [0, 0])
        f[0] += 1
        f[1] += d["kind"] == "theorem"
    direct = [d for d in decls if d["scalars"]]
    indirect = [d for d in decls if not d["scalars"] and d["scalarsVia"]]
    added = [d for d in decls if any(a not in STANDARD_AXIOMS for a in d["axioms"])]

    out = ["# Declaration summary", ""]
    out.append("Generated by `tools/browser/build.py` from the compiled library. Do not edit by hand.")
    out.append("")
    state = " (with uncommitted changes to Lean files)" if meta["dirty"] else ""
    out.append(f"- Branch `{meta['branch']}`, commit `{meta['commit']}`{state}; Lean {meta['lean']}.")
    out.append(f"- {len(meta['modules'])} modules, {len(decls)} declarations under "
               f"`{meta['root']}`, {len(generated)} further names generated by Lean.")
    for w in warnings:
        out.append(f"- Warning: {w}")
    out += ["", "## Declarations by kind", "", "| Kind | Count |", "|---|---:|"]
    out += [f"| {k} | {n} |" for k, n in sorted(kinds.items(), key=lambda kv: (-kv[1], kv[0]))]
    out.append(f"| total | {len(decls)} |")
    out += ["", "## Declarations by file", "", "| File | Declarations | Theorems |", "|---|---:|---:|"]
    out += [f"| `{f}` | {n} | {t} |" for f, (n, t) in sorted(files.items())]

    scalar_list = ", ".join(f"`{s}`" for s in meta["scalarTypes"])
    out += ["", "## Statements over concrete scalars", ""]
    out.append(f"Types watched: {scalar_list}. The core is to be stated over a generic ordered "
               "field; entries here should be examples or belong to a layer that needs the type.")
    out += ["", f"### The type mentions a concrete scalar type ({len(direct)})", ""]
    out += [f"- {cite(d)}: {', '.join(d['scalars'])}" for d in direct] or ["None."]
    out += ["", "### The type refers to a declaration whose type or definition does "
            f"({len(indirect)})", ""]
    out += [f"- {cite(d)}: through {', '.join(f'`{n}`' for n in d['scalarsVia'])}"
            for d in indirect] or ["None."]

    std = ", ".join(f"`{a}`" for a in STANDARD_AXIOMS)
    out += ["", f"## Declarations depending on `sorryAx` or on axioms other than {std} "
            f"({len(added)})", ""]
    out += [f"- {cite(d)}: {', '.join(a for a in d['axioms'] if a not in STANDARD_AXIOMS)}"
            for d in added] or ["None."]
    path.write_text("\n".join(out) + "\n", encoding="utf-8")
    return len(direct), len(indirect), len(added)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--library", action="append", metavar="NAME",
                    help=f"Lake library to dump (default {LIBRARY}); may be repeated")
    ap.add_argument("--modules", nargs="+", metavar="MODULE",
                    help="dump exactly these compiled modules instead of a whole library")
    ap.add_argument("--from-source", action="store_true",
                    help="take the module list from the source tree, not from the build output")
    ap.add_argument("--dump", metavar="FILE",
                    help="reuse the raw output of an earlier Dump.lean run; Lean is not started")
    ap.add_argument("--out", metavar="DIR", default=str(HERE / "out"), help="output folder")
    ap.add_argument("--root", default=ROOT_NAMESPACE, help="root namespace of listed declarations")
    ap.add_argument("--branch", help="branch (or commit) for the source links")
    ap.add_argument("--allow-stale", action="store_true",
                    help="continue when Lake reports compiled modules that are not current")
    ap.add_argument("--min-free-gb", type=float, default=MIN_FREE_GB,
                    help="refuse to start Lean with less available memory (0 disables the check)")
    ap.add_argument("--strict", action="store_true",
                    help="exit with code 1 if a declaration depends on sorryAx or an added axiom")
    args = ap.parse_args()

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    # With an explicit module list or a reused dump the libraries are not known.
    libraries = args.library or ([] if args.modules or args.dump else [LIBRARY])
    warnings = []
    stale = []

    if args.dump:
        raw = json.loads(Path(args.dump).read_text(encoding="utf-8"))
        modules = raw["modules"]
    else:
        if args.modules:
            modules = args.modules
        else:
            modules = []
            for lib in libraries:
                found, w = find_modules(lib, args.from_source)
                modules += found
                warnings += w
        if not modules:
            fail("no compiled modules found; run `lake build` first")
        free = available_gb()
        if free is not None and free < args.min_free_gb:
            fail(f"only {free:.1f} GB of memory available, {args.min_free_gb:.1f} GB wanted; "
                 "retry later or lower --min-free-gb")
        stale = not_current(modules)
        if stale and not args.allow_stale:
            fail(f"the compiled form of {', '.join(stale)} is not current; run `lake build` first "
                 "(or pass --allow-stale to describe the last compiled state)")
        warnings += [f"{m}: the compiled module is not current; its records describe the last "
                     "compiled state" for m in stale]
        raw_path = out / "dump.raw.json"
        seconds, peak_mb = run_dump(modules, raw_path, args.root, TYPE_CAP)
        print(f"dump: {len(modules)} modules, {seconds:.1f} s, peak memory {peak_mb:.0f} MB")
        raw = json.loads(raw_path.read_text(encoding="utf-8"))
        raw_path.unlink()

    decls = enrich(raw["decls"])
    generated = raw["generated"]

    # Hashes of the source files let the citation checker see whether this dump is current.
    # A module that was not current gets no valid hash, so the checker will not trust the dump.
    sources = {}
    for m in modules:
        f = "/".join(m.split(".")) + ".lean"
        if m in stale:
            sources[f] = "not current when the dump was made"
        elif (REPO / f).is_file():
            sources[f] = hashlib.sha256((REPO / f).read_bytes()).hexdigest()
        else:
            warnings.append(f"{m}: source file {f} not found; source links for it will not work")

    kinds = {}
    files = {}
    for d in decls:
        kinds[d["kind"]] = kinds.get(d["kind"], 0) + 1
        files[d["file"]] = files.get(d["file"], 0) + 1
    meta = {
        "root": raw["root"],
        "repo": REPO_URL,
        "branch": args.branch or current_branch(),
        "commit": git("rev-parse", "--short", "HEAD") or "unknown",
        "dirty": bool(sources and git("status", "--porcelain", "--", *sources)),
        "lean": raw["lean"],
        "cap": TYPE_CAP,
        "modules": modules,
        "stale": stale,
        "libraries": libraries,
        "sources": sources,
        "standardAxioms": STANDARD_AXIOMS,
        "scalarTypes": raw["scalarTypes"],
        "kinds": sorted(kinds.items(), key=lambda kv: (-kv[1], kv[0])),
        "files": sorted(files.items()),
    }

    # decls.json: one record per line, so that diffs between two builds stay readable.
    lines = ["{", '"meta": ' + json.dumps(meta, ensure_ascii=False) + ",", '"decls": [']
    lines += [json.dumps(compact(d), ensure_ascii=False, sort_keys=True) + ("," if i + 1 < len(decls) else "")
              for i, d in enumerate(decls)]
    lines += ["],", '"generated": ' + json.dumps(generated, ensure_ascii=False), "}"]
    (out / "decls.json").write_text("\n".join(lines) + "\n", encoding="utf-8")

    # index.html: the data goes into a JSON script element; `<`, `>` and `&` are escaped so that
    # no declaration text can end the element.
    page_meta = {k: v for k, v in meta.items() if k not in ("sources", "modules", "libraries")}
    data = json.dumps({"meta": page_meta, "decls": [compact(d) for d in decls]},
                      ensure_ascii=False, separators=(",", ":"))
    data = data.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    page = (HERE / "template.html").read_text(encoding="utf-8")
    page = page.replace("__TITLE__", f"{meta['root']}: declarations").replace("__DATA__", data)
    (out / "index.html").write_text(page, encoding="utf-8")

    n_direct, n_indirect, n_added = write_summary(out / "summary.md", meta, decls, generated, warnings)

    for w in warnings:
        print(f"warning: {w}")
    print(f"{len(decls)} declarations ({len(generated)} generated names) from {len(modules)} modules; "
          f"{n_direct} + {n_indirect} statements over concrete scalars (direct + indirect); "
          f"{n_added} with sorryAx or added axioms")
    print(f"wrote {out / 'decls.json'}, {out / 'index.html'}, {out / 'summary.md'}")
    return 1 if args.strict and n_added else 0


if __name__ == "__main__":
    sys.exit(main())
