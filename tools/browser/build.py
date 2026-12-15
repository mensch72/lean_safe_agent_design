#!/usr/bin/env python3
"""Build the project browser from the compiled libraries.

Run from anywhere, after `lake build` (of the libraries to be shown):

    tools/browser/build.py

It reads `config.json` beside this file, finds the compiled modules of each configured library,
runs `Dump.lean` on them (one Lean process per library, one at a time, each under the lock
`/tmp/lean.lock`) and writes, into `tools/browser/out/`:

    index.html        the page (project data embedded; opens from disk, no server)
    data/<lib>.js     the declarations of one library, loaded by the page when needed
    decls.json        one record per declaration of the libraries marked `declsJson`; also read
                      by `scripts/check_cites.py`
    summary.md        counts, statements over concrete scalars, added axioms and `sorry`, the
                      layer check, the claims and the verdict matrices

The raw dump of a library is kept in `tools/browser/.cache/` and reused while its compiled
modules and `Dump.lean` are unchanged, so a library that did not change starts no Lean process.

See `README.md` in this folder for the options, the cost and the known limits.
"""

import argparse
import bisect
import fcntl
import fnmatch
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
OLEAN_DIR = REPO / ".lake" / "build" / "lib" / "lean"
CACHE = HERE / ".cache"
CONFIG = json.loads((HERE / "config.json").read_text(encoding="utf-8"))

REPO_URL = CONFIG["repo"]
FALLBACK_BRANCH = CONFIG["fallbackBranch"]
STANDARD_AXIOMS = CONFIG["standardAxioms"]
TYPE_CAP = CONFIG["typeCap"]
MIN_FREE_GB = CONFIG["minFreeGb"]
LOCK = CONFIG.get("lock")
PROJECT = CONFIG["project"]
LIBRARIES = {lib["name"]: lib for lib in CONFIG["libraries"]}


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


def module_file(m):
    return "/".join(m.split(".")) + ".lean"


def find_modules(library, from_source):
    """Modules of a library, with warnings about missing sources and modules that are not
    compiled. Only file names are read here, not the files."""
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
    env.setdefault("LEAN_NUM_THREADS", "2")
    return env


@contextmanager
def lean_lock():
    """The lock that every Lean process of the project holds (plan Section 8.2), taken for one
    process only. Without a configured lock nothing is taken."""
    if not LOCK:
        yield
        return
    with open(LOCK, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(f, fcntl.LOCK_UN)


def not_current(modules, args):
    """The modules whose compiled form is not current, according to Lake (it compares content
    hashes of the sources and of everything they import; `--no-build` compiles nothing). With
    `--no-lake` Lake is not asked and every module counts as not checked."""
    if args.no_lake:
        return list(modules)
    cmd = ["lake", "build", "--no-build", *("+" + m for m in modules)]
    try:
        with lean_lock():
            r = subprocess.run(cmd, cwd=REPO, env=lean_environment(), capture_output=True, text=True)
    except OSError as e:
        fail(f"cannot run lake ({e})")
    if r.returncode == 0:
        return []
    lines = (r.stdout + r.stderr).splitlines()
    if r.returncode != 3:               # 3 is Lake's code for "a build would be needed"
        fail(f"lake could not check the build (exit code {r.returncode}): " + " | ".join(lines[-3:]))
    return [line[2:].strip() for line in lines if line.startswith("- ")] or ["(not named by lake)"]


def run_dump(modules, raw_path, options):
    """Run Dump.lean in one Lean process under the lock. Returns (seconds, peak memory in MB);
    the time does not include waiting for the lock."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write("\n".join(modules) + "\n")
        module_file_list = f.name
    cmd = ["lake", "env", "lean", "--run", str(HERE / "Dump.lean"), str(raw_path),
           *options, "--cap", str(TYPE_CAP), "--modules", module_file_list]
    try:
        with lean_lock():
            start = time.time()
            p = subprocess.Popen(cmd, cwd=REPO, env=lean_environment())
            # The resource usage of this process and its children alone (`lake env` waits for
            # Lean), not the running maximum over all children of this script.
            _, code, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(code)
            seconds = time.time() - start
    except OSError as e:
        fail(f"cannot run lake ({e})")
    finally:
        os.unlink(module_file_list)
    if p.returncode != 0:
        fail(f"the dump failed with exit code {p.returncode}")
    return seconds, usage.ru_maxrss / 1024


def fingerprint(modules, options):
    """What the raw dump of a library depends on: Dump.lean, the options and the compiled
    modules (Lake's hash of each `.olean`, or its size and time)."""
    h = hashlib.sha256((HERE / "Dump.lean").read_bytes())
    h.update(json.dumps([options, TYPE_CAP]).encode())
    for m in modules:
        olean = OLEAN_DIR / (module_file(m)[:-len(".lean")] + ".olean")
        marker = olean.with_name(olean.name + ".hash")
        if marker.is_file():
            stamp = marker.read_text().strip()
        elif olean.is_file():
            st = olean.stat()
            stamp = f"{st.st_size}:{st.st_mtime_ns}"
        else:
            stamp = "missing"
        h.update(f"{m}={stamp}\n".encode())
    return h.hexdigest()


def dump_options(lib):
    return ["--by-module", "--root", lib["namespace"], *[x for p in PROJECT for x in ("--project", p)]]


def obtain_library(name, args):
    """The raw dump of one library and its record (modules, warnings, stale modules, cost):
    from the cache if it is valid, otherwise from a new Lean process."""
    lib = LIBRARIES[name]
    modules, warnings = find_modules(name, args.from_source)
    if not modules:
        fail(f"no compiled modules of {name} found; run `lake build {name}` first")
    stale = not_current(modules, args)
    if stale and not args.allow_stale and not args.no_lake:
        fail(f"the compiled form of {', '.join(stale[:5])}{' ...' if len(stale) > 5 else ''} "
             f"({name}) is not current; run `lake build {name}` first "
             "(or pass --allow-stale to describe the last compiled state)")
    if args.no_lake:
        warnings.append(f"{name}: not checked against the sources (--no-lake); the records "
                        "describe the last compiled state")
    else:
        warnings += [f"{m}: the compiled module is not current; its records describe the last "
                     "compiled state" for m in stale]
    options = dump_options(lib)
    fp = fingerprint(modules, options)
    raw_path, info_path = CACHE / f"{name}.raw.json", CACHE / f"{name}.info.json"
    info = json.loads(info_path.read_text()) if info_path.is_file() else {}
    if not args.fresh and raw_path.is_file() and info.get("fingerprint") == fp:
        print(f"{name}: compiled modules unchanged since the last dump; cached dump reused")
        info.update(stale=stale, warnings=warnings, reused=True)
    else:
        free = available_gb()
        if free is not None and free < args.min_free_gb:
            fail(f"only {free:.1f} GB of memory available, {args.min_free_gb:.1f} GB wanted; "
                 "retry later or lower --min-free-gb")
        CACHE.mkdir(parents=True, exist_ok=True)
        seconds, peak_mb = run_dump(modules, raw_path, options)
        print(f"{name}: dump of {len(modules)} modules, {seconds:.1f} s, peak memory {peak_mb:.0f} MB")
        info = {"fingerprint": fp, "seconds": round(seconds, 1), "peakMB": round(peak_mb),
                "modules": modules, "made": time.strftime("%Y-%m-%d %H:%M")}
        info_path.write_text(json.dumps(info, indent=1))
        info.update(stale=stale, warnings=warnings, reused=False)
    raw = json.loads(raw_path.read_text(encoding="utf-8"))
    return raw, info


def cached_library(name):
    """A library that is not dumped in this run, from the cache, if there is one."""
    raw_path, info_path = CACHE / f"{name}.raw.json", CACHE / f"{name}.info.json"
    if not (raw_path.is_file() and info_path.is_file()):
        return None
    info = json.loads(info_path.read_text())
    info.update(stale=[], warnings=[f"{name}: taken from the cache of {info.get('made', '?')}; "
                                    "not checked against the build in this run"], reused=True,
                cachedOnly=True)
    return json.loads(raw_path.read_text(encoding="utf-8")), info


# ---- Records -------------------------------------------------------------------------------

def enrich(decls):
    """Sort the records and add `usedBy` and `scalarsVia` (the declarations in the statement
    through which a concrete scalar type enters it)."""
    decls.sort(key=lambda d: (d["file"], d.get("line", 0), d["name"]))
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


def status(d):
    """proved, sorry (depends on `sorryAx`) or axiom (on another added axiom)."""
    added = [a for a in d.get("axioms", []) if a not in STANDARD_AXIOMS]
    return "sorry" if "sorryAx" in added else "axiom" if added else "proved"


def plain(via):
    """A conclusion entry reached through `∧` only (or directly): it states its predicate."""
    return all(c == "∧" for c in via)


# ---- Derived edges: claims and verdicts ----------------------------------------------------

def claims_of(decls, by_name):
    """Claims: definitions `X : Prop` without explicit arguments (binders of types and instances
    are allowed). A theorem settles X if its conclusion is X or ¬ X (directly or as a conjunct);
    with further hypotheses it settles it conditionally."""
    claims = {d["name"] for d in decls
              if d["kind"] in ("def", "abbrev") and d.get("tSort") == "Prop" and not d.get("tArgs")}
    settles = {}
    for t in decls:
        if t["kind"] != "theorem":
            continue
        for e in t.get("tConcl", []):
            head, pol, via = e[:3]
            if head in claims and plain(via):
                settles.setdefault(head, []).append(
                    {"thm": t["name"], "pol": pol, "cond": bool(t.get("tHyps")), "status": status(t)})
    ledger = []
    for c in sorted(claims):
        ss = settles.get(c, [])
        firm = [s for s in ss if not s["cond"] and s["status"] == "proved"]
        pos, neg = any(s["pol"] > 0 for s in firm), any(s["pol"] < 0 for s in firm)
        if pos and neg:
            st = "contradictory"
        elif pos:
            st = "proved"
        elif neg:
            st = "refuted"
        elif any(not s["cond"] for s in ss):
            st = "sorry"
        elif ss:
            st = "conditional"
        else:
            st = "open"
        d = by_name[c]
        # Not every closed proposition is a claim: the named hypotheses of rule 8a and the
        # axioms of a level are assumed, not to be settled (the main session, 15 December 2026).
        last = c.rsplit(".", 1)[-1]
        if d.get("module", "").startswith("SafeAgents.Axiomatics.Classical"):
            role = "named hypothesis"
        elif last.startswith("Axiom"):
            role = "axiom"
        else:
            role = "claim"
        if role != "claim" and st == "open":
            st = "assumed"
        ledger.append({"claim": c, "lib": d["lib"], "role": role, "status": st, "settledBy": ss})
    return ledger


def selects(spec, d):
    """Does the declaration `d` satisfy a row or column specification of a verdict matrix?"""
    libs = spec.get("library")
    if libs and d["lib"] not in ([libs] if isinstance(libs, str) else libs):
        return False
    if "kinds" in spec and d["kind"] not in spec["kinds"]:
        return False
    if "namespace" in spec and not d["name"].startswith(spec["namespace"] + "."):
        return False
    if "pattern" in spec and not re.search(spec["pattern"], d["name"]):
        return False
    if "exclude" in spec and re.search(spec["exclude"], d["name"]):
        return False
    if "sort" in spec and d.get("tSort") != spec["sort"]:
        return False
    if "resultType" in spec and not set(spec["resultType"]) & set(d.get("tRes", [])):
        return False
    if "args" in spec and d.get("tArgs", []) != spec["args"]:
        return False
    if "argsExclude" in spec and set(spec["argsExclude"]) & {h for a in d.get("tArgs", []) for h in a}:
        return False
    return True


def verdict_matrices(decls):
    """For each configured matrix: the rows, the columns and the cells. A verdict is a theorem
    whose conclusion (after the binders of types and instances, directly or as a conjunct) is
    `P s …` or `¬ P s …` with P a column and the head of its first explicit argument s a row;
    with further hypotheses it is conditional. With `"subject": "lastRow"` the subject is the
    last explicit argument whose head is a row (for axioms that take the objects of several
    levels). If s has constant parameters (`odrsuw (ownerInfos ℚ)`), the row is s with them
    (`odrsuw(ownerInfos)`): the configured row `odrsuw` then stands for its instances."""
    out = []
    for spec in CONFIG["verdicts"]:
        heads = [d["name"] for d in decls if selects(spec["rows"], d)]
        cols = [d["name"] for d in decls if selects(spec["columns"], d)]
        rset, cset = set(heads), set(cols)
        cells, subjects = {}, {}
        for t in decls:
            if t["kind"] != "theorem":
                continue
            for e in t.get("tConcl", []):
                head, pol, via, args = e[:4]
                if head not in cset or not plain(via):
                    continue
                at = [i for i, a in enumerate(args) if a in rset]
                if not at or (spec.get("subject", "first") == "first" and at[0] != 0):
                    continue
                i = at[0] if spec.get("subject", "first") == "first" else at[-1]
                row = (e[4][i] if len(e) > 4 else "") or args[i]
                subjects.setdefault(args[i], set()).add(row)
                cells.setdefault(f"{row}|{head}", []).append(
                    [t["name"], pol, 1 if t.get("tHyps") else 0, status(t)])
        rows = []
        for h in heads:
            rows += sorted(subjects.get(h, {h}), key=lambda r: (r != h, r))
        out.append({"id": spec["id"], "title": spec["title"], "about": spec.get("about", ""),
                    "rows": rows, "columns": cols, "cells": cells})
    return out


def cell_state(entries):
    """The state of a cell from its theorems: holds, fails, holds or fails with `sorry`,
    conditional; `both` if unconditional proofs of both exist."""
    firm = [e for e in entries if not e[2] and e[3] == "proved"]
    if any(e[1] > 0 for e in firm) and any(e[1] < 0 for e in firm):
        return "both"
    if firm:
        return "holds" if firm[0][1] > 0 else "fails"
    loose = [e for e in entries if not e[2]]
    if loose:
        return "holds (sorry)" if loose[0][1] > 0 else "fails (sorry)"
    return "conditional"


# ---- Architecture: folders, imports, the layer check ---------------------------------------

def folder_of(m, all_modules):
    """The folder of a module: its first `depth` components; a file at the top level of a
    library without a folder of the same name belongs to the library itself."""
    depth = CONFIG["folders"]["depth"]
    parts = m.split(".")
    if len(parts) < depth:
        return parts[0]
    f = ".".join(parts[:depth])
    if len(parts) == depth and not any(x.startswith(f + ".") for x in all_modules):
        return parts[0]
    return f


def under(m, prefix):
    return m == prefix or m.startswith(prefix + ".")


def external_of(m):
    for e in CONFIG["folders"]["external"]:
        if under(m, e):
            return e
    return m.split(".")[0]


def layer_problem(a, b, fa, fb):
    """Why the import of module `b` by module `a` breaks the layer rule, or None."""
    for pa, pb in CONFIG["folders"]["forbidden"]:
        if under(a, pa) and under(b, pb):
            return f"{pa} must not import {pb}"
    if a in CONFIG["folders"]["rootImportsAny"] or fa == fb:
        return None
    layers = CONFIG["folders"]["layers"]
    la, lb = layers.get(fa), layers.get(fb)
    if la is None or lb is None:
        return None
    if lb > la:
        return f"imports upwards (layer {la} imports layer {lb})"
    if lb == la:
        return f"imports another library of its own layer ({la})"
    return None


def architecture(libs, decls):
    """Modules with their counts, folders, import edges and the layer check."""
    all_modules = set()
    for raw, _ in libs.values():
        all_modules.update(raw["modules"])
    stats = {}
    for d in decls:
        s = stats.setdefault(d["module"], [0, 0, 0, 0])
        s[0] += 1
        s[1] += d["kind"] == "theorem"
        st = status(d)
        s[2] += st == "sorry"
        s[3] += st == "axiom"
    modules, edges, problems = [], [], []
    for name, (raw, _) in libs.items():
        for m in raw["modules"]:
            s = stats.get(m, [0, 0, 0, 0])
            modules.append({"name": m, "lib": name, "folder": folder_of(m, all_modules),
                            "decls": s[0], "theorems": s[1], "sorry": s[2], "axiom": s[3]})
        for m, imps in raw.get("imports", {}).items():
            fa = folder_of(m, all_modules)
            for b in imps:
                if b == "Init":
                    continue
                if b in all_modules:
                    fb = folder_of(b, all_modules)
                    p = layer_problem(m, b, fa, fb)
                    edges.append([m, b, p or ""])
                else:
                    p = layer_problem(m, b, fa, external_of(b))
                    edges.append([m, "ext:" + external_of(b), p or ""])
                if p:
                    problems.append({"from": m, "to": b, "problem": p})
    layered = {f for f in CONFIG["folders"]["layers"]}
    unlayered = sorted({mod["folder"] for mod in modules if mod["lib"] == "SafeAgents"
                        and mod["folder"] != "SafeAgents" and mod["folder"] not in layered})
    return {"modules": modules, "edges": edges, "problems": problems, "unlayered": unlayered}


# ---- Documents: sections, citations, mentions ----------------------------------------------

def load_check_cites():
    path = REPO / "scripts" / "check_cites.py"
    if not path.is_file():
        return None
    spec = importlib.util.spec_from_file_location("check_cites_for_browser", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


HEADING = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
TASK = re.compile(r"^- (\d+\.\d+[a-z]?)\b")
FENCE = re.compile(r"^\s*(```|~~~)")
TICKS = re.compile(r"`([^`\n]+)`")


def sections_of(text, tasks):
    """Sections of a Markdown text: (title, level, first line, start offset), from headings and,
    if `tasks`, from list items that start with a task number."""
    out, pos, fence, path = [], 0, None, []
    for no, line in enumerate(text.splitlines(keepends=True), start=1):
        f = FENCE.match(line)
        if f:
            fence = None if fence == f.group(1) else (fence or f.group(1))
        elif fence is None:
            h = HEADING.match(line.rstrip("\n"))
            t = TASK.match(line) if tasks else None
            if h:
                level = len(h.group(1))
                out.append((h.group(2), level, no, pos))
            elif t:
                out.append((f"Task {t.group(1)}", 7, no, pos))
        pos += len(line)
    return out


def documents(decls, modules):
    """Every configured document with its sections, and the declarations each section cites
    (a checked citation: a full name, with or without its location) or mentions (a name in
    backticks that is the unique full name or the unique ending of a declaration's name)."""
    cc = load_check_cites()
    conf = CONFIG["documents"]
    files = []
    for pattern in conf["include"]:
        files += sorted(REPO.glob(pattern))
    seen, docs = set(), []
    for p in files:
        rel = p.relative_to(REPO).as_posix()
        if rel in seen or not p.is_file() or any(fnmatch.fnmatch(rel, x) for x in conf["exclude"]):
            continue
        seen.add(rel)
        docs.append((rel, p))
    names = {d["name"] for d in decls}
    ending = {}
    for n in names:
        parts = n.split(".")
        for i in range(1, len(parts)):
            ending.setdefault(".".join(parts[i:]), set()).add(n)
    module_names = {m["name"] for m in modules}
    out, refs = [], []
    for di, (rel, p) in enumerate(docs):
        text = p.read_text(encoding="utf-8", errors="replace")
        secs = sections_of(text, rel in conf.get("tasks", []))
        starts = [s[3] for s in secs]
        line_starts = [0] + [m.end() for m in re.finditer("\n", text)]

        def where(pos):
            i = bisect.bisect_right(starts, pos) - 1
            return i, bisect.bisect_right(line_starts, pos)

        taken = set()
        masked = cc.mask(text, False) if cc else text
        if cc:
            for c in cc.find_citations(text, False):
                if c.kind == "malformed":
                    continue
                si, line = where(c.pos)
                if c.name in names:
                    refs.append([di, si, c.name, "cite", line])
                elif c.name in module_names:
                    refs.append([di, si, c.name, "module", line])
                taken.add(c.pos)
        if conf.get("mentions"):
            for m in TICKS.finditer(masked):
                if m.start() in taken:
                    continue
                token = m.group(1).strip()
                if not re.fullmatch(r"[^\W\d][\w'!?.]*", token) or token.endswith("."):
                    continue
                si, line = where(m.start())
                if token in names:
                    refs.append([di, si, token, "cite" if "." in token else "mention", line])
                elif token in module_names:
                    refs.append([di, si, token, "module", line])
                elif len(token) >= 4 and len(ending.get(token, ())) == 1:
                    refs.append([di, si, next(iter(ending[token])), "mention", line])
        out.append({"file": rel, "lines": len(line_starts),
                    "sections": [[s[0], s[1], s[2]] for s in secs]})
    return out, refs


# ---- Summary -------------------------------------------------------------------------------

def cite(d):
    where = f"{d['file']}:{d['line']}" if d.get("line") else d["file"]
    return f"`{d['name']}` (`{where}`)"


def write_summary(path, meta, decls, generated, warnings, arch, ledger, matrices):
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
    out.append("Generated by `tools/browser/build.py` from the compiled libraries. Do not edit by hand.")
    out.append("")
    state = " (with uncommitted changes to Lean files)" if meta["dirty"] else ""
    out.append(f"- Branch `{meta['branch']}`, commit `{meta['commit']}`{state}; Lean {meta['lean']}.")
    out.append(f"- Libraries in `decls.json`: {', '.join(meta['libraries'])}; {len(meta['modules'])} "
               f"modules, {len(decls)} declarations, {len(generated)} further names generated by Lean.")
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

    out += ["", f"## Layer check of the imports ({len(arch['problems'])} problems)", ""]
    out.append("The folder layers and forbidden imports of `tools/browser/config.json` (plan "
               "Section 7.3), checked on the module headers of the compiled modules.")
    out.append("")
    out += [f"- `{p['from']}` imports `{p['to']}`: {p['problem']}" for p in arch["problems"]] or ["None."]
    if arch["unlayered"]:
        out.append(f"- Folders of `SafeAgents` without a layer: {', '.join(arch['unlayered'])}.")

    counts = {}
    for c in ledger:
        counts[c["status"]] = counts.get(c["status"], 0) + 1
    out += ["", f"## Claims ({len(ledger)})", ""]
    out.append("Definitions `X : Prop` without explicit arguments, with the theorems that prove "
               "or refute them: " + (", ".join(f"{n} {k}" for k, n in sorted(counts.items())) or "none") + ".")
    out += ["", "## Verdict matrices", "", "| Matrix | Rows | Columns | Filled cells |", "|---|---:|---:|---:|"]
    out += [f"| {m['title']} | {len(m['rows'])} | {len(m['columns'])} | {len(m['cells'])} |"
            for m in matrices]
    path.write_text("\n".join(out) + "\n", encoding="utf-8")
    return len(direct), len(indirect), len(added)


# ---- Main ----------------------------------------------------------------------------------

def shard_js(name, payload):
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    data = data.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
    return f"window.__browserShard({json.dumps(name)},{data});\n"


def legacy_modules(args):
    """`--modules` or `--dump`: one set of modules dumped by namespace, as before; it is shown
    as the library `modules`."""
    if args.dump:
        raw = json.loads(Path(args.dump).read_text(encoding="utf-8"))
        return raw, {"stale": [], "warnings": [], "reused": True}
    modules = args.modules
    stale = not_current(modules, args)
    if stale and not args.allow_stale and not args.no_lake:
        fail(f"the compiled form of {', '.join(stale)} is not current; run `lake build` first "
             "(or pass --allow-stale to describe the last compiled state)")
    CACHE.mkdir(parents=True, exist_ok=True)
    raw_path = CACHE / "modules.raw.json"
    seconds, peak_mb = run_dump(modules, raw_path, ["--root", args.root])
    print(f"dump: {len(modules)} modules, {seconds:.1f} s, peak memory {peak_mb:.0f} MB")
    raw = json.loads(raw_path.read_text(encoding="utf-8"))
    warnings = [f"{m}: the compiled module is not current" for m in stale]
    return raw, {"stale": stale, "warnings": warnings, "reused": False,
                 "seconds": round(seconds, 1), "peakMB": round(peak_mb)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--library", action="append", metavar="NAME",
                    help="dump this configured library (may be repeated); default: those marked "
                         "`default` in config.json. Other libraries are taken from the cache.")
    ap.add_argument("--modules", nargs="+", metavar="MODULE",
                    help="dump exactly these compiled modules (by namespace, see --root)")
    ap.add_argument("--from-source", action="store_true",
                    help="take the module list from the source tree, not from the build output")
    ap.add_argument("--dump", metavar="FILE",
                    help="reuse the raw output of an earlier Dump.lean run; Lean is not started")
    ap.add_argument("--fresh", action="store_true", help="do not reuse cached dumps")
    ap.add_argument("--no-cache", dest="use_cache", action="store_false",
                    help="show only the libraries dumped in this run")
    ap.add_argument("--out", metavar="DIR", default=str(HERE / "out"), help="output folder")
    ap.add_argument("--root", default="SafeAgents",
                    help="with --modules: root namespace of listed declarations")
    ap.add_argument("--branch", help="branch (or commit) for the source links")
    ap.add_argument("--allow-stale", action="store_true",
                    help="continue when Lake reports compiled modules that are not current")
    ap.add_argument("--no-lake", action="store_true",
                    help="do not ask Lake whether the compiled modules are current (while another "
                         "process changes the tree); the output is marked as not checked")
    ap.add_argument("--min-free-gb", type=float, default=MIN_FREE_GB,
                    help="refuse to start Lean with less available memory (0 disables the check)")
    ap.add_argument("--strict", action="store_true",
                    help="exit with code 1 if a declaration depends on sorryAx or an added axiom")
    args = ap.parse_args()

    out = Path(args.out)
    (out / "data").mkdir(parents=True, exist_ok=True)

    libs = {}                       # name -> (raw dump, info)
    if args.modules or args.dump:
        libs["modules"] = legacy_modules(args)
        json_libs = ["modules"]
    else:
        wanted = args.library or [n for n, l in LIBRARIES.items() if l.get("default")]
        for n in wanted:
            if n not in LIBRARIES:
                fail(f"library {n} is not configured in config.json")
        for n in LIBRARIES:
            if n in wanted:
                libs[n] = obtain_library(n, args)
            elif args.use_cache:
                c = cached_library(n)
                if c:
                    libs[n] = c
        json_libs = [n for n in libs if LIBRARIES[n].get("declsJson")]

    warnings = [w for _, info in libs.values() for w in info["warnings"]]
    decls, generated = [], []
    for name, (raw, _) in libs.items():
        for d in raw["decls"]:
            d["lib"] = name
        decls += raw["decls"]
        if name in json_libs:
            generated += raw["generated"]
    decls = enrich(decls)
    by_name = {}
    for d in decls:
        by_name.setdefault(d["name"], d)

    ledger = claims_of(decls, by_name)
    matrices = verdict_matrices(decls)
    arch = architecture(libs, decls)
    docs, refs = documents(decls, arch["modules"])

    # Hashes of the source files let the citation checker see whether decls.json is current.
    # A module that was not current gets no valid hash, so the checker will not trust the dump.
    json_modules, sources = [], {}
    for name in json_libs:
        raw, info = libs[name]
        json_modules += raw["modules"]
        for m in raw["modules"]:
            f = module_file(m)
            if m in info["stale"] or info.get("cachedOnly"):
                sources[f] = "not current when the dump was made"
            elif (REPO / f).is_file():
                sources[f] = hashlib.sha256((REPO / f).read_bytes()).hexdigest()
            else:
                warnings.append(f"{m}: source file {f} not found; source links for it will not work")
    json_decls = [d for d in decls if d["lib"] in json_libs]

    kinds, files = {}, {}
    for d in json_decls:
        kinds[d["kind"]] = kinds.get(d["kind"], 0) + 1
        files[d["file"]] = files.get(d["file"], 0) + 1
    lean = next((raw["lean"] for raw, _ in libs.values()), "?")
    meta = {
        "root": "SafeAgents" if not args.modules else args.root,
        "repo": REPO_URL,
        "branch": args.branch or current_branch(),
        "commit": git("rev-parse", "--short", "HEAD") or "unknown",
        "dirty": bool(sources and git("status", "--porcelain", "--", *sources)),
        "lean": lean,
        "cap": TYPE_CAP,
        "modules": json_modules,
        "stale": [m for n in json_libs for m in libs[n][1]["stale"]],
        "libraries": json_libs,
        "sources": sources,
        "standardAxioms": STANDARD_AXIOMS,
        "scalarTypes": next((raw["scalarTypes"] for raw, _ in libs.values()), []),
        "kinds": sorted(kinds.items(), key=lambda kv: (-kv[1], kv[0])),
        "files": sorted(files.items()),
    }

    # decls.json: one record per line, so that diffs between two builds stay readable.
    lines = ["{", '"meta": ' + json.dumps(meta, ensure_ascii=False) + ",", '"decls": [']
    lines += [json.dumps(compact(d), ensure_ascii=False, sort_keys=True) + ("," if i + 1 < len(json_decls) else "")
              for i, d in enumerate(json_decls)]
    lines += ["],", '"generated": ' + json.dumps(generated, ensure_ascii=False), "}"]
    (out / "decls.json").write_text("\n".join(lines) + "\n", encoding="utf-8")

    # data/<lib>.js: the declarations of one library.
    shard_sizes = {}
    for old in (out / "data").glob("*.js"):
        if old.stem not in libs:
            old.unlink()
    for name in libs:
        payload = {"decls": [compact({k: v for k, v in d.items() if k not in ("lib", "file")})
                             for d in decls if d["lib"] == name]}
        text = shard_js(name, payload)
        (out / "data" / f"{name}.js").write_text(text, encoding="utf-8")
        shard_sizes[name] = len(text.encode())

    # index.html: the project data goes into a JSON script element; `<`, `>` and `&` are escaped
    # so that no text can end the element.
    lib_info = []
    for name, (raw, info) in libs.items():
        conf = LIBRARIES.get(name, {"namespace": args.root, "about": "modules given on the command line"})
        lib_info.append({"name": name, "namespace": conf["namespace"], "about": conf.get("about", ""),
                         "load": conf.get("load", True), "count": len(raw["decls"]),
                         "modules": len(raw["modules"]), "stale": len(info["stale"]),
                         "seconds": info.get("seconds"), "peakMB": info.get("peakMB"),
                         "bytes": shard_sizes[name], "cachedOnly": bool(info.get("cachedOnly")),
                         "made": info.get("made")})
    page_meta = {k: v for k, v in meta.items() if k not in ("sources", "modules", "files", "kinds")}
    page_meta.update(libraries=lib_info, warnings=warnings,
                     folders={k: v for k, v in CONFIG["folders"].items() if k != "_comment"},
                     modelTypes=CONFIG["hierarchies"]["modelTypes"],
                     built=time.strftime("%Y-%m-%d %H:%M"))
    project = {"meta": page_meta, "arch": arch, "claims": ledger, "verdicts": matrices,
               "docs": docs, "refs": refs}
    data = json.dumps(project, ensure_ascii=False, separators=(",", ":"))
    data = data.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    page = (HERE / "template.html").read_text(encoding="utf-8")
    page = page.replace("__TITLE__", "Project browser").replace("__DATA__", data)
    (out / "index.html").write_text(page, encoding="utf-8")

    n_direct, n_indirect, n_added = write_summary(out / "summary.md", meta, json_decls, generated,
                                                  warnings, arch, ledger, matrices)

    for w in warnings:
        print(f"warning: {w}")
    for name, (raw, _) in libs.items():
        print(f"{name}: {len(raw['decls'])} declarations from {len(raw['modules'])} modules, "
              f"shard {shard_sizes[name] / 1e6:.1f} MB")
    print(f"decls.json: {len(json_decls)} declarations ({len(generated)} generated names) of "
          f"{', '.join(json_libs) or 'no library'}; {n_direct} + {n_indirect} statements over "
          f"concrete scalars (direct + indirect); {n_added} with sorryAx or added axioms")
    print(f"layer check: {len(arch['problems'])} problems; claims: {len(ledger)}; verdict cells: "
          + ", ".join(f"{m['id']} {len(m['cells'])}" for m in matrices)
          + f"; document references: {len(refs)} in {len(docs)} documents")
    print(f"wrote {out / 'index.html'}, {out / 'data'}/*.js, {out / 'decls.json'}, {out / 'summary.md'}")
    return 1 if args.strict and n_added else 0


if __name__ == "__main__":
    sys.exit(main())
