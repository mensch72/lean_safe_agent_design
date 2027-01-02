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
                      by `scripts/check_cites.py` and `scripts/check_argdocs.py`
    decls.json.gz     the same, packed; this copy is committed
    summary.md        counts by kind and by folder (statements over concrete scalars among them),
                      added axioms and `sorry`, the layer check, the claims, the verdict matrices
                      and the arguments without an explanation

The raw dump of a library is kept in `tools/browser/.cache/` and reused while its compiled
modules and `Dump.lean` are unchanged, so a library that did not change starts no Lean process.

See `README.md` in this folder for the options, the cost and the known limits.
"""

import argparse
import bisect
import fcntl
import fnmatch
import gzip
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


def folder_layers():
    """The layers of the folders of SafeAgents/, from the table in `scripts/check_sources.py`."""
    spec = importlib.util.spec_from_file_location("check_sources",
                                                  REPO / "scripts" / "check_sources.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return {f"SafeAgents.{name}": layer for name, layer in mod.LAYERS.items()}


CONFIG["folders"]["layers"] = folder_layers()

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
    stale = 0
    for m in sorted(sources if from_source else built):
        if m not in sources:
            stale += 1
        elif m not in built:
            warnings.append(f"{m}: not compiled; skipped (run `lake build`)")
        else:
            modules.append(m)
    if stale:
        warnings.append(f"{library}: {stale} compiled modules without a source file skipped "
                        "(stale build output)")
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


# ---- Arguments and their roles (ruling 102 of DECISIONS.md) --------------------------------
#
# An argument of the dump is `[name, kind, type, links, head]` (kind `e` explicit, `i` implicit,
# `s` strict implicit, `c` instance; name `""` for an anonymous binder). `roles` appends the
# entry of the docstring's argument list as a sixth element (`""` if there is none); a field of
# `fieldArgs` has its own docstring there already.

ITEM = re.compile(r"^\s*[*+-]\s+(.*)$")
ENTRY = re.compile(r"^((?:`[^`]+`\s*(?:,|\band\b)?\s*)+)(?::|—|–|-)\s*(.*)$", re.S)
RESULT = re.compile(r"^\s*(?:[*+-]\s+)?(?:the result|result\b|returns\b|the value\b)", re.I)
INST_NAME = re.compile(r"inst(_\d+)?")


def norm(s):
    return " ".join(s.split())


def list_items(doc):
    """The items of the Markdown lists of a docstring (outside code blocks), with their
    continuation lines joined."""
    items, cur, code = [], None, False
    for line in doc.split("\n"):
        if line.strip().startswith("```"):
            code, cur = not code, None
            continue
        if code:
            continue
        m = ITEM.match(line)
        if m:
            cur = [m.group(1)]
            items.append(cur)
        elif cur is not None and line.strip() and line[:1] in (" ", "\t"):
            cur.append(line.strip())
        else:
            cur = None
    return [" ".join(x).strip() for x in items]


def result_sentence(doc):
    """The sentence of a docstring on the result ("The result is ..."), or ""."""
    for part in re.split(r"(?<=[.!?])\s+|\n\s*\n", doc):
        if RESULT.match(part):
            return norm(re.sub(r"^\s*[*+-]\s+", "", part))
    return ""


def first_sentence(doc):
    d = norm(doc)
    m = re.match(r"(.+?[.!?])(?=\s|$)", d)
    s = m.group(1) if m else d
    return s if len(s) <= 240 else s[:240] + " …"


def anonymous_inst(a):
    return a[1] == "c" and (not a[0] or INST_NAME.fullmatch(a[0]))


def arg_label(a):
    """How the page and the checker name an argument: its binder name, or `[type]` for an
    instance without a name of its own."""
    return f"[{a[2]}]" if anonymous_inst(a) else a[0] or "(anonymous)"


NAMED_INST = re.compile(r"^[^\s()\[\]:]+\s*:")


def inst_tokens(t):
    """The names and symbols of an instance type, without brackets, binders and `·`."""
    return [x for x in re.findall(r"[^\s()\[\]{}·:,.]+", t) if x not in ("fun", "↦", "=>")]


def inst_class(t):
    """The class of an instance type, without its namespace (`ProbabilityTheory.IsFiniteKernel`
    and `IsFiniteKernel` agree)."""
    head = t.split()[:1]
    return [head[0].rsplit(".", 1)[-1]] if head else []


def parse_argdoc(doc, args, start=0):
    """The entries of a docstring's argument list for `args[start:]`: one text per argument
    (`""` without an entry), and the cases that do not fit the convention."""
    entries, issues = [""] * len(args), []
    named = {}
    for i in range(start, len(args)):
        if args[i][0] and not anonymous_inst(args[i]):
            named.setdefault(args[i][0], i)
    insts = [i for i in range(start, len(args)) if args[i][1] == "c"]
    for item in list_items(doc or ""):
        m = ENTRY.match(item)
        if not m:
            continue
        text = m.group(2).strip()
        for tok in re.findall(r"`([^`]+)`", m.group(1)):
            t, hit = tok.strip(), None
            if t.startswith("[") and t.endswith("]"):
                inner = norm(t[1:-1])
                if NAMED_INST.match(inner):            # `[h : C x]`, not `[NeZero (1 : K)]`
                    nm, inner = (x.strip() for x in inner.split(":", 1))
                    hit = named.get(nm)
                if hit is None:
                    free = [i for i in insts if not entries[i]]
                    exact = [i for i in free if norm(args[i][2]) == inner]
                    cls = inst_class(inner)
                    same = [i for i in insts if inst_class(norm(args[i][2])) == cls]
                    hit = exact[0] if exact else same[0] if len(same) == 1 else None
                    if hit is None and len(same) > 1:
                        # the source spelling (`(· ∈ Z₁)`) against the printed one
                        # (`fun x ↦ x ∈ Z₁`): the candidate whose names include those written
                        want = set(inst_tokens(inner)) - set(cls)
                        sub = [i for i in same if not entries[i]
                               and want <= set(inst_tokens(norm(args[i][2])))]
                        hit = sub[0] if len(sub) == 1 else None
            else:
                hit = named.get(t)
            if hit is None:
                issues.append(f"`{t}`: no argument of this name or class")
            elif entries[hit]:
                issues.append(f"`{t}`: a second entry for the same argument")
            else:
                entries[hit] = text
    return entries, issues


def roles(decls, by_name):
    """Add the docstring entries to the arguments and record, per declaration, the arguments
    that the convention asks an entry for and that have none (`argMissing`), the sentence on the
    result (`resDoc`) and the cases that do not fit (`argIssues`)."""
    types = {}                           # file -> structures and inductive types
    for d in decls:
        if d["kind"] in ("structure", "class", "inductive"):
            types.setdefault((d["lib"], d["file"]), []).append(d)

    def made_by_lean(d):
        """No text of its own in the source: it lies within a structure or an inductive type and has
        no docstring (`X.ext`, the projections, what `deriving` makes)."""
        return not d.get("doc") and d["kind"] not in ("constructor", "field") and any(
            p is not d and p["firstLine"] <= d["firstLine"] and d["lastLine"] <= p["lastLine"]
            for p in types.get((d["lib"], d["file"]), []))
    for d in decls:
        if "args" not in d:
            continue
        k, args = d["kind"], d["args"]
        start = d.get("nParams", 0) if k == "constructor" else 0
        entries, issues = parse_argdoc(d.get("doc", ""), args, start)
        for a, e in zip(args, entries):
            a.append(e)
        prefix, _, last = d["name"].rpartition(".")
        parent = by_name.get(prefix)
        # the projection of a field of a structure in `Prop` is dumped as a theorem, that of a field
        # in square brackets as an instance
        proj = (parent is not None and k in ("theorem", "instance")
                and last in [f[0] for f in parent.get("fieldArgs", [])])
        if k == "field" or proj or made_by_lean(d) or (
                k == "constructor" and parent is not None and "fieldArgs" in parent):
            need = []       # a projection, the constructor of a structure, or made by Lean itself
        else:
            need = range(start, len(args))
        missing = [arg_label(args[i]) for i in need if not args[i][5]]
        missing += [f"field {f[0]}" for f in d.get("fieldArgs", []) if not f[5]]
        for c in d.get("ctorArgs", []):
            ents, _ = parse_argdoc(c[1], c[2])
            for a, e in zip(c[2], ents):
                a.append(e)
        d["argNeed"] = len(need) + len(d.get("fieldArgs", []))
        d["argMissing"] = missing
        d["resDoc"] = result_sentence(d.get("doc", ""))
        if issues:
            d["argIssues"] = issues
    return decls


# ---- Source text, highlighted and linked ---------------------------------------------------
#
# The links of the source text come from the `.ilean` file that Lean writes beside each compiled
# module: the position of every reference to a constant, as the elaborator resolved it
# (namespaces, `open`, dotted access, `simp` lemmas), the information the editor uses for
# "go to definition". Names in backticks in comments are resolved by name: among the constants
# that the enclosing declaration uses (`consts` of the dump), then those the file uses, then the
# project's declarations, each only if exactly one name matches.

KEYWORDS = set("""
theorem lemma def abbrev instance structure class inductive where extends deriving namespace
section end open variable universe import noncomputable private protected partial unsafe mutual
example axiom opaque fun let have show from by at with match if then else do return calc for in
obtain intro intros exact apply refine rw rwa simp simp_all simpa simp_rw omega decide constructor
cases rcases induction use unfold norm_num linarith nlinarith positivity field_simp ring ring_nf
aesop tauto contradiction exfalso rintro ext funext congr gcongr specialize subst by_contra
by_cases push_neg split_ifs split left right convert change exacts all_goals any_goals first try
repeat next case haveI letI set notation infixl infixr prefix postfix macro syntax scoped local
attribute export termination_by decreasing_by Type Prop Sort sorry fun_prop norm_cast push_cast
exact_mod_cast filter_upwards refine' nomatch nofun suffices assumption trivial native_decide only
using generalizing
""".split())
NOTATION = {"ℝ": "Real", "ℚ": "Rat", "ℕ": "Nat", "ℤ": "Int", "ℂ": "Complex"}
_ST = "A-Za-z_\u00c0-\u024f\u0370-\u039f\u03a1\u03a2\u03a4-\u03ba\u03bc-\u03ff\u1f00-\u1fff" \
      "\u2100-\u214f\U0001d400-\U0001d7ff"
_RE = _ST + "0-9'!?\u2070-\u209c\u1d62-\u1d6a"
_PART = f"(?:«[^»]*»|[{_ST}][{_RE}]*)"
IDENT = re.compile(f"{_PART}(?:\\.{_PART})*")
TOKEN = re.compile(f"(?P<id>{_PART}(?:\\.{_PART})*)|(?P<str>\"(?:\\\\.|[^\"\\\\])*\"?)"
                   f"|(?P<chr>'(?:\\\\.|[^\\\\'])')|(?P<note>[ℝℚℕℤℂ])")
PRIVATE = re.compile(r"^_private\.(?:.*?)\.\d+\.")


def user_name(n):
    return PRIVATE.sub("", n)


def utf16_columns(line):
    """Map from UTF-16 offsets (the columns of `.ilean`) to character offsets, or None if
    they agree."""
    if all(ord(c) < 0x10000 for c in line):
        return None
    m, u = {}, 0
    for i, c in enumerate(line):
        m[u] = i
        u += 2 if ord(c) >= 0x10000 else 1
    m[u] = len(line)
    return m


def scan(lines):
    """Comments (`c`; `d` for documentation comments), strings (`s`), keywords (`k`) and the
    identifiers of the code, per line: lists of [start, end, class]; nested `/- -/` counted."""
    out, ids = [], []
    depth, kind = 0, "c"
    for s in lines:
        spans, idl, i, n = [], [], 0, len(s)
        while i < n:
            if depth:
                j = i
                while j < n and depth:
                    if s.startswith("/-", j):
                        depth, j = depth + 1, j + 2
                    elif s.startswith("-/", j):
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
                spans.append([i, j, kind])
                i = j
                continue
            if s.startswith("--", i):
                spans.append([i, n, "c"])
                break
            if s.startswith("/-", i):
                kind = "d" if s.startswith(("/--", "/-!"), i) else "c"
                depth = 1
                j = i + 2
                while j < n and depth:
                    if s.startswith("/-", j):
                        depth, j = depth + 1, j + 2
                    elif s.startswith("-/", j):
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
                spans.append([i, j, kind])
                i = j
                continue
            m = TOKEN.match(s, i)
            if not m or (m.group("chr") and i and IDENT.match(s[i - 1])):
                i += 1
                continue
            if m.group("id"):
                w = m.group("id")
                if w in KEYWORDS:
                    spans.append([i, m.end(), "k"])
                else:
                    idl.append([i, m.end(), w])
            elif m.group("note"):
                idl.append([i, m.end(), m.group("note")])
            else:
                spans.append([i, m.end(), "s"])
            i = m.end()
        out.append(spans)
        ids.append(idl)
    return out, ids


def overlay(base, links):
    """Non-overlapping spans: the links, and the base spans outside them (a keyword that a link
    touches is dropped; a comment is cut around the links in it)."""
    if not links:
        return base
    out = list(links)
    for a, b, cls in base:
        cut = [(x[0], x[1]) for x in links if x[0] < b and x[1] > a]
        if not cut:
            out.append([a, b, cls])
        elif cls in ("c", "d"):
            p = a
            for x, y in sorted(cut):
                if x > p:
                    out.append([p, x, cls])
                p = max(p, y)
            if p < b:
                out.append([p, b, cls])
    return sorted(out)


class Resolver:
    """Names of the project for the links of the source: the listed declarations, by full name
    and by ending."""

    def __init__(self, decls, generated):
        self.listed = {d["name"] for d in decls}
        self.known = self.listed | set(generated)
        self.ending = {}
        for n in self.listed:
            parts = n.split(".")
            for k in range(1, len(parts)):
                self.ending.setdefault(".".join(parts[k:]), set()).add(n)

    def target(self, name, project):
        """The listed declaration a project constant belongs to (a generated name such as
        `Foo.rec` to `Foo`), or the name itself for a constant outside the project."""
        if not project and name not in self.known:
            return name, False
        n = name
        while n and n not in self.listed:
            n = n.rpartition(".")[0]
        return (n or None), True

    def by_name(self, tok, *candidates):
        short = len(tok) <= 2              # `F`, `f`: by full name only, never by ending
        for cs in candidates:
            hit = {c for c in cs if c == tok or (not short and c.endswith("." + tok))}
            if len(hit) == 1:
                c = hit.pop()
                return self.target(c, c in self.known)
            if hit:
                return None, False
        if tok in self.listed:
            return tok, True
        hit = self.ending.get(tok, ()) if not short else ()
        return (next(iter(hit)), True) if len(hit) == 1 else (None, False)


def source_payload(module, text, ilean, file_decls, res, project_prefixes):
    """The source of one module for the page: its lines, the spans per line
    (`[start, end, class]`, links `[start, end, "l", target]`), the targets (`[name, 1]` for a
    declaration of the project, `[name, 0]` for a constant outside it) and the declarations with
    their lines. Columns count characters."""
    lines = text.split("\n")
    base, idents = scan(lines)
    targets, tindex = [], {}

    def tid(name, project):
        key = (name, project)
        if key not in tindex:
            tindex[key] = len(targets)
            targets.append([name, 1 if project else 0])
        return tindex[key]

    links = [[] for _ in lines]
    file_consts = set()
    refs = (ilean or {}).get("references", {})
    for key, v in refs.items():
        try:
            c = json.loads(key).get("c")
        except ValueError:
            c = None
        if not c:
            continue
        project = any(c["m"] == p or c["m"].startswith(p + ".") for p in project_prefixes)
        name, project = res.target(user_name(c["n"]), project)
        if not name:
            continue
        file_consts.add(name)
        ranges = [u[:4] for u in v.get("usages", [])]
        if v.get("definition"):
            ranges.append(v["definition"][:4])
        for l0, c0, l1, c1 in ranges:
            if l0 != l1 or l0 >= len(lines):
                continue
            m = utf16_columns(lines[l0])
            a, b = (c0, c1) if m is None else (m.get(c0, c0), m.get(c1, c1))
            links[l0].append([a, b, "l", tid(name, project)])
    decl_at = []
    for d in file_decls:
        if d.get("firstLine"):
            decl_at.append((d["firstLine"] - 1, d["lastLine"] - 1, d))
    for ln, s in enumerate(lines):
        for a, b, w in idents[ln]:
            if w in NOTATION and not any(x[0] < b and x[1] > a for x in links[ln]):
                links[ln].append([a, b, "l", tid(NOTATION[w], False)])
        for a, b, cls in base[ln]:
            if cls not in ("c", "d"):
                continue
            for m in re.finditer(r"`([^`\n]+)`", s[a:b]):
                tok = m.group(1).strip()
                if not IDENT.fullmatch(tok):
                    continue
                enclosing = [d.get("consts", []) for f, l, d in decl_at if f <= ln <= l]
                name, project = res.by_name(tok, *enclosing, file_consts)
                if name:
                    x = a + m.start(1)
                    links[ln].append([x, x + len(m.group(1)), "l", tid(name, project)])
    spans = []
    for ln in range(len(lines)):
        ls = sorted(links[ln])
        keep, end = [], -1
        for x in ls:                                     # first of overlapping references
            if x[0] >= end and x[1] > x[0]:
                keep.append(x)
                end = x[1]
        spans.append(overlay(base[ln], keep))
    decl_lines = [[d["name"], d["firstLine"], d.get("line", d["firstLine"]), d["lastLine"]]
                  for d in file_decls if d.get("firstLine")]
    return {"lines": lines, "spans": spans, "targets": targets, "decls": decl_lines}


def write_sources(out, libs, decls, generated):
    """`data/src/<module>.js` for every module of a library whose sources are shown."""
    folder = out / "data" / "src"
    folder.mkdir(parents=True, exist_ok=True)
    res = Resolver(decls, generated)
    by_module = {}
    for d in decls:
        by_module.setdefault(d["module"], []).append(d)
    written, total = set(), 0
    for name, (raw, _) in libs.items():
        if not LIBRARIES.get(name, {}).get("sources", True):
            continue
        for m in raw["modules"]:
            src = REPO / module_file(m)
            if not src.is_file():
                continue
            il = OLEAN_DIR / (module_file(m)[:-len(".lean")] + ".ilean")
            ilean = json.loads(il.read_text(encoding="utf-8")) if il.is_file() else None
            payload = source_payload(m, src.read_text(encoding="utf-8"), ilean,
                                     by_module.get(m, []), res, PROJECT)
            payload["ilean"] = ilean is not None
            data = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
            data = data.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
            text = f"window.__browserSrc({json.dumps(m)},{data});\n"
            (folder / f"{m}.js").write_text(text, encoding="utf-8")
            written.add(f"{m}.js")
            total += len(text.encode())
    for old in folder.glob("*.js"):
        if old.name not in written:
            old.unlink()
    return len(written), total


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


def write_summary(path, meta, decls, generated, warnings, arch, ledger, matrices, all_decls=()):
    kinds = {}
    folders = {}
    for d in decls:
        kinds[d["kind"]] = kinds.get(d["kind"], 0) + 1
        f = folders.setdefault(folder_name(d["file"]), [set(), 0, 0, 0, 0])
        f[0].add(d["file"])
        f[1] += 1
        f[2] += d["kind"] == "theorem"
        f[3] += bool(d["scalars"])
        f[4] += bool(not d["scalars"] and d["scalarsVia"])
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
    scalar_list = ", ".join(f"`{s}`" for s in meta["scalarTypes"])
    out += ["", "## Declarations by folder", "",
            f"The last two columns count the statements over a concrete scalar type ({scalar_list}): "
            f"those whose type mentions one ({len(direct)}), and those whose type refers to a "
            f"declaration that does ({len(indirect)}). The core is stated over a generic ordered "
            "field; the page lists the single declarations.", "",
            "| Folder | Files | Declarations | Theorems | Concrete | Through others |",
            "|---|---:|---:|---:|---:|---:|"]
    out += [f"| `{f}` | {len(fs)} | {n} | {t} | {c or ''} | {i or ''} |"
            for f, (fs, n, t, c, i) in sorted(folders.items())]

    std = ", ".join(f"`{a}`" for a in STANDARD_AXIOMS)
    out += ["", f"## Declarations depending on `sorryAx` or on axioms other than {std} "
            f"({len(added)})", ""]
    out += [f"- {cite(d)}: {', '.join(a for a in d['axioms'] if a not in STANDARD_AXIOMS)}"
            for d in added] or ["None."]

    out += ["", f"## Layer check of the imports ({len(arch['problems'])} problems)", ""]
    out.append("The folder layers of `scripts/check_sources.py` (plan Section 7.3) and the forbidden "
               "imports of `tools/browser/config.json`, checked on the module headers of the "
               "compiled modules.")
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
    out += argument_summary(decls, all_decls)
    path.write_text("\n".join(out) + "\n", encoding="utf-8")
    return len(direct), len(indirect), len(added)


def folder_name(f):
    """The folder of a source file, with the library: `SafeAgents/Power/Axioms`."""
    return f.rsplit("/", 1)[0] if "/" in f else f


def argument_summary(decls, all_decls):
    """The coverage of the argument documentation (ruling 102), per library and per file."""
    def count(ds):
        ds = [d for d in ds if "args" in d]
        need = sum(d["argNeed"] for d in ds)
        miss = sum(len(d["argMissing"]) for d in ds)
        no_role = sum(1 for d in ds for a in argument_list(d) if not a[5] and not a[4])
        return len(ds), need, miss, no_role, sum(1 for d in ds if d["argMissing"])

    out = ["", "## Argument documentation (ruling 102)", ""]
    out.append("Arguments that the convention asks a docstring entry for: every argument of a "
               "declaration (implicit, instance and section variables included), the arguments "
               "of a constructor after the parameters, and every field of a structure (its own "
               "docstring); projections and the constructor of a structure need none. \"Without "
               "a role\" counts those that have neither an entry nor a head constant in their "
               "type whose docstring could stand in. `scripts/check_argdocs.py` lists them.")
    out += ["", "| Library | Declarations | Arguments | Without an entry | Without a role | "
            "Declarations with a gap |", "|---|---:|---:|---:|---:|---:|"]
    libs = {}
    for d in all_decls or decls:
        libs.setdefault(d.get("lib", "?"), []).append(d)
    for lib, ds in libs.items():
        n, need, miss, no_role, gaps = count(ds)
        out.append(f"| {lib} | {n} | {need} | {miss} | {no_role} | {gaps} |" if n else
                   f"| {lib} | not recorded (cached dump of an earlier `Dump.lean`) | | | | |")
    files = {}
    for d in decls:
        files.setdefault(d["file"], []).append(d)
    out += ["", "Files with an argument without an entry:", "",
            "| File | Arguments | Without an entry | Without a role |", "|---|---:|---:|---:|"]
    for f, ds in sorted(files.items()):
        _, need, miss, no_role, _ = count(ds)
        if miss:
            out.append(f"| `{f}` | {need} | {miss} | {no_role} |")
    issues = [(d, x) for d in decls for x in d.get("argIssues", [])]
    out += ["", f"{len(issues)} entries do not fit the convention (for example an entry for a name "
            "that is no argument of the declaration); `scripts/check_argdocs.py` lists them."]
    return out


def argument_list(d):
    """The arguments of a record that need an entry (see `roles`), with the fields."""
    k, args = d["kind"], d.get("args", [])
    if k == "field" or d["argNeed"] == 0:
        return []
    start = d.get("nParams", 0) if k == "constructor" else 0
    return args[start:] + d.get("fieldArgs", [])


def for_json(d):
    """A record for `decls.json`: without the used constants and the links of printed types
    (the page has them in its shards)."""
    d = {k: v for k, v in d.items() if k not in ("consts", "typeLinks")}
    strip = lambda a: a[:3] + [[]] + a[4:]
    for k in ("args", "fieldArgs"):
        if k in d:
            d[k] = [strip(a) for a in d[k]]
    if "res" in d:
        d["res"] = [d["res"][0], [], d["res"][2]]
    if "ctorArgs" in d:
        d["ctorArgs"] = [[c[0], c[1], [strip(a) for a in c[2]]] for c in d["ctorArgs"]]
    return d


def link_tables(mine, head_docs, known):
    """For the shard of a library: the first sentence of the documentation of each head constant
    of an argument type (`heads`), and the linked constants that are not declarations of the
    project (`ext`, linked to the Mathlib documentation)."""
    heads, ext = set(), set()

    def see(a):
        if a[4]:
            heads.add(a[4])
        ext.update(x[2] for x in a[3] if x[2] not in known)

    for d in mine:
        for a in d.get("args", []) + d.get("fieldArgs", []):
            see(a)
        for c in d.get("ctorArgs", []):
            for a in c[2]:
                see(a)
        if "res" in d:
            ext.update(x[2] for x in d["res"][1] if x[2] not in known)
        ext.update(x[2] for x in d.get("typeLinks", []) if x[2] not in known)
    return {"heads": {h: first_sentence(head_docs[h]) for h in sorted(heads) if h in head_docs},
            "ext": sorted(ext)}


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
    decls, generated, all_generated = [], [], []
    for name, (raw, _) in libs.items():
        for d in raw["decls"]:
            d["lib"] = name
        decls += raw["decls"]
        all_generated += raw["generated"]
        if name in json_libs:
            generated += raw["generated"]
    decls = enrich(decls)
    by_name = {}
    for d in decls:
        by_name.setdefault(d["name"], d)
    roles(decls, by_name)
    n_src, src_bytes = write_sources(out, libs, decls, all_generated)
    known = {d["name"] for d in decls} | set(all_generated)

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
    lines += [json.dumps(compact(for_json(d)), ensure_ascii=False, sort_keys=True)
              + ("," if i + 1 < len(json_decls) else "") for i, d in enumerate(json_decls)]
    lines += ["],", '"generated": ' + json.dumps(generated, ensure_ascii=False), "}"]
    # The packed copy is the one that is committed; without a time stamp it depends on the text only.
    text = "\n".join(lines) + "\n"
    (out / "decls.json").write_text(text, encoding="utf-8")
    (out / "decls.json.gz").write_bytes(gzip.compress(text.encode("utf-8"), 9, mtime=0))

    # data/<lib>.js: the declarations of one library.
    shard_sizes = {}
    for old in (out / "data").glob("*.js"):
        if old.stem not in libs:
            old.unlink()
    for name, (raw, _) in libs.items():
        mine = [d for d in decls if d["lib"] == name]
        payload = {"decls": [compact({k: v for k, v in d.items() if k not in ("lib", "file", "consts")})
                             for d in mine]}
        payload.update(link_tables(mine, raw.get("headDocs", {}), known))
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
                         "sources": conf.get("sources", True),
                         "args": any("args" in d for d in raw["decls"]),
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
                                                  warnings, arch, ledger, matrices, decls)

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
    need = sum(d.get("argNeed", 0) for d in json_decls)
    miss = sum(len(d.get("argMissing", [])) for d in json_decls)
    print(f"arguments ({', '.join(json_libs)}): {need} that need an entry, {miss} without one; "
          f"sources of {n_src} modules, {src_bytes / 1e6:.1f} MB")
    print(f"wrote {out / 'index.html'}, {out / 'data'}/*.js, {out / 'data' / 'src'}/*.js, "
          f"{out / 'decls.json'}, {out / 'summary.md'}")
    return 1 if args.strict and n_added else 0


if __name__ == "__main__":
    sys.exit(main())
