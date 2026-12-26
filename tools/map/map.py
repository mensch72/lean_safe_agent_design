#!/usr/bin/env python3
"""Write `Trial/MAP.md`: which module of `Trial/` holds what, by topic, and which ones to read.

The topics are in `topics.toml` beside this file (written by hand). What a theorem rests on is read
from the raw dumps of `tools/browser/build.py` (`tools/browser/.cache/<library>.raw.json`), the
title of a module from its header. Every module gets one mark:

    R  it holds a definition that the statement of a main theorem uses: to be read and reviewed
    P  no such definition, but the proof of a main theorem uses it
    otherwise its kind, from `kinds.tsv` beside this file (written by hand; module, kind, the name
    of what covers it, remark; tabs between them), or a dot if it is not in that file

    python3 tools/map/map.py            write Trial/MAP.md
    python3 tools/map/map.py --check    only look: 1 if a module has no topic or two, if a pattern
                                        or a theorem of topics.toml does not exist
    python3 tools/map/map.py --topics   as --check, without the dumps (modules and patterns only)
"""

import argparse
import collections
import json
import re
import sys
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
CACHE = REPO / "tools" / "browser" / ".cache"
OUT = REPO / "Trial" / "MAP.md"
DEF = {"def", "abbrev", "structure", "inductive", "class", "instance", "opaque"}
WIDTH = 150
KINDS = {
    "version": "another version side by side with others (another list of axioms, another order, "
               "rule or domain), with results of its own",
    "link": "compares two metrics, two layers, or a notion of this project with one from the literature",
    "verdicts": "which axioms a given metric or rule meets, without a characterisation",
    "needed": "shows that an axiom cannot be left out or that a claim fails, or gives a counterexample",
    "example": "worked numbers, or a test that a definition can be computed",
    "tools": "lemmas and constructions that other files use",
    "covered": "all that it proves of any interest is a special case of the theorem named",
    "outdated": "its definitions are an earlier form of the one named",
    "loose": "lemmas that no other file uses",
}


def pattern(p):
    r = re.escape(p)
    for a, b in ((r"\*", r"[\w']*"), (r"\(", "("), (r"\)", ")"), (r"\|", "|")):
        r = r.replace(a, b)
    return re.compile(r + "$")


def modules():
    return sorted(str(f.relative_to(REPO / "Trial"))[:-5] for f in (REPO / "Trial").rglob("*.lean"))


def assign(topics, mods):
    """The topic of each module, and what does not fit."""
    of, bad = {}, []
    for t in topics:
        for p in t["modules"]:
            hit = [m for m in mods if pattern(p).match(m)]
            if not hit:
                bad.append(f"pattern without a module: {p} ({t['name']})")
            for m in hit:
                if m in of and of[m] is not t:
                    bad.append(f"two topics: {m}: {of[m]['name']}; {t['name']}")
                of[m] = t
    bad += [f"no topic: {m}" for m in mods if m not in of]
    return of, bad


def title(m):
    text = (REPO / "Trial" / (m + ".lean")).read_text(encoding="utf-8")
    h = re.search(r"/-!\s*(.*?)-/", text, re.S)
    k = re.match(r"#+\s*(.*?)(\n\s*\n|\n(?=[A-Z*`]))", (h.group(1) if h else "") + "\n\n", re.S)
    t = re.sub(r"\s+", " ", re.sub(r"\n#+\s*", " ", k.group(1))) if k else ""
    t = re.sub(r"^Trial:\s*", "", t)
    t = re.sub(r"\s*\((?:trial|plan|for plan|Stage|ruling|wave|task)[^()]*(?:\([^()]*\)[^()]*)*\)\s*$",
               "", t)
    t = t.strip().rstrip(".").replace("|", "\\|")
    return t[:1].upper() + t[1:]


def kinds(mods):
    """The kind of each module that has one, and what does not fit."""
    of, bad = {}, []
    f = HERE / "kinds.tsv"
    for i, l in enumerate(f.read_text(encoding="utf-8").split("\n") if f.is_file() else [], 1):
        if l.strip():
            m, k, by, note = (l.split("\t") + ["", "", ""])[:4]
            if m not in mods:
                bad.append(f"kinds.tsv:{i}: no such module: {m}")
            if k not in KINDS:
                bad.append(f"kinds.tsv:{i}: no such kind: {k}")
            if m in of:
                bad.append(f"kinds.tsv:{i}: twice: {m}")
            of[m] = (k, by, note)
    return of, bad


def load():
    recs, kids = {}, collections.defaultdict(list)
    for lib in ("SafeAgents", "Trial"):
        for d in json.loads((CACHE / f"{lib}.raw.json").read_text(encoding="utf-8"))["decls"]:
            recs[d["name"]] = d
    for n, d in recs.items():
        if d["kind"] in ("constructor", "field"):
            kids[n.rsplit(".", 1)[0]].append(n)
    return recs, kids


def owner(n, recs):
    """A field or a constructor stands for its structure."""
    if n in recs and recs[n]["kind"] in ("constructor", "field"):
        p = n.rsplit(".", 1)[0]
        return p if p in recs else n
    return n


def reach(heads, recs, kids, proofs):
    """What the statements of `heads` use; with `proofs`, also what the proofs use."""
    seen = set()
    todo = list(heads)
    while todo:
        x = owner(todo.pop(), recs)
        if x in seen or x not in recs:
            continue
        seen.add(x)
        d = recs[x]
        todo += d.get("usesType") or []
        if proofs or d["kind"] != "theorem":
            todo += d.get("usesBody") or []
        for k in kids.get(x, ()):
            todo += recs[k].get("usesType") or []
    return seen


def says(d):
    """The first sentence of a docstring."""
    t = re.sub(r"\s+", " ", (d.get("doc") or "").split("\n* ")[0]).strip()
    m = re.match(r"(.+?[.!?](?:\*\*)?)(?=\s|$)", t)
    s = (m.group(1) if m else t).replace("**", "")
    return s.rstrip(".") if len(s) <= WIDTH * 2 else s[: WIDTH * 2].rsplit(" ", 1)[0] + " …"


def file_of(d):
    return d["file"][:-5]


# ---- Definitions with the same body --------------------------------------------------------

NAME = "A-Za-z_\u0370-\u03ff\u1d00-\u1dff\u2070-\u209c\u2100-\u214f\U0001d400-\U0001d7ff"
TOKEN = re.compile(f"[{NAME}][\\w'!?.\u2070-\u209c\u1d62-\u1d6a]*|\\S")
BINDERS = ("fun", "∑", "∏", "∀", "∃", "λ", "let", "⨆", "⨅")


def source(d, texts):
    if d["file"] not in texts:
        texts[d["file"]] = (REPO / d["file"]).read_text(encoding="utf-8").split("\n")
    return "\n".join(texts[d["file"]][d["firstLine"] - 1:d["lastLine"]])


def body(d, texts):
    """The body of a definition as a list of tokens, with its arguments and bound variables
    renamed in the order in which they occur; None if there is none."""
    s = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", source(d, texts), flags=re.S))
    m = re.search(r"\b(?:def|abbrev|structure)\b\s+\S+", s)
    if not m:
        return None
    rest, depth, start = s[m.end():], 0, None
    for i, c in enumerate(rest):
        depth += (c in "([{⟨") - (c in ")]}⟩")
        if depth == 0 and (rest.startswith(":=", i) or c == "|"
                           or rest.startswith("where", i) and rest[i - 1].isspace()):
            start = i
            break
    if start is None:
        return None
    toks = TOKEN.findall(rest[start:])
    own = d["name"].rsplit(".", 1)[-1]
    local = {a[0] for a in d.get("args") or [] if a[0]}
    local |= {b for a, b in zip(toks, toks[1:]) if a in BINDERS}
    names, out = {}, []
    for x in toks:
        head, _, tail = x.partition(".")
        if x == own:
            out.append("·")
        elif head in local:
            out.append(names.setdefault(head, f"v{len(names)}") + ("." + tail if tail else ""))
        else:
            out.append(x.rsplit(".", 1)[-1] or x)
    return out


def repeats(recs):
    """Groups of definitions in different files with the same body, without those that have no
    argument (the data of an example) or a very short body."""
    texts, groups = {}, collections.defaultdict(list)
    for n, d in recs.items():
        if d["kind"] in ("def", "abbrev", "structure") and d.get("args"):
            b = body(d, texts)
            if b and len(b) >= 9:
                groups[" ".join(b)].append(n)
    return sorted(([n for n in g] for g in groups.values()
                   if len({recs[n]["file"] for n in g}) > 1
                   and any(recs[n]["file"].startswith("Trial/") for n in g)), key=lambda g: g[0])


def stale(recs):
    """Whether the dump was made from other files than those here."""
    texts = {}
    for n, d in recs.items():
        if d["kind"] == "theorem" and d.get("doc") and d["file"].startswith("Trial/"):
            if not (REPO / d["file"]).is_file():
                return d["file"]
            if n.rsplit(".", 1)[-1] not in source(d, texts):
                return d["file"]
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--topics", action="store_true")
    args = ap.parse_args()
    hand = tomllib.loads((HERE / "topics.toml").read_text(encoding="utf-8"))
    topics, twice = hand["topic"], hand["twice"]
    mods = modules()
    of, bad = assign(topics, mods)
    kind, worse = kinds(set(mods))
    bad += worse
    if args.topics:
        print("\n".join(bad) or f"map: {len(mods)} modules, {len(topics)} topics, every module has one")
        return 1 if bad else 0
    recs, kids = load()
    old = stale(recs)
    if old:
        print(f"map: the dump does not fit {old}; run tools/browser/build.py first")
        return 2
    for t in topics:
        for n in t["main"] + t.get("also", []):
            if n not in recs or recs[n]["kind"] != "theorem":
                bad.append(f"no such theorem: {n} ({t['name']})")
    if bad:
        print("\n".join(bad))
        return 1
    if args.check:
        print(f"map: {len(mods)} modules, {len(topics)} topics: ok")
        return 0
    heads = [n for t in topics for n in t["main"]]
    read = {x for h in heads for x in reach([h], recs, kids, False) if recs[x]["kind"] in DEF}
    used = reach(heads, recs, kids, True)
    n_read = collections.Counter(file_of(recs[x])[6:] for x in read
                                 if recs[x]["file"].startswith("Trial/"))
    in_use = {file_of(recs[x])[6:] for x in used if recs[x]["file"].startswith("Trial/")}
    mark = {m: "R" if n_read[m] else "P" if m in in_use else "·" for m in mods}
    c = collections.Counter(mark.values())
    rest = [m for m in mods if mark[m] == "·"]
    n_kind = collections.Counter(kind[m][0] for m in rest if m in kind)
    without = [m for m in rest if m not in kind]
    place = {k: i for i, k in enumerate(["R", "P", *KINDS, "·"])}

    def row(m):
        """The place of a module in the table of its topic, and its first and last cell."""
        if mark[m] != "·":
            return mark[m], f"R ({n_read[m]})" if mark[m] == "R" else "P", ""
        k, by, note = kind.get(m, ("·", "", ""))
        more = "; ".join(x for x in (f"contained in `{by}`" if by else "", note) if x)
        return k, k, f" ({more})" if more else ""

    out = ["# Map of `Trial/`", "",
           "Written by `tools/map/map.py` from `tools/map/topics.toml`, the headers of the modules and "
           "the compiled files; not to be edited by hand.", "",
           f"The {len(mods)} modules stand under {len(topics)} topics. The mark in front of a module:", "",
           f"* **R**, {c['R']} modules: it holds a definition that the statement of a main theorem "
           f"uses (in brackets how many). These {sum(n_read.values())} definitions are the ones to "
           "review: if they say what they should, the main theorems say what they should.",
           f"* **P**, {c['P']} modules: no such definition, but the proof of a main theorem uses it. "
           "Lean checks proofs; they need no review.",
           f"* The other {c['·']} modules are needed by no main theorem. Instead of a mark they have "
           "their kind:"]
    out += [f"  * **{k}**, {n_kind[k]}: {v}" for k, v in KINDS.items() if n_kind[k]]
    out += [f"  * **·**, {len(without)}: not sorted yet"] if without else []
    out += ["",
           "## Topics", "",
           "| topic | question | modules | R | P |", "|---|---|---|---|---|"]
    part = None
    for t in topics:
        if t["part"] != part:
            part = t["part"]
            out.append(f"| **{part}** | | | | |")
        ms = [m for m in mods if of[m] is t]
        k = collections.Counter(mark[m] for m in ms)
        anchor = re.sub(r"[^\w\- ]", "", t["name"].lower()).replace(" ", "-")
        out.append(f"| [{t['name']}](#{anchor}) | {t['ask']} | {len(ms)} | {k['R'] or ''} | "
                   f"{k['P'] or ''} |")
    part = None
    for t in topics:
        if t["part"] != part:
            part = t["part"]
            out += ["", f"## {part}"]
        out += ["", f"### {t['name']}", "", t["ask"], ""]
        for n in t["main"]:
            out.append(f"* **Main theorem** `{n.replace('SafeAgents.', '', 1)}` "
                       f"(`{file_of(recs[n])}.lean`): {says(recs[n])}.")
        for n in t.get("also", []):
            out.append(f"* `{n.replace('SafeAgents.', '', 1)}` (`{file_of(recs[n])}.lean`): "
                       f"{says(recs[n])}.")
        out.append(f"* **Read first**: {t['order']}")
        out.append("* Notes: " + ", ".join(f"`notes/{x}.md`" for x in t["notes"]) + ".")
        out += ["", "| | module | what it holds |", "|---|---|---|"]
        for m in sorted((m for m in mods if of[m] is t), key=lambda m: (place[row(m)[0]], m)):
            out.append(f"| {row(m)[1]} | `{m}` | {title(m)}{row(m)[2]} |")
    same = repeats(recs)
    out += ["", "## Same definition, two names", "",
            f"{len(same)} groups of definitions have the same body, up to the names of variables. "
            "Where no reason is given they are to become one definition.", "",
            "| definition | the same as | why there are two |", "|---|---|---|"]
    for g in same:
        short = [n.replace("SafeAgents.", "", 1) for n in g]
        why = [w["why"] for w in twice if any(re.fullmatch(re.escape(p).replace(r"\*", ".*"), n)
                                              for p in w["names"] for n in short)]
        show = [f"`{s}` (`{file_of(recs[n])}`)" for s, n in zip(short, g)]
        out.append(f"| {show[0]} | {', '.join(show[1:])} | {why[0] if why else ''} |")
    OUT.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"map: {len(mods)} modules, {len(topics)} topics; R {c['R']} ({sum(n_read.values())} "
          f"definitions), P {c['P']}, · {c['·']} ({len(without)} without a kind); {len(heads)} main "
          "theorems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
