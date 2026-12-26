#!/usr/bin/env python3
"""Write the reading list of a theorem: every definition on which its meaning depends.

    tools/closure/closure.py <topics.json> <out.html> [--data <closure.json>]

The topics file names the theorem and its module and sorts the definitions into chapters with a
short introduction each. Without `--data` the script runs `Closure.lean` first (after `lake build`
and `lake build Trial`); it reads the compiled modules and the sources, and changes nothing.

It stops if a definition is in no chapter or in two, or if a chapter names one that the theorem
does not depend on. It warns if a definition stands before one that it uses.
"""
import argparse, html, json, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
IDENT = re.compile(r"[A-Za-z_\u0370-\u03ff\u1d00-\u1dbf\u2080-\u209c][A-Za-z0-9_'!?\u0370-\u03ff\u1d00-\u1dbf\u2080-\u209c]*"
                   r"(?:\.[A-Za-z_\u0370-\u03ff\u2080-\u209c][A-Za-z0-9_'!?\u0370-\u03ff\u1d00-\u1dbf\u2080-\u209c]*)*")
WORDS = set("def noncomputable structure class instance where extends abbrev theorem fun if then else let have match with "
            "by exact do open in variable section namespace end deriving inductive omit include private protected".split())


def short(name):
    for p in ("SafeAgents.", ):
        if name.startswith(p):
            return name[len(p):]
    return name


def source(module):
    return (ROOT / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8").split("\n")


def inline(s):
    """Markdown inside a paragraph: code, bold, emphasis."""
    parts = re.split(r"(`[^`]*`)", s)
    out = []
    for p in parts:
        if p.startswith("`") and p.endswith("`") and len(p) > 1:
            out.append("<code>" + html.escape(p[1:-1]) + "</code>")
        else:
            q = html.escape(p)
            q = re.sub(r"https?://[^\s()<>]+", lambda m: f'<a href="{m.group(0)}">{m.group(0)}</a>', q)
            q = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", q)
            q = re.sub(r"(?<![\w*])\*([^*\s][^*]*)\*(?!\w)", r"<em>\1</em>", q)
            out.append(q)
    return "".join(out)


def prose(doc):
    """The documentation comment as HTML: paragraphs, lists and tables."""
    out, para, items = [], [], []

    def flush():
        nonlocal para, items
        if para:
            out.append("<p>" + inline(" ".join(para)) + "</p>")
        if items:
            out.append("<ul>" + "".join("<li>" + inline(" ".join(i)) + "</li>" for i in items) + "</ul>")
        para, items = [], []

    for line in doc.split("\n"):
        t = line.strip()
        if not t:
            flush()
        elif t.startswith("* ") or t.startswith("- "):
            if para:
                flush()
            items.append([t[2:]])
        elif items and line.startswith("  "):
            items[-1].append(t)
        else:
            if items:
                flush()
            para.append(t)
    flush()
    return "\n".join(out)


def split(decl):
    lines = source(decl["module"])[decl["first"] - 1:decl["last"]]
    text = "\n".join(lines)
    m = re.match(r"\s*/--(.*?)-/\s*\n?", text, re.S)
    return (m.group(1).strip(), text[m.end():]) if m else ("", text)


def code(text, targets, own):
    """The code with links to the definitions that it uses."""
    out, pos = [], 0
    # comments keep their text
    for m in re.finditer(r"/--.*?-/|--[^\n]*|" + IDENT.pattern, text, re.S):
        out.append(html.escape(text[pos:m.start()]))
        w = m.group(0)
        pos = m.end()
        if w.startswith("/--") or w.startswith("--"):
            out.append('<span class="c">' + html.escape(w) + "</span>")
            continue
        if w in WORDS:
            out.append('<span class="k">' + html.escape(w) + "</span>")
            continue
        done = False
        comps = w.split(".")
        for i in range(len(comps)):
            suffix = ".".join(comps[i:])
            hit = targets.get(suffix)
            if hit and hit != own:
                lead = ".".join(comps[:i]) + ("." if i else "")
                out.append(html.escape(lead) + f'<a href="#{html.escape(hit)}">' + html.escape(suffix) + "</a>")
                done = True
                break
        if not done:
            out.append(html.escape(w))
    out.append(html.escape(text[pos:]))
    return "".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("topics")
    ap.add_argument("out")
    ap.add_argument("--data")
    a = ap.parse_args()
    cfg = json.loads(Path(a.topics).read_text(encoding="utf-8"))
    data = a.data
    if not data:
        data = tempfile.mkstemp(suffix=".json")[1]
        subprocess.run(["lake", "env", "lean", "--run", str(HERE / "Closure.lean"), data, cfg["theorem"], cfg["module"]],
                       cwd=ROOT, check=True)
    d = json.loads(Path(data).read_text(encoding="utf-8"))
    decls = {x["name"]: x for x in d["decls"]}
    parent = {x["name"]: x["parent"] for x in d["decls"] if x["parent"] and x["parent"] in decls}
    main_names = [n for n in decls if n not in parent]
    # chapters
    place, order = {}, []
    problems = []
    for k, ch in enumerate(cfg["chapters"]):
        for s in ch["definitions"]:
            n = "SafeAgents." + s if "SafeAgents." + s in decls else s
            if n not in decls or n in parent:
                problems.append(f"chapter {k + 1}: {s} is not on the list")
                continue
            if n in place:
                problems.append(f"{s} is in two chapters")
            place[n] = k
            order.append(n)
    problems += [f"no chapter: {short(n)}  ({decls[n]['module']})" for n in main_names if n not in place]
    if problems:
        sys.exit("\n".join(problems))
    index = {n: i for i, n in enumerate(order)}
    top = lambda n: parent.get(n, n)
    uses = {n: sorted({top(u) for u in decls[n]["uses"] if top(u) in place and top(u) != n}, key=lambda u: index[u])
            for n in order}
    for n in order:
        for f in (x for x in d["decls"] if x["parent"] == n):
            uses[n] = sorted(set(uses[n]) | {top(u) for u in f["uses"] if top(u) in place and top(u) != n},
                             key=lambda u: index[u])
    for n in order:
        for u in uses[n]:
            if index[u] > index[n]:
                print(f"warning: {short(n)} stands before {short(u)}, which it uses", file=sys.stderr)
    used_by = {n: [m for m in order if n in uses[m]] for n in order}

    def targets(names):
        t = {}
        for u in names:
            comps = u.split(".")
            for i in range(len(comps)):
                s = ".".join(comps[i:])
                t[s] = None if s in t and t[s] != top(u) else top(u)
        return t

    def entry(x, own_uses, users):
        doc, text = split(x)
        n = x["name"]
        t = targets(x["uses"] + [u for f in d["decls"] if f["parent"] == n for u in f["uses"]])
        chips = "".join(f'<a href="#{html.escape(u)}">{html.escape(short(u))}</a>' for u in own_uses)
        back = "".join(f'<a href="#{html.escape(u)}">{html.escape(short(u))}</a>' for u in users)
        where = f'{x["module"].replace(".", "/")}.lean, lines {x["first"]}–{x["last"]}'
        return (f'<section class="d" id="{html.escape(n)}"><h3><code>{html.escape(short(n))}</code>'
                f'<span class="w">{html.escape(where)}</span></h3>'
                f'<div class="doc">{prose(doc)}</div><pre>{code(text.rstrip(), t, n)}</pre>'
                + (f'<p class="u"><b>uses</b> {chips}</p>' if chips else "")
                + f'<details><summary>all arguments, as Lean reads them{"; used by" if back else ""}</summary>'
                f'<pre>{html.escape(x["signature"])}</pre>'
                + (f'<p class="u"><b>used by</b> {back}</p>' if back else "") + "</details></section>")

    toc, body = [], []
    for k, ch in enumerate(cfg["chapters"]):
        names = [n for n in order if place[n] == k]
        toc.append(f'<li><a href="#ch{k + 1}">{html.escape(ch["title"])}</a> <span class="n">{len(names)}</span></li>')
        body.append(f'<h2 id="ch{k + 1}">{k + 1}. {html.escape(ch["title"])}</h2><div class="intro">{prose(ch["intro"])}</div>')
        body += [entry(decls[n], uses[n], used_by[n]) for n in names]
    lines = sum(decls[n]["last"] - decls[n]["first"] + 1 for n in order)
    outside = sorted({o for x in d["decls"] for o in x["outside"]})
    values = {"title": html.escape(cfg["title"]), "intro": prose(cfg["intro"]), "toc": "".join(toc),
              "count": str(len(order)), "lines": str(lines), "body": "\n".join(body), "n": str(len(cfg["chapters"]) + 1),
              "theorem": entry(d["theorem"], sorted({top(u) for u in d["theorem"]["uses"] if top(u) in place},
                                                    key=lambda u: index[u]), []),
              "lean": html.escape(d["lean"]), "outside": ", ".join(f"<code>{html.escape(o)}</code>" for o in outside)}
    page = (HERE / "template.html").read_text(encoding="utf-8")
    for k, v in values.items():
        page = page.replace("{{" + k + "}}", v)
    Path(a.out).write_text(page, encoding="utf-8")
    print(f"{len(order)} definitions, {lines} lines, {len(cfg['chapters'])} chapters -> {a.out}")


if __name__ == "__main__":
    main()
