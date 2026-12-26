# The trial layer

This folder holds what no main theorem needs: other versions of definitions, links between them,
verdicts on which version meets which axiom, counterexamples, proofs that an axiom cannot be left
out, worked examples, tests. Its proofs are checked by Lean like those of the library.

A new definition is first written here. When a main theorem needs it, its file moves to
`SafeAgents/`, under the same path; so did 348 files on 26 December 2026. The main session compares
each definition with its source and lists it with its meaning and with what else could be meant
(`notes/definitions-settled.md`); the user is not asked, but can object at any time (ruling 123).

**Where to look**

* `MAP.md` at the top of the repository: all modules of both layers by topic. For each topic it has
  the question, the main theorems, what to read first and the notes that explain it. A mark says of
  what kind a module of this folder is (another version, a link, verdicts, an example, …).
* `REGISTER.md`: what each step of the work added until 26 December 2026, with plan tasks.

**Rules**

* The main library never imports anything from this folder.
* The default `lake build` does not build this folder; use `lake build Trial`. One file is checked
  with `scripts/check.sh Trial/<file>.lean`.
* Unfinished proofs (`sorry`) are allowed here and nowhere else. One file has one,
  `GameTheoryBridge.lean`; no other file imports it.
* The axiom audit `Audit/Sketch.lean` (`lake build Audit`) covers the files that have no `sorry` and
  reach none through their imports, that is every other file. A new file is added to its imports.

**A new module**

* Its name begins with the prefix of its topic (`tools/map/topics.toml`) and ends with what it is:
  `…Example` or `…Ex`; `…Iff` or `…Unique` (a characterisation); `…Needed` or `…Indep` (an axiom
  cannot be left out); `…Verdicts` (which version meets which axiom); `…Counter` or `…Not` (a claim
  that is false).
* The first line of its header says in one sentence what it holds. This sentence stands in the map.
* `python3 tools/map/map.py --topics` must find exactly one topic for it; the commit gate runs this.
* If no main theorem needs it, it gets a line in `tools/map/kinds.tsv` with its kind (another
  version, a link, verdicts, a proof that an axiom is needed, an example, tools).
  `python3 tools/map/map.py` writes the map anew after `tools/browser/build.py`, and fails if a main
  theorem rests on a module of this folder.

**Versions and repeated definitions**

* Versions of an axiom, a metric or a rule stand side by side; none replaces another (rulings 112
  and 118). If one result contains another as a special case, `topics.toml` says so under "read
  first", so that a reader can begin with the general one.
* The same definition under two names is something else: the section "Same definition, two names" of
  the map lists them, and those without a reason become one.
