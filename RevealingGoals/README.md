# RevealingGoals: the Lean development of the goal-revelation paper (copied)

**Authors and credit.** The files in this directory, and `RevealingGoals.lean` at the repository
root, are the Lean development of

> Jaime Ruiz-Serra, Tomáš Gavenčiak and Jobst Heitzig (2026). *Goal Revelation as a Bridge Between
> Information-Theoretic Empowerment and Capability-Based Human Power.* arXiv:2611.07247.

written for that paper by its authors (Appendix B of the paper describes the development, its
audit and how it was produced). All credit for these definitions, statements and proofs belongs to
them. Please cite the paper when using this part of the repository:

```bibtex
@online{RuizSerra2026RevealingGoals,
  title      = {Goal Revelation as a Bridge Between Information-Theoretic Empowerment and Capability-Based Human Power},
  author     = {Ruiz-Serra, Jaime and Gaven{\v{c}}iak, Tom{\'a}{\v{s}} and Heitzig, Jobst},
  year       = {2026},
  eprint     = {2611.07247},
  eprinttype = {arXiv},
}
```

**Source.** <https://github.com/RuizSerra/revealing-goals>, branch `lean-v2`, commit
56efe0f0754ea8085281e6aa2cf1208d149f6225, directory `lean/` (`RevealingGoals/*.lean` and
`RevealingGoals.lean`), copied on 3 December 2026. The source pins Lean and Mathlib v4.35.0. The
upstream audit (`audit.py`, `make_check.py`, the frozen statements in `baseline/`) refers to the
upstream repository and was not copied; the axiom audit of this copy is
`lake build AuditRevealingGoals`.

**Licence.** MIT, copyright (c) 2026 Jaime Ruiz-Serra, Tomáš Gavenčiak and Jobst Heitzig; the
licence text is `LICENSE` in this directory and applies to these files, and to any modified
versions of them kept here. The rest of this repository is under the Apache License, Version 2.0.

**Why it is here.** Plan task 3.10 (`plan.md`; `notes/revealing-goals.md`): bridge theorems from
this project's power metrics into this development, so that its chain (Fano floor ≤ goal
revelation ≤ directed information ≤ capacity) applies to them. Unlike `Responsibility`, this copy
may be adapted later (for example renaming `empow` to `KlyubinEmpowerment`, or rebasing parts on
the core of this repository); every change is listed below, so that the relation to the authors'
audited version stays traceable.

## Changes against the source

| Date | File | Change | Reason |
|---|---|---|---|
| 3 December 2026 | `README.md`, `LICENSE` (this directory) | added (`LICENSE` is the licence file of the source repository, verbatim) | credit and licence |

The 18 Lean files and `RevealingGoals.lean` are unchanged against the source. Under this
repository's pins (Lean and Mathlib v4.36.0) they compile as they are (`lake build RevealingGoals`,
3 December 2026), and `lake build AuditRevealingGoals` reports 890 declarations that use no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.
