# SafeAgents: a common Lean 4 framework for human power, steerability, responsibility, assistance games and world-model updating

A Lean 4 library on top of Mathlib (root namespace `SafeAgents`) that aims to state several formal
theories about AI systems acting among people in one mathematical framework:

- metrics of human power and their use in steering an AI system's behaviour (EMPO);
- steerability of AI systems by a human overseer;
- degrees of moral responsibility in multi-agent decision situations with risk and ambiguity;
- assistance games;
- world-model updating and hierarchies of models.

Results that are proved once (backward induction, reduction of a model to a coarser one, updating
of beliefs) should then serve every strand, and the strands should become combinable.

**Status on 28 December 2026.** The repository has two layers; `MAP.md` says how many modules each
of them has.

- *The library* `SafeAgents/` holds the 58 main theorems, which `MAP.md` lists by topic, and
  everything that they rest on: the finite core, frozen at version 0.1
  (`checkpoints/CHECKPOINT-2.md`); models of a world, of people and of their goals; the power
  metrics of the EMPO paper and their axioms; the weighted metric of a [public
  note](https://mensch72.github.io/posts/2026-12-power-metric-candidate/), with and without goals;
  responsibility and steerability; beliefs, assistance games and models that contain models;
  hierarchies of models; aspirations; rules for a robot; continuous states and times.
- *The trial layer* `Trial/` holds what no main theorem needs: other versions of definitions,
  links between them, verdicts on axioms, counterexamples, proofs that an axiom cannot
  be left out, worked examples.

The Stages 3 to 9 of the plan have a checkpoint note each. Their criteria are met with the
exceptions that the notes name; the note of Stage 9 is still a draft.

What is proved: every theorem of both layers has a Lean proof without `sorry` and with the standard
axioms only, except in one trial file (`Trial/GameTheoryBridge.lean`). What this does **not** show:
that a definition means what its name says. The definitions of Stages 4 to 9 and of the weighted
metric were compared with their sources by the AI sessions that work here, not one by one by the
author; `notes/readings.md` says in plain words what the definitions behind the main theorems mean,
what else could be meant, and whether that version is in Lean, too; `notes/definitions-settled.md`
lists the others. So read the definitions of a theorem before you cite it.

No metric, axiom or rule is recommended here. The library puts versions side by side and proves
which axioms each of them satisfies, and which axioms single one of them out.

## What to read first

Each of these notes can be read without the Lean files and ends with the names of the theorems.

- `notes/example-ramp.md`: a story with two persons and two delivery robots at a kerb ramp, and a
  model with three levels, from a day down to seconds and metres. The finest level turns the best
  joint action into the worst one.
- `notes/weighted-metric.md`: which axioms hold exactly for the weighted metric of human power on
  hierarchies of models, for one person, for all persons and over time.
- `notes/proposed-rule.md`: a robot that assists softly and keeps limits: on what it takes from
  people's power, on what an overseer can no longer prevent, and on its contribution to a harm that
  is named beforehand. What these limits promise for any number of choices, for several robots and
  with models that are only roughly right.
- `notes/population-axioms.md`: the axioms of population ethics, and what a robot does about births
  and deaths under each way to count.
- `notes/readings.md`: what the definitions behind the main theorems say in plain words.

## Documents

| File | Content |
|---|---|
| `MAP.md` | which module holds what, by topic, with the main theorems and what to read first |
| `plan.md` | the plan: purpose, glossary, mathematical design, decisions, workplan, working rules |
| `DECISIONS.md` | the rulings of the user, and what was decided on the design and in Lean (with plan Section 6) |
| `NAMES.md` | names and symbols: literature against framework and Lean (from Checkpoint 0 on) |
| `notes/` | notes on the results by topic, on the libraries this project builds on and on the background materials; `notes/README.md` lists them |
| `checkpoints/` | one note per finished stage |
| `HANDOVER.md` | the current state of the work, for whoever continues it |
| `HISTORY.md` | what was done until 26 December 2026, step by step (a record, not kept up to date) |
| `literature/README.md` | index of the background materials |

## The responsibility library

`Responsibility/` and `Responsibility.lean` form a second Lake library, `Responsibility`: the Lean
formalisation of the responsibility functions of Heitzig and Hiller, of their axioms and of further
axioms and measures, with all verdicts (which measure satisfies which axiom) as theorems. It was
copied unchanged from an earlier repository (source commit in `NOTICE`), so that file names, line
numbers and declaration names cited elsewhere stay valid; this repository holds the maintained copy.
The default build compiles only the 20 modules of it that `SafeAgents/` imports; `lake build
Responsibility` builds all of it (342 modules; some need up to about 12 GB of memory, so build with
little parallelism, for example `LEAN_NUM_THREADS=2`); built module by module, it took about 2¼
hours on four cores. Under Lean and Mathlib `v4.36.0` all 342 modules compile unchanged, with
deprecation and linter warnings only. `lake build AuditResponsibility` checks that its 23,148
declarations use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## The goal-revelation development

`RevealingGoals/` and `RevealingGoals.lean` form the Lake library `RevealingGoals`: the Lean
development by Jaime Ruiz-Serra, Tomáš Gavenčiak and Jobst Heitzig of their paper "Goal Revelation
as a Bridge Between Information-Theoretic Empowerment and Capability-Based Human Power"
(arXiv:2611.07247), copied from their repository (`RuizSerra/revealing-goals`, MIT licence; source
commit, credit and every change in `RevealingGoals/README.md` and `NOTICE`). The default build
compiles only the 14 modules of it that `SafeAgents/GoalFree/` imports; `lake build RevealingGoals`
builds all of it, `lake build AuditRevealingGoals` runs the axiom audit. It serves the comparison of
plan task 3.10.

## Building

The Lean version is fixed in `lean-toolchain` (`v4.36.0`), Mathlib in `lakefile.toml` and
`lake-manifest.json` (tag `v4.36.0`).

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
```

```bash
lake exe cache get
```

```bash
lake build
```

`lake exe cache get` downloads the prebuilt Mathlib (about 7 GB unpacked). `lake build` builds the
main library `SafeAgents` with the modules of the two copied libraries that it imports. Lake also
fetches the library GameTheory (`elazarg/GameTheory`, pinned at its release tag `v4.36.0`); only the
trial bridge `Trial/GameTheoryBridge.lean` imports it, and the default build compiles nothing of it.
GameTheory brings the package `fixed-point-theorems` (MIT licence), from which
`SafeAgents/Rules/FixedPoint.lean` takes Brouwer's fixed-point theorem.

## Layout

| Path | Content |
|---|---|
| `SafeAgents.lean`, `SafeAgents/` | the main library: the main theorems and all that they rest on; no `sorry`, no added axioms |
| `Trial/` | other versions, links, verdicts, counterexamples, examples; not part of the default build (`lake build Trial`); unfinished proofs are allowed there and nowhere else |
| `Responsibility.lean`, `Responsibility/` | the reused responsibility library (above); single modules are imported |
| `RevealingGoals.lean`, `RevealingGoals/` | the copied goal-revelation development (above; MIT licence); single modules are imported |
| `Audit/` | axiom audits (`lake build Audit`, `AuditResponsibility`, `AuditRevealingGoals`) |
| `scripts/gate.sh` | the commit gate: full build, `Trial`, `Audit`, textual audit |
| `scripts/check.sh` | checks single Lean files without building anything downstream |
| `scripts/leanslot.sh` | runs one Lean or lake command in a free slot (sessions with several agents) |
| `scripts/leancheck.sh` | checks one Lean file in a slot and prints a summary of its errors |
| `scripts/audit.sh` | textual audit of the main library (`sorry`, `admit`, `native_decide`, `axiom`) |
| `scripts/check_cites.py` | checks citations of Lean declarations in documents |
| `tools/map/` | the topics and the script that writes `MAP.md` |
| `tools/browser/` | declaration dump and a static browser page generated from the compiled library |
| `tools/closure/` | the reading list of a theorem: every definition on which its meaning depends, as one page |
| `tools/rates/` | the numbers of `notes/two-rates.md` |

## Working rules

See Sections 8 and 9 of `plan.md`. In short: statements over a generic ordered field; ℚ only for
computed examples and ℝ only where logarithms or real powers are needed, or for the necessity part
of a characterisation; laws as separate predicates; every claim in a paper or supplement is a Lean
theorem cited by name, file and line, and the notes mark what is by hand or open; single-file
checks while editing and one full build per batch of edits.

## Licence

Apache License 2.0, see `LICENSE`, except `RevealingGoals/` and `RevealingGoals.lean`, which are
under the MIT License of their authors (`RevealingGoals/LICENSE`); see `NOTICE`.
