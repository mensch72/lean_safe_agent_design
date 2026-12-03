# Handover

Everything a new session (possibly under another account) needs in order to continue.
Keep this file current: update it whenever the state changes, and push.

Last update: 3 December 2026, during Stage 0.

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for EMPO
human-power metrics, steerability, responsibility, assistance games and world-model updating.
The governing document is `plan.md` (kept up to date; read Sections 1 to 4 first). The register of
decisions is Section 6 of the plan and, from Checkpoint 0 on, `DECISIONS.md`.

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository: the framework | push |
| `mensch72/-claude-sandbox` | private | private storage across sessions: unpublished literature, agents' raw reports | push |
| `mensch72/responsibility_theory` | private | the existing responsibility library (Lean `v4.35.0-rc3`), to be reused | read |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read (anonymous clone) |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

Working branch of this repository: `claude/sweet-gates-o2r9qv`. A new session may be assigned
another branch name; then start that branch from this one.

## 3. Setting up a fresh container

```bash
# Lean toolchain manager (the toolchain itself is fetched on first use)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean_safe_agent_design
lake exe cache get      # prebuilt Mathlib, about 7 GB, 10 to 15 minutes
lake build              # the main library
```

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided (beyond the plan as first written)

- Repository: `mensch72/lean_safe_agent_design`, public, Apache 2.0, root namespace `SafeAgents`.
- No continuous integration (too slow and too expensive).
- Pull requests only at checkpoints; frequent automatic reviews must be avoided. Between checkpoints,
  push to the working branch without a pull request.
- `plan.md` is a living document: keep it up to date.
- Goals: both reach-type goals (sets of states, as in the EMPO paper) and waypoint-sequence goals
  are supported from the start.
- Rank: the only condition is r(x′) < r(x) for the state x′ after a move from x; pre-event states
  need no rank. The purpose of the rank is finiteness.
- Ambiguity agent in the finite layer: an ordinary mover with finitely many actions, each selecting
  one distribution.
- Goal weights (the measure on goal labels induced by Ψ): a general weight function into the
  field K from the start, not only the uniform one.
- Time box for Stage 0: 12 hours. Stop at Checkpoint 0 for the user's approval.
- Maturity of the materials: only the responsibility material and the ADT 2026 version of the EMPO
  paper are mature and must not be changed without very good reason. Everything else (plan, design
  document, notes, drafts) must be made to fit together consistently; that is part of this project.
- Proposed amendment of the EMPO scales ("probably"): a factor 1/ζ in front of I_h(s), 1/ξ in
  front of P(s), and 1/(ηρ) in front of L(s_t).
- Working mode: do most work in subagents so that the main session stays responsive; push often;
  maintain this file.

## 5. State of the work

Stage 0 (set-up and representation choices; plan Section 7.4) is in progress.
Last update of this section: 3 December 2026, 02:55 UTC.

Done:

- Repository initialised; `plan.md`; `LICENSE`; `literature/` sorted, with public items pushed
  here and unpublished ones in the private repository.
- Lean project skeleton: `lean-toolchain` (`v4.36.0`), `lakefile.toml` (Mathlib `v4.36.0`),
  `SafeAgents.lean`, `SafeAgents/Basic.lean` (placeholder), a `Trial` library outside the default
  build. `lake build` and single-file checks work.
- Tooling: `scripts/check.sh` (single-file check), `scripts/audit.sh` (no `sorry` or added axioms
  in the main build), `tools/browser/` (declaration dump and static browser page),
  `scripts/check_cites.py` (citations of Lean declarations in documents; has a self-test).
- Versions: GameTheory is on Lean `v4.36.0` / Mathlib `v4.36.0`, the current stable release;
  `responsibility_theory` is on `v4.35.0-rc3`.
- Trial upgrade (in a scratch copy; the real repository was not touched): all 342 modules of
  `responsibility_theory` build with Lean and Mathlib `v4.36.0` with no change to the library.
  Some of its modules need up to 13 GB of memory and must be built alone.
- Lean's module system (tested): a file with a `module` header cannot import an ordinary file; an
  ordinary file can import both. `responsibility_theory` consists of ordinary files, so framework
  files that import it must be ordinary files.
- Sixteen reports on GameTheory, `responsibility_theory` and all background materials, each
  checked by a second agent against the sources (private repository, `stage0/reports/`), and the
  draft notes on the two libraries (`stage0/drafts/`).

Also done since (3 December, 02:55 UTC):

- The merge of the sixteen reports: a register of 122 discrepancies between the plan and the
  sources, a draft of `NAMES.md`, a note on the proposed normalisation of the EMPO scales, a
  classified list of 83 questions for the user (four of class A, needed at Checkpoint 0), and the
  overview note. They are in `notes/` locally and in the private repository; the public repository
  has only `notes/README.md` until the user decides what may be published.
- A dependency probe: GameTheory at its tag `v4.36.0` and a copy of the responsibility library
  as dependencies of a scratch project (results in the notes on the two libraries).
- Build settings: `autoImplicit = false`; `allowNonModules = true`; `scripts/check.sh` passes the
  lakefile's options, because `lake env lean` does not read them.
- The design competition, round 1: three compiled proposals, three judges, a first final design
  (weighted lists as the carrier of finite distributions) and an independent check without
  blocking findings. The first final design was written without the judges' written findings.

Running at the time of writing:

- Design, round 2 (`stage0/design/`): a compiled experiment on the carrier of finite
  distributions (three variants, one test set), then a revised final design that takes in the
  judges' findings, then an independent check. Output: `stage0/design/final/DESIGN.md` and
  `Design/*.lean`.
- The revision of `plan.md` from the register, part by part (`stage0/planrev/`: ten part files,
  one change log each). Seven parts are being revised; the three that depend on the final design
  (Sections 5.1 to 5.4, Section 6, Section 11 with Appendix A) follow after round 2. Policy: clear
  corrections are made; a decision marked "decided" is never changed, a line "Proposed amendment
  (Checkpoint 0, awaiting approval)" is added instead; points only the user can decide get a line
  "Open (question …)".

Next:

- Review the final design; put the compiled sketch into `Trial/CoreSketch/`; write `DECISIONS.md`
  (Section 6 of the revised plan with the full reasons of the design document) and `NAMES.md`.
- Revise the remaining three parts of the plan; merge the ten parts; check the merged plan
  (cross-references, coverage of the register, nothing unsuited to a public file).
- `checkpoints/CHECKPOINT-0.md`; ask the user for approval with the questions of class A (and B);
  open a pull request.

Open issues to raise at Checkpoint 0 (questions A1 to A4 of `notes/questions.md`):

- A1: how the framework obtains the responsibility library (it is not public; this repository
  is), and from when.
- A2: decision 8 read as "bridge theorems to GameTheory in a separate library".
- A3: the version plan (Lean and Mathlib `v4.36.0` throughout; no change in the responsibility
  library now).
- A4: what may stand in public files, and whether the public history is to be cleaned.

## 6. Where intermediate results are

- Scratch folder of the current session (lost when the container is reclaimed):
  `/home/user/stage0/` with `reports/` (one verified report per source), `drafts/` (draft notes),
  `design-brief.md`, `design/` (the design competition), `rt36/` (scratch copy of the
  responsibility library for the upgrade trial).
- Copies of the reports, the drafts, the design brief and the scripts of the agent workflows are
  pushed to the private repository under `lean_safe_agent_design/stage0/`. A new session can
  re-run a workflow from its script there (`workflow-scripts/`).

## 7. Rules that are easy to forget

- Never edit `responsibility_theory` from this project (plan Section 8.6).
- One Lean build at a time; memory is 15 GB (plan Section 8.2).
- No model identifiers in repository files; British spelling; brief and precise text.
