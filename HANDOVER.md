# Handover

Everything a new session (possibly under another account) needs in order to continue.
Keep this file current: update it whenever the state changes, and push.

Last update: 2 December 2026, during Stage 0.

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
| `mensch72/responsibility-lean` | private | anonymised export of the responsibility library; attached by mistake, not used | none |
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

Done:

- Repository initialised; `plan.md`; `literature/` sorted, with public items pushed here and
  unpublished ones in the private repository.
- Lean project skeleton: `lean-toolchain` (`v4.36.0`), `lakefile.toml` (Mathlib `v4.36.0`),
  `SafeAgents.lean`, `SafeAgents/Basic.lean` (placeholder). `lake build` and single-file checks
  (`lake env lean <file>`) work.
- Versions found: GameTheory is on Lean `v4.36.0` / Mathlib `v4.36.0`, the current stable
  release; `responsibility_theory` is on `v4.35.0-rc3`.

Running (results arrive as files; see below):

- Parallel reading of GameTheory, `responsibility_theory` and all background materials, each
  report checked by a second agent, then three draft notes.
- A trial, in a scratch copy, of building `responsibility_theory` with Lean and Mathlib `v4.36.0`
  (to estimate the adaptation; the real repository is not touched).

Next:

- From the verified reports: `notes/gametheory.md`, `notes/responsibility_theory.md`,
  `notes/materials.md` (how the materials fit together, with the discrepancies found).
- Fix the representation choices L1 to L8 with reasons; revise the Lean sketch of Appendix A.
- Tooling (single-file check script, `Trial/` folder outside the main build), `README.md`,
  `DECISIONS.md`, `NAMES.md`; update `plan.md`.
- `checkpoints/CHECKPOINT-0.md`, then ask the user for approval and open a pull request.

Open issue to raise at Checkpoint 0: `responsibility_theory` is private and this repository is
public, so a plain Lake dependency on it cannot be built by outsiders.

## 6. Where intermediate results are

- Scratch folder of the current session (lost when the container is reclaimed):
  `/home/user/stage0/` with `reports/` (one verified report per source), `drafts/` (draft notes),
  `rt36/` (scratch copy of the responsibility library for the upgrade trial).
- Copies of the reports and drafts are pushed to the private repository under
  `lean_safe_agent_design/stage0/` when they are complete.

## 7. Rules that are easy to forget

- Never edit `responsibility_theory` from this project (plan Section 8.6).
- One Lean build at a time; memory is 15 GB (plan Section 8.2).
- No model identifiers in repository files; British spelling; brief and precise text.
