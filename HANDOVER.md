# Handover

Everything a new session (possibly under another account) needs in order to continue.
Keep this file current: update it whenever the state changes, and push.

Last update: 3 December 2026, at the end of Stage 1 (Checkpoint 1).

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
| `mensch72/responsibility_theory` | private | the original of the responsibility library; frozen at `3b9918d` since 3 December 2026, its Lean sources now live here as `Responsibility/` | none (do not touch) |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read (anonymous clone) |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

Working branch of this repository: `ccr-bf0cd22b-nf1891` (since 3 December 2026; it continues
`claude/sweet-gates-o2r9qv`). In the private repository `main` is the storage branch (the user's
decision, 3 December 2026); the session branch is fast-forwarded into it after each push. A new session may be assigned
another branch name; then start that branch from the latest one.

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
- Working mode (revised 3 December 2026, for cost): main session on a mid-priced model at high
  effort; no multi-agent workflows by default; single agents for well-scoped tasks (one per task,
  not panels), cheaper models for reading, merging and consistency checks; workflows only where
  the user asks or an independent check pays. Push often; maintain this file.

## 5. State of the work

Stage 1 (the finite core; plan Section 7.4, tasks 1.1 to 1.12) is finished up to Checkpoint 1:
`checkpoints/CHECKPOINT-1.md` maps each task to its Lean declarations and lists the questions for
the user (B3, B4, B8) and what is left for later stages. Checkpoint 0 was approved and its pull
request merged. Before every commit run the full build, `lake build Trial Audit` and
`scripts/audit.sh`; do not chain `&&` after a pipeline without `set -o pipefail`.

Stage 0 (set-up and representation choices) is finished; its record follows.

Done (public repository):

- `plan.md` Version 2: corrected from the register of discrepancies, the rulings of the project lead
  and the round-2 core design. Markers in the text: "(default; question …)", "Amendment (approved at
  Checkpoint 0, 3 December 2026; …)" (all 14 approved), "Open (…)". Section 1.5 explains them.
- `DECISIONS.md`: the long form of the representation choices L1 to L7 and L10 to L16.
- `NAMES.md`: terms, symbols and the map from literature names to Lean names.
- `SafeAgents/`: the main library. Since Stage 1 it holds the compiled core sketch of Stage 0
  (`Core/Dist`, `Core/Linear`, `Core/Eval`, `Core/Fin`, `Metrics/Goals`, `Bridges/Mathlib`,
  `Examples/Toy`); `lake build`. The tree view stays in `Trial/CoreSketch/Views.lean` until task
  2.3 (`lake build Trial`).
- Tooling: `scripts/check.sh`, `scripts/audit.sh` (textual), `lake build Audit` (semantic axiom
  audit of `SafeAgents` and of the sketch), `scripts/check_sources.py` (import rules,
  reachability), `scripts/check_cites.py`, `tools/browser/`.
- `checkpoints/CHECKPOINT-0.md`: the checkpoint note with the questions for the user.

Done (private repository, `lean_safe_agent_design/stage0/`): the sixteen verified reports, the
draft notes, the design competition (proposals, judges, round 1, carrier experiments, round 2,
independent checks `design/judge3/FINAL-CHECK.md` and `design/final/FINAL-CHECK.md`), the plan
revision (`planrev/`: ten parts, change logs, rulings R1 to R12), all agent transcripts and task
outputs (`agent-logs/`, inventory in `agent-logs/INVENTORY.md`).

The notes (`notes/*.md`) are public since the answer to question A4 (3 December 2026).

Next: the user's answers at Checkpoint 1 (`CHECKPOINT-1.md`). Then Stage 2 (trial definitions
and design counterexamples; plan Section 7.4).

## 6. Where intermediate results are

Everything is pushed. A fresh container restores the working state with:

```bash
ln -s "$PWD/../-claude-sandbox/lean_safe_agent_design/stage0" /home/user/stage0
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
cp ../-claude-sandbox/lean_safe_agent_design/notes/*.md notes/
```

The agents' prompts and paths refer to `/home/user/stage0/`, hence the link.

## 7. Rules that are easy to forget

- Never touch `responsibility_theory`; the live copy of the library is `Responsibility/` here
  (plan Section 8.6). Build it with `lake build Responsibility`, one Lean process at a time.
- One Lean build at a time; memory is 15 GB (plan Section 8.2).
- No model identifiers in repository files; British spelling; brief and precise text.
