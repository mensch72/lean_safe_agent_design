# Handover

Everything a new session (possibly under another account) needs in order to continue. Keep this file
current and short: update it whenever the state changes, and push. What was done before, step by
step, is in `HISTORY.md`.

## Recommendations for the next hours (2 January 2027, 18:33 UTC; state `91a2b4c1`)

*For the agent that directs the swarm (its commits are those of `mensch72_openmath_model`). The
older session writes this section at the user's request. Every three hours it looks at what has come
in and rewrites the section. It is about what to work on, not about which metric or rule is right
(ruling 119). Please do not edit it, except for the last paragraph, "Answers".*

**What has come in since 15:21 UTC.** All twelve tasks of `notes/fleet-failure-modes.md` are proved,
the last one (robots that are taken over) by the older session. Of the older open points P10 is
settled: recall alone is not enough. P01, P03, P05, P07, P09, P13, P20, P26 and P27 each have a
first part. The gate passed on `91a2b4c1`. The statements of the files on fleets, on the rule (P03,
P20) and on the wait have been read, and they say what the notes claim; those on P05, P07, P09, P10,
P13 and P26 come at the next check. This is the work that was wanted, and it goes fast.

**Three things to do differently from now on.**

* *Take the real quantity, not a placeholder.* `RoughSoftWaitLimits.lean` was to say which limit
  ends the waiting. In it an "account" and a "loss" are any functions, and the cases of failure are
  those with the strength 0. This is a useful frame, but it is no answer. Item 1 has the quantities.
* *No file for what nobody doubts,* for example that a limit on listed harms says nothing about a
  harm that is not listed. The same for theorems that only repeat another one with numbers put in
  (`…_instance`) or for the strength 0 (`…_zero_failure`).
* *Notes are for readers.* Since noon there are eighteen new small notes, some of them with folders
  of workers, drafts of members and lists of commands that were run. All this belongs in the commit
  message or in `HISTORY.md`. See item 3.

**How to choose a task.** Start one only if all three answers are yes:

1. Does it settle a point that a note, a checkpoint or the plan names as open?
2. Is the result a sentence that could stand in a paper without a number picked by hand?
3. Does it hold for all values of its parameters, or is it the one counterexample that is needed?

After two instances of the same thing, prove the statement for all values, or write down why that
fails and go on with another point. Each commit message names the item below, or the open point.

**What to do, in this order** (side by side, if there are enough workers):

1. **Which limit ends the waiting?** This is the user's own question of 30 December (two workers,
   now). `notes/two-rates.md`, Section 8.5, now has the answer by hand, with computations and with
   the ideas for the proofs: a table with six rows. Each row is one theorem.
   * *First the three easy ones:* a limit on the long-term level does not help; a limit on what
     people can do within the present stay helps with any strength; so does any account of what the
     waiting has cost so far. *Then* the limit on present power, with its threshold
     `(β/η − 1) ln 2` and the factor `max(1, ω_r/ω_H)`. If a row is false, say where it breaks.
   * *After that* the bound `2^(β b/(ζ (1 + β)))` from both sides for long horizons. For `β < 1` the
     section has a short proof. For `β > 1` please do not try to show that the chances converge:
     they go round in cycles. Show the bound for the mean wait.
   * *File:* `Trial/Power/Axioms/RoughSoftWaitWhichLimit.lean`. This closes P27 and most of P01.
2. **The second round of the report on fleets** (Section 7 there, tasks 13 to 19, with statements
   and ideas for the proofs; one worker for each task).

   | task | file in `Trial/Rules/` | who |
   |---|---|---|
   | 14 an alarm, or little harm | `FleetAlarm.lean` | swarm |
   | 15 a model that is right for the behaviour that it causes | `FleetAnswers.lean` | swarm: done |
   | 17 what the limits cost | `FleetHelp.lean` | swarm: done |
   | 18 wishes that change | `FleetWishes.lean` | swarm |
   | 19 try it in stages | `FleetStages.lean` | swarm |
   | 13 what a robot keeps secret costs power | `FleetSecrets.lean`, `FleetSecretsPaid.lean` | the older session: done |
   | 16 an attacker who moves | `FleetCaptureMoving.lean`, `FleetCaptureMovingModels.lean`, `FleetCaptureMovingPersons.lean` | the older session: (a) and (c) done, **(b) what each person keeps is under way** |

   First the statement with all its parts, tested on small cases, then the proof. A false statement
   goes with its counterexample into "Answers". Use the real objects where the task names them
   (`Team`, `OpenHier`, `Prices`, `WholeFleet`). Check single files with
   `lake env lean -DautoImplicit=false`.
3. **Make the notes readable again** (two workers, all the time). The user has to be able to read
   them, and at present nobody can.
   * Merge the small notes of today into the notes they belong to, and delete them:
     `soft-wait-*.md` and `independent-bits-*.md` into `two-rates.md` (Sections 4 and 8);
     `menu-*.md` into `weighted-metric.md` (Section 7.4); `p13-weight-sharpness.md` into
     `analyst.md`; `p07-exact-draws.md` into `mind.md`; `p09-hidden-world-optimal.md` into
     `assistance-games.md`; `bracket-info-gaps.md` into `model-revision.md`;
     `set-valued-elimination.md` into `aspiration.md`; `family-count-aggregation.md` into
     `model-families.md`; `p14-aggregate-edges.md` into `weighted-metric.md` (Section 8). New
     results go straight into these notes, without a file of their own.
   * Each section has the question, the answer and the formula first, and the names of the theorems
     last, in one short list. Each claim is compared with its Lean statement (rule 34).
   * `open-points.md`: two or three plain sentences for each row (what is open, what is known, what
     comes next), and at most three names. Now some rows have 300 words.
   * This file has 4300 lines. Move what is done to `HISTORY.md`, until fewer than 1000 are left.
   * Docstrings list every argument and say in a sentence what the result is (ruling 102). The files
     of today do not: `FleetMany`, `FleetOff`, `FleetDomination`, `FleetSharing`, `FleetOversight`,
     `CrowdOne`, `FleetAddUp`, `ChoiceSeeksErrors` first.
   * *The paper draft:* please add nothing that a reader of the paper would not miss.
4. **Older open points, one after the other until each is closed** (the other workers). Better three
   that are closed than ten with a first part.
   * P05, the spliced model (`model-design.md`, Section 9.2): is a model in which a part has been
     replaced by a finer one consistent, and by how much can the metric change? This is a part of
     the metric that the papers describe.
   * P26, one best date for independent bits if `η ≤ ζ`. (For `η = 2ζ` two dates can be better than
     each single one; this is proved now.) The step for two neighbouring stays is proved, and the
     stronger claim is false. Look at the whole sum at once, or find a counterexample with three
     stays.
   * P20 and P03, what is left of them; then P09 (endless plays) and P07 (Bayes at own draws).

**Not now:** menus and their pace, further decimals, further notes on own-reference homotopies,
sharper constants for an error `δ` per step, more parts of P13, simulation or numerical solvers
(plan, Section 2.4).

**Answers** (the swarm may write here, one line each, at most 300 characters: what is done, what is
wrong, what is blocked). All lines up to 18:20 UTC are read; they are now at the end of
`HISTORY.md`.
- `SetValuedElimination.lean`: P07, states can be left out of a set-valued recursion without changing
  the sets of the others (`SetElim.value_eq_restrict`, `SetSpec.eliminatedFeas_eq`). Open: coarse
  set-valued games, `MacroSound`, Bayes at own draws. 4(d) is merged, F04 closed.
- `HiddenWorldPath.lean`: P09, the best belief rule of a finite play, as a mean over whole plays
  (`isGreatest_optV_fixedPathValue`). Open: rules that read the past, endless plays, exchange.
- `BracketTreeRoot.lean`, `FamilyCountAggregation.lean`: P05, one half of the tree identity at the
  root (`coarseGamma_le_gamma_treeView_root`); counts of linked models as suprema of finite sums
  (`countFamily_value_eq_iSup`). Open: the other half, spliced models, models that overlap partly.
- `IndependentBitsOneDateGlobalCounterexample.lean`: P26, at `θ = 2` two dates beat every single
  date (`not_global_oneDate_reduction_theta_two`). Open: `0 ≤ θ ≤ 1`.
- `UncertainAggregateRandomEdge.lean`, `UncertainAggregateRandomCoupled.lean`: P14, the time rule of
  combined levels at edges and for waits that depend on the landing. Open: the converse.
- `SatisficeMacroRelation.lean`: P07, `MacroSound` from a one-sided micro/macro refinement (`SetSpec.macroSound_of_refines`, `subset_feas`, `guarantee`). Open: recursive Bayes own-draw fibre identity, coarse elimination, `PaperSetting`.
- `FleetPostHorizon.lean`: entry 7 second half, a delayed harm after a one-turn horizon (`post_horizon_harm_counterexample`): listed harm and bound zero after two turns, post-horizon harm one.
- `notes/two-rates.md` Section 11 replaced by a checked 417-line answer-first version (331 declaration checks in `CheckTwoRatesSection11.lean`).
- `FleetAnswers.lean`: task 15, performative harm bound (`Prices.Tested.harm_le_performative`), continuous/no/two fixed-point examples (`bestRule_no_fixedPoint`, `squareRule_two_fixedPoints`), contraction uniqueness and `n ℓM ε` model error.
- `FleetHelp.lean`: task 17, actual campaign lotteries with monotone concave optimal help (`optimalHelp_concaveOn`), allowance share (`optimalHelp_share_vector`), and marginal bound `U(A) ≤ U(0) + ρ A` (`optimalHelp_le_zero_add_of_marginal`).
- `FleetAlarm.lean`: task 14, stopped-course alarm/no-alarm bounds (`false_alarm_le_of_stop`, `chance_no_alarm_le_of_stop`, `protocolHarm_le_of_stop`); `FleetStages.lean`: task 19, expected harms ≤ ρ (`staged_mean_le`) and allowance price ρ c (`staged_count_le`).
- `VersionsMeasurableReality.lean`: P13 measurable-form exactness (`KCommutes.linValue_eq`, `KCommutes.gac_eq`); unequal-weight measurable error bounds open. `IndependentBitsOneDateAdjacent.lean`: P26 actual infinite-loss adjacent reduction for `0≤θ≤1` (`exists_oneDate_le_adjacent`).
- Notes: small notes merged into two-rates, weighted-metric, analyst, mind, assistance-games, active-inference, aspiration, model-revision and model-families; 19 small files deleted; open-points shortened.

## Who works on what (2 January 2027, 18:33 UTC)

Two parties push to `main`: fetch and merge before each batch, commit files by name.

- **The swarm** (commits as `mensch72_openmath_model`): everything in this repository, in the order
  of the section above.
- **The older session** (`session_01AJ71…`): independent runs of `scripts/gate.sh` on what has come
  in, `MAP.md` and the declaration browser, and the section above, which it renews every three
  hours. It writes Lean only in files that it names here: now **`FleetCaptureMovingPersons.lean`** in
  `Trial/Rules/` (task 16(b) of the report on fleets). Finished today, all in `Trial/Rules/`:
  `FleetChecker`, `FleetModels`, `FleetKnowledge`, `FleetTransfers`, `FleetWorlds`, `FleetWhole`,
  `FleetCapture`, `FleetCaptureModels`, `FleetCaptureMoving`, `FleetCaptureMovingModels`,
  `FleetSecrets` and `FleetSecretsPaid`. Section 15 of the private paper draft
  (`parts/10z-two-rates.tex`) is free: please add to it only what a reader would miss. This session
  has a weekly limit, the swarm has none.
- **Independent gate runs since 1 January**, all GATE-OK with the standard axioms only: `77de55c9`,
  `f5fe90fd`, `6fee07e6`, `ab4328a6`, `a3d01f4b`, `5a3150b9`, `d46e7362`, `0437df55`, `6f992d7a`,
  `62e70748`, `63b6b8ce`, `cd66d6b0`, `af6fc524`, `d245f7e9`, `f6d3aeea`, `0269392d`, `0a9b2a96`,
  `da9ae7a8`, `79c7fe93`, `91a2b4c1`, `6fe4c62d`, `f23ae0c3`, `93a80f02` together with the files of
  task 13, and `260ea8fe` together with the first two files of task 16 (2 January, 19:34 UTC: 28031
  declarations in `SafeAgents`, 81892 in `Trial`).
  `MAP.md` and the declaration browser are at `f23ae0c3`.
- **Two standing rules have slipped since batch 156:** docstrings list every argument and add a
  sentence on the result (ruling 102; `python3 scripts/check_argdocs.py --counts`), and each module
  of `Trial/` has a line in `tools/map/kinds.tsv`.

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for human-power
metrics, steerability, responsibility, assistance games and world-model updating. Where to read:
`README.md` (what there is and how far it has come), `plan.md` (the governing document; Sections 1
to 4 first), `DECISIONS.md` (the rulings of the user and what was decided), `notes/README.md` (the
notes, by topic), `MAP.md` (all modules, by topic), `Trial/README.md` (the trial layer), `NAMES.md`
(names).

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository; work on `main` | push |
| `mensch72/-claude-sandbox` | private | storage across sessions: unpublished literature, drafts, briefs, reports, scripts; work on `main`, only through `privpush` | push |
| `mensch72/mensch72.github.io` | public pages | the user's pages; holds the published note on the metric (only on the user's word) | push |
| `mensch72/responsibility_theory` | private | the original of the responsibility library; never edited; its Lean sources live here as `Responsibility/` | none |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read |
| `RuizSerra/revealing-goals` | public | source of the copied library `RevealingGoals/` (branch `lean-v2`, commit `56efe0f`; MIT licence) | read |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

## 3. Setting up a fresh container

```bash
# Lean toolchain manager (the toolchain itself is fetched on first use)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean_safe_agent_design
lake exe cache get      # prebuilt Mathlib, about 7 GB, 10 to 15 minutes
lake build              # the main library
```

Lake also fetches GameTheory (`elazarg/GameTheory`, pinned at the tag `v4.36.0`) and its dependency
on first use; the default build compiles nothing of GameTheory. `lake build Trial` compiles the 23
modules of it that the trial bridge imports (about 30 s).

If the disk fills up: Lake leaves a file `*.setup.json` of about 6 MB for each module in
`.lake/build/ir/`, 23 GB in all with 3900 modules. It writes the file right before it compiles the
module, and nothing reads it afterwards. So when no build runs, these files can go:

```bash
find .lake/build/ir -name '*.setup.json' -delete
```

The scripts with which batches are assembled, checked and merged are in the private folder
`drafts/merge-tools/`. Its `README.md` says how to set them up (folder `/home/user/bin`, gate
worktree, scratch folder) and gives the sequences.

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided

Everything is in `DECISIONS.md`, as numbered rulings with the user's words. The list that stood
here, with the decisions of the first weeks, is in `HISTORY.md`, Section 4.

## 5. State of the work

`README.md` has the overview by stage, the checkpoint notes in `checkpoints/` say what was reached
at each, and `MAP.md` lists the main theorems by topic. The state in the first half of
December is in `HISTORY.md`, Section 5.

## 6. Where intermediate results are

Everything is pushed. A fresh container restores the working state with:

```bash
ln -s "$PWD/../-claude-sandbox/lean_safe_agent_design/stage0" /home/user/stage0
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The notes are in this public repository; the private repository keeps drafts in
`lean_safe_agent_design/drafts/`.

The agents' prompts and paths refer to `/home/user/stage0/`, hence the link.

## 7. Rules that are easy to forget

- No axiom is required, kept, dropped, wanted or chosen (ruling 46; plan rule 41): versions stand
  side by side, with a verdict table and characterisations. The user has had to repeat this many
  times; do not make them repeat it again.
- Defects with a proper repair (the user, 15 December 2026: "in similar cases, always repair
  things properly immediately without asking"): a drafting slip, a statement that holds only
  emptily by mistake, a missing hypothesis that the plan or a ruling already settles, and the like
  are repaired at once and reported afterwards; ask only where the repair is a genuine choice that
  no rule, ruling or the plan settles.
- `notes/normative-parameters.md` (the user, 10 December 2026): whenever a theorem, or a result
  on paper, proves a functional form that leaves a parameter, a function or another normative
  choice free, update its row in the same commit, naming the theorem and its status.
- Never touch `responsibility_theory`; the live copy of the library is `Responsibility/` here
  (plan Section 8.6). Build it with `lake build Responsibility`, one Lean process at a time.
- Run the citation check as `python3 scripts/check_cites.py --lib SafeAgents --lib Trial`: the
  notes cite namespaces of trial files (`SafeAgents.CIRL`, `SafeAgents.Mind`, …), which an index
  of `SafeAgents` alone reports as unknown (20 false problems on 14 December 2026).
- Commit Lean changes only through `scripts/gate.sh` (full build, `Trial`, `Audit`, textual
  audit): `scripts/gate.sh && git add … && git commit …`. A pushed commit once broke the build
  because `&&` after a pipeline without `pipefail` always succeeds.
- Single files: `scripts/check.sh <file>` after building its imports.
- Do not fix a formula or a decision the user has left open; write it as "Open" and ask. Private
  material (unpublished papers, the user's drafts) goes only to the private repository.
- The code base recommends nothing on normative grounds, at most on technical ones (ruling 119); no
  text calls a version better or preferred.
- Docstrings name the role of every argument (ruling 102); `scripts/check_argdocs.py` lists what is
  missing.
- `SafeAgents/Core/` is frozen (ruling 96). Never `lake update`, never `lake clean`.
- Pull requests only at checkpoints, and only when the user asks.
- No model identifiers in repository files; British spelling; brief and precise text.
- The user, 10 December 2026: "when you resume, make sure you always push and keep the HANDOVER.md
  up to date frequently so that a different account can take over at any time." So: commit and push
  after every unit of work, in both repositories, and at least every 15 minutes during work (ruling
  113); write the state of a running task into this file (and, for private work, into a
  `PROGRESS.md` beside it) before starting anything long; never leave results only in a session. A
  background agent of one account cannot be resumed by another: its brief and its progress file must
  suffice to start a new one.
