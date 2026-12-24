# Helper sessions of wave 12 (24 December 2026)

Wave 12 runs in the main session (see `HANDOVER.md`, "Resume here (24 December 2026)"). Lean
compute is the bottleneck there, so further tasks run in helper sessions, each on a machine of
its own. This note is the brief of a helper session: its rules and its tasks. The main session
merges the helpers' work into `main` through the gate and writes the registers.

## 1. Role of a helper session

You lead a group of agents. Set up the machine, then run one background agent per task of your
group (Section 4), all in parallel, round after round, until the tasks are done or about 20
hours have passed. Give every agent this note and its task section; you verify what the agents
report (rule 15 of `plan.md`), commit and push. Do not ask the user anything: where a decision
is missing, take the plan's working default or state the variants side by side (ruling 112) and
record the point in the report.

## 2. Set-up, branch, commits

- Set-up as in `HANDOVER.md`, Section 3: elan, `lake exe cache get`, then once `lake build` and
  `lake build Trial` (about 20 to 40 minutes) before any agent starts Lean. Never `lake update`
  or `lake clean`.
- Work only on the branch this session was given (its name starts with `wave12-`); create it
  from `main` as checked out. Push only to it. Never push to `main`; no pull request.
- Ruling 113: commit and push at least every 15 minutes during work. A commit contains only
  files that passed `scripts/leancheck.sh` (0 errors; `sorry` only in `Trial/`), reports and
  notes. Before a round is reported as finished, build each new or changed module with
  `scripts/leanslot.sh lake build <Module.Name>`. Commit trailer: the two lines this session's
  instructions give; no model identifiers anywhere else.
- Reports: one file per agent and round, `wave12-reports/<agent>-round<N>.md` on your branch
  (format: Section 3, "Report"). After each round send the main session one short message
  (session `session_01LgpGPRFrRjt6ew7PhaYGCP`, tool `send_message`): branch, commit, agent,
  round, what is settled in one line each, and the path of the report. Then start the agent's
  next round yourself.

## 3. Rules for the agents (binding)

Read first: `HANDOVER.md` ("Resume here" of 24 and 22 December; Section 7), `plan.md` Section 8
and the passages of the task, the rulings 102 and 107 to 114 of `DECISIONS.md`, `NAMES.md`.

- **Method.** Axioms come first, per domain (Round ⊂ Tick ⊂ SemiMarkov). No axiom replaces
  another, and none is "chosen" (rulings 46 and 109, plan rule 41): the work proves which
  candidates satisfy which axioms, which axioms force which forms, which are incompatible.
- **Claims are yours to prove or disprove** (ruling 108). A false claim stays as the closed
  `def Name : Prop := ∀ …` with `theorem not_Name : ¬ Name`, and a sensible repair is added
  beside it without asking (ruling 112). Where a claim holds only emptily, prove that.
- **A proved claim moves verbatim** (statement unchanged) to `SafeAgents/` when everything it
  names is in the library; otherwise it stays in `Trial/`, proved. `sorry` only in `Trial/`.
- **Meanings for review** (plan rule 37): a new definition that carries meaning (a model, a
  reading of an axiom, a candidate, a modelling choice) is written in `Trial/` with a docstring
  that says what it means and why this form, and is listed in the report.
- Classical theorems enter only as the named hypotheses of
  `SafeAgents/Axiomatics/Classical.lean`. Transformations of models are relations (ruling 107).
- `SafeAgents/Core/` is frozen (ruling 96). Never edit `Responsibility/` or `RevealingGoals/`;
  do not open them unless the task says so. Standard axioms only; no `native_decide`, no
  `implemented_by`, no new `axiom`.
- **Files.** Edit only the files of your task; new files only under its patterns. A trial file
  you do not own is not edited: to prove a claim stated there, copy its `def` verbatim into your
  library file with the proof (the main session removes the trial copy); a disproof goes to a
  trial file of your own. Never import the aggregates `SafeAgents`, `SafeAgents.Power` or
  `Trial`; import modules by name. Do not edit `NAMES.md`, `DECISIONS.md`, `HANDOVER.md`,
  `plan.md`, `Trial/README.md`, `Audit/Sketch.lean`, `SafeAgents.lean`, `SafeAgents/Power.lean`
  or `Trial.lean`: propose rows and import lines in the report.
- **Lean.** Every Lean or lake process runs through `scripts/leanslot.sh <command>`; check a
  file with `scripts/leancheck.sh <file>`. No full builds by agents. Logs go to files; read
  targeted error lines only. Keep new files at about 400 lines (limit 900), in import chains.
  For a large existing file: put new proofs in new small files that import it; to close a
  `sorry`, prove the statement under the same name in a new file and delete the `sorry`
  statement from the large file in one edit at the end of the round (check first that nothing
  else uses it). Find Mathlib names by grep under `.lake/packages/mathlib` before each check;
  after two or three failed attempts at a step, simplify the design.
- **Style.** British spelling; brief and precise; claim only what compiles, and mark what is by
  hand (`[by hand]`, `[a sketch]`, `[open]`). Lines at most 100 characters. Ruling 102: every
  docstring lists each parameter in backticks with its role and says what the result is.
- **Report** (at most 60 lines): per item proved / disproved / stated / open with name and
  file; the full Lean text of every new statement that carries meaning; moves and the trial
  copies to remove; files and import lines to merge; the `leancheck` summaries and
  `#print axioms` of the main results; proposed rows for `NAMES.md`, `Trial/README.md`,
  `DECISIONS.md` and the notes; points for the user's review; the next round.

## 4. Tasks

Line numbers of `plan.md` are those of 24 December 2026.

### Group A

#### S4A: the unfolding into the responsibility library's tree type (tasks 4.1, 4.2)

`Trial/Resp/Embed.lean` (you own it; about 1900 lines; one `sorry` at its end: large-file rule),
`Trial/Resp/Unfold.lean` and `Trial/Resp/Examples.lean` (read only). Plan: tasks 4.1 and 4.2
(lines 5131 to 5165), Section 5.7 and Section 8.6 (rules 24 to 26 on reusing the library);
`notes/responsibility-bridge.md`, `notes/responsibility_theory.md`. For this task you may read
the library `Responsibility/` (never edit it, never copy code from it, never import its root
file; import single modules; never open its namespace at file level). Deliver: the open
statement of `Embed.lean`; the correctness of the unfolding (for every pure profile of the
opened movers, the tree's likelihood of every outcome set and its probabilities of reaching each
node equal those of the closed model from the start state; `GTree.WF`, `PosProb`, `NoUnary`);
then task 4.2: existing theorems of the library applied to unfolded models, stated for the
generic field, the variants 0 to 4 first. New files: `Trial/Resp/Unfold*.lean`,
`Trial/Resp/Embed*.lean`, `Trial/Resp/Apply*.lean`.

#### S4D: recall predicates and the reordering of hidden sub-moves (tasks 4.3, 4.4)

Plan: tasks 4.3 and 4.4 (lines 5166 to 5192), ruling 53. (4.3) The recall predicates from the
information maps and the histories from a start state: no absent-mindedness (the label
condition), complete information, perfect group recall, in the two named strengths with the
implication between them. Look first at what `Trial/Resp/Unfold.lean` and the core already
define (label condition, records). (4.4) The invariance of the waypoint chain and of the linear
metrics under reordering hidden sub-moves within an event, with the correspondence of policy
profiles stated explicitly at the level of the waypoint chain (one composed kernel per event);
reorderings are relations (ruling 107); time box: stop 4.4 after two rounds and report what is
proved. No invariance is claimed for responsibility. Do not open `Responsibility/`. New files:
`Trial/Resp/Recall*.lean`, `Trial/Models/Reorder*.lean`.

#### S3TF: a goal-coupled split of waits (ruling 112 variant)

`SMSplitExposure.smSplitExposure` is proved for the existential `SplitOf` with a universal
unit-weight goal record (`SafeAgents/Power/Axioms/SMSplitExposure*.lean`, read only; the
qualification is in `SMSplitExposureCore.lean`). State beside it the stronger relation in which
the split model carries the original human goals (each goal of the original pulled back along
the embedding of the old states, weights kept), and prove or disprove exposure and the
path-step-end claim for it. New files: `SafeAgents/Power/Axioms/SMSplitGoal*.lean`,
`Trial/Power/SMSplitGoal*.lean`.

#### S3TI: the remaining open statements of Proposition 2 (Phase A)

`FirstTheoremIP`, `FirstTheoremIP4S` (`Trial/Power/Axioms/FirstTheorems.lean`) and
`FirstTheoremIPZRel` (`Trial/Power/Axioms/Parallel.lean`); you own neither file (copy rule).
The docstrings say what is known by hand: `FirstTheoremIP` is false given the named hypotheses
(so the Lean result is `QuasiArithRepSeq → InvariantGeneratorScale → AdditiveOuter → ¬ …` or the
unconditional `¬` if the counter-models suffice); the second part of `FirstTheoremIP4S` has a
counter-model (`FindingIP4SConvexCounter`); `FirstTheoremIPZRel` has a sketch of 15 December
(`notes/phase-a-gac-ip.md`). Settle each in Lean. New files:
`SafeAgents/Power/Axioms/FirstIPRel*.lean`, `Trial/Power/Axioms/FirstIPVerdict*.lean`.

#### S3TK: Lean proofs of the named hypotheses Q3 and Q2 (ruling 112 variant)

The named hypotheses stay as they are (rule 8a). Add, in new files, proofs of those that are
within reach, so that results can also be stated without them: `AdditiveOuter` (Q3: a strictly
increasing solution of `G (x y) = G x + G y` on the positive reals is `λ log₂`), then
`InvariantGeneratorShift` (Q2, translation) and the trial claim `InvariantGeneratorScale`
(`Trial/Power/Axioms/FirstTheorems.lean`, read only; copy rule) from it by `x = e^t`. Q1
(`QuasiArithRepSeq`, `QuasiArithRepLottery`) is out of scope. Then list, without proving them,
the library theorems whose hypothesis `AdditiveOuter` or `InvariantGeneratorShift` could now be
discharged (`grep -rln`), and add the unconditional corollaries for the five most important.
New files: `SafeAgents/Axiomatics/ClassicalProofs*.lean`, `SafeAgents/Power/Axioms/Uncond*.lean`.

#### S3TH: step (g): G5 (random waits, several robots) and G6 (weights on humans and actions)

`notes/phase-a-g-semimarkov.md`, Sections 5.5 and 5.6, and the count files (read only). (G5)
The immediate term of a random wait is open: state both kernels (the capability-based
`(q E a^D)^ζ` and the event kernel `E a^(ζD)`), the compatibility axiom (sure durations give
G3), and prove which axioms each satisfies and which characterise it; with several robots, `q`
under the profile of all AI players. (G6) Weights on actions: invariance under splitting an
action with the volumes of ruling 64; determine the exponent of the weight (the note of the
candidate metric uses `(Ψ_h(a) Ψ(x′)/p₀)^(1−ζ) q^ζ`: prove that this kernel is the one the
splitting axioms force, or what else they allow). New files:
`SafeAgents/Power/Axioms/CountRand*.lean`, `CountAct*.lean`, `Trial/Power/CountRand*.lean`,
`Trial/Power/CountAct*.lean`; status paragraphs in the note by its lock.

### Group B

#### S9A: aspiration-based rules (extension point; tasks 2.8, 2.16; Stage 9)

`Trial/Aspiration/SetValued.lean` (about 1700 lines, 5 `sorry`) and `Trial/Aspiration/Rule.lean`
(about 1000 lines, 2 `sorry`); you own both (large-file rule). Prove or disprove every `sorry`
statement. Plan: Stage 9 (lines 5445 to 5482) and the tasks 2.8 and 2.16; `notes/aspiration.md`.
Definitions stay in `Trial/`. New files: `Trial/Aspiration/SetValued*.lean`,
`Trial/Aspiration/Rule*.lean`.

#### S9B: active inference: the two open statements (task 2.7; Stage 9)

`Trial/Mind/InferenceOpen.lean` (you own it; 108 lines, 2 `sorry`), on top of
`Trial/Mind/Inference.lean` (read only). Its header says what the statements rest on
(`Filter.exact`, `fwd_factor` of `Trial/Mind/Belief.lean`, which agent S5A is proving: do not
edit that file; you may assume its statements as hypotheses of lemmas of your own until they
are proved). `notes/active-inference.md`; plan Stage 9. New files: `Trial/Mind/Inference*.lean`
(not the existing `Inference.lean`).

#### S7A: the measurable layer: the statements not yet proved (task 2.11; Stage 7)

`Trial/Measurable/Stated.lean` (you own it; 253 lines, 10 `sorry`), on top of
`Trial/Measurable/Form.lean`, `Embed.lean`, `Clock.lean` (read only): the laws of probability of
the move law, of the weighted step law and of the path law; the measurability of values;
`measurable_cons`; the path law of the embedding (E6); memorylessness; the race as the race of
the rests; the finite family as measures. `notes/measurable-layer.md`; plan Stage 7 (lines 5372
to 5425). Mathlib's measure theory is large: find the exact lemma names by grep before each
check. New files: `Trial/Measurable/Stated*.lean`, `Trial/Measurable/Proofs*.lean`.

#### S6A: hierarchies of models: the two open statements (task 2.9; Stage 6)

`Trial/Levels/Hierarchy.lean` (you own it; about 2700 lines, 2 `sorry` near lines 1305 and
1446: large-file rule). `notes/two-level-models.md`, `notes/model-families.md`; plan Stage 6
(lines 5302 to 5371). Prove or disprove both; then, if time remains, state and prove the
exactness theorem of Stage 6 for macro models (plan, Stage 6, first task). New files:
`Trial/Levels/Hierarchy*.lean`.

#### S3BG: one worked example over ℚ with exact numbers (Checkpoint 3)

A small Round-domain model over ℚ (two humans, one robot, three or four rounds, a chance move,
at least one goal reached with probability strictly between 0 and 1) on which every level is
computed exactly by `decide`-free evaluation (`SafeAgents/Core/Eval.lean`, the table
evaluators of `SafeAgents/Power/Metrics.lean`; `SafeAgents/Examples/Toy.lean` and
`Trial/Examples/Grid.lean` show the style): GAC for each goal, the count-level individual power
`Σ_g C^ζ` for ζ = 1 and ζ = 2, the level-P aggregate at the count level, and the level-L
positive sum for ρ = 1, each as a theorem `… = (exact rational)`. Use the forms of the library;
where Phase B agents (S3BB, S3BC) define the same quantities later, your numbers are their test
cases. New files: `SafeAgents/Examples/Power*.lean`, `Trial/Examples/Power*.lean`.
