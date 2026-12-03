# Checkpoint 1: the finite core

Date: 3 December 2026. Stage 1 of the plan (Section 7.4, tasks 1.1 to 1.12) is finished up to this
checkpoint. Work stops here until the user has answered the questions of Section 3.

## 1. The criteria of Checkpoint 1

| Criterion (plan Section 7.4, Stage 1) | State |
|---|---|
| No `sorry`, no added axioms in the main build (semantic audit of task 0.6) | `lake build Audit`: 1,334 declarations under `SafeAgents`, axioms reached only `propext`, `Classical.choice`, `Quot.sound`; `scripts/audit.sh`: ok |
| Every statement over a generic ordered field, except the bridges of task 1.11 | the declaration dump (`tools/browser/out/summary.md`) lists 48 statements that mention a concrete scalar type: 14 in `Bridges/Mathlib` (ℝ, `NNReal`, `ENNReal`) and 34 in `Examples/` (ℚ); none in `Core/` or `Metrics/` |
| The examples over ℚ check by the route of task 1.8 | `Examples/Toy` and `Examples/Lumping`, by `decide +kernel` and by the table evaluator |
| The transfer lemmas are proved | Section 2, task 1.7 |
| Claims audit (rule 34) | Section 4 |
| Checkpoint note | this file |

Scalars needed (DR-11): the solver, its uniqueness, elimination, truncation and the aggregation
identity need a semiring with values in a module over it; the agreement of the staged linear
instance with the linear system needs commutative scalars; the exact error of the event cut needs
a ring; order enters only in the laws, in monotonicity and in the bounds, which are stated over a
linearly ordered field.

## 2. What Stage 1 proved, task by task

Names are in namespace `SafeAgents`; the files are under `SafeAgents/`.

- **1.1 Finite distributions.** Two layers (L1): `Meas K α = α →₀ K` with kernels, and weighted
  lists `FinDist` with the denotation `FinDist.toFinsupp`; agreement lemmas for each operation
  (for example `SafeAgents.FinDist.toFinsupp_bind` (`SafeAgents/Core/Dist/FinDist.lean:548`),
  `SafeAgents.FinDist.expect_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:537`),
  `SafeAgents.FinDist.toFinsupp_mapK` (`SafeAgents/Core/Dist/FinDist.lean:617`)); the laws as
  predicates, with the converses under non-negativity,
  `SafeAgents.FinDist.isProb_iff_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:651`) and
  `SafeAgents.FinDist.isSubProb_iff_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:655`).
- **1.2 The event game form** and its well-formedness `EventGameForm.WF`, with a checker; as in
  the sketch of Stage 0.
- **1.3 Profiles and closing a model.** Sub-probability of the closed kernel at every rate,
  `SafeAgents.EventGameForm.stepAt_isSubProb` (`SafeAgents/Core/Fin.lean:556`); the kernel-level
  deviation lemma (a mover or group that owns no charged move at x cannot change the closed kernel
  at x), `SafeAgents.EventGameForm.stepAt_updateGroup` (`SafeAgents/Core/Fin.lean:589`) and
  `SafeAgents.EventGameForm.step_update` (`SafeAgents/Core/Fin.lean:608`); the path law lists
  exactly the complete histories of positive weight,
  `SafeAgents.EventGameForm.pathLaw_sound` (`SafeAgents/Core/Fin.lean:703`) and
  `SafeAgents.EventGameForm.charges_pathLawFrom_iff` (`SafeAgents/Core/Fin.lean:784`), besides
  `SafeAgents.EventGameForm.pathLaw_isProb` (`SafeAgents/Core/Fin.lean:629`).
- **1.4 The linear system** V = c + KV on a rank: existence and uniqueness,
  `SafeAgents.linSolve_eq` (`SafeAgents/Core/Linear.lean:118`) and
  `SafeAgents.linSolve_unique` (`SafeAgents/Core/Linear.lean:123`); monotonicity in c,
  `SafeAgents.linSolve_mono` (`SafeAgents/Core/Linear.lean:173`); non-negativity,
  `SafeAgents.linSolve_nonneg` (`SafeAgents/Core/Linear.lean:181`); monotonicity in the kernel,
  `SafeAgents.linSolve_mono_kernel` (`SafeAgents/Core/Linear.lean:190`).
- **1.5 Elimination**: `SafeAgents.elimination` (`SafeAgents/Core/Linear.lean:586`);
  transitivity, `SafeAgents.elimKernel_restrictTo` (`SafeAgents/Core/Linear.lean:638`) and
  `SafeAgents.elimConst_trans` (`SafeAgents/Core/Linear.lean:671`); truncation as elimination,
  with continuation values on a closed set of states, `SafeAgents.truncation`
  (`SafeAgents/Core/Linear.lean:740`).
- **1.6 Aggregation.** (a) Under unresolvability (`SafeAgents.Unresolvable`
  (`SafeAgents/Core/Linear.lean:215`): every row of K, pushed to cells, is spread over each cell by
  the cell's weights) the weighted cell averages solve the aggregated system, the note's Lemma 14:
  `SafeAgents.aggregation` (`SafeAgents/Core/Linear.lean:242`). (b) Strong lumpability gives
  pointwise agreement: `SafeAgents.linSolve_lump` (`SafeAgents/Core/Linear.lean:159`). The
  one-sided bound: if a smaller kernel `kl ≤ k` is unresolvable, its aggregated system bounds the
  cell averages from below, `SafeAgents.aggregation_le` (`SafeAgents/Core/Linear.lean:252`). This
  is the step of the note's Proposition 20 that does not depend on the form of the kernel; the
  construction of `kl` from the discounted hitting function and the power ζ, and the one-event
  bounds of Proposition 18, are left for Stage 3 (task 3.2), which is where the plan needs them
  ("at least in the form Stage 3 needs"). The acyclic counterexample: `Examples/Lumping`, six
  states and five cells, count 7/4 at the start state and in its cell average, 15/8 in the
  aggregated system (`SafeAgents.LumpingExample.overstates`
  (`SafeAgents/Examples/Lumping.lean:105`)); the kernel is not unresolvable
  (`SafeAgents.LumpingExample.not_unresolvable` (`SafeAgents/Examples/Lumping.lean:113`)).
- **1.7 Transfer lemmas** along ring homomorphisms φ : K →+* L, in `Core/` without the
  responsibility library: the denotation and every list operation; the laws and well-formedness
  for strictly monotone φ, `SafeAgents.EventGameForm.wf_mapK_iff` (`SafeAgents/Core/Fin.lean:1165`)
  and `SafeAgents.Profile.legal_mapK_iff` (`SafeAgents/Core/Fin.lean:1379`); the solver,
  `SafeAgents.linSolve_mapK_scalar` (`SafeAgents/Core/Linear.lean:477`); elimination,
  `SafeAgents.elimKernel_mapK` (`SafeAgents/Core/Linear.lean:768`); the event cut,
  `SafeAgents.cutSolve_mapK` (`SafeAgents/Core/Linear.lean:449`); the path law,
  `SafeAgents.EventGameForm.pathLaw_mapK` (`SafeAgents/Core/Fin.lean:1236`), with reach masses and
  path weights; the staged values with a choice of minimum or maximum; the metrics,
  `SafeAgents.EventGameForm.gacMinOver_mapK` (`SafeAgents/Metrics/Goals.lean:228`) (monotone φ
  between linear orders), `SafeAgents.EventGameForm.seqCap_mapK`
  (`SafeAgents/Metrics/Goals.lean:330`) and `SafeAgents.EventGameForm.capability_mapK`
  (`SafeAgents/Metrics/Goals.lean:363`).
- **1.8 Exact examples over ℚ.** `Examples/Toy`: two players, chance and an ambiguity move; exact
  values by the table evaluator on the list of reachable states
  (`SafeAgents.Toy.game_reachable_closed` (`SafeAgents/Examples/Toy.lean:135`)), and their
  transfer to every ordered field. `Examples/Lumping` as under 1.6.
- **1.9 The recursion on the rank.** `rankFix` with its equation and uniqueness; the staged form
  `Staged` with locality for the linear instance (`SafeAgents.EventGameForm.Staged.linear_local`
  (`SafeAgents/Core/Fin.lean:1057`)), its agreement with the linear system for commutative scalars
  (`SafeAgents.EventGameForm.Staged.linear_value` (`SafeAgents/Core/Fin.lean:1137`)) and for the
  minimum or maximum over chosen movers' actions
  (`SafeAgents.EventGameForm.Staged.withChoice_local` (`SafeAgents/Core/Fin.lean:906`)). The
  set-valued instance is task 2.8 (Stage 2); its sketch is `Trial/CoreSketch/Views.lean`.
- **1.10 Bounds for the event cut.** With `cutSolve c k u n` the cut after n events with
  continuation values u: the exact error V − cut = K^(n+1)(V − u), for counts V − V_n = K^(n+1) V,
  `SafeAgents.cutSolve_error` (`SafeAgents/Core/Linear.lean:325`); the geometric bound
  |V − cut| ≤ q^(n+1)(hi − lo) when rows have mass at most q and values and continuation values lie
  in [lo, hi], `SafeAgents.cutSolve_abs_error_range` (`SafeAgents/Core/Linear.lean:375`); for
  counts with a drift vector u ≥ c, u ≥ 0, Ku ≤ θu, 0 ≤ θ < 1: every cut stays below u/(1 − θ)
  (`SafeAgents.cutSolve_le_of_drift` (`SafeAgents/Core/Linear.lean:403`)) and
  V_M − V_N ≤ θ^(N+1) u/(1 − θ) for M ≥ N (`SafeAgents.cutSolve_tail_le`
  (`SafeAgents/Core/Linear.lean:423`)). The plan's form (c = 1, u ≥ 1) is the special case.
- **1.11 Bridges** (`Bridges/Mathlib`, outside `Core/`): a probability measure is a point of
  `Convexity.StdSimplex K α`, over the generic field (`SafeAgents.Meas.toStdSimplex`
  (`SafeAgents/Bridges/Mathlib.lean:25`)); for real scalars a measure of mass at most one maps to a
  `PMF` on `Option α` (the added point is the absorbing state), and binds commute with the map
  (`SafeAgents.Meas.toPMFOption_bind` (`SafeAgents/Bridges/Mathlib.lean:149`)); the closed kernel
  at a rate as a `PMF` kernel, `SafeAgents.EventGameForm.stepAtPMF`
  (`SafeAgents/Bridges/Mathlib.lean:172`). Count and occupation kernels have no image.
- **1.12 The list of states.** A frontier search that lists the reachable states once each,
  sorted by decreasing rank, `SafeAgents.reachSorted_closed` (`SafeAgents/Core/Eval.lean:322`); for a game form,
  `SafeAgents.EventGameForm.closedB_reachableStates` (`SafeAgents/Core/Fin.lean:1025`): the list
  passes the table's check, so values on it equal the reference values
  (`SafeAgents.EventGameForm.Staged.table_eq_reachable` (`SafeAgents/Core/Fin.lean:1031`)). Measured
  once (evidence, not a theorem): a ladder of 2,000 states is listed in seconds.

Findings 3 to 6 of the independent design check of Stage 0 (`DECISIONS.md`, Section 3a) are
resolved by the items above. Finding 7 (checkers for `PerfectRecall`, `TreeShaped`,
`InstantSubmoves`, `WaypointBeforeEnd`) is deferred until a model needs them.

## 3. What the user is asked to decide

A default to which the user does not object stands. Details are in `notes/questions.md`.

- **B3. Cyclic (stationary) examples.** Default (a): keep R11; reproduce such examples by an event
  cut with the bounds of task 1.10, which are now proved; (b), a uniqueness certificate for fixed
  policies outside the core, stays optional.
- **B4. One joint model, or one model per human.** Default (a): one joint model with decision 1 as
  it stands, weights per human; the note's example is the case in which the other agents have no
  private events. Decision 1 freezes at this checkpoint.
- **B8. Contributions to Mathlib.** Default (b): offer the general, game-free lemmas (finite
  measures and kernels over ordered fields, the rank-based linear system, elimination,
  aggregation, the cut bounds) to Mathlib in one batch of module files after this checkpoint;
  nothing to GameTheory unless its maintainer asks (B7).
- **B6** was answered at Checkpoint 0 (per true state).

## 4. Claims audit (rule 34)

<!-- filled in after the audit -->

## 5. What froze, what was harder than expected

- Froze, subject to the answers above: decision 1 (with B4), and the core interface of
  `Core/Dist`, `Core/Linear`, `Core/Eval`, `Core/Fin`.
- Harder than expected: none of the mathematics. Two practical points: the event cut needed its own
  definition `cutSolve` (a solver run for n + 1 steps from the continuation values) rather than a
  truncated model; and a broken commit was pushed once because a shell pipeline hid lake's exit
  status (fixed in the next commit; commits now go through a gate script with `pipefail`).
- Not done in Stage 1, by the plan's own scope: the parts of the note's Propositions 18 and 20 that
  need the discounted hitting function (Stage 3); the set-valued instance (task 2.8); checkers for
  four named predicates (finding 7); the GameTheory bridge data against GameTheory itself (task
  2.14, by the answer to A2).

## 6. Next

After the answers: Stage 2 (trial definitions and design counterexamples), plan Section 7.4.
