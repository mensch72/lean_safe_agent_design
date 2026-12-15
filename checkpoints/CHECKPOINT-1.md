# Checkpoint 1: the finite core

Date: 3 December 2026. Stage 1 of the plan (Section 7.4, tasks 1.1 to 1.12) is finished up to this
checkpoint. Work stops here until the user has answered the questions of Section 3.

*12 December 2026: the line numbers of `SafeAgents/Core/Fin.lean` cited here were updated after
the core batch of ruling 48 (`notes/model-design.md`, Section 2.14); no cited statement changed.*

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: the line numbers of `SafeAgents/Core/Fin.lean` cited here were updated after
the amendment of ruling 76 (`notes/model-design.md`, Section 2.15). The three lemmas of
`reachSorted` cited under task 1.12 are replaced (a dated line there names the replacements); no
other cited statement changed, except that the two lemmas of the game form under task 1.12
now hold for every key and every `d` (implicit arguments; the defaults give the earlier
statements).*

## 1. The criteria of Checkpoint 1

| Criterion (plan Section 7.4, Stage 1) | State |
|---|---|
| No `sorry`, no added axioms in the main build (semantic audit of task 0.6) | `lake build Audit`: 1,334 constants defined in the `SafeAgents` modules (auxiliary constants included; the dump counts 627 declarations), axioms reached only `propext`, `Classical.choice`, `Quot.sound`; `scripts/audit.sh`: ok |
| Every statement over a generic ordered field, except the bridges of task 1.11 | the declaration dump (`tools/browser/out/summary.md`) lists 48 statements that mention a concrete scalar type: 14 in `Bridges/Mathlib` (ℝ, `NNReal`, `ENNReal`) and 34 in `Examples/` (ℚ); none in `Core/` or in `Metrics/` (since task 2.18 `Models/Goals` and `Power/Metrics`) |
| The examples over ℚ check by the route of task 1.8 | `Examples/Toy` and `Examples/Lumping`, by `decide +kernel` and by the table evaluator |
| The transfer lemmas are proved | Section 2, task 1.7 |
| Claims audit (rule 34) | Section 4 |
| Checkpoint note | this file |

Scalars needed (DR-11): the solver, its uniqueness, elimination, truncation and the aggregation
identity need a semiring with values in a module over it; the agreement of the staged linear
instance with the linear system needs commutative scalars; the exact error of the event cut needs
a ring; order enters only in the laws, in monotonicity and in the bounds. Monotonicity and the
one-sided bound of aggregation are stated over an ordered semiring (with `PosSMulMono`,
`SMulPosMono` for the values); only the geometric and drift bounds of the event cut ask for a
linearly ordered field. `Core/` and `Metrics/` (since task 2.18 `Models/` and `Power/`) import
neither the responsibility library nor GameTheory.

## 2. What Stage 1 proved, task by task

Names are in namespace `SafeAgents`; the files are under `SafeAgents/`. "Charged" means listed with
a non-zero weight (`FinDist.Charges`).

- **1.1 Finite distributions.** Two layers (L1): `Meas K α = α →₀ K` with kernels, and weighted
  lists `FinDist` with the denotation `FinDist.toFinsupp`; agreement lemmas for each operation
  (for example `SafeAgents.FinDist.toFinsupp_bind` (`SafeAgents/Core/Dist/FinDist.lean:1245`),
  `SafeAgents.FinDist.expect_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:1212`),
  `SafeAgents.FinDist.toFinsupp_mapK` (`SafeAgents/Core/Dist/FinDist.lean:1387`)); the laws as
  predicates, with the converses under non-negativity,
  `SafeAgents.FinDist.isProb_iff_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:1456`) and
  `SafeAgents.FinDist.isSubProb_iff_toFinsupp` (`SafeAgents/Core/Dist/FinDist.lean:1469`).
- **1.2 The event game form** and its well-formedness `EventGameForm.WF`, with a checker,
  `SafeAgents.EventGameForm.wfB_iff` (`SafeAgents/Core/Fin.lean:617`); as in the sketch of Stage 0.
- **1.3 Profiles and closing a model.** For a well-formed form and a legal profile the closed
  kernel is a sub-probability at every rate, `SafeAgents.EventGameForm.stepAt_isSubProb`
  (`SafeAgents/Core/Fin.lean:1696`). The kernel-level deviation lemma: if no member of a group owns
  a charged pre-event draw at x, replacing the group's policies does not change the denotation of
  the closed kernel at x; at a rate for a group,
  `SafeAgents.EventGameForm.stepAt_updateGroup` (`SafeAgents/Core/Fin.lean:1778`), for one mover
  `SafeAgents.EventGameForm.stepAt_update` (`SafeAgents/Core/Fin.lean:1811`) and, undiscounted,
  `SafeAgents.EventGameForm.step_update` (`SafeAgents/Core/Fin.lean:1828`). The path law: at every
  fuel n a charged history is terminal or has length n, for a profile on the menu,
  `SafeAgents.EventGameForm.pathLaw_sound` (`SafeAgents/Core/Fin.lean:1986`); and, for a
  well-formed form and a legal profile, a history is charged by `pathLawFrom` iff it is a complete
  history whose actions the profile charges, `SafeAgents.EventGameForm.charges_pathLawFrom_iff`
  (`SafeAgents/Core/Fin.lean:2107`); besides `SafeAgents.EventGameForm.pathLaw_isProb`
  (`SafeAgents/Core/Fin.lean:1877`).
- **1.4 The linear system** V = c + KV on a rank: existence and uniqueness,
  `SafeAgents.linSolve_eq` (`SafeAgents/Core/Linear.lean:261`) and
  `SafeAgents.linSolve_unique` (`SafeAgents/Core/Linear.lean:279`); monotonicity in c,
  `SafeAgents.linSolve_mono` (`SafeAgents/Core/Linear.lean:410`); non-negativity,
  `SafeAgents.linSolve_nonneg` (`SafeAgents/Core/Linear.lean:435`); monotonicity in the kernel,
  `SafeAgents.linSolve_mono_kernel` (`SafeAgents/Core/Linear.lean:463`).
- **1.5 Elimination**: `SafeAgents.elimination` (`SafeAgents/Core/Linear.lean:1375`);
  transitivity, `SafeAgents.elimKernel_trans` (`SafeAgents/Core/Linear.lean:1423`) and
  `SafeAgents.elimConst_trans` (`SafeAgents/Core/Linear.lean:1528`), with the commutation lemma
  `SafeAgents.elimKernel_restrictTo` (`SafeAgents/Core/Linear.lean:1479`); truncation as
  elimination, with continuation values on a closed set of states, `SafeAgents.truncation`
  (`SafeAgents/Core/Linear.lean:1688`).
- **1.6 Aggregation.** (a) Unresolvability (`SafeAgents.Unresolvable`
  (`SafeAgents/Core/Linear.lean:499`)) says that every row of K, pushed to cells, is spread over
  each cell by the cell's weights. Under it, and where the aggregated kernel obeys a rank law on
  cells, the weighted cell averages solve the aggregated system, the note's Lemma 14:
  `SafeAgents.aggregation` (`SafeAgents/Core/Linear.lean:583`). (b) If the kernel pushed forward
  to cells depends only on the cell (`map p (k x) = k' (p x)`) and c = c' ∘ p, the values agree
  pointwise with those of the coarse system: `SafeAgents.linSolve_lump`
  (`SafeAgents/Core/Linear.lean:379`). The one-sided bound: if a smaller non-negative kernel
  `kl ≤ k` that obeys the rank law is unresolvable, with a rank law for its aggregated kernel and
  non-negative weights, then for non-negative constants its aggregated system bounds the cell
  averages of the solution of k from below, `SafeAgents.aggregation_le`
  (`SafeAgents/Core/Linear.lean:622`). This is the step of the note's Proposition 20 that does not
  depend on the form of the kernel; the construction of `kl` from the discounted hitting function
  and the power ζ, and the one-event bounds of Proposition 18, are left for Stage 3 (task 3.2),
  where the plan needs them ("at least in the form Stage 3 needs"). The acyclic counterexample:
  `Examples/Lumping`, six states and five cells, count 7/4 at the start state and in its cell
  average, 15/8 in the aggregated system (`SafeAgents.LumpingExample.overstates`
  (`SafeAgents/Examples/Lumping.lean:149`)); the kernel is not unresolvable
  (`SafeAgents.LumpingExample.not_unresolvable` (`SafeAgents/Examples/Lumping.lean:157`)).
- **1.7 Transfer lemmas** along homomorphisms φ : K →+* L, in `Core/` and `Metrics/` (since task
  2.18 `Power/`) without the responsibility library: the denotation and every list operation (for
  example `SafeAgents.FinDist.toFinsupp_mapK`); the laws and well-formedness for strictly monotone
  φ, both ways, `SafeAgents.EventGameForm.wf_mapK_iff` (`SafeAgents/Core/Fin.lean:2950`) and
  `SafeAgents.Profile.isPolicy_mapK_iff` (`SafeAgents/Core/Fin.lean:3344`); the solver,
  `SafeAgents.linSolve_mapK_scalar` (`SafeAgents/Core/Linear.lean:1116`); elimination,
  `SafeAgents.elimKernel_mapK` (`SafeAgents/Core/Linear.lean:1762`); the event cut,
  `SafeAgents.cutSolve_mapK` (`SafeAgents/Core/Linear.lean:1060`); the path law,
  `SafeAgents.EventGameForm.pathLaw_mapK` (`SafeAgents/Core/Fin.lean:3077`), with reach masses and
  path weights, `SafeAgents.EventGameForm.prefixMass_mapK` (`SafeAgents/Core/Fin.lean:3119`) and
  `SafeAgents.EventGameForm.pathWeight_mapK` (`SafeAgents/Core/Fin.lean:3154`); linear values,
  `SafeAgents.EventGameForm.linValue_mapK` (`SafeAgents/Core/Fin.lean:3179`); staged values,
  `SafeAgents.EventGameForm.Staged.value_map` (`SafeAgents/Core/Fin.lean:3220`); the metrics,
  `SafeAgents.EventGameForm.gacMinOver_mapK` (`SafeAgents/Power/Metrics.lean:547`) and
  `SafeAgents.EventGameForm.gacMaxOver_mapK` (`SafeAgents/Power/Metrics.lean:577`) (monotone φ
  between linear orders), `SafeAgents.EventGameForm.seqCap_mapK`
  (`SafeAgents/Power/Metrics.lean:822`) and `SafeAgents.EventGameForm.capability_mapK`
  (`SafeAgents/Power/Metrics.lean:871`).
- **1.8 Exact examples over ℚ.** `Examples/Toy`: two players, chance and an ambiguity move; exact
  values by the table evaluator on the list of reachable states
  (`SafeAgents.Toy.game_reachable_closed` (`SafeAgents/Examples/Toy.lean:217`)), and their
  transfer to every ordered field (`SafeAgents.Toy.gac_s0_K` (`SafeAgents/Examples/Toy.lean:259`)).
  `Examples/Lumping` as under 1.6.
- **1.9 The recursion on the rank.** `rankFix` with its equation and uniqueness,
  `SafeAgents.rankFix_eq` (`SafeAgents/Core/Linear.lean:108`) and `SafeAgents.rankFix_unique`
  (`SafeAgents/Core/Linear.lean:127`). The staged form `Staged`: locality of the linear instance for
  a profile on the menu (`SafeAgents.EventGameForm.Staged.linear_local`
  (`SafeAgents/Core/Fin.lean:2723`)) and its agreement with the linear system for commutative
  scalars (`SafeAgents.EventGameForm.Staged.linear_value` (`SafeAgents/Core/Fin.lean:2896`));
  locality of the staged form with a choice over chosen movers' actions, for any binary operation
  such as minimum or maximum (`SafeAgents.EventGameForm.Staged.withChoice_local`
  (`SafeAgents/Core/Fin.lean:2393`)). The set-valued instance is task 2.8 (Stage 2); its sketch is
  `Trial/CoreSketch/Views.lean`.
- **1.10 Bounds for the event cut.** `SafeAgents.cutSolve` (`SafeAgents/Core/Linear.lean:672`),
  `cutSolve c k u n`, is the cut after n events with continuation values u. The exact error, over
  a ring, for every fixed point V: V − cut = K^(n+1)(V − u), for counts V − V_n = K^(n+1) V,
  `SafeAgents.cutSolve_error` (`SafeAgents/Core/Linear.lean:772`). For a non-negative kernel whose
  rows have mass at most q, 0 ≤ q, and values and continuation values in [lo, hi]:
  |V − cut| ≤ q^(n+1)(hi − lo), `SafeAgents.cutSolve_abs_error_range`
  (`SafeAgents/Core/Linear.lean:898`). For counts with a drift vector u ≥ c, u ≥ 0, Ku ≤ θu,
  0 ≤ θ < 1: every cut stays below u/(1 − θ) (`SafeAgents.cutSolve_le_of_drift`
  (`SafeAgents/Core/Linear.lean:971`)) and V_M − V_N ≤ θ^(N+1) u/(1 − θ) for M ≥ N
  (`SafeAgents.cutSolve_tail_le` (`SafeAgents/Core/Linear.lean:1009`)). The plan's form (c = 1,
  u ≥ 1) is the special case.
- **1.11 Bridges** (`Bridges/Mathlib`, outside `Core/`): a probability measure is a point of
  `Convexity.StdSimplex K α`, for any semiring with an order (`SafeAgents.Meas.toStdSimplex`
  (`SafeAgents/Bridges/Mathlib.lean:33`)); for real scalars a non-negative measure of mass at most
  one maps to a `PMF` on `Option α` (the added point is the absorbing state), and binds commute
  with the map (`SafeAgents.Meas.toPMFOption_bind` (`SafeAgents/Bridges/Mathlib.lean:279`)); the
  closed kernel at a rate of a well-formed form under a legal profile as a `PMF` kernel,
  `SafeAgents.EventGameForm.stepAtPMF` (`SafeAgents/Bridges/Mathlib.lean:320`). Count and
  occupation kernels have no image.
- **1.12 The list of states.** A frontier search lists the reachable states
  <!-- check_cites: off (the three lemmas below were removed by ruling 76) -->
  (`SafeAgents.mem_reachSorted` (`SafeAgents/Core/Eval.lean:318`)), sorted by decreasing rank
  (`SafeAgents.reachSorted_pairwise` (`SafeAgents/Core/Eval.lean:327`)) and closed under moves
  (`SafeAgents.reachSorted_closed` (`SafeAgents/Core/Eval.lean:322`)); duplicates are removed by
  <!-- check_cites: on -->
  construction, without a theorem. For a game form with the rank law,
  `SafeAgents.EventGameForm.closedB_reachableStates` (`SafeAgents/Core/Fin.lean:2648`): the list
  passes the table's check, so for a local staged instance the table's values at states reachable
  from the start equal the reference values
  (`SafeAgents.EventGameForm.Staged.table_eq_reachable` (`SafeAgents/Core/Fin.lean:2671`)).
  Measured once (evidence, not a theorem): a ladder of 2,000 states is listed in seconds.
  *14 December 2026, ruling 76: the frontier search and its sort are replaced by the listing by
  rank `SafeAgents.rankSearch` (`SafeAgents/Core/Eval.lean:727`), which the kernel evaluates;
  `mem_reachSorted` by `SafeAgents.mem_rankSearch` (`SafeAgents/Core/Eval.lean:1155`),
  `reachSorted_pairwise` and `reachSorted_closed` by `SafeAgents.rankSearch_closed`
  (`SafeAgents/Core/Eval.lean:1133`) (every successor of a listed state is listed later and of
  lower rank), and the duplicates are excluded by a theorem, `SafeAgents.rankSearch_nodup`
  (`SafeAgents/Core/Eval.lean:1103`). The two lemmas of the game form keep their
  statements, now for every key and every `d`.*

Findings 3 to 6 of the independent design check of Stage 0 (`DECISIONS.md`, Section 3a) are
resolved by the items above. Finding 7 (checkers for `PerfectRecall`, `TreeShaped`,
`InstantSubmoves`, `WaypointBeforeEnd`) is deferred until a model needs them.

## 3. What the user is asked to decide

A default to which the user does not object stands. Details are in `notes/questions.md`.

- **B3. Cyclic (stationary) examples.** Default (a): keep R11; reproduce such examples by an event
  cut with the bounds of task 1.10, which are now proved (`SafeAgents.cutSolve_error`,
  `SafeAgents.cutSolve_tail_le`); (b), a uniqueness certificate for fixed
  policies outside the core, stays optional.
- **B4. Which events enter a trajectory goal's event sequence.** Reformulated and left open (the
  user, 3 December 2026): every single-level model contains all of its level's players (decision
  14); no new parameter such as per-human waypoint flags; which events enter is to be derived from
  axioms on the count (task 3.8), for example recursive computability, which the user expects to
  force that every event enters. The freeze of decision 1 is postponed to Stage 3. The core is not
  affected: its waypoint flag is per move, and no count is defined yet.
- **B8. Contributions to Mathlib.** Default (b): offer the general, game-free lemmas (finite
  measures and kernels over ordered fields, the rank-based linear system, elimination,
  aggregation, the cut bounds) to Mathlib in one batch of module files after this checkpoint;
  nothing to GameTheory unless its maintainer asks (B7).
- **B6** was answered at Checkpoint 0 (per true state).

## 4. Claims audit (rule 34)

An independent reader compared every claim of Section 2 with the cited Lean statements (scope,
hypotheses, scalars, constants). All cited names and lines were correct. Corrected after the
audit: the hypotheses of `aggregation` (rank law on cells), `aggregation_le` (non-negativity, rank
laws) and `linSolve_lump` (the push-forward equation) were missing from the prose; the deviation
lemma's hypothesis is about charged pre-event draws and its conclusion an equality of
denotations; the path-law lemmas are about charged (non-zero weight, not positive) histories, with
soundness and the equivalence under different hypotheses; `withChoice_local` gives locality, not
agreement, for a choice; the scalar sentence of Section 1 named a field where an ordered semiring
suffices; the `PMF` bridge needs non-negativity. Citations were added where a claim had none.
`NAMES.md` called the path-law lemmas "completeness"; it now says "soundness and completeness".
`scripts/check_cites.py` passes on this note, `DECISIONS.md` and `NAMES.md`.

## 5. What froze, what was harder than expected

- Froze, subject to the answers above: the core interface of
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
