# Two-level models: specification of plan tasks 2.9 and 2.13 (draft, 12 December 2026)

Written before the trial files of the two tasks (plan rule 35). The frame is the plan's tasks 2.9
and 2.13 (Section 7.4, Stage 2), the tests of L1, L2, L3 and L7 with the results recorded so far,
the glossary (Section 4.6; "Players need not be individuals", "Elimination", "Aggregation",
"Exactness theorem", "Bracket", "Continuation value"), Sections 5.1, 5.4, 5.8 and 5.9, the rows
`Models/Macro` and `Models/Hierarchy` of Section 7.3, decision 14 and Stage 6 (tasks 6.1 to 6.6);
`DECISIONS.md`, L1 (its refutation test); rulings 11, 13 to 18, 23 to 25, 30 and 31
(`notes/what-belongs-where.md`); questions C14 and C21 to C24 (`notes/questions.md`);
`notes/model-design.md`, Sections 2.10, 7.2 and 9; `notes/model-families.md`, Sections 3 and 4.
This note is phase 1 of the step. It contains no Lean. Phase 2 writes the trial files after the
main session has reviewed this note.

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

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. A
reduction (elimination, lumping, aggregation, a coarse player) is exact under stated hypotheses or
gives brackets; this note states what holds and what fails, with the counterexample, and never
which reduction is preferred. Each reading of a condition is a statement of its own.

**Words.** Y and Z are the retained and the eliminated states; a *cell* is a fibre of the state map
p; a *stretch* is the run of fine moves from a retained state up to the first arrival at a retained
state. Numbers at blind spots are inputs of a metric's formula (ruling 16), never data of a model.

Contents: 1. What the step delivers. 2. Task 2.9. 3. Task 2.13. 4. Building blocks and locality.
5. Scalars. 6. Open points. 7. What is not in this step. 8. Findings for the note of Checkpoint 2.
9. Result (phase 2).

---

## 1. What the step delivers

Two trial files. Neither changes the core, `Models/Goals.lean`, `Power/Metrics.lean` or another
trial file.

- `SafeAgents/Levels/Hierarchy.lean` (task 2.9): general statements on elimination and lumping on
  the reference layer, their list copies, the eliminated model as an event game form, and the
  example `BldgExample` (102 fine states over ℚ). Imports `SafeAgents.Core.Fin` and
  `SafeAgents.Power.Inputs`.
- `Trial/Levels/Entity.lean` (task 2.13): the actor map, realisability in its readings, the
  members' additive quantity as an input at the blind spot, and the example `CoinExample`.
  Imports `SafeAgents.Levels.Hierarchy`, `SafeAgents.Steer.Strategic` (`maxD`, `fleetCount`,
  `prop7a_count`) and `Trial.Power.Data` (`InfoPolicy.ofProfile`).

General declarations are in the namespace `SafeAgents`, so that they can move to `Models/Macro`
unchanged; the examples are in `SafeAgents.BldgExample` and `SafeAgents.CoinExample`. The names
are proposals, fixed in phase 2 and entered in `NAMES.md` by the main session.

**When a test passes** (as in `notes/steerability.md`). A test passes if its statements can be
written and proved against the core as it is. It fails if a statement cannot be written, or cannot
be proved, without a change of the core; a failure is a finding for the note of Checkpoint 2, with
the change it would need. Phase 2 proves the structural statements (marked P below) and evaluates
the examples by the kernel; statements marked S may stay `sorry` (rule 37) and are attempted.
Two statements were compiled with proofs in a private scratch file during phase 1
(`elimKernel_union`, `elimKernel_lump`; marked P*).

### 1.1 Declarations of `SafeAgents/Levels/Hierarchy.lean`

K is a semiring where nothing else is needed (as in `Core/Linear.lean`), a linearly ordered field
for order statements and for the examples' laws.

| Proposed name | Type, in words | Mark |
|---|---|---|
| `elimKernel_union` | for a kernel with the rank law and decidable sets Z₁, Z₂: eliminating Z₁ and then Z₂ gives the kernel of eliminating Z₁ ∪ Z₂ at once (an equation between kernels) | P* |
| `elimKernel_comm` | eliminating Z₁ then Z₂ gives the kernel of eliminating Z₂ then Z₁ | P |
| `elimConst_union`, `elimConst_comm` | the same for the constants: the constant of the two-step elimination is that of Z₁ ∪ Z₂, in either order | P |
| `elimination_comm` | the solutions of the two two-step systems are the solution of the full system | P |
| `Saturated p Z Z'` | a proposition: x ∈ Z ↔ p x ∈ Z′ (the eliminated set is a union of cells) | def |
| `restrictTo_lump` | under exact lumping (`∀ x, Meas.map p (k x) = k' (p x)`) and `Saturated`: the image of the restricted kernel is the restricted coarse kernel | P |
| `elimKernel_lump` | **the commuting square**: under exact lumping and `Saturated`, `Meas.map p (elimKernel rank k Z x) = elimKernel rank' k' Z' (p x)` | P* |
| `elimConst_lump` | under the same hypotheses, for a constant `c' ∘ p`: the eliminated constant is the coarse eliminated constant composed with p | P |
| `elim_lump_value` | the solution of the eliminated coarse system at p x is the fine solution at x | P |
| `aggregation_ge` | the mirror of `aggregation_le`: a larger unresolvable kernel bounds the cell averages from above | P |
| `Unresolvable.elimKernel` | elimination keeps unresolvability, for cell weights that are probabilities on their cells (`Meas.map p (μ s) = Meas.pure s`) and a saturated eliminated set | S |
| `aggregation_elim` | under these hypotheses the cell averages of the fine solution solve the aggregated eliminated system (Lemma 14 after elimination) | S |
| `exitSet cellOf term x` | the set of states in the cell of x that are not terminal (`term : X → Bool`), decidable | def |
| `exitKernel rank k cellOf term x` | `elimKernel rank k (exitSet cellOf term x) x`: the law of the first arrival at a state of another cell or at a terminal state (the termination of an option) | def |
| `restrictToL k keep`, `restrictToL_toKern` | list copy of `restrictTo` (`FinDist.filter`) and its agreement (by `toFinsupp_filter`) | def, P |
| `elimConstTable`, `elimConstTable_eq` | the eliminated constant evaluated by `linTable` on `restrictToL`, and its agreement with `elimConst` after `linClosedB` | def, P |
| (reused) `elimKernelL`, `elimKernelL_toFinsupp` | the existing list copy of the first-arrival kernel (`Core/Eval.lean`), evaluated by the fuel recursion | exists |
| `elimClosedB`, `elimTable`, `elimTable_eq` | only if the fuel recursion is too slow on the example: a Boolean check that every listed entry of a listed state that is not kept, whatever its weight, is listed later with lower rank; the first-arrival kernel by `tableValue`; agreement with `elimKernelL` by `tableValue_eq` | def, P |
| `aggKernelL`, `aggKernelL_toKern` | list copy of `aggKernel` (bind of the cell weights with the image of the kernel) and its agreement (as `kAgg_toKern` of `Examples/Lumping.lean`) | def, P |
| `elimDur`, `elimDurL`, `elimDurL_toFinsupp` | the joint first-arrival law of the landing state and the sequence of waiting pieces along the stretch, for a form closed under a state policy: on the reference layer (values in `Meas K (X × List (WaitPiece K))`, by `rankFix`), its list copy, and their agreement through `rankFix_rel` | def, P |
| `condHold d x'` | for a joint law `d` of landing and pieces: the law of the pieces given the landing x′ (filter, image, division by the weight of x′; `WaitLaw.none` where that weight is 0); model-design Section 2.10 | def |
| `macroSig S who O Bc opts` | the signature of the macro form: the movers of S with their kinds, one event type owned by `who`, information states `Bc`, actions the options `O`, the menu `opts` at every label | def |
| `EventGameForm.macroForm G who opts refine cellOf term p μ infoC termC rankC` | **the eliminated model as an event game form** on coarse states `Xc`: at a coarse state that is not terminal (`termC`) one draw of the event type, with the coarse state as pre-event state; the landing law of the option o: the mixture by the cell weights `μ` of the images under p of the list `exitKernel` of the fine form closed under `refine o`; the waiting-time law of a coarse move: `condHold` of the mixed `elimDurL`; every coarse move a waypoint move; rank `rankC`; information `infoC` | def |
| `EventGameForm.Summarises Gf Gc p keep σf σc xs` | named property, the consistent case of ruling 15: at every listed retained fine state y, the image under p of the first-arrival kernel of `Gf.step σf` is `Gc.step σc` at p y (denotations) | def |
| `macroForm_wf` | the macro form is well formed if the fine form is, every refinement is legal at the draws, every terminal fine state is retained, the cell weights are probabilities, `opts` is non-empty without repetitions, `who` is a player, and `rankC` falls along the images of the charged first arrivals | S (attempted) |
| `macroForm_step` | the closed kernel of the macro form under a law over options is the mixture of the options' mixed and lumped first-arrival kernels (denotations) | P |
| `macroForm_summarises` | under exact lumping of each refinement's closed kernel, the macro form summarises the fine form for every option | P |
| `macroForm_weight` | for a weight that is the expectation of a multiplicative weight of pieces (`WaitLaw.weightOf`), the weighted closed kernel of the macro form is the mixed and lumped first-arrival kernel of the weighted fine kernel | S |
| `OptionsReadCells`, `EventGameForm.lumpForm` | the refinements and the form's data (pre-event and landing kernels, information, laws) read only the cell; the lumped fine form through a representative of each cell | def |
| `lumpForm_step`, `macro_lump_comm` | the closed kernel of the lumped form is the lumped closed kernel; the two paths (eliminate then lump; lump then eliminate) give the same landing laws of the macro form (from `elimKernel_lump`) | P / S |
| `macroInputs`, `linValueRepl_macro` | the inputs of the replacement candidate at the coarse steps, computed from the fine form (`StepInput.const` the eliminated constant, `StepInput.kern` the first-arrival kernel), and the statement that the coarse value with these inputs is the fine value at retained states (ruling 16; exactness through the inputs) | def, S |
| `BldgExample.*` | the example of Section 2.2 with its facts (below) | def, kernel |

### 1.2 Declarations of `Trial/Levels/Entity.lean`

| Proposed name | Type, in words | Mark |
|---|---|---|
| `ActorMap Sf Sc`, `ActorMap.members a E` | a map from the fine movers to the coarse movers; the members of a coarse mover E as a predicate on the fine movers | def |
| `RealisesOutcome` | `Summarises` for the entity's behaviour: the coarse closed kernel is the image of the fine first-arrival kernel at every listed retained state (reading (o)) | def |
| `RealisesOutcomeW δ` | the same for the kernels weighted by the weight `δ` of a metric (`stepAt (G.weight δ)`) (reading (o-w)) | def |
| `RealisesAction act` | with an action map `act : List Sf.A → Sc.A` on the members' actions of one event: at every listed retained state the law of `act` of the members' part of the event law (`eventLaw`) is the entity's law at the coarse label (reading (a)) | def |
| `RealisableProfile` | ∃ a profile of the members, legal for each member, which with the others' fixed behaviour realises the entity's state policy in reading (o): the members choose with their own information (reading (u)) | def |
| `RealisableJoint` | ∃ a joint policy of the members (`InfoPolicy`, legal on the group), lifted by `liftInfo`, which realises it: correlated believed behaviour, ruling 12 (reading (j)) | def |
| `NoOverstate cs fs`, `NoUnderstate cs fs` | for lists of coarse and fine behaviours: every coarse one is realised by a fine one; every fine one realises a coarse one | def |
| `realisableProfile_joint` | (u) implies (j) (through `InfoPolicy.ofProfile`) | P |
| `realises_value` | (o) at every retained state implies, for a linear metric that collects nothing and passes the factor 1 on moves that land inside a stretch, and whose contribution and factor on the other moves read the landing state through p: coarse value at p y = fine value at y for retained y (from `elimination` and `linSolve_lump`) | P |
| `value_le_of_noUnderstate`, `value_ge_of_noOverstate` | for these values: the fine maximum over the list `fs` is at most the coarse maximum over `cs` (the coarse value is a ceiling); the converse bound under `NoOverstate`; equality under both | P |
| `realisableJoint_of_pooled` | if the entity's information is a function of the tuple of its members' information states, each member's information records its own sub-move (ruling 43), and `act` is a bijection onto the coarse actions, every probability law of the entity is realised in reading (j) (conditional laws: a field) | S |
| `addWith singles groups q I x` | **candidate reader (ruling 30)**: Σ over the single players `singles x` of `q h x`, plus Σ over the group players `groups x` of `I.group E x`, plus `I.absent x`, for `I : PeopleInputs` (`SafeAgents/Power/Inputs.lean`): the general form of the sum in equation (3) at count level, and of the additive quantity of F | def |
| `PeopleInputs.fromFine members qf b` | the inputs computed from a finer model: `group E x` is the mean under a law `b x` on fine states of Σ over the members of E of the fine quantity `qf`; `absent` 0 | def |
| `addWith_exact` | for `b x` the point mass at a fine state y with p y = x, single players whose values agree with the fine ones, and the fine relevant list a permutation of the singles and the members: `addWith` at x is the fine sum at y | P |
| `addWith_mean` | for `b x` a probability on the cell of x and single values constant on the cell: `addWith` at x is the mean of the fine sums (count level) | P |
| `addWith_bracket` | with lower and upper inputs that bound the members' sum on the cell: the two values of `addWith` bound the fine sum at every state of the cell | P |
| `aggPower_bracket` | over ℝ, P = −log₂ of the positive sum: the bracket reversed (antitone) | P |
| `humanTerm ξ n`, `fleetTerm m n` | the instances: `n⁻¹ ^ ξ` for a count n = 2^(I_h) (the term 2^(−ξ I_h) of the powerlessness mass, ξ natural) and `n ^ m` for n = 2^(−S_r/ζ′) (the term 2^(−ξ′ S_r) of F, m = ξ′ζ′ natural) | def |
| `addWith_fleet` | with `fleetTerm` inputs `addWith` is `fleetCount m` of the fine robots' values (from `prop7a_count`) | P |
| `CoinExample.*` | the example of Section 3.1 with its facts | def, kernel |

---

## 2. Task 2.9: hierarchy

### 2.1 What is still a test of the core, and what belongs to Stage 6

Rulings 11 and 13 to 16 overtake items 1 to 3 of plan Section 5.9 (global levels, total state
maps, actor maps, commutation as a law of a hierarchy, priors per level); nothing of a family of
models is built before Stage 6 (ruling 14). The macro view (Section 5.8; row `Models/Macro` of
Section 7.3) is not overtaken. What the task still tests:

| Part of task 2.9 | After the rulings | Where |
|---|---|---|
| state map | a total map p on one fine model, as a reduction of that model; between models of partial scope it is partial (rulings 11, 13) | trial (reduction); Stage 6 (partial maps between models) |
| action refinement into options | an option is a state policy of the fine form, run until the first arrival at another cell or at a terminal state; the coarse action is its label | trial |
| composed maps commute | an equation between denotations of kernels: elimination in two orders, and elimination against lumping (the commuting square) | trial |
| the coarse model | the consistent special case of ruling 15, derived from the fine one (`macroForm`); `Summarises` is a named property, not a law | trial; the general pair of independent models, Stage 6 |
| numbers at the coarse steps | inputs of the metric (ruling 16): the eliminated constant and kernel per option and per weight, through the replacement candidate | trial (`macroInputs`); their general form, Stage 6 and Stage 3 |
| levels as a partially ordered set; links, entry laws (ruling 24), priors and their consistency, containment | not in the trial | Stage 6 (task 6.1) |

So the trial tests the core (L1, L7; L2 and L3 in passing) and the macro view, on one fine model
and its reductions. It builds no type of a hierarchy, a level or a link.

### 2.2 The example `BldgExample`

A building of three rooms in a row, each with two positions (sub-positions 0 and 1), one human (a
player) and chance. States, with the time t = number of rounds left in the state (ruling 48):

- `at t r s` (t ≤ 4, r < 3, s < 2): 30 round states;
- `mid t r s a` (1 ≤ t ≤ 4, a ∈ {left, right, stay}): 72 states after the human's sub-move.

A round: the human chooses a (a sub-move, no waypoint, waiting law `none`), landing in
`mid t r s a`; chance then moves (a waypoint move): with probability 3/4 the move succeeds (room
r ± 1, or r for `stay` and at the walls), else the room stays; the landing sub-position is 0 or 1
with probability 1/2 each. The waiting law of chance's move is `fixed 1` from sub-position 0 and
`fixed 2` from sub-position 1, so that a coarse move has a genuine mixture of waits. Rank 2t at
round states and 2t − 1 at intermediate states. The human's information is (t, r): it does not see
s. 102 states, listed in decreasing rank with an `Enum` instance (for `wfB`).

- *Cells* (the lumping p): `at t r s ↦ (t, r)`, `mid t r s a ↦ (t, r, a)`; uniform cell weights.
- *Options* (`opts`): `left`, `right`, `stay`, and `right0`, which lists `right` with weight 1
  and `stay` with weight 0, so that zero-weight entries arise (L7); `refine o` chooses o at every
  round (it reads (t, r) only, so `OptionsReadCells` holds). An option ends at the first arrival
  in another room or at t = 0 (`exitKernel` with `cellOf` the room).
- *The coarse form* `coarse`: `macroForm` on the 15 coarse states (t, r), with `termC` (t = 0) and
  `rankC` t.
- *The variant* `formObs`: the human also sees s and has a fourth action `walk` (switch s); a move
  through the door succeeds with probability 1 from the door side and 1/2 from the far side, and
  enters the next room at the side next to the door. Neither exact lumping nor unresolvability
  holds there.

Facts, evaluated by the kernel (phase 2): `form_wf`, `formObs_wf`, `coarse_wf` (`wfB`); the
lumping of each option's closed kernel is exact on the listed states (`equivB`); the two orders of
elimination (intermediate states and the room, in either order; also the odd times as a third set)
agree on the listed states; the probability of reaching room 2 from `at 4 0 s` under `right` is
243/256 for both s (computed by hand) and equals the coarse value at (4, 0); with the standard
weight `WaitLaw.discount ω χ` and a rational factor function χ (χ(1) = 1/2, χ(2) = 1/4) the
round-level kernel (after the intermediate states are eliminated) is unresolvable but not
exactly lumpable, so the cell averages agree with the coarse value while the pointwise values at
s = 0 and s = 1 differ (before that elimination it is not unresolvable: from `at t r s` the
landing in the cell (t, r, a) is at s only); in
`formObs` the aggregated coarse value differs from the cell average (an overstatement or an
understatement, whichever the numbers give, as in `Examples/Lumping.lean`); the number of
zero-weight entries in the landing lists of `coarse` (L7).

### 2.3 Lumping, elimination in two orders, and the commuting statement

- **Two orders of elimination.** `elimKernel_trans` (core) covers Z₁ ⊆ Z₂. For any two sets,
  `elimKernel_union` gives the kernel of Z₁ ∪ Z₂ (the first elimination never charges Z₁, so
  eliminating Z₂ ∪ Z₁ after it changes nothing; then `elimKernel_trans`), and `elimKernel_comm`
  follows; `elimConst_union`, `elimConst_comm` and `elimination_comm` likewise.
- **Lumping.** Exact lumping is the hypothesis of `linSolve_lump`; under unresolvability with
  cell weights, `aggregation` (Lemma 14 of the trajectory-power note) makes the cell averages
  exact, and `aggregation_le` with `aggregation_ge` give one-sided bounds.
- **The commuting square.** Path A eliminates on the fine states, then lumps; path B lumps, then
  eliminates on the coarse states. Under exact lumping and a saturated eliminated set the paths
  agree: `elimKernel_lump` for kernels, `elimConst_lump` for constants, `elim_lump_value` for
  values. The state maps commute as partial maps (both send a retained y to p y and are undefined
  on Z) exactly because Z is saturated. With weights in place of exact lumping, the square holds
  for cell averages under unresolvability (`Unresolvable.elimKernel`, `aggregation_elim`, S).
- **At the level of forms.** Path A is `macroForm` of the fine form; path B is `macroForm` of
  `lumpForm` with the identity cells. `macro_lump_comm` reduces to `lumpForm_step` and
  `elimKernel_lump`. Action refinements commute because the refinements read only cells
  (`OptionsReadCells`): the option on the lumped form is the image of the option on the fine one.

### 2.4 The eliminated model as an event game form

`macroForm` is the macro view written as an event game form, with one decision per coarse step
(the deciding player chooses an option; ruling 18: what the coarse model does not resolve is in its
chance laws and durations).

- *Landing law*: the mixed, lumped first-arrival law of the refinement; `macroForm_step`.
- *Waiting-time law*: the mixture over the fine paths of the stretch of the `seq` of their waits,
  with the conditional probabilities given the landing state as weights (model-design Section 2.10,
  working default); `elimDurL` and `condHold`. It is exact for the weights of metrics that are
  expectations of multiplicative weights of pieces, at every rate (`macroForm_weight`), because
  the law is attached to the whole move.
- *Waypoint flag*: every coarse move is a waypoint move (each coarse step ends a coarse event;
  record of Section 5.9, item 3). Metrics that read waypoints inside a stretch (a hit of a goal at
  an eliminated waypoint, counts) are then not determined by the macro form (Proposition 21 of the
  trajectory-power note, task 2.12 (a)); they are exact only through the inputs (`macroInputs`).
- *General type of laws* (ruling 48): the form is generic in its type D of laws, which the core asks
  only for `WaitWF` and `NoWait`. The summary of a stretch needs mixtures and concatenation on D,
  which only the finite family `WaitLaw K` has; `macroForm` is defined for that family (Section 8).

### 2.5 Exactness and brackets for values

| Situation | What holds | Statement |
|---|---|---|
| exact lumping of the closed kernel, saturated Z, a constant through p (the eliminated constant collects what lies inside the stretches) | coarse system's value at p x = fine value at x | `elim_lump_value` |
| the same, for the macro form's own linear metric that reads only the arrivals at retained states, through p | coarse value at p y = fine value at y, y retained | `realises_value`; the example's 243/256 |
| a metric with contributions or kills inside the stretches | exact through the inputs of the replacement candidate, not through the macro form | `linValueRepl_macro` (S) |
| unresolvable after elimination, not strongly lumpable (the discounted example) | cell averages exact; pointwise values differ | `aggregation`, `aggregation_elim`; example |
| neither (`formObs`) | the aggregated value can differ from the cell average in either direction; one-sided bounds from smaller or larger unresolvable kernels | `aggregation_le`, `aggregation_ge`; example |
| minimum and maximum metrics, optimised policies | not in this step (Section 7) | — |

### 2.6 The test of L1: what is measured, and what favours which alternative

L1 is refuted if the hierarchy trial needs, for more than two recursively defined kernels, a second
list copy whose agreement lemma is longer than about ten lines or needs a law (`DECISIONS.md`,
L1). Core-design question 1 is decided again after this task.

**The recursively defined kernels of the trial and their list copies.**

| Kernel (reference) | Recursion | List copy | Agreement | Expected |
|---|---|---|---|---|
| `elimKernel` (and `exitKernel`) | `rankFix` of `elimStep` | `elimKernelL` (exists) | `elimKernelL_toFinsupp`, 8 proof lines, no law | reused, nothing new |
| `elimConst` | `linSolve` on `restrictTo` | `elimConstTable` with `restrictToL` | `linTable_eq` and `toFinsupp_filter` | short, no law |
| `elimDur` | `rankFix`, values in measures on pairs | `elimDurL` | through `rankFix_rel`, as for `elimKernelL` | about ten lines, no law |
| `elimKernel` by the table | the same recursion, another evaluator | `elimTable` (only if needed) | `tableValue_eq` with `elimClosedB` | about 15 lines; a check on all listed entries, not a law |
| `aggKernel` | none | `aggKernelL` | 3 lines | short |

What phase 2 records, per list copy: the number of proof lines of its agreement lemma, every
hypothesis it needs, and whether the hypothesis is a clause of `WF` or a law of a policy (a *law*)
or a Boolean check on listed data such as `linClosedB` (a *check*). It also records the kernel time
of the evaluations on the 102 states and whether the fuel recursion finishes.

**What favours which alternative.**

- Every agreement lemma at most about ten lines and free of laws: the default (two layers) stands.
- More than two recursively defined kernels whose list copies need longer agreement lemmas or a
  law: the computable quotient of lists (rejected alternative of L1).
- The fuel recursion too slow, so that a table copy is needed: this does not discriminate, since
  the quotient does not evaluate faster; it counts only through the length and the hypotheses of
  the table copy's agreement lemma. The table needs a check on *all* listed entries, because
  `bind` keeps zero-weight entries while an expectation ignores them (`linClosedB` checks charged
  entries only). Whether such a check counts as "a law" in the test is reading H1 (Section 6.2).

### 2.7 The test of L7 (the brief's "L3"), and L2, L3

The brief attributes to L3 the test "the eliminated model of the hierarchy trial as an event game
form: does well-formedness fail for a model whose denotation is lawful, because of cancelling or
zero-weight entries?". In the plan this is the test of L7 (L3's test is about one action type with
three or more agents). Both are answered.

- **L7.** Measured by `macroForm_wf` (general) and `coarse_wf` (kernel), with the count of
  zero-weight entries. Expected: no failure. Every clause of `WF` reads charged draws or masses,
  which zero-weight entries do not change, and in a well-formed fine form with legal refinements
  and non-negative cell weights every weight is non-negative, so nothing cancels. The one
  substantive hypothesis is that terminal fine states are retained; without it a stretch can end
  inside Z and the coarse landing law loses mass, which the denotation shows as well (not a
  failure of the list layer). The rank law of the macro form is proved on the list (a charged
  entry of a `bind` has charged factors), which needs no law; the route through the denotation
  would need non-negativity (`mem_support_toFinsupp_iff`). Phase 2 records which route it takes.
- **L2.** States are an inductive type with decidable equality and a listed enumeration; 102
  states do not reach L2's test (thousands of states), which belongs to task 2.17.
- **L3.** The macro form has its own action type (the options). Task 2.13 has four movers with one
  action type (sides, messages, chance's single action); phase 2 counts the statements that need
  case splits or injections on it.

---

## 3. Task 2.13: an entity as a player

### 3.1 The forms

One coarse player E stands for two fine players m₁ and m₂ (plan Section 5.1). The example
`CoinExample`:

- *Fine form* `fine msg` (`msg : Bool`): chance draws a coin (heads or tails, 1/2 each; an event
  of its own, `fixed 1`); m₁ sees the coin, m₂ does not. Then one event of sub-moves: if `msg`, m₁
  first sends a message (heads, tails or silent), which m₂ sees; m₁ chooses a side, then m₂ chooses
  a side, hidden from m₁'s choice (design principle 1; each member's information records its own
  sub-move, ruling 43). The last sub-move is the waypoint move (`fixed 1`), the others take no
  time. About 25 states.
- *Coarse form* `coarse`: chance draws the coin; E sees it and chooses a pair of sides in one move.
  11 states.
- *Maps*: the actor map sends m₁ and m₂ to E and chance to chance; p sends the start, the coin
  states and the final states to their coarse counterparts; the retained fine states are those
  three kinds, so a stretch is the event of the members' sub-moves.
- *The goal* "both on the coin's side": its probability is a linear value (`linValue` with the hit
  indicator), not the candidate `gac` of `Power/Metrics.lean` (moved there from `Metrics/Goals.lean`
  by task 2.18).

The same forms are read in two ways by the modeller's record (`HumanModel`): as a household of two
humans, believed players and relevant; and as a fleet of two robots, the modeller's own movers.

### 3.2 Realisability: the predicate and its readings

Plan Section 5.1: "The entity's behaviour at the coarse level should be realisable by its members
at the finer level, with their own information and the message actions available to them.
Otherwise the coarse model can overstate what the entity can do, and only one-sided bounds hold."
Each reading is a predicate of its own (Section 1.2).

- *What is matched*: (o) the law of the next retained state, through p (`RealisesOutcome`, which
  is `Summarises` of task 2.9); (o-w) the same for the weighted kernels of a metric
  (`RealisesOutcomeW`); (a) the law of the coarse action, through an action map on the members'
  actions of the event (`RealisesAction`). (a) gives (o) where the landings correspond; neither
  implies the other in general.
- *How the members choose*: (u) a profile, each member reading its own information state (the
  plan's wording; the message actions are those of the given fine form); (j) a joint policy of the
  members reading the tuple of their information states (correlated believed behaviour, ruling
  12). (u) implies (j) (`realisableProfile_joint`).
- *Over which behaviours*: for one coarse behaviour (`RealisableProfile`, `RealisableJoint`), or
  for lists (`NoOverstate`: every coarse behaviour is realised; `NoUnderstate`: every fine behaviour
  realises a coarse one).
- *Where*: at the listed retained states, reachable from the start (as the table checks).

On the example (kernel, phase 2): the coarse maximum of the goal's probability is 1 (E reads the
coin); over the pure member profiles of `fine false` it is 1/2 (m₂ guesses); over those of
`fine true` it is 1 (m₁ tells m₂); a joint policy of the members that reads the tuple reaches 1
on `fine false`, since the tuple contains m₁'s view of the coin. So the coin-matching behaviour of
E is realisable in reading (j) and not in reading (u) without messages
(`match_realisableJoint`; `match_not_realisableProfile`, S for all profiles, kernel for the pure
ones), and `NoUnderstate` holds on the listed behaviours. For the fleet, own movers follow a
profile, so reading (u) is the relevant one there; for a believed household ruling 12 admits (j).

### 3.3 Statements that tie the coarse value to the fine value

| Statement | Hypotheses | Kind |
|---|---|---|
| `realises_value` | reading (o) at every retained state; a linear metric that reads only the arrivals at retained states, through p | exact |
| `value_le_of_noUnderstate` | `NoUnderstate` on the lists | the coarse maximum is a ceiling |
| `value_ge_of_noOverstate` | `NoOverstate` on the lists | the coarse maximum is a guarantee; with both, equal |
| `realisableJoint_of_pooled` | the entity's information a function of the members' tuple; ruling 43; `act` a bijection | every coarse law is realised in reading (j) (S) |
| example | `fine false`, reading (u) | ceiling strict: 1 against 1/2 |

### 3.4 The members' additive quantity at the blind spot (ruling 16)

A player that stands for several people is a blind spot of the coarse model. The metrics aggregate
individuals' additive quantities (plan Sections 5.1 and 5.4), never a pooled capability. The
numbers are inputs of the metric's formula, computed from a finer model of the same modeller or
estimated, possibly as a bracket, and held next to the metric (ruling 16): `PeopleInputs` (exists,
no reader so far) is an argument of the reader `addWith`, and no model type gets a field.

- **Humans.** The term of the powerlessness mass Σ_{h∈G} 2^(−ξ I_h) at count level is
  `humanTerm ξ n` with n = 2^(I_h) = Σ_g C^ζ for natural ζ and ξ; the count n is an argument (the
  metrics are instantiated in Stage 3). P = −log₂ of the sum, over ℝ only.
- **Fleet** (question C14, default): the additive quantity of F, Σ_r 2^(−ξ′ S_r) =
  `fleetCount m` of the values 2^(−S_r/ζ′) with m = ξ′ζ′ natural (`fleetTerm`); F⁰ has the terms
  `c ^ m − 1` (`fleet0Count`). The per-robot S_r are inputs.
- **Exact or brackets.** Exact at a fine state, for the point input and consistent single players
  (`addWith_exact`; for the fleet `addWith_fleet`, which is `prop7a_count`, the representative
  merge); exact for the mean over a law on the cell at count level (`addWith_mean`), not after the
  logarithm; brackets from lower and upper inputs (`addWith_bracket`), reversed over ℝ
  (`aggPower_bracket`).
- **The pooled fleet** (the union merge, one robot with its members' cells): exact for F⁰ at
  m = 1 (`prop7c_real`, `prop9a_setting`) and only bounded for F (`prop9a_count`); these are
  statements of task 2.2, left there for task 4.5, and are cited, not repeated.

---

## 4. Building blocks and locality

| Object | Built from | Recursion, locality | What would be a finding |
|---|---|---|---|
| `elimKernel_union`, `_comm`, `elimKernel_lump`, `restrictTo_lump` | `elimKernel_eq`, `elimKernel_support`, `elimKernel_trans`, `Meas.map_eq_bind`, `bind_assoc` | induction on the rank; no new recursion | none expected (P*) |
| `elimConst_*`, `elim_lump_value`, `elimination_comm` | `elimination`, `elimConst_trans`, `linSolve_lump`, `linSolve_unique` | `linSolve`, local under `RankDecreasing` | none expected |
| `exitKernel` | `elimKernel` with a set that depends on the source | the set is fixed for each source, so `elimKernel` applies as it is | none |
| `aggregation_ge`, `Unresolvable.elimKernel`, `aggregation_elim` | `aggregation`, `linSolve_mono_kernel` | none new | a hypothesis beyond normalised cell weights and saturation |
| `elimDur`, `elimDurL` | `rankFix`, `Meas.bind`, `FinDist.bind`, the moves' laws `hold` | local: `elimStep`'s reading pattern (successors of lower rank) | an agreement lemma that needs a law (L1) |
| `elimTable` | `tableValue`, `tableValue_eq` | `ReadsBelow` from `elimClosedB` | see Section 2.6 |
| `macroForm` | `EventGameForm`, `closeWith`/`lift`, `step`, `elimKernelL`, `condHold`, `FinDist.bind`, `map` | no recursion of its own | a clause of `WF` that fails on the list with a lawful denotation (L7) |
| `macroForm_weight` | `stepAt`, `weight`, `WaitLaw.weightOf`, `WaitLaw.seq` | none | a weight of a metric that is not linear in the law breaks it: a result, not a failure |
| `Summarises`, `RealisesOutcome` | `elimKernel`, `Meas.map`, `step`, `toKern` | none | none |
| `RealisableProfile`, `RealisableJoint` | `Profile.updateGroup`, `lift`, `liftInfo`, `InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` | none | none |
| `RealisesAction` | `eventLaw` (`SafeAgents/Models/Humans.lean`) | its fuel recursion on moves | none |
| `addWith`, `fromFine` | `PeopleInputs`, `List.sum`, `FinDist.expect` | none | none |
| `humanTerm`, `fleetTerm`, `addWith_fleet` | field operations; `fleetCount`, `prop7a_count` | none | none |

---

## 5. Scalars

- **Over a semiring** (no subtraction, no order): elimination in two orders, the commuting square,
  the constants, `exitKernel`, `elimDur`, the list copies and their agreement lemmas,
  `Summarises`, `RealisesOutcome`, `addWith` and `addWith_exact` (values in an additive monoid).
- **Over the generic ordered field K**: everything with laws, order or division — `aggregation_ge`,
  `aggregation_elim`, `condHold`, `macroForm` and `macroForm_wf`, `macroForm_weight`, the
  realisability readings with legality, the bounds of Section 3.3, `realisableJoint_of_pooled`,
  `addWith_mean`, `addWith_bracket`, `humanTerm`, `fleetTerm`.
- **Over ℝ**: P = −log₂ of the sum and `aggPower_bracket`; the log forms F and F⁰ are those of
  `SafeAgents/Steer/Strategic.lean`.
- **Over ℚ**: the two examples, evaluated by the kernel. Transfer lemmas from ℚ to K are not in this
  step; the general statements are made over K, so none is needed for them.

---

## 6. Open points

### 6.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Which two orders of elimination | Z₁ then Z₂ ⊇ Z₁ against Z₂ at once (`elimKernel_trans`); the trial adds any two sets in either order (`elimKernel_union`) | `DECISIONS.md`, L1 |
| What "the composed maps commute" means | the commuting square of elimination and lumping, as an equation between denotations; no theorem between lists | plan Section 5.9, item 3 (record); L1 |
| Termination of an option | the first arrival at another cell or at a terminal state | glossary "Option" |
| Waiting-time law of a coarse move | the mixture over paths of the `seq` of their waits, with conditional weights | `notes/model-design.md`, Section 2.10 |
| Waypoint flag of a coarse move | every coarse move ends a coarse event | plan Section 5.9, item 3 (record) |
| Exactness | per metric, through the inputs at the blind spots | rulings 16, 30; plan Sections 5.4, 5.9 |
| Behaviour not resolved by the coarse model | folded into its chance laws and durations; ambiguity not used | ruling 18 |
| Cell weights | an argument; uniform in the example | plan Section 5.4; ruling 25 |
| Realisability | the plan's wording (own information, the given message actions) as reading (u), with (j), (o), (o-w), (a) as statements of their own (reading H2, Section 6.2) | plan Section 5.1; ruling 12 |
| The measurement of L1 | reading H1 (Section 6.2); phase 2 also reports the verdict under the other options | `DECISIONS.md`, L1, L7 |
| Behaviour sets for optima | finite lists, maximum as `maxD` | `notes/steerability.md`, Section 6.3, choice 3 |
| Additive quantity for humans | the powerlessness mass, count level, natural ξ and ζ | plan Sections 5.1, 5.4, 3.3; decision 7 |
| Fleet aggregate | F the default, F⁰ a named variant; the representative merge the grouping, the union and coalition merges second constructions | question C14 |
| Who is summed | an argument (singles and group players as functions of the state) | rulings 12, 28 |
| Where computed inputs come from | a law on the fine states of the cell (point mass, or the modeller's belief, ruling 23); estimated inputs as brackets | rulings 16, 23 |

### 6.2 Questions without a working default (rule 36)

None. Two defaults above are readings of this note rather than wording of the plan; the main
session may put them to the user. Neither blocks the step: phase 2 records the raw measurements
and the statements under both options.

- **H1. "A law" and "a recursively defined kernel" in the refutation test of L1.** Reading: a law
  is one of the laws that L1 and L7 name (non-negativity, `IsProb`, `IsSubProb`, the rank law, a
  clause of `WF`, the laws of a policy); a Boolean check on listed data, such as `linClosedB` or
  `elimClosedB`, is not. Kernels are counted, not copies: a kernel counts against L1 if one of
  its list copies (the fuel copy or a table copy) has an agreement lemma longer than about ten
  lines or one that needs a law. Source: `DECISIONS.md`, L1 and L7. The other options: a check
  counts as a law; a table copy counts as a kernel of its own.
- **H2. Realisability for a believed group.** Reading (u), the plan's wording ("with their own
  information and the message actions available to them", Section 5.1), is the default. Ruling 12
  admits for believed players a correlated joint policy that reads the tuple of the members'
  information states and so pools their information; under it a coarse player whose information
  is pooled from its members' never overstates (reading (j), `realisableJoint_of_pooled`). The
  other options: (j) for believed players and (u) for own movers; both as named properties
  without a default. Only the wording of plan Section 5.1 depends on the answer.
  *Answered (13 December 2026; ruling 68):* (u) only in the analyst's finest model; (j) also in a
  coarse model and in a robot's finest model, which need not resolve the members' communication.

### 6.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The folder `Trial/Levels/`, general declarations in `SafeAgents`, examples in
   `SafeAgents.BldgExample` and `SafeAgents.CoinExample`.
2. The coarse form on a coarse state type with a representative-free mixture by cell weights; the
   lumped form through a representative of each cell (only for path B).
3. One event type in `macroSig`; the information of all movers given by one function `infoC`.
4. `condHold` returns `WaitLaw.none` at a landing of weight 0.
5. `exitKernel` through a set that depends on the source, not a flag in the state.
6. The probability of reaching a goal as `linValue` with the hit indicator, not `gac`.
7. `RealisesOutcome` as `Summarises`, at listed retained states; undiscounted unless the weighted
   reading is named.
8. Optima over finite lists of behaviours; pure member profiles for the kernel-evaluated maximum.
9. `addWith` with values in an additive monoid; `absent` set to 0 by `fromFine`.
10. Entity.lean imports `SafeAgents/Steer/Strategic.lean` for `maxD`, `fleetCount` and
    `prop7a_count` rather than copying them.

---

## 7. What is not in this step

- Families of models of partial scope, links, partial maps between models, entry laws, priors per
  level, consistency and containment of two independently given models, the refinement axiom
  (Stage 6, task 6.1; rulings 11, 13 to 16, 24); nested models with ambiguity (requirement R7).
- Error bounds of discretisations (task 6.3); brackets for responsibility on macro models and the
  comparison of an entity's responsibility with its members' (tasks 6.4, 6.6); minimum and maximum
  metrics and policy-optimised summaries on macro models (question C21).
- The counterexample "options do not determine counts" (task 2.12 (a)); the metrics' formulas and
  their proofs (Stage 3); the characterisation of F (task 4.5).
- Any change of the core, of `Models/Goals.lean` and `Power/Metrics.lean` or of other trial files;
  the entries in `Trial/README.md`, `NAMES.md` and the audit, which the main session makes.

**Size of phase 2 (estimate).** `Hierarchy.lean`: about 60 declarations and 1,000 to 1,300 lines,
of which about 350 for the example (data generated by functions, not listed by hand) and its
kernel evaluations. `Entity.lean`: about 45 declarations and 600 to 800 lines. Two to three
working runs of an agent; the risk is the kernel time of the evaluations on 102 states (fuel
recursion of the first-arrival kernel, `wfB` of the fine form).

---

## 8. Findings for the note of Checkpoint 2

1. The brief's "L3" test is L7's test in the plan; L3's own test is touched only by task 2.13.
2. Elimination in two orders for any two sets, and the commuting square of elimination and exact
   lumping, need no core change: `elimKernel_union` and `elimKernel_lump` compiled with short
   proofs in a private scratch file in phase 1. The square needs the eliminated set to be a union
   of cells; otherwise the composed state maps do not even agree as partial maps.
3. The eliminated model as an event game form needs mixtures and concatenation of laws of waiting
   times with conditional weights; the general type of laws of ruling 48 provides neither, so the
   elimination of a form is defined only for the finite family `WaitLaw K` (or a type of laws with
   that structure).
4. A table copy of a recursively defined kernel needs a check on all listed entries, zero weights
   included, unlike the table of a linear system (reading H1).
5. An option that ends "when the coarse state changes" is not a fixed set of states once the time
   is in the state (ruling 48), since every round changes the coarse state (t, r); it is the
   first arrival outside the source's cell with the time ignored, which `elimKernel` expresses at
   each source.
6. Under rulings 12 and 43 a believed joint policy of the members can pool their information, so
   the plan's reading of realisability ("their own information") and the believed-behaviour
   reading differ; the coin example separates them (1 against 1/2; reading H2).

---

## 9. Result (phase 2, 13 December 2026)

Both trial files compile with the options of the build (`scripts/check.sh`). They change nothing in
the core or in the other trial files. `Hierarchy.lean` has `sorry` (allowed in `Trial/`), so the
axiom audit does not cover it; `Entity.lean` has none. `Entity.lean` imports
`SafeAgents.Levels.Hierarchy`; the olean it was checked against was written from the full file with
`lean -o`, not by `lake build`.

| File | Lines | Declarations | Check | `sorry` |
|---|---|---|---|---|
| `SafeAgents/Levels/Hierarchy.lean` | 1,662 | 67 general; `BldgExample`, `LiveExample` | about 140 s, nearly all kernel evaluations | `macroForm_weight`, `macroForm_wf` (both proved since, Section 9.2) |
| `Trial/Levels/Entity.lean` | 1,077 | 41 general; `CoinExample` | about 10 s | none |

### 9.1 What is proved

`Hierarchy.lean`, general part (over a semiring where the statement needs nothing else):

- two orders: `elimKernel_union`, `elimKernel_comm`, `elimConst_union`, `elimConst_comm`,
  `elimination_comm`;
- the square: `restrictTo_lump`, `elimKernel_lump`, `elimConst_lump`, `elim_lump_value`;
- aggregation: `aggregation_ge`, `Unresolvable.elimKernel`, hence `aggregation_elim`;
- list copies: `restrictToL_toKern`, `elimConstTable_eq`, `exitKernelL_toFinsupp`,
  `aggKernelL_toKern`, `elimDurL_toFinsupp`;
- laws of waits: the class `WaitSummary` (operations `cat` and `mix` as data), its instance for
  `WaitLaw K`, and for a multiplicative weight `WaitLaw.weightOf_cat`,
  `WaitLaw.weightOf_summaryMix`, `WaitLaw.weightOf_noWait`;
- the macro form: `macroForm_step`, `macroForm_summarises`; for the check of L7 by evaluation
  `EventGameForm.wf_of_wfNoHoldB` and `macroForm_hold_wf`;
- the two paths at the level of forms: `lumpForm_step`, `macro_lump_comm` (landing laws);
- exactness through the inputs: `linValueRepl_macro`.

`BldgExample` (by the kernel, or from the general part where named): `form_wf`, `formObs_wf`,
`coarse_wf`; `zeroEntries_eq` (280 of the 376 listed landing entries of `right0` have weight 0,
none of the other options'); `lump_exact` (every option's closed kernel lumps exactly), `square`
(from `elimKernel_lump`), `square_evalB`; `two_orders` (from `elimKernel_comm`),
`two_orders_eval` and `two_orders_eval_right0` (intermediate states against room 0 and against
the odd times, in either order and against the union, at the 18 round states, all four options);
`reach_fine` and `reach_coarse` (9/16 at (2, 0), from both positions); `coarse_summarises` (every
option, at the round states that are not terminal); `kwRound_unresolvable`,
`kw_not_unresolvable`, `kwRound_not_lumpable`, `disc_fine` (27/256 and 27/512), `disc_agg` and
`disc_agg_table` (81/1024, their mean); for `formObs`: `kObs_not_unresolvable`,
`kObs_not_lumpable`, `obs_fine` (1/4 and 1/2), `obs_agg` (9/16), `obs_overstates` (3/8 < 9/16).
`LiveExample`: `hyps`, `not_wf` (Section 9.6, finding 1).

`Entity.lean`, general part: the readings (`RealisesOutcome`, `RealisesOutcomeW`,
`RealisesAction`, `RealisableProfile`, `RealisableJoint`, `NoOverstate`, `NoUnderstate`);
`realisableProfile_joint`; `realisableJoint_of_pooled` (in the form of Section 9.3);
`summary_value`, `realises_value`, `value_le_of_noUnderstate`, `value_ge_of_noOverstate`;
`addWith`, `PeopleInputs.fromFine`, `addWith_exact`, `addWith_mean`, `addWith_bracket`,
`aggPower_bracket`, `humanTerm`, `fleetTerm`, `addWith_fleet`; the checkers `realisesB` (with
`realisesB_iff`) and `InfoPolicy.isPolicyOnB`.

`CoinExample` (29 fine states, 11 coarse; by the kernel): `fine_wf`, `coarse_wf`; `coarse_max`
(1), `noMsg_max` (1/2, the 8 pure profiles), `tell_max` (1, 16 profiles in which the first member
tells the coin), `noMsg_lt_coarse`; `match_realisableJoint` (reading (j) without the message),
`match_not_realised_pure` (reading (u) fails for the 8 pure profiles),
`match_realisableProfile_tell` (reading (u) with the message); `noMsg_noUnderstate`,
`noMsg_not_noOverstate`, `tell_noOverstate`, `tell_noUnderstate`. Not by the kernel:
`firstArrival_coin` (the first-arrival law from a coin state under any profile, tested with a
function of the coarse final states, is the iterated mixture of the two members' laws) and from
it `match_not_realisableProfile` (reading (u) without the message fails for every profile, pure
or mixed); `#print axioms` shows `propext`, `Classical.choice` and `Quot.sound` for both.

### 9.2 What is left (`sorry`)

*25 December 2026: nothing is left. Both statements are proved, unchanged and under their names:
`macroForm_weight` in `Trial/Levels/HierarchyWeight.lean`, along the plan of the first item (its
hypothesis `hnone`, the weight 1 at no wait, is not used), and `macroForm_wf` in
`Trial/Levels/HierarchyWF.lean`. Beyond this step, exactness through the inputs is proved for every
policy over the options, not only for one option, at every retained state at which the inputs,
means over its cell, are the fine data (`InputsAgree`; `linValueRepl_macro_options`,
`SafeAgents/Levels/HierarchyOptionsExact.lean`; plan, task 6.2). Where the data differ within a
cell, it is proved on average over the weights of the cell, if every option ends in the weights of
the cells that it reaches (`CellsKept`; `linValueRepl_macro_mean`, `HierarchyOptionsMean.lean`). The
two items below are the plan of 13 December.*

*26 December 2026:* an option may also be left early. If the player changes, at any state on the
way, to an option that is worth at least as much there, no state loses value
(`optionsValue_le_leaveEarly`, `Trial/Levels/VersionsLeaveEarly.lean` **[Lean]**). In an example
every policy of the coarse model has at most 3/4, and with a change on the way it is 7/8
(`HallDoors.leaveEarly_gain`).

*Options that end by a rule of their own* **[Lean]** (`Trial/Levels/VersionsStopping*.lean`; 26
December 2026). An option may end after each step with a chance that its own rule gives
(`StopRule`). If the options look the same from all fine states of a coarse state, the coarse value
is the value of the behaviour that draws options by the coarse state and follows each until it ends
(`StopRule.coarseValue_eq`). To end when the cell is left is the special case
(`stopKernel_of_cells`, `stopConst_of_cells`).

*Coarse states with a record* **[Lean]** (`Trial/Levels/VersionsRecord.lean`; 26 December 2026).
With fixed weights for the fine states of a cell the coarse value is right only under an assumption
(`CellsKept`, `InputsAgree`). Let the coarse state hold the list of all options and coarse states so
far, and weigh the fine states by their chances given this record. Then every option leads back to
such weights, and for any number of options in a row the coarse value is the mean of the fine ones,
without any assumption of this kind (`RecordModel.option_leads_back`, `.coarseValue_eq_mean`). In an
example the weight of one fine state changes from 1/2 to 2/3 to 4/5
(`RecordModel.Survive.weights_change`).

*The least value, step by step* **[Lean]** (`Trial/Levels/VersionsLeast.lean`; 26 December 2026).
Take at each state the worst that others may do there. The value found in this way is the least one
of the whole play if they may choose anew in each step, also by all that has happened
(`OpenOthers.leastValue_isLeast`). If they are bound to one of some behaviours, it is only a bound
from below (`leastValue_le_of_bound`): in an example it is 0, and the least value is 1
(`not_StepwiseIsLeast`).

- `macroForm_weight`. Not proved. The proof along the definitions needs two inductions on the
  rank that are not written: the landing marginal of `exitDurL` is `exitKernelL` (denotations),
  and the exit law of the weighted fine kernel is the image of the joint law of landing and
  waits, weighted by `δ` of the waits (from `hcat`); `hmix` then cancels the division in
  `condHold` where the landing weight is not zero, and the non-negative weights make the terms
  vanish where it is.
- `macroForm_wf`. Not proved; the statement is corrected (finding 1). Along the definitions,
  the clause `land_prob` needs an induction on the rank (an exit law from a fine state that is
  not terminal is a probability when every terminal state is retained), and `hold_wf` an
  induction through the fuel recursion of `exitDurL` (every charged entry carries a
  concatenation of laws of fine moves).

### 9.3 Differences from the specification

1. The example has two rounds, not four: 54 fine states (18 round states, 36 intermediate), 9
   coarse states, 27 cells. With four rounds the kernel did not evaluate the coarse form's
   well-formedness within 9 GB; with three rounds the clauses without the laws of waits passed
   in 26 s and the laws exceeded 9 GB. The probability of reaching room 2 is 9/16, not 243/256.
   The round states are `round t r s` (the specification's `at`); `mid t r s a` lies in a round
   with t + 1 rounds left; the rank is 2t at round states and 2t + 1 at intermediate states.
2. `formObs` has no action `walk`: the human reads the position, and a move through a door
   succeeds with probability 1 from the side next to the door and 1/2 from the far side.
3. The data of `macroForm` are one structure, `MacroSpec`. `macroForm` is generic in the type of
   laws through the class `WaitSummary`, with `WaitLaw K` as an instance (the instruction of
   phase 2); `elimDur` takes values in `Meas K (X × D)`; `condHold` returns `NoWait.noWait`.
4. `macroForm_weight` is stated for a weight `δ : D → K` that is multiplicative under `cat`,
   linear under `mix` and 1 at no wait (for `WaitLaw K`, `WaitLaw.weightOf w` is one), with
   non-negative fine kernels and cell weights. `macroForm_wf` has three hypotheses on `WaitWF`
   (closure under no wait, `cat` and `mix`) and the hypothesis `hlive` (finding 1).
5. `Summarises` takes the fine kernel as an argument (`Gc.Summarises kf p σc ys`);
   `RealisesOutcome` is it for the first-arrival kernel of `Gf.step σf` at the retained states.
6. `Unresolvable.elimKernel` asks, beyond the image `Meas.map p (μ s) = Meas.pure s` and a
   saturated set, that the cell weights be supported on their cells and the rank be constant on
   cells (the induction applies the hypothesis at the states of a reached cell).
7. `elimTable` and `elimClosedB` are not written: the fuel recursion finishes on the example.
8. `OptionsReadCells` asks that `rep` be a section of `q` and that the pre-event and landing
   kernels (denoted, after the cell map), the rank, the refinements, `cellOf`, `term` and `p`
   read only the cell; it has no clause on information or on the laws of waits, which no
   statement uses. `macro_lump_comm` compares the landing laws of the two paths, not their laws
   of waits. The lumped form's data are `MacroSpec.lump` and `StatePolicy.atRep`.
9. `macroInputs` gives inputs at every coarse step, also where no draw reads them, and the mean
   continuation under the cell weights as boundary value; the coarse form then collects nothing
   and passes the factor 1. `linValueRepl_macro` is stated for one option (the coarse policy that
   always chooses it, the fine policy its refinement) and for retained states given as a
   predicate closed under the exits; its hypotheses say that the mixed inputs at `p y` are the
   fine data at `y` (the eliminated constant and the image of the exit law), that a retained
   state with a terminal image is terminal and has its cell's mean continuation, and that the
   coarse kernel with inputs obeys the rank law.
10. `realisableJoint_of_pooled` is stated as: a behaviour of the members that realises the
    entity's policy in reading (o), reads the state only through the tuple of the members'
    information states and is legal on the group is a joint policy that realises it. The
    specification's form (every law of an entity whose information is a function of the tuple
    is realised) is not stated: the trial has no general description of the members' sub-moves
    of one event, along which the conditional laws would be built.
11. Not printed in the specification and needed to compile: `elimKernel_congr`,
    `elimConst_congr`, `restrictTo_congr`, `restrictTo_elimKernel_union`, `restrictTo_eq_bind`,
    `Meas.bind_map`, `Meas.map_bind`, `Meas.bind_const`, `exitKeep`, `elimDurStep`,
    `elimDurStepL`, `EventGameForm.stepHold`, `exitDurL`, `macroKernel`,
    `EventGameForm.step_toFinsupp'`, `EventGameForm.wfNoHoldB` (Hierarchy); `membersActs`,
    `elimConst_of_zero`, `summary_value`, the lemmas on `maxD`, `FinDist.expect_const_smul`,
    `FinDist.expect_list_sum`, `sum_map_flatMap`, `fleetCount_natCast`, an instance
    `Enum (Option α)`, and in `CoinExample` `sides`, `ind`, `firstArrival_coin` (Entity). The
    lemma `WaitLaw.weightOf_mix` is named `WaitLaw.weightOf_summaryMix` (the first name is taken
    in `Trial/Models/Discount.lean`).

### 9.4 The tests

- **L1.** Agreement lemmas (proof lines; hypotheses): `restrictToL_toKern` (3; none),
  `elimConstTable_eq` (2; the check `linClosedB`), `exitKernelL_toFinsupp` (2; none, from the
  core's `elimKernelL_toFinsupp`, 8), `elimDurL_toFinsupp` (8; none, the same pattern through
  `rankFix_rel`), `aggKernelL_toKern` (3; none). No agreement lemma needs a law, none is longer
  than ten lines, and no table copy is needed, so the refutation condition of L1 does not occur
  under reading H1. Under its other option (a check counts as a law) one kernel, `elimConst`,
  has a list copy that needs one; the condition asks for more than two. The fuel recursion
  finishes on the 54 states; zero-weight entries lengthen the lists (`right0`: 376 listed
  landing entries against 96 for `right`), and the two orders for `right0` exceed the default
  limit of heartbeats (about 50 s for the 18 states).
- **L7.** `coarse_wf` holds by evaluation, with 280 zero-weight entries: zero-weight entries do
  not make the list layer fail. The general statement needs, beside `hterm`, the hypothesis
  `hlive`, whose failure the denotation shows as well (a landing law of mass 0), so it is no
  failure of the list layer (finding 1). Since 25 December 2026 the general statement is proved
  (`macroForm_wf`, `Trial/Levels/HierarchyWF.lean`).
- **L2.** 54 states do not reach the test of L2 (task 2.17).
- **L3.** `CoinExample` has one action type for its three movers; no statement outside the
  kernel evaluations needed a case split or an injection on it.

### 9.5 Choices to revisit (phase 2; in addition to Section 6.3)

1. The structure `MacroSpec`; the class `WaitSummary` with operations only, its laws hypotheses.
2. The example's horizon of two rounds; `two_orders_eval` with one evaluation per state (an
   evaluation over the list of states exceeds 7 GB); the raised limit of heartbeats for `right0`.
3. The check of L7 split in two evaluations (`wfNoHoldB`, `macroForm_hold_wf`): one evaluation
   of `wfB` on the coarse form exceeds 15 GB even at two rounds.
4. `OptionsReadCells` without clauses on information and on the laws of waits.
5. `macroInputs` at every coarse step; the boundary value as the mean continuation;
   `linValueRepl_macro` for one option, with its hypotheses as equalities of mixtures.
6. The hypotheses `hsupp` and `hr` of `Unresolvable.elimKernel`.
7. The form of `realisableJoint_of_pooled`; the instance `Enum (Option α)` in `Entity.lean`.
8. The olean of `Hierarchy.lean` for the import of `Entity.lean` written by `lean -o`.

### 9.6 Findings for the note of Checkpoint 2

1. `macroForm_wf` as specified (Section 1.1) fails: `LiveExample` has a fine form whose only
   state is terminal and a coarse state that is not terminal with the cell weight at that state;
   all other hypotheses hold (`hyps`), and the landing law of the coarse draw has mass 0
   (`not_wf`). The statement now asks that the cell weights of a coarse state that is not
   terminal charge only fine states that are not terminal (`hlive`).
2. Elimination keeps unresolvability, so aggregation after elimination is exact for cell
   averages, when the cell weights lie on their cells with image the point mass, the rank is
   constant on cells and the eliminated set is saturated (`Unresolvable.elimKernel`,
   `aggregation_elim`; no core change).
3. Lumping and elimination commute at the level of forms for the landing laws when the data and
   the refinements read only the cell (`macro_lump_comm`). The laws of waits are a separate
   matter: in the example the law of chance's move reads the position, which the lumping
   forgets, so a clause on them in `OptionsReadCells` would fail there.
4. With the inputs computed from the fine form, the coarse linear value equals the fine value at
   the retained states (`linValueRepl_macro`) when the mixed inputs at `p y` are the fine data
   at `y`; for genuine mixtures over a cell this asks that the eliminated constants and the
   images of the exit laws agree across the cell.
5. The kernel's memory, not well-formedness, limits the example: one evaluation of `wfB` on the
   macro form exceeds 15 GB at two rounds, while the split check (the clauses without the laws
   of waits; the laws at every enumerated triple of a coarse state, an option and a landing
   state) passes.
6. On the discounted example the round-level kernel is unresolvable but not exactly lumpable: the
   values at the two positions are 27/256 and 27/512 and the aggregated value is their mean,
   81/1024. On `formObs` the aggregated value overstates the cell average (9/16 against 3/8).
7. On `CoinExample` without the message the coarse maximum 1 is a strict ceiling over the members'
   pure profiles (1/2); a joint policy realises the matching behaviour (reading (j)), no profile,
   pure or mixed, does (reading (u)); with the message a profile does. The second member's law
   does not depend on the coin, and the matching behaviour asks it to choose side c with
   probability 1 at coin c for both coins.
