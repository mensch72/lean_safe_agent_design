# The AI player's mind: specification of plan tasks 2.5, 2.6 and 2.10 (draft, 13 December 2026)

Written before the trial files of the three tasks (plan rule 35). Task 2.5 is world-model
updating in the sense of belief updating: an AI player's memory and Bayes filter, with model
hypotheses ϑ chosen by an initial chance or ambiguity move. Task 2.6 is extension point A: a model
code with a meaning map into finite models, inside a mental state, and a learning update of the
code. Task 2.10 is an embedded AI player: a toy reality in which the sensor reading, the memory
and the model code are state components and the decision procedure is plugged in as the policy,
and the reopening of its choice for a counterfactual. The frame is plan Sections 4.3 (glossary),
5.7, 5.10 and 5.11, decisions 4 and 14, L1 to L3, L6, L9 to L16, Stages 5 and 8,
`notes/model-design.md` Sections 0 and 7.3 to 7.5 (rulings 23 and 35), and questions C18 to C20,
C26 and C32 of `notes/questions.md`.

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen.
Filters, memories and learning updates are candidates; the note states what holds of each
(exactness against the posterior, finiteness of the reachable beliefs, dependence on the AI
player's own policy under which hypothesis of recall). Choices of representation are working
defaults, easy to reverse, and are listed in Section 7.

**Status of the claims (25 December 2026).** Sections 1 to 9 are the specification as it was
written before the files; *expected*, *task 5.2* and *task 5.4* say what was to be proved then.
The statements named in Section 1 are proved since, some with other hypotheses than planned (Result
section, "Differences"), and no file in `Trial/Mind/` has a `sorry`. What Section 3 says about
`RefersBelow` is superseded by its status paragraph. The four values on the toy model in Section
2.3 were evaluated in a scratch file outside the repository.

Contents: 1. What the step delivers. 2. Task 2.5: memory and the Bayes filter. 3. Task 2.6:
model codes. 4. Task 2.10: an embedded AI player. 5. Building blocks, locality, and the tests of
L1, L2, L3 and L14. 6. Scalars. 7. Open points. 8. What is not in this step. 9. Findings so far.

---

## 1. What the step delivers

Three files in the Lake library `Trial`, namespace `SafeAgents.Mind`. None changes the core
(`SafeAgents/`) or another trial file.

- `SafeAgents/Mind/Belief.lean` (task 2.5), importing `SafeAgents/Aspiration/Rule.lean` (for
  `augment`) and `SafeAgents/Power/Inputs.lean` (for `WithinInfo`).
- `SafeAgents/Mind/Code.lean` (task 2.6), importing `Belief.lean`.
- `Trial/Mind/Embedded.lean` (task 2.10), importing `SafeAgents/Mind/Code.lean` and
  `SafeAgents/Resp/Unfold.lean` (for `treeView`, and with it the responsibility library, as the
  files of task 2.3 do).

**Existing declarations considered** (principle 5; rule 35).

| Existing declaration | Use in this step |
|---|---|
| `EventGameForm.augment` (`SafeAgents/Aspiration/Rule.lean`) | reused unchanged: the form with a mind is `augment` with the identity at the draw and the sensor at the landing (`withMind`) |
| `GameSig.withMemoryFor`, `writeMem`, `MemRule` (same file) | not used: there the action writes the memory; a mind's memory is written by perception, in the landing kernel (plan Section 5.10) |
| `StatePolicy`, `update`, `updateGroup`, `IsPolicyAtDraws` (core) | the decision procedure is a state policy; reopening is `update` |
| `Profile`, `lift`, `ReadsInfo`, `PerfectRecall`, `NoAbsentMindedness` (core) | apply to a mind only when the memory is in the information states (Section 2.5, route I) |
| `linValue`, `linValue_eq` (core) | the occupation measure is a linear metric with values in measures, as `nextWaypointAt` is (`Trial/Power/Waypoints.lean`) |
| `pathLawFrom`, `prefixMass`, `PrefixWeightAgrees` (core) | the posterior is stated against `pathLawFrom`; `PrefixWeightAgrees` is still open (Stage 1); the filter theorems are proved without it |
| `autoStaged`, `autoValue_eq_pathLaw` (`SafeAgents/Steer/Sequential.lean`) | not reused; cited as the proved precedent of a likelihood by recursion on the rank (Section 5) |
| `reachableStates`, `mem_reachableStates` (core) | the reachable beliefs and codes are images of this list |
| `atBelief`, `WithinInfo` (`SafeAgents/Power/Inputs.lean`) | `atBelief` is the mean over a belief; `WithinMem` copies the pattern of `WithinInfo` |
| `treeView`, `treeView_wf` (`SafeAgents/Resp/Unfold.lean`) | reopening the AI player's choice as decision nodes (Section 4.3) |
| `AspRule.ofHistory` (`SafeAgents/Aspiration/Rule.lean`) | not reused: its label is the full history; the mind's label is the view (what the sensor shows) |

### 1.1 Declarations of `SafeAgents/Mind/Belief.lean`

| Proposed name | Type, in words | Note |
|---|---|---|
| `Sensor S X Ω` | `S.E → X → S.A → X → Ω`: what is perceived of a complete move, read from the event type, the pre-event state, the action and the landing state (the arguments of the landing update of `augment`) | L2: a sensor is a function |
| `Sensor.ofMove`, `view see h` | the reading of a move; the list of the readings along a history, of the length of the history | |
| `ownSensor G r` | the sensor that the core alone gives to mover r: its label and action at its own moves (`none` elsewhere), and its information state at the landing | glossary "Information map" |
| `SeesOwnPlay G r see dec` | a proposition: `dec : Ω → Option (S.Label × S.A)` returns r's label and action from the reading of every move of r, and `none` from every other reading | C19 |
| `occ G σ x` | the occupation measure from x in `Meas K X`: the point mass at x plus `linValue` with weight 1, contribution the point mass at the landing state, factor 1 and continuation 0 | L14 |
| `occ_eq` | its defining equation, from `linValue_eq` | expected |
| `occ_eq_pathLaw` | for a well-formed form and a policy legal at the draws: `occ G σ x₀ x` is the mass of the complete histories from x₀ that pass through x (by the rank law, at most once) | task 5.2 |
| `bayesStep G σ see b ω` | one step of the filter in forward form, in `FinDist K X`: bind b with `moveLaw σ`, keep the moves whose reading is ω, map to the landing state; no division | decision 4 |
| `fwd G σ see b₀ o` | the fold of `bayesStep` over a list o of readings | |
| `fwdNormal`, `fwdNormal_toFinsupp` | the same with `FinDist.normal` after every step (the computing form), and the equality of the two denotations | L1; expected |
| `viewMass G σ see x₀ o x` | the mass under `pathLawFrom σ x₀` of the complete histories c of length at least \|o\| whose first \|o\| moves have the view o and end at x | L14 |
| `fwd_eq_viewMass` | **the filter theorem, forward form**: for a well-formed form and a policy legal at the draws, `(fwd G σ see (pure x₀) o).toFinsupp x = viewMass G σ see x₀ o x`, for every o and x | task 5.2 |
| `IsPosteriorOf b j` | for measures b, j on one type: `b x * mass j = j x` for every x (product form; no division) | L9 (c) |
| `normalise d` | `d.reweight fun _ => d.mass⁻¹`, over a division ring | L9 |
| `normalise_isPosteriorOf` | for non-negative d: `normalise d` is a posterior of d, also when the mass is 0 | expected |
| `normalise_isProb`, `normalise_zero` | for non-negative d: `normalise d` is a probability iff the mass is not 0; at mass 0 it denotes the zero measure | L9 (b); expected |
| `normalise_fold` | normalising after every step and normalising once at the end give the same denotation, for non-negative data | expected |
| `pendingBelief G b e β` | the belief at a decision: b bound with `G.pre`, restricted to the draws of event type e whose owner's information state is β; a measure on pre-event states | decision 4 |
| `MemoryOf G see mem upd` | a proposition on a form with a component `mem : X → Mem`: every move keeps the memory at the draw and lands with `upd (mem y) (reading)` | L2 |
| `RecordsView G see mem x₀` | `MemoryOf` with `Mem = List Ω`, `upd` the appending of the reading, and `mem x₀ = []` | decision 4 |
| `MemTicks G x₀ mem` | a proposition: no history from x₀ has a proper prefix that ends with the same memory | Section 2.4 |
| `fibre mem j μ` | the measure j restricted to the states with memory μ | |
| `IsBeliefAt G σ x₀ mem about bel` | for `about : X → Y` and `bel : Mem → FinDist K Y`: for every μ, `bel μ` is a posterior of the image under `about` of `fibre mem (occ G σ x₀) μ` | decision 4 |
| `fibre_mass_le_one` | under `MemTicks`, well-formedness and legality: the mass of `fibre mem (occ G σ x₀) μ` is at most 1 (that it is the mass of the complete histories that reach the memory μ: by hand, from `occ_eq_pathLaw`) | proved |
| `fwd_eq_fibre` | **the filter theorem, rank form**: under `RecordsView`, `(fwd G σ see (pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o` | task 5.2 |
| `withMind G see upd` | `G.augment (fun μ _ _ _ => μ) (fun μ e y a x' => upd μ (see e y a x'))`, a form on `X × Mem` | plan 5.10 |
| `withMind_memoryOf`, `withMind_rankLaw` | the second component is a memory in the sense of `MemoryOf`; the rank law carries over (`augment_rankLaw`) | expected |
| `augment_wf` | the augmented form of a well-formed form is well formed | L2; expected |
| `mindPolicy G r pol σ` | the state policy on `X × Mem`: `pol μ e (G.info r y)` at the moves of r, `σ e y` elsewhere | plan 5.7: π_r(· \| m_r) |
| `ReadsMind G r mem σ` | a proposition on any form with a memory component: at the moves of r, σ reads the pre-event state only through the memory and r's information state | |
| `mindPolicy_readsMind`, `mindPolicy_isPolicyAtDraws` | by construction; legality from the legality of `pol` on the menus and of σ | expected |
| `Filter Ω Mem K Y` | a memory with a meaning: `bel : Mem → FinDist K Y` and `upd : Mem → Ω → Mem` | L6 |
| `Filter.IsBayes` | a proposition: the meaning of the updated memory is a posterior of `bayesStep` applied to the meaning of the memory, for every memory and reading | |
| `Filter.history` | `Mem = List Ω`, the appending update, `bel = normalise ∘ fwd` | decision 4 |
| `Filter.exact` | an `IsBayes` filter whose first meaning is the point mass at the start state gives `IsBeliefAt` on the form with this memory, for behaviours that read the world state and not this memory; where r's rule reads its belief, `ownInput_bayes_isBeliefAt` (`InferenceBayes.lean`) takes its place; a prior over start states enters through `withRoot` | proved |
| `reachableBeliefs`, `mem_reachableBeliefs` | the list `(G.reachableStates x₀).map (bel ∘ mem)`, and its completeness from `mem_reachableStates` | decision 4 |
| `bayesStepFree`, `fwdFree` | the filter with the own action as an input: where `dec ω` shows an action a of r, `bayesStep` under σ with r's part replaced by the point mass at a | C19 |
| `fwdFree_update` | `fwdFree` does not depend on r's part of σ, under `SeesOwnPlay` | expected |
| `WithinMem mem b` | a proposition: the memory is the same at all states that the belief b charges | as `WithinInfo` |
| `fwd_factor` | under `SeesOwnPlay`, `MemoryOf`, `ReadsMind` and a start belief within one memory: `fwd σ o` is `fwdFree o` scaled by one scalar, the product of the weights that r's policy gives to the actions shown in o | task 5.2 |
| `posterior_update` | under the same hypotheses, for two policies that differ at the moves of r only: where both give o a non-zero mass, the normalised filters have the same denotation | task 5.2 |
| `Forgetful` | an example over ℚ in which the sensor does not show r's action and the posterior of the state depends on r's own policy | kernel |
| `GameSig.withInfo S Λ` | the signature with `B := S.B × Λ` and the menus read from the first component | route I |
| `augmentInfo G look updDraw updLand` | `augment` over `S.withInfo Λ`, with `info i z = (G.info i z.1, look i z.2)` | route I |
| `augmentInfo_isMove`, `augmentInfo_rankLaw`, `augmentInfo_step` | the moves project to moves of G; the rank law; the closed chain is that of `augment` when the policies correspond | expected |
| `perfectRecall_of_recordsView` | on `augmentInfo` with the view as r's memory, shown to r, and `SeesOwnPlay`: the core's `PerfectRecall z₀ r` and `NoAbsentMindedness` for r | expected |
| `HypFixed G hyp` | a proposition for a component `hyp : X → Θ`: every move keeps it | plan 5.7 |
| `withRoot G e₀ priors …` | the form on `Option X` with a root `none`: one draw of the event type e₀, whose action a lands in `(priors a).map some`; arguments for the root's information states, rank, waiting law and waypoint flag | decision 4 |
| `withRoot_wf`, `pathLawFrom_withRoot` | well-formedness from that of G and of the priors; the path law from the root under the action a is the mixture over `priors a` of the path laws of G, each history with the root move in front | expected |
| `fwd_withRoot` | the filter from the root agrees with the filter of G started at the prior | expected |
| `Coin.*` | the example of Section 2.7, by the kernel | L14 |

### 1.2 Declarations of `SafeAgents/Mind/Code.lean`

| Proposed name | Type, in words | Note |
|---|---|---|
| `CodeSpec C S X K D` | a meaning map `mean : C → EventGameForm S X K D` for a type C of codes; one signature and one state type for all codes | L6; plan 5.11 |
| `FinModel K`, `CodeSpec.Bundled C K` | a signature, a state type and a form in one record (in `Type 1`); a meaning map into it | HX-4 |
| two `example`s | a state type `X × C` with C a code type of a `Bundled` meaning is in `Type`; a `CodeSpec C S (X × C) K D`, whose inner states hold codes, is in `Type` | Checkpoint 5 |
| `Learner Ω C` | `learn : C → Ω → C` | plan 5.11 |
| `withCode G see upd learn` | `withMind` with the memory `Mem × C` and the update `(upd μ ω, learn c ω)` | plan 5.10 |
| `reachableCodes G x₀ codeOf`, `mem_reachableCodes` | the list `(G.reachableStates x₀).map codeOf` and its completeness | task 5.4 |
| `Counts Ω`, `Counts.learn` | `Multiset Ω`; adding the reading | Dirichlet counts |
| `predictive obs α c` | the law on the listed readings with the weights (α ω + count ω) / (Σ α + \|c\|), in `FinDist K Ω` over a division ring | |
| `predictive_isProb` | a probability when Σ α + \|c\| is not 0 in K and `obs` has no repetitions | expected |
| `urnSpec` | the `CodeSpec` whose meaning of a count is the form in which every remaining reading is drawn by chance with the predictive law and the count is updated | plan 5.11 |
| `gridFilter` | counts as the memory of a `Filter` for a finite list of hypotheses ϑ with prior weights: the meaning of a count is the prior reweighted by the likelihood of the count | decision 4 |
| `gridFilter_isBayes` | it is `IsBayes` for the model in which ϑ is drawn at the root and the readings are independent given ϑ | expected |
| `Refers cs start codeOf c c'` | the code c′ is read by `codeOf` at a state reachable in `cs.mean c` from `start c` | HX-4 |
| `RefersBelow lt` | every code that c refers to is below c in the relation `lt` | |
| `evalInner wf F`, `evalInner_eq` | `WellFounded.fix`: a quantity of a code computed from the quantities of the codes below it, with its defining equation | task 5.4 |
| `refers_irrefl_of_wf` | under `RefersBelow lt` with `lt` well-founded no code refers to itself | expected |
| `SelfModel` | an example of a `CodeSpec` in which a code refers to itself; `evalInner` does not apply to it | marked as outside |

### 1.3 Declarations of `Trial/Mind/Embedded.lean`

| Proposed name | Type, in words | Note |
|---|---|---|
| `MindOf X Ω Mem C` | the readers of an embedded mind: `reading : X → Ω`, `memOf : X → Mem`, `codeOf : X → C` | L2 |
| `Perceives G see rd upd learn` | a proposition: `MemoryOf` for `memOf` with `upd`, the same for `codeOf` with `learn`, and the reading at a landing state is the sensor's reading of the move | plan 5.10 |
| `procPolicy G r rd proc σ` | the state policy that plays `proc (codeOf y) (memOf y) e (G.info r y)` at the moves of r and σ elsewhere | plan 5.10 |
| `procPolicy_readsMind` | it reads the state only through the code, the memory and r's information | expected |
| `deviateAt σ e y a` | the state policy that plays the action a at the one pair (e, y) and σ elsewhere | counterfactual |
| `step_procPolicy_update` | replacing r's procedure changes the closed kernel only at the draws of r (`stepAt_update`) | expected |
| `Reality.world`, `Reality.game`, `Reality.proc` | the toy reality of Section 4.1: the world, the world with the mind, the procedure | |
| `Reality.game_wf`, `Reality.policy_isPolicy` | well-formedness and legality | kernel or `augment_wf` |
| `Reality.win`, `Reality.win_opposite`, `Reality.win_deviate` | the probability of a correct guess under the procedure, under another procedure, and under a deviation at one memory | kernel |
| `Reality.gameI`, `Reality.view`, `Reality.view_wf` | the same reality with the memory in r's information (`augmentInfo`); its tree view with r opened; its well-formedness from `treeView_wf` | task 2.3 |
| `Reality.labels_M`, `Reality.labels_I` | the numbers of labels at r's decisions in the two forms | kernel |

**When a test passes** (as in `notes/aspiration.md`, Section 1). A test passes if its statements
are written, and those marked *expected* proved, against the core as it is. It fails if a
statement cannot be written or proved without a change of the core; a failure is a finding for
the note of Checkpoint 2. The tests are those of L1 (measures as components of states), L2
(components read through functions; states that are lists), L3 (case splits on the action type)
and L14 (a likelihood on a model whose histories cannot be listed).

## 2. Task 2.5: memory and the Bayes filter

### 2.1 What is observed

The core gives a mover the information map `G.info r : X → S.B`, read by its policy at its own
moves. A filter needs more: what r perceives of every move, its own and the others'. This is a
function of the move (`Sensor`), a datum of the model like the information map. `ownSensor G r`
is the sensor that needs no new datum. The view of a history has one reading for every move, so
a memory that keeps the view counts the moves of all movers (Section 2.4).

*Sensors with errors of their own* **[Lean]** (`Trial/Mind/VersionsSensor*.lean`; 26 December 2026).
In another version the reading is drawn from a law that depends on the move (`ErrSensor`). Such a
sensor can be moved into the world: the states then also hold the last reading (`errWorld`), and a
sensor without errors reads it (`lastReading`). The model with the first sensor and the larger world
with the second have the same plays, values and capabilities (`forgetReading_commutes`,
`pathLaw_errWorld`, `linValue_errWorld`, `gac_errWorld`), the same beliefs are right in both
(`isBeliefAt_errWorld_iff`), and Bayes' rule gives the same belief after each record (`errFwd_eq`).
The world has to grow: in an example a thermometer with errors gives the belief 3/4 after one
reading, and no sensor without errors on the old states, with the same two readings, does so
(`thermoErr_needed`).

### 2.2 The filter in forward form

`bayesStep` and `fwd` use `bind`, `filter` and `map` of `FinDist` only, so they are defined over
every semiring, need decidable equality on the readings only, and involve no division. The
weight of x under `fwd G σ see (pure x₀) o` is meant to be the joint weight of "the first |o|
moves show o and end at x" (`fwd_eq_viewMass`). It is stated against `pathLawFrom`; no convention
for probability zero enters, because both sides are 0 there.

`bind` lists one entry for every path, so the list of `fwd` grows with the number of histories
that show o. `fwdNormal` merges equal points after every step; all statements are between
denotations (L1).

### 2.3 The posterior

`IsPosteriorOf b j` says that b is j divided by its mass, without dividing. What holds:

- `normalise d` is a posterior of every non-negative d. Where the mass is 0, all weights of d are
  0, and the identity reads 0 = 0.
- Where the mass is not 0, the posterior is unique and is a probability. Where the mass is 0,
  every measure is a posterior of d, and `normalise d` denotes the zero measure, because the
  inverse of 0 in a Lean field is 0. It is then not a probability.
- The normalised filter after every step and the normalisation of `fwd` have the same
  denotation. If an intermediate mass is 0, both are the zero measure from there on.

Kernel-evaluated on the toy model of `SafeAgents/Examples/Toy.lean`, with the human's
information at the landing as the sensor and the profile `Toy.prof`: after the readings (s1, sL)
`fwd` gives the weights 1/4 and 1/4 to sL and sR, `normalise` gives 1/2 and 1/2, `viewMass` gives
1/4 at sR, and after the reading (win), which has probability zero as a first reading, the
normalised filter has mass 0.

### 2.4 The memory as a state component

A memory is a function `mem : X → Mem` on the states of a form (L2), with the property
`MemoryOf`. `withMind` builds such a form from a form without a memory, by `augment`; the
statements are about any form with the property, not about the product `X × Mem`.

The belief at a memory μ is read from the occupation measure. `occ G σ x₀ x` is the expected
number of visits to x, and under the rank law a history visits x at most once, so it is the
probability that the play passes through x. `IsBeliefAt` says that `bel μ` is the image under
`about` of the occupation measure restricted to the states with memory μ, divided by its mass.
`about` may be the whole state, the state without the mind, or the hypothesis ϑ.

What holds of the mass of that restriction:

- If the memory ticks (`MemTicks`), a history reaches a memory at most once, the mass is the
  probability that the memory is reached, and the belief is the conditional law of the state at
  the moment at which the memory is μ.
- If it does not tick, the mass is an expected number of visits and can exceed 1; the normalised
  measure is then a ratio of expected visits, not a conditional probability of the path law.
  This is the case of an agent that cannot tell how many moves have passed (Piccione and
  Rubinstein 1997, cited in plan Section 4.3 under perfect recall).
- The memory that records the view ticks (`RecordsView`): the view has one reading for every
  move. For it the filter theorem takes the rank form `fwd_eq_fibre`, in which neither side lists
  histories.

The two representations of decision 4 are two instances of `Filter`: the memory is the
observation history (`Filter.history`), or it is a label of a reachable belief with the belief
as its meaning (L6). `Filter.IsBayes` is the property that the update commutes with `bayesStep`
up to normalisation; `Filter.exact` says that such a filter is a belief in the sense of
`IsBeliefAt`. A filter that is not `IsBayes` (a finite-state controller, a variational update)
is an instance of the same record; `Filter.exact` does not cover it.

**Finiteness.** For a form with the rank law, `reachableStates x₀` is a finite list, so the
reachable beliefs `reachableBeliefs` are finitely many, for every memory and every meaning.
With the view as memory their number is at most the number of views. In the example of Section
2.7 there are 2ⁿ views and n + 1 beliefs of depth n.

**A belief stored as a weighted list is a label** (L1, L6). Two lists that denote one measure
are two states. `FinDist.normal` orders the points by first appearance, so it is not a canonical
form across paths. A memory whose value is the list of the belief therefore has at least as many
reachable values as there are reachable beliefs, and can have more.

### 2.5 Where the memory stands relative to the information map

Two routes, both constructions above the core.

- **Route M** (`augment`, as in task 2.16): the information maps are those of the underlying
  form, and the memory is beside them. What holds: the procedure is a state policy
  (`mindPolicy`), which reads the memory and r's information by construction; it is not a
  `Profile` of the augmented form and satisfies `ReadsInfo` only if it ignores the memory; the
  core's `PerfectRecall` and `NoAbsentMindedness` compare labels (e, b), in which the memory
  does not appear, so they can fail for an AI player that records its whole view.
- **Route I** (`augmentInfo`): the signature becomes `S.withInfo Λ`, with information states
  `S.B × Λ`, and `look : S.M → Mem → Λ` says what each mover sees of the memory (for one AI
  player: `Option Mem`, with `none` for the others). What holds: the procedure is a `Profile`,
  and `lift`, `ReadsInfo`, the recall predicates and `treeView` apply as they are; the moves have
  the same event types and actions, so they project to moves of the underlying form; one
  projection of the information state appears in the menus.

The glossary's information map is "observations and memory", which is route I; task 2.16 took
route M. `augmentInfo_step` states that the two closed chains agree when the policies
correspond. Phase 2 writes the filter on route M and uses route I where a core predicate or the
tree view needs it (Sections 2.6 and 4.3).

*A look that takes time* **[Lean]** (`Trial/Mind/VersionsSlowMemory.lean`; 26 December 2026). In
both routes the memory is read in no time. Let a look into it cost a factor that depends on its
content (`slowValue`). If looks into two memories take alike long, the finer one never does harm
(`finer_never_worse`). If they do not, more memory can lower the best value: in an example it is 1/2
without memory, 1 with a memory that is read in no time, and at most 1/3 if each look costs the
factor 1/3 (`Recall.more_memory_worse`).

### 2.6 The AI player's own policy (question C19)

The filter of Section 2.2 takes a state policy of the whole form, the AI player's part included
(decision 4 as amended; question C19, default (a)). The statements on the own part:

- `fwdFree` treats the own action as an input: at a reading that shows an action a of r, the
  step uses the point mass at a in place of r's policy. It is defined for every shown action,
  also for one to which r's policy gives the weight 0.
- `fwd_factor`: if the sensor shows r its own label and action (`SeesOwnPlay`), the memory is
  written from the readings (`MemoryOf`), r's policy reads the state through the memory and its
  information only (`ReadsMind`), and the start belief lies within one memory (`WithinMem`), then
  `fwd σ o` is `fwdFree o` times one scalar. So `normalise (fwdFree o)` is a posterior for every
  such policy of r, and two such policies give the same normalised filter wherever both give o a
  non-zero mass (`posterior_update`). This is the amendment of decision 4 with question C19's
  option (b) as a named hypothesis.
- Where r's policy gives o the mass 0 through its own actions only, `fwdFree o` can have a
  non-zero mass. The posterior under that policy is then not determined (Section 2.3), and
  `normalise (fwdFree o)` is one posterior among them, the one that every policy of r with a
  non-zero mass at o shares. This bears on the hypothetical policies of decision 13.
- Without `SeesOwnPlay` the conclusion fails: `Forgetful`.
- On route I, with the view as the memory shown to r, `SeesOwnPlay` gives the core's
  `PerfectRecall z₀ r` (`perfectRecall_of_recordsView`). The converse fails: on the blind
  one-move game of `Forgetful`, the route I form with the view as memory still has the core's
  `PerfectRecall` from the empty-memory start (`blindRecall_perfectRecall`), the lifted policies
  `polEven` and `polLeft` are legal, differ only at the mover's moves and both give the blind
  reading mass one, but their normalised filters differ (`posterior_depends_routeI`,
  `perfectRecall_not_independence`, `Trial/Mind/RecallNotEnough.lean`). Thus a sensor hypothesis
  such as `SeesOwnPlay`, or an equivalent one, is necessary.

### 2.7 Hypotheses ϑ, and the example for L14

A hypothesis is a component `hyp : X → Θ` that no move changes (`HypFixed`). Two ways to start:

- a start belief `b₀ : FinDist K X`, the image of a prior on Θ under a map `Θ → X`; the filter
  starts at b₀, and no state is added (ruling 23: the belief about the present state is beside
  the model);
- a root (`withRoot`): a state `none` in front, with one draw of a given event type e₀ of the
  signature. If the owner of e₀ is chance, its one action lands by the prior. If it is the
  ambiguity agent, each action of its menu selects one prior of a finite family (decision 4).

What holds: the path law from the root is the mixture over the prior of the path laws of G, with
the root move in front (`pathLawFrom_withRoot`), and the two filters agree (`fwd_withRoot`).
Under an ambiguity root the full policy contains the resolution, so there is one belief for each
action of the ambiguity agent, the prior-by-prior update of the family; no other credal filter
is in this step. The root move has a waypoint flag and a waiting law, which are arguments:
`notes/model-design.md`, Section 7.3, shows that no single flag makes a move in front neutral
for the linear metrics. The filter does not read either. The event type e₀ and the actions of
the ambiguity agent belong to the given signature; `withRoot` adds none (L3).

**Example (`Coin`).** Θ has two elements, with the biases 1/4 and 3/4 and the prior 1/2 each;
after the root, n chance moves each show heads or tails, independent given ϑ. The AI player's
sensor shows the outcome. Three memories: the view (2ⁿ values of depth n), the pair of counts
(n + 1 values), and the unit memory, which does not tick. To be evaluated by the kernel for a
small n: `fwd` and `viewMass` agree; the counts are `IsBayes`; the numbers of reachable beliefs;
the mass of the fibre of the unit memory is the number of states on a history, n + 2 with the
root. For n = 30 the form with the counts as memory
has 2 · 496 states and 2³¹ complete histories, so `pathLawFrom` cannot be listed; the likelihood
of a count and the posterior of ϑ are to be evaluated by `fwdNormal` and by the table evaluator
(L15). Their cost is not measured yet.

## 3. Task 2.6: model codes

- **The code and its meaning** (L6; plan Section 5.11). A code is a value of a type C with
  decidable equality; `CodeSpec.mean` maps it to an event game form. Two forms are stated.
  With one signature and one state type for all codes (`CodeSpec`), the meaning is a function
  into `EventGameForm S X K D` and everything is in `Type`. With a signature and a state type
  per code (`CodeSpec.Bundled`), the meaning has values in a record in `Type 1`, while C, and
  every state type that holds a code, stays in `Type`. Both type-check; an inner state type may
  itself hold codes (`X × C`). Hierarchical meanings (plan Section 5.11) wait for Stage 6.
- **Where the code lives** (L2). It is a component `codeOf : X → C` of the states of the form in
  which the AI player is embedded, beside the memory; `withCode` builds it by `withMind` with the
  memory `Mem × C`. No form is stored in a state.
- **A learning update** is `learn : C → Ω → C`, applied to the reading in the landing kernel
  (plan Section 5.10). Dirichlet counts: the code is the multiset of the readings so far, and
  the update adds the reading.
- **Two meanings of counts**, each a statement of its own.
  1. `urnSpec`: the meaning of a count is the finite model in which the next reading is drawn by
     the predictive law (α ω + count ω) / (Σ α + |c|). This is a model over the field K; it is
     not a posterior over a finite set of hypotheses, since the Dirichlet prior is not finitely
     supported (decision 4 has finitely many priors).
  2. `gridFilter`: for a finite list of hypotheses the count is a memory whose meaning is the
     exact posterior of ϑ, and the count update is `IsBayes` (`gridFilter_isBayes`). The counts
     then lump the views: the belief is the same for all views with one count.
- **Finiteness.** The reachable codes are the image of `reachableStates` under `codeOf`, a
  finite list, for every update. For counts over k readings their number at depth n is the
  number of multisets of size n, against kⁿ views.
- **The well-founded order** (HX-4, default to be confirmed). `Refers` is the relation "the
  meaning of c has a reachable state that holds the code c′". Theorems that evaluate inner
  models take a relation `lt` on codes, its well-foundedness, and `RefersBelow lt`; the
  evaluation is `WellFounded.fix` (`evalInner`), with `WellFounded.fix_eq` as its equation. What
  holds, if references are counted after at least one move (`RefersAfter`, status paragraph below;
  with `Refers` every code refers to the one held at its own start state):
  - if the states of the meanings hold no codes, no code refers to any;
  - if the meaning of c contains the learner itself, c refers to `learn c ω`, a code with more
    counts; the relation is then well-founded only if the code also bounds what remains (for
    example a cap on the total count), and the order is by what remains, not by the counts;
  - if a code refers to itself after a move, as in `SelfModel`, the references are not well nested
    (`selfModel_not_wellNested`); it is the separate fixed-point construction of plan Section 5.11
    (`CodeFixedPoint.lean`).

*Status (25 December 2026, task 5.4).* `RefersBelow lt` with `lt` well-founded holds only if there
is no code (`isEmpty_of_refersBelow`, `SafeAgents/Mind/CodeOrder.lean`), so it cannot serve as the
standing hypothesis. The proposed repair counts references after at least one move and lets a state
hold no code (`RefersAfter`, `WellNested`, `wellNested_iff_existsUnique`); for the user's decision.
The fixed-point construction for codes that contain themselves is built, kept apart
(`CodeFixedPoint.lean`).

*Models of different make* **[Lean]** (`Trial/Mind/VersionsUnion*.lean`; 26 December 2026). So far
all codes stand for models of one make with different data. Let each code have a model of its own,
with its own states and moves. Put side by side, these models are one model of the present kind with
the same inner values (`Union.innerStep_union`). So every code has exactly one value if there are no
endless chains of codes (`Union.existsUnique_of_nested`), and also if models contain themselves, if
there are finitely many of them and in each the total weight of the inner values that are read is on
average at most some number below 1 (`Union.existsUnique_of_lt_one`).

## 4. Task 2.10: an embedded AI player

### 4.1 The toy reality

Proposed; phase 2 may make it smaller. A world: a hidden bit ϑ, drawn at a root with the prior
1/2 each; two chance moves, each of which writes a sensor reading into the state, equal to ϑ
with probability 3/4; then one move of the AI player r, which guesses a bit; the play ends, and
the guess is right or wrong. r's information map in the world shows nothing. The mind: the
memory is the list of the two readings, the code is their count, both written by the landing
kernels (`withCode`). The procedure reads the code: it guesses the majority reading and mixes
evenly at a tie. Reality is the world with the mind; `reading`, `memOf` and `codeOf` are
functions on its states (`MindOf`), and no statement of the file mentions the product.

### 4.2 The decision procedure as a policy

`procPolicy` is a state policy: at r's moves it applies the fixed function `proc` to the code,
the memory and r's information at the pre-event state (plan Section 5.10). Plugging it in closes
the model (`step`, `pathLawFrom`); the probability of a right guess is evaluated by the kernel.
The procedure reads the code as a value. That it evaluates the meaning of the code, for example
a posterior computed in `urnSpec`, is a property of `proc` and not of its type.

### 4.3 Reopening the choice

Two ways, which give different objects.

- **Another policy** (`StatePolicy.update r`, `deviateAt`). The closed model with r's part
  replaced: by another procedure, or by one action at one pair of an event type and a pre-event
  state. The core's `stepAt_update` says that nothing changes away from r's draws. This serves
  the hypothetical policies of decision 13 and needs no hypothesis on r's memory.
- **Decision nodes** (`treeView` with r in the set of opened movers; plan Section 4.3; task
  2.3). `treeView` closes the other movers by a `Profile`, labels r's decision nodes by (e, b),
  and is well formed under `NoAbsentMindedness` for r. What holds on the two routes of Section
  2.5:
  - on route M the labels of r do not contain the memory. In the toy reality r then has one
    label at its move, so the tree has one information set with two actions, and no strategy of
    the tree depends on the readings; the procedure of Section 4.1 is not among them. A closed
    mover whose policy reads its memory has no `Profile` either;
  - on route I the labels contain the memory: three or four labels (by count or by view), the
    procedure is a profile, and `treeView_wf` applies when no label recurs, which holds here
    because r moves once.
  `Reality.labels_M` and `Reality.labels_I` record the two counts.

The responsibility library's measures then apply to `Reality.view` as to every unfolded model
(`notes/responsibility-bridge.md`); none is evaluated in this step.

## 5. Building blocks, locality, and the tests of L1, L2, L3 and L14

| Object | Built from | Recursion |
|---|---|---|
| `occ` | `linValue` with values in `Meas K X` | on the rank; local by `Staged.linear_local` (through `linValue_eq`) |
| `bayesStep`, `fwd` | `FinDist.bind`, `filter`, `map`; `moveLaw` | on the list of readings; none on the rank |
| `viewMass` | `pathLawFrom`, `FinDist.filter`, `mass` | none (the fuel of `pathLaw`) |
| `withMind`, `withCode` | `augment` | none |
| `augmentInfo`, `GameSig.withInfo` | a structure update of `GameSig`, as `withMemoryFor` | none |
| `mindPolicy`, `procPolicy`, `deviateAt` | `StatePolicy` | none |
| `withRoot` | a new form on `Option X` | none |
| `Filter`, `CodeSpec`, `Learner`, `MindOf` | new records of functions | none |
| `evalInner` | `WellFounded.fix` | well-founded on codes, not on the rank |
| `reachableBeliefs`, `reachableCodes` | `reachableStates` | that of `reachableStates` |
| `Reality.view` | `Resp.treeView` | that of `treeView` |

- **L14** (a likelihood on a model whose paths meet again). The quantities that the filter needs
  are the occupation measure and its fibres. They are defined on the reference layer by
  recursion on the rank through `linValue`, which exists; `fwd` is their computing form. The
  definition of `pathLaw` is not changed for them. The agreement between these quantities and
  `pathLawFrom` is proved (`occ_eq_pathLaw`, `fwd_eq_viewMass`), without `PrefixWeightAgrees`, a
  statement of the same kind that is open since Stage 1. The test is met without a second
  definition of the path law (`Coin` with n = 30; Result section, finding 2).
- **L1** (measures as components of states). A belief is not stored as a measure: the memory is
  a label with the belief as its meaning (Section 2.4). Expected result: no change of the core;
  the number of labels bounds the number of beliefs from above.
- **L2** (components through functions; states that are lists). The statements of Sections 2.4,
  2.6 and 4 take `mem`, `hyp`, `reading`, `memOf`, `codeOf` as functions on an opaque state type.
  A state type `X × List Ω` has no `Enum`, so `wfB` does not apply to a form with the view as
  memory; its well-formedness comes from `augment_wf`, once for all memories.
- **L3** (case splits on the action type). No construction of this step changes the action
  type. `mindPolicy` and `procPolicy` have one case split on the owner of the event type;
  `augmentInfo` changes the type of information states and has one projection in the menus;
  `withRoot` takes its event type and actions from the given signature.

## 6. Scalars

Definitions and statements are over the generic `K`: a semiring for `bayesStep`, `fwd`,
`viewMass`, `occ`, `withMind` and the policies; an ordered semiring for `occ_eq_pathLaw`,
`fwd_eq_viewMass` and `fwd_eq_fibre`; a division ring for `normalise` and `predictive`;
`[Field K] [LinearOrder K] [IsStrictOrderedRing K]` for `Filter.exact`, `fwd_factor`,
`posterior_update`, `normalise_isPosteriorOf` and `fibre_mass_le_one`, and for `treeView`. ℚ
appears only in the examples evaluated by the kernel (`Coin`, `Forgetful`, `Reality`). No
logarithm and no real number occurs in the three files of this step.

## 7. Open points

### 7.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| The exact belief and the own policy | relative to a full policy; recall of own play as a named hypothesis of the statements of Section 2.6 | question C19; decision 4, amendment |
| The memory | the observation history, or a label of a reachable belief with a meaning map | decision 4; L6 |
| Hypotheses ϑ | a component of the state that no move changes, started by a root or by a start belief | plan 5.7; decision 4; ruling 23 |
| Who is unsure about ϑ | the filter is the AI player's; capabilities per ϑ and the model with ϑ integrated out belong to task 5.6 | question C18 |
| Decision rules with memory | a policy with a memory update on an augmented form | question C26; plan 5.10 |
| Codes | a finite label or a parameter with a separate meaning map; a well-founded relation as a hypothesis of `evalInner`; self-reference outside | L6; HX-4 (to be confirmed) |
| Messages | none in this step | question C20 |
| Ambiguity | at the root only, one belief per resolution | decision 5; ruling 24 |

### 7.2 Questions without a working default (rule 36)

M1, M2 and M3 are questions C34, C35 and C36 of `notes/questions.md`.

None blocks phase 2: every statement of the step either does not depend on the answer or carries
a hypothesis under which the options agree.

- **M1. Beliefs after events of probability zero (L9).** The plan asks that options be proposed
  in Stage 2 and put to the user. What holds of each: (a) *defined at positive mass only*: the
  posterior is unique there, and every statement of Section 2 restricted to non-zero mass holds
  under it; (b) *a default belief*: `normalise` yields the zero measure, which is not a
  probability; any other default is a datum that the path law does not give; (c) *the product
  form* `IsPosteriorOf`: the filter theorems hold without restriction, and nothing is determined
  at mass 0; (d) *a conditional probability system*: a datum beyond the path law; `fwdFree`
  provides its values at the histories whose mass is 0 through r's own actions only, and nothing
  at readings to which chance or the other movers give the mass 0. The step states everything in
  form (c).
- **M2. The belief of an AI player whose memory does not tick.** If r cannot tell how many moves
  have passed (it does not perceive some moves of others), a memory value can be reached several
  times on one history, and "the posterior given the memory" is a ratio of expected visits
  (Section 2.4). No source says what the belief of such a player is. Options: (a) beliefs at r's
  own decision points only, given the label and the memory, with no absent-mindedness for that
  pair as a hypothesis; (b) the ratio of expected visits; (c) `MemTicks` as a hypothesis of every
  statement on beliefs. The step states everything under `MemTicks`, where (a) to (c) agree at
  the moments that all three cover. Question C32 asks the same of aspirations.
- **M3. Whose model the filter runs on.** The filter theorem compares a filter with the path law
  of the form on which it is run. In reality an AI player runs it on the meaning of its code,
  with its believed behaviour of the others; whether its beliefs are then compared with the
  analyst's path law through an interpretation map, and in which form, is Stage 8. The step
  states exactness for one form only. This is a question of scope, not a blocking one.

### 7.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The namespace `SafeAgents.Mind` and the folder `Trial/Mind/`.
2. A sensor reads complete moves and the memory is written at the landing only. Perception at
   the draw (a second stage, as `augment` allows) and beliefs on pending moves as stored
   meanings are left out; `pendingBelief` derives the belief at a decision.
3. The landing update of `augment` does not read the source state of the move, so a sensor does
   not either.
4. Beliefs as `FinDist K Y` with statements between denotations; the occupation measure in
   `Meas K X`.
5. `MemoryOf` asks that the draw keeps the memory.
6. Route M for the filter and the codes, route I where a core predicate or the tree view is
   used; `look` with values in `Option Mem` for one AI player.
7. `withRoot` on `Option X`, with the root's rank, waiting law, flag and information states as
   arguments.
8. Counts as `Multiset Ω`; phase 2 may replace it by a list of numbers along an enumeration if
   the kernel evaluates multisets badly.
9. `CodeSpec` with one signature and one state type; `Bundled` only type-checked.
10. `Refers` through reachability from a start state per code.
11. The toy reality of Section 4.1 and the example `Coin` with the biases 1/4 and 3/4.
12. Theorems that stay `sorry` are written as theorems, not as propositions of the kind of
    `PrefixWeightAgrees`.

## 8. What is not in this step

The proofs of the filter theorems, of `Filter.exact`, `fwd_factor` and `posterior_update` (task
5.2) and the Markov property of the augmented state as a theorem (task 5.1), all done since (25
December 2026; Result section, "The statements that stood with `sorry`"); assistance games and
the utility label (tasks 2.4 and 5.3; `notes/assistance-games.md`); the theorems that evaluate inner
models (task 5.4; done since, `SafeAgents/Mind/CodeInner.lean`);
several AI players, messages and information sharing (tasks 5.5 and 8.3; question C20; begun since,
Result section); capabilities per hypothesis and the model with ϑ integrated out (task 5.6; question
C18; done since for reach goals, Result section);
credal filters beyond the prior-by-prior update, and dilation; variational updates; active
inference and expected free energy (task 2.7; `notes/active-inference.md`); interpretation maps,
exactness and misspecification (Stage 8; begun since, `notes/analyst.md`); hierarchical meanings of
codes (Stage 6); the fixed-point construction for a model that contains itself (built since, for
finitely many codes, `CodeFixedPoint.lean`); the measurable layer; the value "at a belief" of
a metric (`notes/model-design.md`, Section 7.3); aspirations across unobserved moves (question
C32); degrees of responsibility on the tree view of the toy reality; any change of the core,
including a memory argument of `GameSig` or a recall predicate on memories.

## 9. Findings so far

For the note of Checkpoint 2; each is a statement of this note, to be confirmed in phase 2.

1. **The tree view and a memory beside the information map.** `treeView` closes movers by a
   `Profile` and labels decisions by (e, b). With the memory beside the information map (the
   `augment` of task 2.16) a procedure that reads its memory is not a profile, the label
   condition speaks of labels without the memory, and the strategies of the tree cannot depend
   on the memory. Reopening as decision nodes needs the memory in the information states
   (`augmentInfo`), which is a construction above the core (Sections 2.5 and 4.3).
2. **L14.** The likelihoods of the filter are fibres of the occupation measure, a linear metric
   with values in measures, defined by recursion on the rank with the declarations that exist.
   No second definition of the path law is needed; the agreement with `pathLawFrom` is proved
   (`occ_eq_pathLaw`), without `PrefixWeightAgrees`, which is still open (Section 5).
3. **L1.** `bind` lists one entry per path, and `normal` is not canonical across paths; a belief
   in a state is a label, possibly finer than the belief (Section 2.4).
4. **A belief given the memory is a conditional probability only if the memory ticks**
   (Section 2.4; question M2).
5. **L9 (b)** with Lean's division gives the zero measure at mass 0 (Section 2.3).
6. **Plan Section 5.7 and ruling 23.** The plan makes m_r a component of x; ruling 23 puts the
   belief about the present state beside the model. Both hold, of different models: in the form
   in which the AI player is embedded its memory is a state component; in the AI player's own
   model, the meaning of its code, the belief is about that model's states and is no component
   of them (Sections 3 and 7.2, M3).
7. **Dirichlet counts and decision 4.** Counts are the exact posterior for a finite list of
   hypotheses (`gridFilter`), and a code of a predictive model (`urnSpec`); they are not a
   posterior over finitely many priors for the Dirichlet prior itself (Section 3).
8. **L2.** `wfB` needs an enumeration of the states; a form whose memory is a list gets its
   well-formedness from a lemma on `augment`, which task 2.16 did not need and does not have.

## Result (phase 2)

### What compiles

At the end of phase 2 (13 December 2026) `SafeAgents/Mind/Belief.lean` (2,011 lines),
`SafeAgents/Mind/Code.lean` (398) and `Trial/Mind/Embedded.lean` (416) passed `scripts/check.sh`,
checked in about 20 s. They have grown since, mostly by docstrings, and other files of `Trial/Mind/`
are built on them (rows in `Trial/README.md`). No axiom, no edit of the core. The kernel evaluations
named below are in the files, except where the text says that one is not kept.

### What is proved

- **Expected rows of Section 1, proved:** `occ_eq`, `normalise_isPosteriorOf`,
  `normalise_isProb`, `normalise_zero`, `normalise_fold`, `fwdNormal_toFinsupp`,
  `withMind_memoryOf`, `withMind_rankLaw`, `augment_wf`, `mindPolicy_readsMind`,
  `mindPolicy_isPolicyAtDraws`, `fwdFree_update`, `augmentInfo_isMove`, `augmentInfo_rankLaw`,
  `augmentInfo_step`, `withRoot_wf`, `pathLawFrom_withRoot`, `fwd_withRoot`,
  `mem_reachableBeliefs`, `withCode` and its two `MemoryOf` lemmas, `mem_reachableCodes`,
  `predictive_isProb`, `gridFilter_isBayes`, `evalInner_eq`, `refers_irrefl_of_wf`,
  `procPolicy_readsMind`, `step_procPolicy_update`.
- **Beyond the rows:** `posterior_update` (from `fwd_factor` and `fwdFree_update`),
  `memTicks_of_recordsView`, `Filter.history_isBayes`, `mass_fibre_occ` and
  `fibreMass_eq_table` (the fibre mass by the table evaluator), `augmentInfo_wf`,
  `Reality.perceives`.
- **Kernel:** `Forgetful` (the posterior depends on the own policy); `Coin` and `Reality`
  (below); a check of `gridFilter_isBayes` on three hypotheses and three readings.

*Tasks 5.5 and 5.6 (25 December 2026).* Two AI players use one likelihood and
share all their data. They hold the same belief about ϑ after every record exactly if their priors
are proportional on each set of hypotheses that some record leaves possible. "Every record" and
"proportional" have two exact readings, both proved (`agree_iff_propOn`, `agree_iff_scaledOn`,
`SafeAgents/Mind/ShareAgree.lean`); a mixed reading is false (`not_AgreeScaledClaim`). A common
prior is enough and not necessary; with two priors the beliefs can differ although everything is
shared (`ShareAgreeEx`).
*In the long run* **[Lean]** (`Trial/Mind/VersionsAgree*.lean`; 26 December 2026). Let the readings
be drawn independently from one law, which depends on the hypothesis, and let there be finitely many
hypotheses. The beliefs *merge* if their difference tends to 0 for each hypothesis (`Merge`). Under
each law that both players hold possible they merge almost surely, exactly if the first beliefs are
proportional on each set of hypotheses that give the readings the same law (`merge_iff_propOn`; with
"at least one of them holds possible" `merge_iff_scaledOn`). To merge is less than to agree: two
beliefs can merge and never be equal (`Coins.never_agree`). Under a law that neither of them holds
possible they need not merge (`not_mergeAnyway`), and also not if the law of the independent
readings changes from step to step (`not_independentIsEnough`). Open: infinitely many hypotheses,
and readings that depend on each other.

The power under uncertainty is the mean, under the AI player's credence, of a metric that is
computed for each hypothesis (`powerUnderCredence`, `Trial/Mind/HypothesesMean.lean`). If ϑ is
hidden from the humans too, the same metric is read on a second model (`HiddenStart.form`). For
goals that are sets of states, that model gives the same capability for one behaviour
(`gac_hidden`) and at most as much for the best behaviour (`hidden_best_le_mean`), if the root move
is not discounted and either is a waypoint move or no start state lies in the goal. For finitely
many such goals with one aim each it gives at most as much after the count with a natural exponent ζ
(`hidden_powerCount_le`); after the logarithm neither order holds in general
(`Landing.log_both_ways`, `Trial/Mind/HypothesesEx.lean`). For the count as
a function of given contributions the order holds for every real ζ ≥ 1 (`countReal_mean_le`,
`HypothesesReal.lean`). Goals that are sequences of waypoints are not done.

*Sharing as an event (task 5.5, second round).* Both characterisations of
agreement hold for the beliefs that the filter computes (`filter_agree_iff_propOn`,
`filter_agree_iff_scaledOn`, `Trial/Mind/ShareEvent.lean`). A sharing move has two variants.
(V), a record that is shown: the receiver's sensor returns the record that the sender holds at that
moment; the receiver's belief is then the belief given both records (`fwd_shown`). (M), a message:
the sensor returns an action of the sender, which the receiver reads under its own model of the
sender; the belief is reweighted by the probability of that action (`bayesStep_told`). If in this
model only one record can send the message, and the message changes nothing else, (M) and (V) give
the same belief (`told_eq_shown`). In the exact examples (`ShareEventEx.lean`) a wrong model of the
sender takes the credence of the true record from 9/20 to 0 (`wrong_model`), and an exchange of all
data changes two estimates of one person's power, from 33/20 and 29/20 to 43/24 and 17/11, so that
their distance grows from 1/5 to 65/264 (`sharing_moves_estimates`).

### The statements that stood with `sorry`

None is left. At the end of phase 2 seven statements stood with `sorry`, and three proofs rested on
them; all ten are proved since 25 December 2026, with the statements unchanged. In all but the last
row the form is well formed and the policy is a policy at every draw.

| Statement | File in `Trial/Mind/` | Further hypotheses |
|---|---|---|
| `occ_eq_pathLaw`, `fwd_eq_viewMass` | `BeliefPath.lean` | none |
| `bayes_pathConsistent`, `resetAt_pathConsistent` | `BeliefPath.lean` | none (each for the rule that it names) |
| `fwd_eq_fibre` | `BeliefOcc.lean` | the memory records the view (`RecordsView`) |
| `fibre_mass_le_one` | `BeliefOcc.lean` | the memory ticks (`MemTicks`) |
| `Filter.exact` | `BeliefExact.lean` | the filter is `IsBayes`, and its first meaning is the point mass at the start state |
| `fwd_factor` | `BeliefFactor.lean` | the sensor shows r its own play (`SeesOwnPlay`); the memory is written from the readings (`MemoryOf`); r's policy reads the memory and r's information only; the start belief lies within one memory |
| `posterior_update` | `BeliefFactor.lean` | those of `fwd_factor` for two policies that differ at r's moves only and both give the readings a mass that is not 0 |
| `perfectRecall_of_recordsView` | `BeliefRecall.lean` | the memory is the view, shown to r, and `SeesOwnPlay` |
| `perfectRecall_not_independence` | `RecallNotEnough.lean` | blind one-move game on route I: `PerfectRecall` and legal own-policy alternatives hold, but the normalised posterior depends on the mover's policy |

`Filter.history_exact` is the case of `Filter.exact` in which the memory is the list of readings.
In both the behaviour reads the world state, not the memory. If r's rule reads its belief, the
belief is still exact: if the sensor shows r its own play and the filter takes the action shown as
an input (`ownInput_bayes_isBeliefAt`, `InferenceBayes.lean`), or if r's self-model gives weight to
every action that the rule plays (`bayes_isBeliefAt_of_self`, `InferenceSelf.lean`).
The Markov property of the state with the memory (task 5.1) is `pathLawHist_withMind` and
`pathLawHist_eq_of_memAfter_eq` (`BeliefMarkov.lean`), for any semiring of weights and without the
rank law. The converse of the recall implication is false: on the blind one-move game of
`Forgetful`, the route I form has the core's `PerfectRecall` from the empty-memory start while
the normalised filter still depends on the mover's own policy (`perfectRecall_not_independence`,
`Trial/Mind/RecallNotEnough.lean`; Section 2.6, last point).

### Updating rules (ruling 54; it supersedes Section 7.2 for M1 and M2)

An updating rule is a parameter of the AI player: `UpdateRule` maps the model (form, full state
policy, sensor), a belief and a reading to a belief; `UpdateRule.run` folds it;
`Filter.Implements` says that a memory with a meaning carries a rule. Candidates: `bayes`
(normalised `bayesStep`), `noUpdate`, `predictOnly`, `resetAt b₀`, `partialBayes λ`. Candidate
axioms, each a `Prop`: `AgreesAtPositive` (M1 (a)), `ProductForm` (M1 (c)), `StaysProb`
(M1 (b), (d)), `OrderIndependent`, `PathConsistent` (the filter theorem as a property of a
rule), and `Filter.Ticks` on memories (M2 (c)). M1 and M2 are therefore no longer questions:
their options are axioms or readings, and the results say which candidates satisfy them.

| | AgreesAtPositive | ProductForm | StaysProb | OrderIndependent | PathConsistent |
|---|---|---|---|---|---|
| `bayes` | holds | holds | fails | holds | holds¹ |
| `resetAt b₀` | holds | holds | holds² | fails | holds¹ |
| `keepOld` | holds | holds | holds | fails | holds |
| `noUpdate` | fails | fails³ | holds | holds | fails |
| `predictOnly` | fails | fails³ | fails | holds | fails |
| `partialBayes (1/2)` | fails | fails³ | fails | not stated | not stated |

¹ through `fwd_eq_viewMass` (`BeliefPath.lean`). ² for a prior b₀ that is a probability. ³ from
`productForm_iff_agreesAtPositive`: for non-negative data the two axioms are equivalent for every
rule. Failures are counterexamples on `Forgetful`, by the kernel; those of `keepOld` and of
`resetAt` are in `Trial/Mind/VersionsKeepOld.lean`. Also proved: `partialBayes 1` and
`partialBayes 0` have the denotations of `bayes` and `predictOnly`; the history filter implements
`bayes` and ticks; a memory that some move keeps (the unit memory) does not tick. M2 (b) is the
definition of `IsBeliefAt` (the ratio of expected visits); `fibre_mass_le_one` carries `MemTicks`;
`Filter.exact` is stated without it. M2 (a) is not stated as a predicate. M3 is unchanged: exactness
is stated for one form.

*Keeping the old belief* **[Lean]** (`keepOld`, `Trial/Mind/VersionsKeepOld.lean`; 26 December
2026). After an observation that had the probability 0 the belief stays as it was. It keeps
probabilities, and it is Bayes' rule wherever that is defined (`keepOld_staysProb`,
`keepOld_agreesAtPositive`). `keepOld` and `resetAt` can depend on the order of two perceptions
although Bayes' rule does not, but in opposite cases: `keepOld` only if each perception alone is
possible and the two together are not (`keepOld_order`), `resetAt` only if one of them alone is
impossible (`resetAt_order`). Examples: `keepOld_not_orderIndependent`,
`resetAt_not_orderIndependent`.

### Differences from Sections 1 to 6

1. `SeesOwnPlay` is stated for every quadruple (e, y, a, x′), not only for moves; with it
   `fwdFree_update` is an equality of lists.
2. `fwd_factor` takes the procedure `pol` with `σ e y = pol (mem y) e (G.info r y)` at r's
   moves instead of `ReadsMind`, and well-formedness with legality at the draws (without them
   `fwdFree` can charge actions off the menu).
3. `normalise_zero` needs no non-negativity; `IsBeliefAt` and `Filter.exact` read the belief
   through `about : X → Y`; `withRoot` takes the root's information, rank, waiting law and flag.
4. `predictive_isProb` needs one more hypothesis: every counted reading is listed (otherwise the
   mass is below 1).
5. `FinModel K D` and `CodeSpec.Bundled C K D`, with D defaulting to `WaitLaw K`.
6. `gridFilter` is `Counts.learn.withMeaning`, on the states (ϑ, readings left) of `iidWorld`,
   the model given ϑ; the root gives the start belief (`fwd_withRoot`).
7. `Coin`: the state is (ϑ, throws left) and the faces are event types of the pre-event kernel.
   `reachableStates` sorts by well-founded recursion, which the kernel does not evaluate, so
   `reachableBeliefs` is not evaluated; the examples use explicit state lists checked by
   `closedB` and the table evaluator (`Staged.table_eq`), and count beliefs over the views.
   (14 December 2026: since ruling 76 `reachableStates` is a listing by rank that the kernel
   evaluates; the examples keep their lists.)
   The counts are checked `IsBayes` on `world` from the prior.
8. `Reality`: world states (ϑ, r₁, r₂, guess) with an enumeration, so `wfB` applies to the
   world; the forms with the mind get well-formedness from `withMind_wf` and `augmentInfo_wf`.
   Its code is the pair of counts; the memory on route I is the view. The search for
   `DecidableEq` of its state products exceeds the default size; one instance is stated.

### Results on the examples

- `Coin` (n = 3): `fwd` and `viewMass` agree on every view and state; the counts are `IsBayes`
  at every count of at most four throws; 8 views, 4 counts, 4 beliefs; the fibre of the unit
  memory has mass 5 = n + 2. n = 30: the posterior after 20 heads and 10 tails is
  59049/59050 for the bias 3/4, by `fwdNormal` (about 1 s). The likelihood of a count by the
  table at n = 30 (993 states) took about 35 s in the kernel and about 2.6 GB above the
  baseline; the file keeps n = 10 (4 heads: 42525/524288, about 2 s), smaller by a factor 3.
- `Reality`: a right guess has probability 3/4 under the procedure, 1/4 under the opposite
  one, 1/2 under the deviation to `false` after two readings `true`, 3/4 under a deviation at a
  tie, and 15/32 under `deviateAt` at one state; route M has 1 label at the AI player's move,
  route I has 4; the tree view of route I is well formed by `Resp.treeView_wf`.

### Choices to revisit

1. `UpdateRule` reads the model; candidate axioms quantify over well-formed forms, policies
   legal at the draws and non-negative beliefs; `OrderIndependent` assumes commuting forward
   steps.
2. The items of the list under Differences, 1, 2, 5 and 6.
3. Counts as `Multiset Ω` in `Code.lean` (the kernel evaluates the small check), as a pair of
   numbers in `Coin` and `Reality`.
4. `urnSpec` on the states (count, readings left), started at (c, N − |c|).
5. The table example of `Coin` at n = 10.

### Findings

1. Section 9, finding 1, holds: 1 label on route M, 4 on route I.
2. L14 holds on `Coin` at n = 30: the posterior by `fwdNormal` and the likelihood of a count by
   the table evaluator, with no listing of paths and no second definition of the path law; the
   agreement with `pathLawFrom` (`fwd_eq_viewMass`) is checked by the kernel at n = 3, and proved
   in general since 25 December 2026.
3. Finding 4 of Section 9 holds: the fibre of the unit memory has mass n + 2, so
   `fibre_mass_le_one` fails without `MemTicks`.
4. `Refers` through reachability from the start state: a code read at its own start state
   refers to itself (`refers_of_start`); so does every count under `urnSpec`
   (`urnSpec_refers_self`), and no well-founded order has `RefersBelow` for it. Section 3's
   "c refers to `learn c ω`" holds for reachability in at least one move.
5. AgreesAtPositive and ProductForm are one axiom for non-negative data; `resetAt b₀` satisfies
   ProductForm, StaysProb and PathConsistent together; `bayes` fails StaysProb.
6. L2 holds: forms with list memories get well-formedness from `augment_wf` and
   `augmentInfo_wf`, both above the core.
7. `reachableStates` is not evaluated by the kernel; explicit state lists with `closedB` replace
   it in the examples. (14 December 2026: since ruling 76 the kernel evaluates it; the examples
   keep their lists.)


## Exact beliefs at own draws (2 January 2027)

**Question.** What does `Mind.ExactAtDraws` mean as a conditional-law condition, and when can one
belief function be exact at every own draw? **Answer and formula.** Over a commutative semiring
with decidable label and state equality, for every form, policy, horizon and labelling,

    ExactAtDraws G σ r n x₀ T lab bel ↔
      ∀ k < T, DrawPosterior G σ r n x₀ k lab bel.

`DrawPosterior` says that each `bel l e` is a posterior of the pre-event-state image of the
labelled fibre of `ownDrawLaw k`. The equivalence needs no well-formedness, probability,
nonnegativity or positive-mass hypothesis, and zero-mass fibres need no special case. `drawFibre`
is the labelled, projected list fibre, `normalisedDrawBelief` normalises it, and `indexedDrawBelief`
uses the first label component to select the draw. Over the required ordered-field scalar, if the
label records the draw index on every charged point (`LabelsDrawIndex`), these normalised fibres
give an exact belief; in a well-formed model with a policy legal at its draws and `WaitWF D`,
`ownDrawLaw_isSubProb` supplies the nonnegativity.

The index condition cannot be dropped in general: the checked two-draw, constant-label example has
certain pre-event states `A` then `B`, and no belief function is exact at both draws
(`SafeAgents.Mind.UnindexedCounter.no_exactBelief`). What remains open is the bridge from the
memory produced by recursive `bayes` or `ownInput … bayes` to these indexed fibres:
`ownInput_bayes_isBeliefAt` is an occupation-measure theorem and does not prove that identity. The
macro relation and set-valued elimination parts of P07 are in `notes/active-inference.md`
Section 11c and `notes/aspiration.md` Section 10. *Names:* `exactAtDraws_iff_drawPosterior`,
`drawPosterior_normalisedDrawBelief`, `exactAtDraws_indexedDrawBelief_of_wf`,
`SafeAgents.Mind.UnindexedCounter.no_exactBelief`.
