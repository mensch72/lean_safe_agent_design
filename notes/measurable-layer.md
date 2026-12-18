# The measurable layer: specification of plan task 2.11 (draft, 18 December 2026)

Written before the trial file of the task (plan rule 35). The frame is the plan's task 2.11
(Section 7.4, Stage 2) and Stage 7 (tasks 7.1 to 7.6); the glossary (Section 4.2: pre-event
kernel, landing kernel, law of the waiting time, terminal state, discount rate, path law; Section
4.6: single-level model); Sections 5.1 (the measurable layer reads κ and O), 5.2 (path laws: "in
the measurable layer, they are finite compositions of Mathlib kernels, for example via
`partialTraj`"), 5.3 (per-rate kernels); principle 7 of Section 7.1 ("prove in the finite
layer"); the rows `Core/Measurable` and `Core/Agree` of Section 7.3; L1, L2, L4, L8, L16 and L17
with their tests and results; rulings 34 and 48 (`DECISIONS.md`); `notes/model-design.md`,
Sections 2.3, 2.13 and 2.14; question C25 (`notes/questions.md`); plan Section 6.2; the code
`SafeAgents/Core/Fin.lean`, `Core/Wait.lean`, `Core/Dist/`, `SafeAgents/Bridges/Mathlib.lean`,
`Trial/README.md`; Mathlib at the pinned revision: `Probability/Kernel/` (`Defs`, `Composition/`,
`Disintegration/`, `IonescuTulcea/PartialTraj.lean`, `IonescuTulcea/Traj.lean`). This note is
phase 1 of the step. It contains no Lean file. Phase 2 writes the trial file after the main
session has reviewed this note. Statements marked **[checked]** were compiled against the pinned
Mathlib in a scratch file outside the repository during phase 1 (Mathlib names and signatures
only; bodies there were partly `sorry`).

**What the task tests.** Not the measurable layer itself (Stage 7), but the vocabulary of the
finite core: which of its names and types a measurable counterpart built on
`ProbabilityTheory.Kernel` can use unchanged, which need a parallel declaration with the same name
in another namespace, which have no counterpart, and what in the core would have to change for
sharing to work (findings with the change they would need; no change is made here).

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. This
note states what can be shared and what cannot, with the reason, and never which design is
preferred. Where the trial must write one of several possible signatures, it writes the one that
shares most with the core, since sharing is what is tested; the others are named next to it
(Section 6.3).

**Words.** κ is the pre-event kernel with the wait, κ(x; dτ, de, dy) (glossary 4.2); R⁰ is its
image on E × X, the undiscounted pre-event kernel, which the finite core stores as `pre`; O is the
occupation kernel without a rate (ruling 34 (1)). A core declaration is *shared* if the measurable
declarations use it unchanged; *shared with a named property* if its type is used unchanged and
measurability is asked by a new predicate; *parallel* if the measurable layer declares the same
name in the namespace `SafeAgents.Measurable` with a type built on Mathlib's kernels; a *copy* is
a parallel declaration with the same body, needed only because the core's declaration takes the
finite form as an argument; *derived* if it is a field in the finite core and a definition from κ
in the measurable layer; *without counterpart* if no measurable declaration corresponds; *new* if
it exists only in the measurable layer. "Charged" (finite: listed with a non-zero weight) reads
"almost every" in the measurable layer.

Contents: 1. What the step delivers. 2. The core objects and their counterparts. 3. Agreement in
signature only. 4. The tests. 5. Scalars. 6. Open points. 7. What is not in this step.
8. Findings for the note of Checkpoint 2.

---

## 1. What the step delivers

One trial file, `Trial/Measurable/Signatures.lean`. It changes neither the core, nor
`SafeAgents/Bridges/Mathlib.lean`, nor another trial file. Imports: `SafeAgents.Bridges.Mathlib`
(the instances `NoWait` and `WaitWF` for `ProbabilityMeasure ℝ≥0`, `laplaceWeight`, the bridges
to `PMF`), `SafeAgents.Examples.Toy`, `Trial.Models.Discount` (`expFactor`), and from Mathlib
`Probability.Kernel.IonescuTulcea.PartialTraj`, `Probability.Kernel.Disintegration.Basic` and
`Probability.Distributions.Exponential`. An ordinary file imports these module files (L17)
**[checked]**.

Parallel declarations are in the namespace `SafeAgents.Measurable`, the namespace of the planned
module `Core/Measurable` (inside it `Measurable f` still names Mathlib's predicate **[checked]**).
The new bridges of the reference layer are in `SafeAgents` (`Meas.toMeasure`, `FinDist.toMeasure`,
`WaitLaw.toMeasure`), the two named properties of finite forms in `SafeAgents.EventGameForm`, the
toy model's image in `SafeAgents.Toy`. The names are proposals, fixed in phase 2 and entered in
`NAMES.md` by the main session.

**Marks.** *def*: a definition; its body may contain a `sorry` where a measurability obligation is
out of reach (allowed in `Trial/`), but its type must elaborate. *P*: proved in phase 2. *S*: a
statement that may stay `sorry` (rule 37); the agreement statements are the shape of task 7.2,
whose proofs are Stage 7. *copy*: a copy of a finite declaration (Section 2.2, item 6).
**[checked]**: its type elaborated in the scratch check.

**When a test passes** (as in `notes/steerability.md` and `notes/two-level-models.md`). A test
passes if its declarations elaborate against the core as it is; it fails if a declaration cannot
be written without a change of the core. A failure is a finding for the note of Checkpoint 2,
with the change it would need (Section 4).

### 1.1 Declarations of `Trial/Measurable/Signatures.lean`

The instance arguments `[MeasurableSpace X] [MeasurableSpace S.E] [MeasurableSpace S.A]` (and
`[MeasurableSpace S.B]` where information states are read measurably) stand beside `S : GameSig`;
the closed kernels also ask `[Countable S.E] [DiscreteMeasurableSpace S.E]` (a landing kernel per
event type is then jointly measurable in the event type).

**A. σ-algebras on types of the core** (Mathlib has none on `Option α` or `List α`
**[checked]**):

| Proposed name | Type, in words | Mark |
|---|---|---|
| `Move.toTuple` | the five components of a move, in X × E × X × A × X | def |
| `instMeasurableSpaceMove` | the σ-algebra on `Move S X` pulled back along `Move.toTuple` | def [checked] |
| `Move.measurableEquiv` | `Move S X ≃ᵐ X × S.E × X × S.A × X` | def, P |
| `List.toSigma`, `instMeasurableSpaceList` | the σ-algebra on `List α` pulled back along l ↦ ⟨l.length, l.get⟩ into `Σ n, Fin n → α` (Mathlib's instance on sigma types) | def [checked] |
| `measurable_cons` | (a, l) ↦ a :: l is measurable | P |

**B. The measurable form.**

| Proposed name | Type, in words | Mark |
|---|---|---|
| `EventGameForm S X` | structure with the fields `info : S.M → X → S.B`; `draw : Kernel X (ℝ≥0 × S.E × X)` (κ); `occ : Kernel X (ℝ≥0 × X)` (O); `land : S.E → Kernel (X × S.A) X`; `wp : S.E → X → Bool`; `rank : X → ℕ`. No law and no class is a field | def [checked] |
| `pre` | `Kernel X (S.E × X)`: the image of `draw` under the projection to (e, y), R⁰ | def [checked] |
| `holdKernel` | `Kernel (X × (S.E × X)) ℝ≥0`: Mathlib's `Kernel.condKernel` of `draw` with the wait moved last; asks `[StandardBorelSpace X] [MeasurableSpace.CountablyGenerated S.E] [IsFiniteKernel G.draw]` | def [checked] |
| `hold` | `Move S X → ProbabilityMeasure ℝ≥0`: `holdKernel` at (m.src, (m.e, m.y)); it reads neither the action nor the landing state | def [checked] |
| `draw_eq` | `draw` is the composition of `pre` and `holdKernel`, up to the order of the components (Mathlib's `Kernel.disintegrate`) | P |
| `weight` | for `δ : ProbabilityMeasure ℝ≥0 → K`, the weight `δ (G.hold m)` of a move | def [checked] |
| `infoAt`, `label`, `menuAt`, `labelOf`, `isDecision`, `decisionLabels`, `ownRecord` | the finite definitions, same bodies on `G.info` | copy |
| `IsTerminal` | `G.draw x = 0` (a proposition) | def |
| `RankLaw` | at almost every draw from x, for every action of the menu, almost every landing state has a lower rank than x | def [checked] |
| `WF` | structure: `draw_law : ∀ x, IsZeroOrProbabilityMeasure (G.draw x)`; at almost every draw (`∀ᵐ p ∂G.pre x`): `menu_ok` (menu not empty, no repetition), `chance_forced`, `land_prob` (`IsProbabilityMeasure` at every action of the menu); `rank_lt : G.RankLaw` | def |
| `MeasurableData` | `info i`, `wp e` and `rank` are measurable, and every fibre {b ∣ S.menu e b = l} is a measurable set | def |
| `OccAgrees` | property 2 of `notes/model-design.md`, Section 2.13: the image of `G.occ x` on the times is Lebesgue measure on [0, ∞) with the density s ↦ `G.draw x (Set.Ioi s ×ˢ Set.univ)`; Lebesgue measure on ℝ≥0 is `(volume : Measure ℝ).comap (↑)`, since Mathlib has no `MeasureSpace ℝ≥0` **[checked]** | def |
| `TimeConsistentWith M` | property 3 for a given family `M : ℝ≥0 → Kernel X X`: O is M_s ds, M_(s+t) = M_t ∘ M_s, and κ shifted by s is κ after M_s | def |
| `TimeConsistent` | ∃ M, `TimeConsistentWith M` (the reading in which M is determined by O for almost every s) | def |
| `InstantSubmoves`, `TimeInState t` | the finite named predicates read at almost every draw: a draw with wp false has τ = 0 and the next draw from the landing state has it as pre-event state; with the time `t : X → ℝ≥0` in the state, t y = t x + τ | def |
| `NoAccumulation σ hσ` | property 4: for every x and T, the probability under `pathTraj σ hσ n` that the n-th event comes before T tends to 0 as n grows | def |
| `noAccumulation_of_rankLaw` | under the rank law `NoAccumulation` holds, for every state policy legal at the draws | S |

**C. Policies** (the core's types at K := ℝ, Section 2.2, item 3):

| Proposed name | Type, in words | Mark |
|---|---|---|
| `Meas.toMeasure` | `Meas ℝ α → Measure α`: the sum over the support of `ENNReal.ofReal (d a) • Measure.dirac a` | def [checked] |
| `Meas.toMeasure_eq_toPMFReal` | for `h : Meas.IsProb d`: `d.toMeasure = (d.toPMFReal h).toMeasure` | P |
| `Meas.toMeasure_bind` | for non-negative d and k: the measure of `Meas.bind d k` is `Measure.bind` of the measures | S |
| `FinDist.toMeasure` | `d.toFinsupp.toMeasure` | def |
| `StatePolicy.MeasurableIn σ` | for `σ : StatePolicy S X ℝ`: `∀ e, Measurable fun y => (σ e y).toMeasure` | def [checked, variant] |
| `Profile.MeasurableIn π` | for `π : Profile S ℝ`: `∀ e, Measurable fun b => (π e b).toMeasure` | def |
| `lift_measurableIn` | measurable information maps and a measurable profile give a measurable state policy | P |
| `StatePolicy.toKernel σ hσ e` | `Kernel X S.A` | def |
| `lift`, `infoTuple`, `liftInfo`, `closeWith`, `AmbiguityObservesState`, `StatePolicy.OnMenu`, `StatePolicy.Legal`, `StatePolicy.ReadsInfo` | the finite definitions, same bodies | copy |
| `StatePolicy.LegalAtDraws σ G` | on the menu at every pair, a probability at almost every draw whose menu is not empty | def |

**D. Closed kernels, path laws, linear values.**

| Proposed name | Type, in words | Mark |
|---|---|---|
| `moveLawT σ hσ` | `Kernel X (ℝ≥0 × Move S X)`: the draw, the owner's action from σ, the landing; the wait kept beside the move (the plan's tuple (x, τ, e, y, a) with the landing) | def |
| `moveLaw`, `step` | `Kernel X (Move S X)` (the wait forgotten) and `Kernel X X` (the landing state) | def |
| `stepAt w σ hσ` | for `w : Move S X → ℝ`: `moveLaw` with the density `ENNReal.ofReal (w m)`, then the landing state | def |
| `discountedPre ω`, `discountedOcc ω` | R^ω and O^ω of plan Section 5.3: `draw` and `occ` with the density e^(−ωτ), then the projection; a metric's derived kernels | def |
| `discountedPre_eq` | R^ω is `pre` with the density of the Laplace weight of `holdKernel`: the per-rate kernel read from κ equals the weight per move read from `hold` | S |
| `pathLaw σ hσ n` | `Kernel X (List (Move S X))`: by recursion on the fuel, as the finite `pathLaw`: `[]` at terminal states (`Kernel.piecewise`), otherwise `moveLaw` composed (`⊗ₖ`) with the path law from the landing state, then cons | def [checked] |
| `pathLawFrom σ hσ hr` | for a measurable rank (`hr`): x ↦ `pathLaw σ hσ (rank x) x`, as a kernel | def |
| `pathLaw_isMarkov` | `G.WF` and `LegalAtDraws` give `IsMarkovKernel (pathLaw σ hσ n)` | S |
| `chain σ hσ`, `pathTraj σ hσ n` | the chain on Z := X ⊕ (ℝ≥0 × Move S X) (the start, then the timed moves; absorbing at terminal states), and `Kernel.partialTraj` of its time-homogeneous kernels from 0 to n, started at the state | def [checked] |
| `histOf`, `pathLaw_eq_pathTraj` | the history (list of moves) of a trajectory of the chain; `pathLaw σ hσ n` is the image of `pathTraj σ hσ n` under `histOf` | def, S |
| `linValue w σ hσ cm κ cont` | `X → ℝ` by the core's `rankFix` on the rank: the continuation value at terminal states, plus the integral under `moveLaw` of w m (cm m + κ m · v (m.dst)) | def [checked, variant] |
| `linValue_eq` | its defining equation under `RankLaw`, as the finite `linValue_eq` with integrals for expectations (`RankLocal` from the almost-everywhere rank law, by `integral_congr_ae`) | S |

**E. Agreement** (Section 3):

| Proposed name | Type, in words | Mark |
|---|---|---|
| `EventGameForm.HoldFactors G h` | for a finite form and `h : X → S.E → X → D`: every move of the form has the law `h m.src m.e m.y` | def [checked] |
| `EventGameForm.drawOnly_iff` | `G.DrawOnly ↔ ∃ h, G.HoldFactors h` | P |
| `EventGameForm.StillBetweenEvents G` | every charged draw from x has the pre-event state x (the state does not move during a wait) | def |
| `occStill κ` | `Kernel X (ℝ≥0 × X)`: O(x; ds, dz) = κ(x; (s, ∞) × E × X) ds δ_x(dz), the occupation kernel of a form whose state stays put between events | def |
| `occStill_agrees` | the form with `occ := occStill draw` satisfies `OccAgrees` | S |
| `ofFinite G μ h occ` | for `G : SafeAgents.EventGameForm S X ℝ D`, `μ : D → Measure ℝ≥0`, `h` as above and an occupation kernel: the measurable form with the discrete σ-algebra on X; `info`, `wp`, `rank` unchanged; `draw x` the bind of `(G.pre x).toMeasure` with (e, y) ↦ μ (h x e y) ⊗ δ_(e, y); `land e (y, a)` the measure of `G.land e y a`. Asks `[DiscreteMeasurableSpace X] [Countable S.A] [DiscreteMeasurableSpace S.A]` | def [checked] |
| `ofFinite_pre` | the R⁰ of the image is the measure of `G.pre x` | P |
| `ofFinite_wf` | `G.WF`, `HoldFactors G h`, and a probability μ (G.hold m) at every move give `(ofFinite G μ h occ).WF` | S |
| `ofFinite_hold` | for `[Countable X]` (then X is standard Borel, by Mathlib's `standardBorelSpace_of_discreteMeasurableSpace` **[checked]**): at every move of G, `hold` of the image is μ (G.hold m) | S |
| `ofFinite_moveLaw`, `ofFinite_pathLaw` | for one and the same `σ : StatePolicy S X ℝ`, legal at the draws: the measurable move law and path law of the image are the measures of the finite `moveLaw σ x` and `pathLaw σ n x` | S [checked, the second] |
| `ofFinite_linValue` | the measurable `linValue` of the image, with the weight `weight (fun μ => laplaceWeight ω μ)`, is the finite `linValue` with the weight `G.weight (fun l => laplaceWeight ω ⟨μ l, _⟩)` | S |
| `WaitLaw.toMeasure` | `WaitLaw ℝ → Measure ℝ≥0`: a fixed duration d the point mass at d, a clock Λ the exponential law (`expMeasure Λ` carried to ℝ≥0), a cut clock the exponential law conditioned on [0, d), a sequence the convolution (`Measure.conv`), a mixture the weighted sum | def |
| `WaitLaw.toMeasure_isProb` | a well-formed law gives a probability measure | S |
| `WaitLaw.ExactSurvival l`, `WaitLaw.laplaceWeight_toMeasure` | every cut piece `cut Λ d s` of a charged sequence has s = e^(−Λd); under it the Laplace weight of `toMeasure l` is `WaitLaw.discount ω (expFactor ω) l` (`notes/model-design.md`, Section 2.14, checked numerically there) | def, S |

**F. The toy model** (`SafeAgents/Examples/Toy.lean`):

| Proposed name | Type, in words | Mark |
|---|---|---|
| `Toy.holdFactors`, `Toy.stillBetweenEvents` | the toy's law of the waiting time depends on the event type only (no wait for the robot's sub-move, the fixed duration 1 otherwise), and every draw has the source state as pre-event state | P |
| `Toy.measurableGame` | `ofFinite (game.mapK (Rat.castHom ℝ))` with `WaitLaw.toMeasure`, the law by event type, and `occStill`, on `St` with the discrete σ-algebra | def |

Measures are not computable, so nothing is evaluated by the kernel; the toy is a test that the
chain of types from a model of the library to the measurable layer goes through.

---

## 2. The core objects and their counterparts

### 2.1 The table

| Core object | Measurable counterpart (Mathlib types and classes) | Status |
|---|---|---|
| `GameSig` (M, E, B, A, kind, owner, menu, decidable equality) | the same signature, with σ-algebras on E, A, B as instance arguments; the menu `S.menu e : S.B → List S.A` measurable in b (its fibres; `MeasurableData`) | shared with a named property |
| `Kind`, `GameSig.Label`, `GameSig.mover`, `believed`, `GameSig.withMemory` | unchanged | shared |
| `Move S X` | unchanged, with a σ-algebra by pull-back (new instance); the timed record of the plan is `ℝ≥0 × Move S X` | shared (new instance) |
| `EventGameForm S X K D` | `Measurable.EventGameForm S X` (fields `info`, `draw`, `occ`, `land`, `wp`, `rank`) | parallel |
| field `info` | the same type; measurability in `MeasurableData` | shared type |
| field `pre` (R⁰) | `Kernel X (S.E × X)`, the image of κ | derived (same meaning) |
| field `land` | `S.E → Kernel (X × S.A) X` | parallel |
| field `hold` | `Move S X → ProbabilityMeasure ℝ≥0`: the conditional law of τ given (x, e, y), by `Kernel.condKernel` (standard Borel X, finite κ) | derived; reads the draw only |
| field `wp` | the same type; measurability in `MeasurableData` | shared type |
| field `rank` | the same type; measurability in `MeasurableData` | shared type |
| (none) | `draw`: κ, `Kernel X (ℝ≥0 × S.E × X)`, zero or a probability at every state | new |
| (none) | `occ`: O, `Kernel X (ℝ≥0 × X)`; s-finite, not finite (its mass is the mean wait) | new |
| `NoWait`, `WaitWF` | the instances for `ProbabilityMeasure ℝ≥0` (point mass at 0; every measure well-formed) | shared (instances exist) |
| `WaitLaw`, `WaitPiece`, `WaitLaw.discount`, `weightOf` | the finite family stays; its measure `WaitLaw.toMeasure` | finite only; denotation new |
| `laplaceWeight`, `ProbabilityMeasure.fixedWait` and their six lemmas | unchanged | shared |
| `EventGameForm.weight` | the same shape, `(D → K) → Move S X → K` with D := `ProbabilityMeasure ℝ≥0`, on the derived `hold` | copy |
| `DiscountRule S X K` (trial) | the type at K := ℝ (over ℝ the factor function is the one the rate gives, `DiscountRule.Fits`); its weight is `laplaceWeight` of the rate at the source | shared type; weight parallel |
| `infoAt`, `label`, `menuAt`, `labelOf`, `isDecision`, `decisionLabels`, `ownRecord`, `AmbiguityObservesState` | the same bodies on `G.info` | copy |
| `endState` | unchanged (it does not take the form) | shared |
| `isTerminal` (a Boolean: no listed draw) | `IsTerminal x : Prop := G.draw x = 0` | parallel; agrees for well-formed forms (`WF.pre_mass`) |
| `IsMove`, `moves`, `IsHistory`, `histories`, `mem_histories` | none: a single move has measure zero in general; statements over `IsMove` become statements at almost every draw | without counterpart |
| `RankLaw` | at almost every draw and landing | parallel |
| `WF` (seven clauses) | `WF`: κ zero or a probability (`IsZeroOrProbabilityMeasure` at every x, nothing to ask of non-negativity); the menu, chance and landing clauses at almost every draw; `hold_wf` is true of every probability measure | parallel |
| `wfB`, `wfB_iff`, `Decidable G.WF`, `Enum`, `noAbsentMindednessB` | none | without counterpart |
| `NoAbsentMindedness`, `PerfectRecall`, `TreeShaped`, `WaypointBeforeEnd` | statements about histories at almost every path | not in this step |
| `InstantSubmoves`, `TimeInState` | at almost every draw; `TimeInState` reads t y = t x + τ, where the finite one reads the landing state (`t m.dst − t m.src`) | parallel |
| `DrawOnly` | holds by construction (the derived `hold` reads the draw only) | without counterpart (automatic) |
| `Profile S K` and its `update`, `pure`, `OnMenu`, `Legal`, `first`, `first_legal` | the same type at K := ℝ; `Profile.MeasurableIn` | shared with a named property |
| `StatePolicy S X K`, `update`, `updateGroup`, `mapK` | the same type at K := ℝ; `StatePolicy.MeasurableIn`, `toKernel` | shared with a named property |
| `StatePolicy.OnMenu`, `Legal`, `ReadsInfo` | the same bodies on the measurable form | copy |
| `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`, `UncorrelatedAtDraws` | a probability at almost every draw | parallel |
| `InfoPolicy S K`, `Uncorrelated` | the same type at K := ℝ; measurability is asked of its lift, so `Option S.B` needs no σ-algebra | shared |
| `lift`, `infoTuple`, `liftInfo`, `closeWith`, `readsInfo_iff` | the same bodies on `G.info` | copy |
| `moveLaw`, `moveLawAt`, `step`, `stepAt` | `Kernel X (Move S X)`, `Kernel X X`; the weight as a density (`Kernel.withDensity`, which asks `IsSFiniteKernel`) | parallel |
| (none) | `moveLawT`, the move with its wait | new |
| `pathLaw`, `pathLawFrom` | `Kernel X (List (Move S X))` with the σ-algebra of group A; `pathTraj` by `Kernel.partialTraj` | parallel (same type of histories) |
| `prefixMass`, `moveWeight`, `pathWeight`, `PrefixWeightAgrees` | the mass of a cylinder; weights of single moves have no counterpart (densities) | not in this step |
| `UnitWeight` | at almost every move | parallel |
| `Staged`, `Staged.value`, `Local`, `withChoice`, `Staged.linear`, the table evaluator | `Staged` takes the finite form as a parameter (its fields need only S and X) | without counterpart in this step (Section 2.2, item 7) |
| `rankFix`, `RankLocal`, `rankFix_eq`, `rankFix_unique` | unchanged: the measurable `linValue` is `rankFix` of an integral | shared |
| `linSolve`, `linStep`, `RankDecreasing`, `Kern`, `elimKernel`, lumping | finite reference kernels | without counterpart |
| `linValue`, `linConst`, `linKernel`, `linValue_eq` | `linValue` through `rankFix`, with integrals | parallel |
| `mapK` and the transfer lemmas | none: the measurable layer is over ℝ | without counterpart |
| `Meas`, `FinDist`, `FinKernel` | Mathlib's `Measure` and `Kernel`; `Meas.toMeasure`, `FinDist.toMeasure` | replaced; denotation new |
| `Meas.toPMF`, `toPMFReal`, `toPMFOption`, `toPMFKernel`, `toPMFOption_bind`, `stepAtPMF` | the start of the agreement (Section 3) | shared |

### 2.2 Reasons

1. **The signature.** `GameSig` is used unchanged; its types are terms of `Type`, so the
   σ-algebras stand beside it as instance arguments, `[MeasurableSpace S.E]` and so on
   **[checked]**. The core puts decidable equality inside the signature (`decE` and the others
   with `attribute [instance]`); a measurable extension of `GameSig` with σ-algebra fields is the
   other possibility (Section 6.3, item 3). Menus stay finite lists (L3; Section 6.1), so the
   action type needs a σ-algebra only for the record of a move, and every law of an action is
   finitely supported.
2. **The form: κ, not `pre` and `hold`.** Ruling 34 (1), plan Section 7.3 and task 7.1 decide that
   the measurable layer reads κ, the joint law of (τ, e, y), and O. The finite core stores R⁰
   (`pre`) and a law of the wait for every whole move (`hold`), because in a coarse model the
   duration may depend on the action and the landing state (ruling 20 (i)). In the measurable
   layer `pre` is the image of κ (the same meaning, R⁰), and `hold` is the conditional law of τ
   given (x, e, y), which `Kernel.condKernel` gives for a standard Borel X, a countably generated
   E and a finite κ **[checked]**. It reads the draw only, as `notes/model-design.md`, Section
   2.13, says ("its law given the move is its law given (x, e, y)"). So the finite `hold` has a
   measurable counterpart with the same name and type only for forms with `DrawOnly`; a finite
   form whose wait reads the action or the landing is not the image of a measurable form without
   a refinement of its moves (Section 3; question Q2).
3. **Policies are shared.** A policy reads labels or states and returns a finitely supported law on
   a finite menu, so `Profile`, `StatePolicy` and `InfoPolicy` at K := ℝ serve the measurable layer
   unchanged; measurability in the state or the information state is a named property, stated for
   the denoted measure (it then needs no countability of the actions). The lift of a joint policy
   is measurable if its state policy is; a σ-algebra on the tuples `S.M → Option S.B` is not
   needed, which matters because Mathlib has none on `Option`.
4. **Laws.** The finite laws hold at charged draws; the measurable ones at almost every draw (plan
   Section 5.1: "a law about transitions is required only of transitions of non-zero weight").
   "Terminal or mass one" is Mathlib's class `IsZeroOrProbabilityMeasure` at every state
   **[checked]**; the kernel class `IsZeroOrMarkovKernel` asks it of the whole kernel (zero
   everywhere or Markov everywhere) and does not fit. Mathlib has no class of sub-probability
   kernels: `IsSubProb` becomes the predicate ∀ x, κ x univ ≤ 1 beside `IsFiniteKernel`.
   Laws stay separate predicates (L7), since Mathlib's laws are classes of propositions on a
   `Kernel`. Two things differ from the finite core: a `Kernel` carries its measurability in its
   type, so every kernel built from shared data takes a measurability proof (`toKernel σ hσ`); and
   some constructions ask a finiteness class as an instance argument (`condKernel` asks
   `IsFiniteKernel`, `Kernel.withDensity` asks `IsSFiniteKernel` **[checked]**), so the derived
   `hold` and the discounted kernels are defined only under a law. No definition of the finite
   core needs a law.
5. **Path laws.** The finite histories are `List (Move S X)`. Mathlib has no σ-algebra on `List`
   or `Option` **[checked]**; the trial pulls one back to `Σ n, Fin n → α`, so that the measurable
   path law has the finite type of histories and is defined by the same recursion. The route of
   plan Section 5.2, `Kernel.partialTraj`, gives laws on fixed-length trajectories
   `Π i : Iic n, Z` of a family indexed by ℕ, from a kernel on the past; the chain runs on
   Z := X ⊕ (ℝ≥0 × Move S X), since Mathlib has a σ-algebra on sums **[checked]**. Its codomain
   depends on n, so `pathLawFrom`, whose fuel is the rank of the start state, is a kernel only into
   a type that does not depend on n (the lists) or into infinite sequences (`Kernel.traj`, which
   asks `IsMarkovKernel` of every step). Under the rank law the chain is absorbed after `rank x`
   steps, so no infinite path space is needed (plan Section 5.2).
6. **Copies.** Fifteen definitions of the core read only the information map, the menu or the law
   of a move but take the finite form as an argument (group B and C copies, and `weight`). The
   measurable layer must copy them. Dot notation does not help: for a shared type the field
   notation looks in the core's namespace, so `σ.OnMenu G` with a measurable G resolves to the
   finite `StatePolicy.OnMenu` and fails; the copy is reached only by its full name
   **[checked]**. Sharing them without copies needs a change of the core (Section 4, M3).
7. **The recursion on the rank.** `rankFix` and `RankLocal` are generic in the states and the
   values and are shared: a measurable linear value is `rankFix` of an integral, and its locality
   follows from the rank law at almost every landing by `integral_congr_ae` **[checked, variant]**.
   `Staged G β γ δ` takes the finite form as a parameter although its three fields need only S and
   X; G enters only `Staged.Local`, `withChoice`, `Staged.linear` and the table check. A
   measurable staged recursion (minima and maxima over the menu, for responsibility and
   capabilities) would therefore be a parallel structure; sharing it needs `Staged` parameterised
   by S and X with the form an argument of `Local` (not tested here).
8. **Weights and discounting.** The weight of a move is shared in shape (`weight δ`, with δ the
   Laplace weight `laplaceWeight ω` of the bridge). The per-rate kernels of plan Section 5.3 are
   read in the measurable layer from κ and O directly, with the density e^(−ωτ) (`discountedPre`,
   `discountedOcc`), and `discountedPre_eq` states that this agrees with the weight per move: the
   statement of task 7.2 that "a metric's discounted kernels are derived on both sides".
9. **The four named properties of κ and O** (`notes/model-design.md`, Section 2.13) have no finite
   counterpart. Property 1 (measurability) is in the type (`Kernel`). Property 3 has two readings,
   M a datum or M determined by O (question Q1); both are written. Property 4 (no accumulation of
   events) holds for every form with the rank law, since a play has at most `rank x` moves; it has
   content only for a model before its cut after n events, which has no rank, so it is a property
   of the kernels and a policy through the n-step laws, not of the cut form.

---

## 3. Agreement in signature only (the shape of task 7.2)

Task 7.2: "the finite layer is the discrete case of the measurable layer (for real scalars), via
the pre-event kernel and the occupation kernel; a metric's discounted kernels are derived on both
sides". In signature:

```
ofFinite (G : SafeAgents.EventGameForm S X ℝ D) (μ : D → Measure ℝ≥0)
    (h : X → S.E → X → D) (occ : Kernel X (ℝ≥0 × X)) : Measurable.EventGameForm S X
```

with `draw x = ∫ (e, y) ↦ μ (h x e y) ⊗ δ_(e, y) d(G.pre x)`, the landing kernels and the data
`info`, `wp`, `rank` carried over, and the statements `ofFinite_pre`, `ofFinite_wf`,
`ofFinite_hold`, `ofFinite_moveLaw`, `ofFinite_pathLaw`, `ofFinite_linValue` and
`discountedPre_eq` of Section 1.1 (S). The form of `ofFinite_pathLaw` elaborated **[checked]**.
What the shape shows:

- **One state policy on both sides.** The finite and the measurable path laws are taken under the
  same `σ : StatePolicy S X ℝ`; nothing is translated between the layers.
- **The law of the wait.** `D` is the core's parameter (ruling 48), and μ gives its measure: the
  coercion for `D := ProbabilityMeasure ℝ≥0` (the instance of `Bridges/Mathlib.lean`), and
  `WaitLaw.toMeasure` for the finite family. The image needs `HoldFactors G h`, that is `DrawOnly`
  (`drawOnly_iff`): κ holds the law of τ given (x, e, y) and no law of a whole move.
- **The occupation kernel.** A finite form has no O (rulings 1 and 7). Where the state does not
  move between events (`StillBetweenEvents`), O is `occStill κ` and the agreement of property 2
  holds (`occStill_agrees`); otherwise the finite form does not say where the state is during a
  wait, and O is an input of `ofFinite` (question Q3).
- **The σ-algebra.** The image carries the discrete σ-algebra on X, on which every map is
  measurable (`Measurable.of_discrete` **[checked]**). It is standard Borel exactly for countable X
  (Mathlib's `standardBorelSpace_of_discreteMeasurableSpace`), so the statements that read the
  conditional law (`ofFinite_hold`, `ofFinite_linValue` with weights) ask `[Countable X]`, while
  the core allows any type of states (L2; question D6). The landing kernel is jointly measurable in
  (y, a) for countable discrete actions.

**The bridges it starts from.** The denotation `FinDist.toFinsupp` (reference layer, L1), then:
`Meas.toPMFReal` (a real probability measure is a `PMF`) with Mathlib's `PMF.toMeasure`, to which
the new `Meas.toMeasure` is equal on probabilities (`Meas.toMeasure_eq_toPMFReal`);
`Meas.toPMFOption_bind`, the model for `Meas.toMeasure_bind` (composition agrees); and for the
waits the instances `NoWait` and `WaitWF (ProbabilityMeasure ℝ≥0)` with `laplaceWeight` and its
lemmas. `Meas.toPMFOption` and `EventGameForm.stepAtPMF` are not used: a Mathlib measure may have
mass below one, so the absorbing state `none` is not needed, and `Option` has no σ-algebra in
Mathlib. The new bridge is a sum of point masses with the weights `ENNReal.ofReal`, which is
additive on non-negative numbers only, so its agreement lemmas ask non-negativity, which `WF` and
legality give.

---

## 4. The tests

What result of phase 2 shows that the layers share their vocabulary, and what shows that the core
must change. Each test is read off the trial file; the outcome is reported, never decided.

| Test | Passes if | Fails if; the change of the core it would need |
|---|---|---|
| M1. Shared types | every declaration of Section 1.1 elaborates with `GameSig`, `Kind`, `Move`, `Profile`, `StatePolicy`, `InfoPolicy`, `NoWait`, `WaitWF`, `endState`, `believed`, `rankFix`, `RankLocal`, `laplaceWeight` unchanged | one of them needs a new field, parameter, universe or instance; the change is that field or parameter (for the σ-algebras: fields of `GameSig`, as for decidability) |
| M2. Derived fields | `pre`, `hold` and `weight` are definitions from κ with the finite meanings, and `weight` has the finite shape `(D → K) → Move S X → K` at D := `ProbabilityMeasure ℝ≥0` | the law of the wait cannot be typed as a function of moves; then either the measurable form stores a law per move (against ruling 34 (1) as written), or the finite `hold` is restricted to draws (against ruling 20 (i)) |
| M3. Copies | measured, not passed or failed: the number of copies (expected 15, Section 2.2, item 6) and whether any copy needs a body other than the finite one | a copy needs another body; sharing without copies needs the core's definitions on the information map (or on a base structure with `info`, `wp`, `rank` that both forms extend), and the predicates that relate a shared policy to a form in the form's namespace (`G.LegalAtDraws σ` rather than `σ.LegalAtDraws G`) |
| M4. Laws | every clause of the finite `WF` has one clause of the measurable `WF`, read at almost every draw, and `ofFinite_wf` elaborates | a clause needs a hypothesis that the finite form cannot state |
| M5. Path law | `pathLaw` has values in `List (Move S X)` and is defined by the finite recursion; `pathLaw_eq_pathTraj` elaborates (the route of plan Section 5.2) | the recursion cannot be typed with Mathlib's kernels; then the histories of the core would need a fixed-length or padded type |
| M6. Agreement | `ofFinite_moveLaw`, `ofFinite_pathLaw`, `ofFinite_linValue` elaborate for one state policy on both sides | a policy must be translated between the layers |
| M7. Toy | `Toy.measurableGame` elaborates; `Toy.holdFactors` and `Toy.stillBetweenEvents` are proved | the toy needs a hypothesis it does not satisfy |

---

## 5. Scalars

- **Finite core:** a generic ordered field K, a semiring where nothing else is needed (plan Section
  8.1, rule 1). No measurable declaration is over K: Mathlib's measures and kernels take values in
  ℝ≥0∞.
- **Waits:** ℝ≥0 (plan Section 7.3: kernels "into ℝ≥0 × E × X"; the instance `ProbabilityMeasure
  ℝ≥0`). Lebesgue measure on ℝ≥0, for O and its agreement, is the pull-back of `volume` on ℝ.
- **Shared policies and the image of a finite form:** K := ℝ (task 7.2 "for real scalars"; the
  bridges `toPMFReal`, `toPMFOption`, `stepAtPMF` are over ℝ). Weights enter measures by
  `ENNReal.ofReal`, so the agreement lemmas ask non-negativity. With K := ℝ≥0 the coercion into
  ℝ≥0∞ is a semiring homomorphism and no such hypothesis is needed (the bridge `Meas.toPMF` is over
  ℝ≥0); but there is no ring homomorphism from ℚ to ℝ≥0, and the examples are over ℚ.
- **Weights, rates, values:** ℝ (`laplaceWeight : ℝ → ProbabilityMeasure ℝ≥0 → ℝ`); densities
  e^(−ωτ) by `Real.exp` and `ENNReal.ofReal`; linear values in ℝ by Bochner integrals, which are 0
  for integrands that are not integrable (Mathlib's convention), so statements on values carry
  integrability hypotheses. Counts need not be bounded (plan Section 5.3); for them values in
  ℝ≥0∞ with `lintegral` are the other possibility (Section 6.3, item 8).
- **Casts.** From an example over ℚ: `mapK (Rat.castHom ℝ)` (the core's change of scalars, for the
  finite family of laws), then `Meas.toMeasure`. From a generic K there is no map into ℝ (a
  non-Archimedean field has none); an Archimedean ordered field has Mathlib's ordered ring
  homomorphism into ℝ (`LinearOrderedField.inducedOrderRingHom`), and the core's `mapK` then
  carries a form over it to ℝ. Results of the finite layer over K reach the measurable layer only
  through ℝ.
- **Count and occupation kernels** (plan Section 6.2: one carrier for probability,
  sub-probability and count kernels): they have no image in `PMF`, but they are Mathlib kernels,
  finite and s-finite respectively, and the measurable layer holds them as such.

---

## 6. Open points

### 6.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| What the measurable form stores | κ (with the wait) and O, landing kernels, information maps, flags, rank; R⁰ and the law of the wait are derived | ruling 34 (1); plan Section 7.3, task 7.1 (decided, not open) |
| Type of waiting times | ℝ≥0 | plan Section 7.3; `Bridges/Mathlib.lean` (ruling 48) |
| Menus | finite lists of a shared action type, as in the finite layer | L3; `notes/model-design.md`, Section 2.13 (held actions in the finite set of modes; the mover "chooses from its menu ... as in the finite layer") |
| Terminal states | κ x = 0 | plan Section 5.1 ("no draw"); L4, core-design question 2 |
| Laws about transitions | at almost every draw and landing | plan Section 5.1 ("only of transitions of non-zero weight") |
| Path laws | finite compositions of kernels, no infinite path space | plan Section 5.2 |
| Standard Borel spaces | asked only by the statements that read conditional laws | `notes/model-design.md`, Section 2.13 ("asked because conditional laws are needed") |
| Named properties of κ and O | separate predicates, asked by the statements that need them | L7; `notes/model-design.md`, Section 2.13 |
| Scalars of the agreement | ℝ | plan task 7.2; Section 8.1, rule 1 |
| Diffusions | admitted as assumed kernels: the structure accepts any κ and O | ruling 34 (3) |

### 6.2 Questions without a working default (rule 36)

None of them blocks phase 2: the trial writes each reading as a declaration of its own, or takes
the undecided datum as an argument.

- **Q1. Time consistency: is M_s a third kernel?** `notes/model-design.md`, Section 2.13, leaves
  open whether the core takes the family M_s (the law of the state at time s before the next
  event) as a datum, or states time consistency with M determined by O for almost every s. The
  trial writes both (`TimeConsistentWith M`, `TimeConsistent`). Only Stage 7 (task 7.1) depends on
  the answer.
- **Q2. Task 7.2 for finite forms whose wait reads the action or the landing.** The measurable form
  of ruling 34 (1) holds no law of a whole move, so such forms (ruling 20 (i), coarse models) are
  not images of measurable forms as they stand. The options: (a) task 7.2 states the agreement for
  forms with `DrawOnly` only; (b) through a refinement that splits each such move into an
  instantaneous sub-move of the action and a timed chance move whose draw carries the joint law of
  the wait and the landing (the path laws then agree after merging pairs of moves); (c) the
  measurable form also stores a law of the wait for every move. The plan's wording ("the finite
  layer is the discrete case of the measurable layer") does not say which; phase 2 states (a),
  the only one that the types allow without new constructions.
- **Q3. Where the occupation kernel of a finite form comes from.** Task 7.2 relates the layers "via
  the pre-event kernel and the occupation kernel", but a finite form has none. The options: (a)
  the forms whose state does not move between events, with `occStill`; (b) O given with the finite
  form, as an input of the agreement. `ofFinite` takes O as an argument, and `occStill` is one
  value of it.

### 6.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The file `Trial/Measurable/Signatures.lean`, the namespace `SafeAgents.Measurable`, the bridges
   in `SafeAgents`.
2. The field names `draw` for κ ("the draw: (τ_n, e_n, y_n) ∼ κ(x_n; ·)", plan Section 5.1) and
   `occ` for O, with `pre` and `hold` derived with their finite meanings. Naming the field of κ
   `pre` would give `pre` two meanings (R⁰ in the finite layer, κ in the measurable one). `occ`
   was the name of the finite occupation field per rate, which the batch removed.
3. The σ-algebras on E, A, B as instance arguments beside the signature, not fields of an
   extension of `GameSig`.
4. `land : S.E → Kernel (X × S.A) X` (the order y, a of the finite field). The alternative
   `S.E → S.A → Kernel X X` needs no σ-algebra on the actions for the dynamics, since menus are
   finite.
5. The σ-algebra on `Move S X` by pull-back; on `List α` by pull-back to `Σ n, Fin n → α`, an
   instance on a Mathlib type that would clash with one that Mathlib may add later; the chain of
   `partialTraj` on a sum type rather than on `Option`.
6. The shared policies at K := ℝ, not ℝ≥0.
7. Measurability of a policy as measurability of its denoted measure in the state.
8. Values of linear metrics in ℝ by Bochner integrals, not in ℝ≥0∞.
9. `ofFinite` with the discrete σ-algebra on X and countable discrete actions; μ with values in
   measures, its probability asked by `ofFinite_wf`.
10. `HoldFactors` and `StillBetweenEvents` as named properties of finite forms, in the trial.

---

## 7. What is not in this step

- The measurable layer itself (Stage 7): `Core/Measurable` and `Core/Agree`; the proofs of the
  agreement statements (task 7.2); flows with hazards and guards and the proof that they give κ
  and O with properties 1 to 4 (task 7.3); the truncation bounds (task 7.4); long-term power over
  real time (task 7.5); diffusions (task 7.6).
- The refinement of question Q2 (b); the measurable staged recursion (minima and maxima over the
  menu, `withChoice`), set-valued recursions; the label condition and recall on measurable
  histories; reach probabilities of prefixes; goals in the measurable layer (cylinder sets, plan
  Section 5.5); beliefs and filters on measurable spaces (the measurable part of `Models/Agents`,
  Stage 8); hierarchies across the two layers (Stage 6).
- Any change of the core, of `Bridges/Mathlib.lean`, of other trial files; the entries in
  `Trial/README.md`, `NAMES.md` and the audit, which the main session makes.

**Size of phase 2 (estimate).** About 70 declarations (about 15 of them copies) and 500 to 700
lines. Most statements are S. The work lies in the measurability obligations inside definitions
(a `Kernel` carries its measurability): the σ-algebra on lists and `measurable_cons`, the
recursion of `pathLaw` (the set of terminal states, the pull-back along the landing state),
`ofFinite`, `WaitLaw.toMeasure`. One working run of an agent. The imports compile from Mathlib's
cache (the scratch check with them took about 30 s).

---

## 8. Findings for the note of Checkpoint 2

1. **Task 7.2 and ruling 20 (i).** With κ as the datum (ruling 34 (1)), the law of the wait of a
   measurable move reads (x, e, y) only, as `notes/model-design.md`, Section 2.13, says. The
   finite layer is therefore the discrete case of the measurable layer only for forms with
   `DrawOnly`; a finite form whose wait reads the action or the landing (coarse models, ruling 20
   (i)) has no image without a refinement of its moves (question Q2).
2. **The occupation kernel of a finite form.** A finite form determines O only if its state does
   not move between events (every charged draw from x has the pre-event state x); otherwise O is
   an input of the agreement (question Q3).
3. **`NAMES.md`, row κ** ("pre-event kernel of the measurable layer; finite layer `pre`"): the
   finite `pre` is R⁰, the image of κ on E × X; the finite counterpart of κ is the pair `pre`,
   `hold`, and only under `DrawOnly`.
4. **Mathlib at the pinned revision** (L8): it has everything the signatures need
   (`Kernel.partialTraj`, `Kernel.traj`, `Kernel.condKernel`, `Kernel.disintegrate`,
   `IsZeroOrProbabilityMeasure`, `standardBorelSpace_of_discreteMeasurableSpace`, `expMeasure`,
   `Measure.conv`), but no σ-algebra on `Option` or `List`, no `MeasureSpace ℝ≥0` and no class of
   sub-probability kernels. The core's histories are lists and the bridge `toPMFOption` uses
   `Option`; the trial pulls a σ-algebra back for lists and does not need `Option`.
5. **L2 and question D6.** The image of a finite form carries the discrete σ-algebra and is
   standard Borel only for a countable type of states, so the statements of task 7.2 that read
   conditional laws ask `Countable X`, although the core allows any type.
6. **Layout (plan Section 7.3, L16, question D5).** The instances `NoWait` and `WaitWF` for
   `ProbabilityMeasure ℝ≥0` and `laplaceWeight` are in `Bridges/Mathlib.lean`, above the core. The
   derived law of the wait of `Core/Measurable` has that type and `Core/Agree` reads the Laplace
   weight, so these declarations would move into the core, or the two modules would sit above
   `Bridges/Mathlib`, against "`Core/` imports only Mathlib and other files of `Core/`".
7. **Sharing by copies.** Fifteen definitions read only the information map, the menu or the law
   of a move but take the finite form; the measurable layer copies them, and dot notation on a
   shared type reaches only the core's version **[checked]**. `Staged` takes the finite form as a
   parameter although its fields need only the signature and the states. The changes that would
   share them are named under test M3 and in Section 2.2, item 7.
8. **No accumulation of events** (property 4 of `notes/model-design.md`, Section 2.13) holds for
   every form with the rank law; it is a property of the kernels before the cut after n events,
   stated through n-step laws.
9. **Count and occupation kernels** (plan Section 6.2) have no `PMF` image but are Mathlib
   kernels (finite, s-finite); the measurable layer holds them without an absorbing state.
10. **L7 carries over with one difference.** Laws stay separate predicates, but Mathlib's `Kernel`
    carries measurability in its type, and `condKernel` and `withDensity` take finiteness classes
    as instance arguments, so some derived data of the measurable layer exist only under a law.
11. **Positive results expected of phase 2.** The signature, moves, profiles, state policies,
    joint policies, the two classes of ruling 48 with their instance for probability measures,
    the Laplace weight and the recursion on the rank are shared unchanged; the agreement is
    stated for one and the same state policy in both layers.

---

## 9. Result (18 December 2026)

Phase 2 wrote `Trial/Measurable/Signatures.lean` (859 lines) in the order of Section 1.1, groups
A to F. It checks with `lake env lean` and builds with `lake build Trial.Measurable.Signatures`;
the only warnings are the 14 `sorry` of Section 9.2, all in statements marked S. No definition
contains a `sorry`, and every statement marked P is proved. The file has 112 declarations: 82
named in Section 1.1 and 30 helpers (Section 9.3, item 1), against the estimate of about 70
declarations and 500 to 700 lines (Section 7). The core, `SafeAgents/Bridges/Mathlib.lean` and
the other trial files are unchanged.

### 9.1 The tests

| Test | Result | Declarations that show it |
|---|---|---|
| M1. Shared types | passed | Every declaration elaborates with `GameSig`, `Kind`, `Move`, `Profile`, `StatePolicy`, `InfoPolicy`, `believed`, `WaitWF`, `rankFix` and `laplaceWeight` unchanged; the σ-algebras on E, A, B stand beside the signature as instance arguments. `NoWait`, `endState` and `RankLocal` are shared by type but read by no declaration of the file (`RankLocal` would be read by the proof of `linValue_eq`). |
| M2. Derived fields | passed | `pre` (the image of κ), `holdKernel` and `hold` (Mathlib's `Kernel.condKernel`), `weight` of type `(ProbabilityMeasure ℝ≥0 → K) → Move S X → K`; `draw_eq` is proved from Mathlib's `Kernel.disintegrate`. `hold` and `weight` exist only under `[StandardBorelSpace X] [MeasurableSpace.CountablyGenerated S.E] [IsFiniteKernel G.draw]`. |
| M3. Copies | measured: 16 | 15 copies with the finite bodies unchanged (7 in group B: `infoAt`, `label`, `menuAt`, `labelOf`, `isDecision`, `decisionLabels`, `ownRecord`; 8 in group C: `lift`, `infoTuple`, `liftInfo`, `closeWith`, `AmbiguityObservesState`, `StatePolicy.OnMenu`, `StatePolicy.Legal`, `StatePolicy.ReadsInfo`), and `weight`, whose body is the finite text on the derived `hold`. No copy needed another body. Inside `SafeAgents.Measurable` the copies are reached as `StatePolicy.OnMenu σ G`, not by dot notation (Section 2.2, item 6). |
| M4. Laws | passed | `WF` has five clauses (`draw_law` with Mathlib's `IsZeroOrProbabilityMeasure`; `menu_ok`, `chance_forced`, `land_prob`, `rank_lt` at almost every draw); the finite `pre_nonneg` and `hold_wf` have no clause, since they hold by type. `ofFinite_wf` elaborates; it asks countable discrete event types (Section 9.3, item 6). |
| M5. Path law | passed | `pathLaw` has values in `List (Move S X)` and follows the finite recursion (`Kernel.piecewise`, `⊗ₖ`, `Kernel.comap`, `Kernel.map`); `pathLawFrom` is a kernel for a measurable rank (proved); `chain` and `pathTraj` (Mathlib's `Kernel.partialTraj` on `ChainState S X = X ⊕ (ℝ≥0 × Move S X)`); `pathLaw_eq_pathTraj` elaborates. The σ-algebra on lists rests on `measurable_cons` (proved). |
| M6. Agreement | passed | `ofFinite_moveLaw`, `ofFinite_pathLaw` and `ofFinite_linValue` elaborate with one `σ : StatePolicy S X ℝ` on both sides; its measurability on the image is `fun _ => Measurable.of_discrete`. `ofFinite_pre` is proved. |
| M7. Toy | passed | `Toy.measurableGame` elaborates; `Toy.holdFactors` and `Toy.stillBetweenEvents` are proved. The toy's types needed discrete σ-algebras and a `Countable Ac` instance, which the example file does not provide. |

### 9.2 The `sorry`s (all statements marked S)

| Statement | Task that would remove it |
|---|---|
| `Meas.toMeasure_bind` | 7.2 (the bridge under the agreement) |
| `discountedPre_eq` | 7.2 ("a metric's discounted kernels are derived on both sides") |
| `pathLaw_isMarkov` | 7.1 (the path law by finite composition) |
| `pathLaw_eq_pathTraj` | 7.1 |
| `noAccumulation_of_rankLaw` | 7.1 (rank-bounded termination, property 4) |
| `linValue_eq` | 7.1 |
| `occStill_agrees` | 7.2 (question C38) |
| `ofFinite_wf`, `ofFinite_hold`, `ofFinite_moveLaw`, `ofFinite_pathLaw`, `ofFinite_linValue` | 7.2 |
| `WaitLaw.toMeasure_isProb`, `WaitLaw.laplaceWeight_toMeasure` | 7.2 (the waits of the finite family as measures) |

### 9.3 Departures from Sections 1 to 7

1. **Helpers.** Not named in Section 1.1: `Move.ofTuple`, `Move.measurable_toTuple`,
   `Move.measurable_dst`, `List.toSigma_cons`, `List.toSigma_symm_mk`,
   `measurableEmbedding_sigmaMk`, `measurable_finCons`, `lebesgueNNReal` (Lebesgue measure on
   ℝ≥0, Section 5) with its `SigmaFinite` instance, `measurableSet_isTerminal`, `actAt` and
   `landAt` (the action and the landing at a draw as kernels, which need countable discrete event
   types), `ChainState`, `cur`, `measurable_cur`, `waitsOf`, `WaitPiece.toMeasure`, `Toy.waitLaw`;
   the instances `IsSFiniteKernel` and `IsFiniteKernel` of `pre`, `IsMarkovKernel` of
   `holdKernel`, `IsSFiniteKernel` of `moveLawT` and `moveLaw`, which a definition hides from
   instance search; and seven instances for the toy's types.
2. **`List.toSigma`** is a measurable equivalence built on Mathlib's `List.equivSigmaTuple`;
   Mathlib already has the equivalence, though not the σ-algebra.
3. **Order.** `NoAccumulation` and `noAccumulation_of_rankLaw` stand in group D after
   `pathTraj`, which they read, and not in group B.
4. **`drawOnly_iff`** asks `[Nonempty D]`: with an empty type of laws, a signature with states and
   event types but no actions satisfies `DrawOnly` and has no function `h`. Both instances of D
   are non-empty.
5. **`ofFinite`** writes κ at `x` as the finite sum over the support of R⁰ of the weight times
   `(μ (h x e y)).map (·, (e, y))`, which is the bind of Section 1.1 written out. `ofFinite_pre`
   asks that μ be a probability at the draws of the support. Without that, the R⁰ of the image
   is not the measure of R⁰, so the hypothesis is not left to `ofFinite_wf` alone.
6. **Hypotheses added to statements marked S.** Without them the statements could be false under
   Mathlib's conventions:
   - `Meas.toMeasure_bind` asks measurable singletons in `α`, since `Measure.bind` is zero for a
     map that is not almost everywhere measurable.
   - `discountedPre_eq` and `WaitLaw.laplaceWeight_toMeasure` ask `0 ≤ ω`. Otherwise the transform
     may be infinite while `laplaceWeight`, a Bochner integral, is 0.
   - `linValue_eq` and `noAccumulation_of_rankLaw` ask a measurable rank, so that the moves that do
     not lower the rank form a measurable set and the rank law at almost every draw passes through
     the composition of kernels.
   - `ofFinite_wf` and `ofFinite_hold` ask countable discrete event types. "Almost every" under a
     point mass means "at the point" only if singletons are measurable; with a coarser σ-algebra
     on E, an uncharged event type at the same pre-event state can break an almost-everywhere
     clause.
   - `pathLaw_eq_pathTraj` asks `G.WF` and legality at the draws.
   - `TimeInState` also says that the landing keeps the time.

### 9.4 Findings that change Section 8

1. **Finding 7, the count.** The copies are 16: 15 in groups B and C, and `weight`. Section 2.2,
   item 6, and test M3 said fifteen including `weight`.
2. **Finding 4, Mathlib.** Mathlib's σ-algebra on sigma types has almost no lemmas at the pinned
   revision. That the inclusion of one summand is a measurable embedding had to be proved here
   (`measurableEmbedding_sigmaMk`), and so did the measurability of consing. Mathlib's
   `Kernel.map` and `Measure.map` take no proof of measurability and are zero for maps that are
   not measurable. A statement that reads a map, such as `pathLaw_eq_pathTraj` with `histOf`, is
   therefore only as strong as the measurability its proof establishes.
3. **Findings 5 and 10, the agreement.** Besides countable states for the conditional law
   (finding 5), the statements of task 7.2 that read laws at almost every draw ask measurable
   singletons in the event types; the trial asks countable discrete event types, which the closed
   kernels need anyway. Every derived kernel needs its finiteness instance restated, since a
   definition hides the construction from instance search (finding 10).
