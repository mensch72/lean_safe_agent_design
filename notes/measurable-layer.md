# The measurable layer: specification of the trial of plan task 2.11 (draft)

Draft of 14 December 2026, written before the trial files (plan rule 35). Plan task 2.11: "type
signatures of the same core objects with Mathlib's Markov kernels, to check early that the two
layers can share their vocabulary". Ruling 77 puts this trial before the freeze of Checkpoint 2,
because half of the test of L4 belongs to it: "the measurable layer must be able to share this
shape (task 2.11)" (plan Section 6.2, L4). The frame is rulings 20, 34, 38, 48, 82, 83 and 85
(`DECISIONS.md`); plan Sections 5.1 (the entry for κ), 5.2 (path laws) and Stage 7;
`notes/model-design.md`, Sections 2.3, 2.5, 2.13 and 2.14; `notes/semi-markov-domain.md`,
Sections 2.2, 3.1 and 3.3; `notes/power-axiomatics.md`, Section 6.5 (the shape test (S1)); the
core (`SafeAgents/Core/Fin.lean`, `Core/Wait.lean`, `Core/Linear.lean`,
`SafeAgents/Bridges/Mathlib.lean`, `SafeAgents/Power/Metrics.lean`); and Mathlib at the pinned
revision (`v4.36.0`): `ProbabilityTheory.Kernel` (folder `Mathlib/Probability/Kernel/`),
`MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.cond` and the exponential law
`ProbabilityTheory.expMeasure`. This note is phase 1. It puts no Lean file into the repository,
and no Lean build was run for it (another build was running); the signatures below were written
against the declarations as read, and are unchecked.

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
note states what can be written, what is expected to hold, and what would refute L4. Each of the
five points of the task gives options, a recommendation and the reason. Representation choices
are working defaults, easy to reverse (Section 7.2).

**Status marks.** [read off]: read off the cited declaration on 14 December 2026, not compiled
for this note; [by hand]: a derivation on paper in this note, not checked; [proposed]; [open];
[cited]: a published result, not checked against its source. In Section 6: P, to be proved in
phase 2; S, stated, may stay `sorry` (rule 37); V, an optional variant.

**Words.** The *finite layer* is the core as it is: `EventGameForm` with weighted lists. The
*measurable layer* is the forms of this note, whose kernels are Mathlib's. The *shape* is the five
items of Section 5.2. The *discrete σ-algebra* makes every set measurable (Mathlib's `⊤`, with
`DiscreteMeasurableSpace`). A *junk value* is the value Mathlib gives a construction outside its
hypotheses: `Kernel.map` along a map that is not measurable is 0, and so are `Kernel.withDensity`
with a density that is not measurable and `Kernel.compProd` with a kernel that is not s-finite
[read off]. Rates of clocks are written Λ, as in `WaitPiece.clock`, since `λ` is a keyword of
Lean.

Contents: 0, what the step delivers; 1, summary; 2 to 6, points 1 to 5 of the task; 7, open
points; 8, what is not in this step; 9, findings.

---

## 0. What the step delivers

Four files in the Lake library `Trial`, folder `Trial/Measurable/` (Section 6), in the root
namespace `SafeAgents`; the example has the proposed namespace `ClockExample`. Plan Section 7.3
names the module of Stage 7 `Core/Measurable`; the trial takes the folder name from it. Nothing
changes the core or another trial file. The files import `SafeAgents.Bridges.Mathlib` (which
imports all of Mathlib through `SafeAgents/Core/Dist/Meas.lean`) and `SafeAgents.Power.Metrics`,
and nothing of `Trial/`.

**Existing declarations considered** (principle 5; rule 35).

| Existing declaration | Use in this step |
|---|---|
| `GameSig`, `Move`, `Kind` (core) | shared, unchanged; σ-algebras are added (Section 2.2) |
| `EventGameForm` and its fields `info`, `pre`, `land`, `hold`, `wp`, `rank` | the counterpart `KernelForm` has the same fields (Section 2.3) |
| `infoAt`, `label`, `menuAt`, `labelOf`, `weight`, `isTerminal`, `IsMove`, `RankLaw`, `WF`, `UnitWeight` | counterparts with the same names (Sections 2.3 to 2.6) |
| `TimeInState`, `InstantSubmoves`, `DrawOnly` (core); `EventTimes` (`Trial/Parallel/Product.lean`) | counterparts, almost everywhere (Sections 2.4, 2.9, 4.1); the trial file is not imported |
| `Timed` (proposed in `notes/semi-markov-domain.md`, Section 2.2; not yet in Lean) | its counterpart in the same form (Section 4.1) |
| `Profile`, `StatePolicy`, `InfoPolicy`, `lift`, `liftInfo`, `closeWith`, `believed` | the policy types are shared, unchanged; the lifts have counterparts with the same bodies (Section 2.5) |
| `StatePolicy.OnMenu`, `IsPolicy`, `IsPolicyAtDraws` | counterparts in the namespace `KernelForm` (Section 2.5; finding 6) |
| `moveLaw`, `moveLawAt`, `step`, `stepAt`, `pathLaw`, `pathLawFrom` | counterparts with the same names, Mathlib kernels (Sections 2.6, 2.7) |
| `linValue`, `linValue_eq`, `gacBelow`, `gac`, `hit` (`SafeAgents/Power/Metrics.lean`) | counterparts with the same names and bodies (Section 2.8) |
| `rankRec`, `rankFix`, `RankLocal`, `rankFix_eq`, `rankFix_unique`, `rankFix_rel` (`Core/Linear.lean`) | reused verbatim: the values of the measurable layer are `rankFix` (Section 2.8) |
| `Staged`, `withChoice`, the table evaluator, `wfB`, `isPolicyB` | no counterpart in the trial (Section 8) |
| `NoWait`, `WaitWF` and their instances for `ProbabilityMeasure ℝ≥0`, `ProbabilityMeasure.fixedWait`, `laplaceWeight` and its six lemmas (`Bridges/Mathlib.lean`) | reused verbatim, with measurability lemmas (Section 2.9) |
| `Meas`, `FinDist.toFinsupp` (L1) | the embedding goes through the denotation (Section 3) |
| `Meas.toPMF`, `toPMFReal`, `toPMFOption`, `toPMFKernel`, `EventGameForm.stepAtPMF` | considered and not used: a `PMF` needs the law of probability inside the definition, and the sub-probability route goes through `Option`, which has no σ-algebra in Mathlib (Section 3.1) |
| `WaitPiece.discount`, `WaitLaw.discount` (core); `expFactor` (`Trial/Models/Discount.lean`) | the weight of a clock, Λ/(Λ + ω), is compared with the Laplace weight of Mathlib's exponential law (Section 6.4) |
| `Shape.timeIntegral`, `Shape.weight_timeInState` (`Trial/Power/Shape.lean`) | the first half of the L4 test; compared in Section 5.3 |
| `parA`, `ParState` (`Trial/Parallel/Product.lean`) | not lifted; the race of (S2) is a kernel of its own (Section 4.4) |

**When a test passes** (as in `notes/assistance-games.md`, Section 0). A statement passes if it
is written, and proved where marked P, against the core as it is. The L4 half-test has the
operational reading of Section 5.

## 1. Summary of the recommendations

1. **Counterparts.** `KernelForm S X D` has the six fields of the finite form: `pre` a Mathlib
   kernel `Kernel X (S.E × X)`, `land : S.E → Kernel (X × S.A) X`, `hold : Move S X → D` with
   `D := ProbabilityMeasure ℝ≥0`, and `info`, `wp`, `rank` as functions. Laws are predicates;
   every law that the finite layer states with `IsMove` is stated with one predicate,
   `ForAEMove` ("at almost every move"). Signatures, moves, profiles and state policies are the
   finite layer's types, unchanged. The step laws, the path law (into lists) and the linear
   values (the core's `rankFix`, values in a real Banach space) have the finite names. The
   `NoWait` and `WaitWF` instances of the bridge are reused. Ruling 34's κ is derived, not stored
   (option f1, Section 2.3).
2. **Embedding.** With the discrete σ-algebra on the states, a finite form over ℝ gives a
   `KernelForm` with the same law type `D` by sums of point masses of its denotation. Stated:
   well-formedness, terminal states, `ForAEMove` against `IsMove`, the step law, the weighted step
   law, the path law and every linear value agree; the values by the one-step identity and
   `rankFix`, with no rank law and no cast (Section 3).
3. **Time.** The time is a measurable `t : X → ℝ` read through `TimeInState` and `EventTimes`
   almost everywhere, with `fixed d = fixedWait d.toNNReal`. With the time in the state every
   waypoint move has a point law, and the continuous law sits in the event time of the pre-event
   state. The timed exponential clock is then a member that the finite layer cannot have. The
   race of a fixed wait against a clock (S2) is a kernel on the age, `raceKernel d Λ`: the fixed
   wait wins with the probability e^(−Λ(d−a)) (Section 4).
4. **The L4 half-test** compares the five items of the shape with their counterparts, with
   ruling 34's κ and occupation kernel, with the embedding, and with the timed clock. L4 is
   refuted by any of R1 to R5 (Section 5.4). Expected: it passes; ruling 34's κ is the case in
   which the law of a wait depends on the draw only (question MS1).
5. **Phase 2.** `SafeAgents/Measurable/Form.lean`, `Embed.lean`, `Clock.lean`, free of `sorry`, and
   `Stated.lean` for the statements marked S (Section 6). P: the lemmas that make the definitions
   free of junk values, the embedding of the step laws and of the values, κ and its
   disintegration, the clock's value Λ/(Λ + ω) and the race's probability.
   S: measurability of the values, the laws of the path law, the occupation kernel, the
   memorylessness of the clock, and the finite family of laws as measures.

---

## 2. The core objects and their signatures with kernels (point 1)

### 2.1 What gets a counterpart

| Finite layer | In the trial | Counterpart |
|---|---|---|
| `GameSig` | shared, unchanged | discrete σ-algebras on `S.E`, `S.B`, `S.A` (2.2) |
| `Move S X` | shared, unchanged | σ-algebra through the product (2.2) |
| `EventGameForm S X K D` | counterpart | `KernelForm S X D` (2.3) |
| `WF`, `IsMove`, `RankLaw`, `isTerminal` | counterparts | `WF`, `ForAEMove`, `RankLaw`, `IsTerminal` (2.4) |
| `TimeInState`, `InstantSubmoves`, `DrawOnly`, `EventTimes` | counterparts | almost everywhere; `DrawOnly` as `HoldOnDraws` (2.9, 4.1) |
| `NoAbsentMindedness`, `PerfectRecall`, `TreeShaped`, `AmbiguityObservesState`, `WaypointBeforeEnd` | none | properties of histories and labels, not of the kernels |
| `Profile`, `StatePolicy`, `InfoPolicy` | shared, unchanged | a measurability predicate (2.5) |
| `lift`, `liftInfo`, `closeWith`, `OnMenu`, `IsPolicy`, `IsPolicyAtDraws` | counterparts | same bodies, or almost everywhere (2.5) |
| `weight`, `UnitWeight`, `moveLaw`, `moveLawAt`, `step`, `stepAt` | counterparts | kernels (2.6) |
| `pathLaw`, `pathLawFrom` | counterparts | a kernel into lists (2.7) |
| `linValue`, `linValue_eq`, `gacBelow`, `gac` | counterparts | by `rankFix` (2.8) |
| `rankFix` and its lemmas | shared, unchanged | |
| `Staged`, `withChoice`, table evaluator, checkers | none | Stage 7; a checker needs an enumeration |
| `NoWait`, `WaitWF`, their instances on measures, `fixedWait`, `laplaceWeight` | shared, unchanged | measurability lemmas (2.9) |
| `mapK` and the transfer lemmas | none | the scalars are ℝ; the change of the law type `mapLaw` (3.3) |
| none | new | κ (`kappa`), the occupation kernel (`Occupation`) (2.9) |

### 2.2 Carriers and σ-algebras

- **Events, information states, actions.** Options: (c1) the discrete σ-algebra as instances on
  the carriers of every signature, in the trial file; (c2) σ-algebras as instance arguments of
  every statement; (c3) a field of `GameSig`. **Recommendation: (c1)**, with `[Countable S.E]`,
  `[Countable S.A]`, `[Countable S.B]` asked by the statements that need them (kernels from
  products with `S.E`, measurability of a lift). Reason: menus are finite lists (L3), so a policy
  never charges more than finitely many actions; every signature of the repository has finite
  carriers; (c2) adds three instance arguments to every statement; (c3) changes the core.
- **States.** `[MeasurableSpace X]`. Ruling 34 asks standard Borel spaces; the trial asks
  `[StandardBorelSpace X]` only where a disintegration is used (Section 2.9), as the finite layer
  asks decidable equality only where used (L2).
- **Moves.** The σ-algebra through `Move.equivProd : Move S X ≃ᵐ X × S.E × X × S.A × X`, the
  comap along `fun m => (m.src, m.e, m.y, m.a, m.dst)` [proposed].
- **Laws.** `[MeasurableSpace D]` where `hold` must be measurable; for `ProbabilityMeasure ℝ≥0`
  Mathlib's instance (the Giry σ-algebra, restricted) [read off:
  `MeasureTheory/Measure/ProbabilityMeasure.lean`].
- **Numbers.** Durations and times are real (ruling 38); measures take values in `ℝ≥0∞`, as in
  Mathlib; weights, contributions and values are real (Section 2.8).

### 2.3 The form

- **(f1)** The six fields of the finite form; `pre` and `land` Mathlib kernels; `info`, `hold`,
  `wp`, `rank` functions, their measurability a predicate.
- **(f2)** Ruling 34's κ stored, `kappa : Kernel X ((S.E × X) × ℝ≥0)`, in place of `pre` and
  `hold`.
- **(f3)** Unbundled measures `pre : X → Measure (S.E × X)`, with measurability in a predicate,
  as L7 has it for every law.

**Recommendation: (f1)** [proposed]:

```lean
/-- **The measurable event game form**: the fields of `EventGameForm`, with Mathlib kernels for
the pre-event and the landing kernels -/
structure KernelForm (S : GameSig) (X : Type) [MeasurableSpace X]
    (D : Type := ProbabilityMeasure ℝ≥0) where
  info : S.M → X → S.B
  /-- the undiscounted pre-event kernel R⁰(x; e, y); the zero measure at terminal states -/
  pre : Kernel X (S.E × X)
  /-- the landing kernel L_e(y, a; x′) -/
  land : S.E → Kernel (X × S.A) X
  /-- the law of the waiting time of a move -/
  hold : Move S X → D
  wp : S.E → X → Bool
  rank : X → ℕ
```

Reasons:

1. **Ruling 20**: "the law of the duration is attached to the whole step: start state, event,
   action, end state. The finest model is the special case in which the action takes no time and
   the duration depends on the state and the event only." (f2) attaches the law to the draw, which
   is that special case only. The finite forms whose laws depend on the action or the landing,
   among them every form with sub-moves, whose waypoint move carries the duration after the
   selection (`notes/model-design.md`, Section 2.5), would not embed.
2. **κ is derived.** Where the laws depend on the draw only, κ is `pre` composed with the law of
   the draw, and `pre` with that law is recovered from any κ by disintegration (Section 2.9). So
   (f1) reads ruling 34's κ without storing it.
3. **Mathlib's calculus.** `Kernel.compProd`, `Kernel.comp`, `Kernel.map`, `Kernel.withDensity`
   and their integral lemmas take bundled kernels; (f3) would rebuild them. The measurability of
   a kernel is then part of its type, against the letter of L7; the laws of probability stay
   predicates (`WF`), and the measurability of the other fields is the predicate `MeasurableData`
   (Section 2.4).
4. **The access reads the same**: `G.pre x`, `G.hold m`, `G.wp e y`. The landing takes the pair:
   `G.land e (y, a)` against `G.land e y a`. With countable discrete actions,
   `land : S.E → S.A → Kernel X X` is equivalent; the pair keeps the order e, y, a and composes
   with `compProd` directly.

**Name.** Options: `KernelForm`; `MeasurableEventGameForm`; `EventGameForm` in a namespace
`Measurable`. **Recommendation: `KernelForm`**, with the docstring "the measurable event game
form" (the plan's words). It is short and clashes with nothing: `Measurable` is Mathlib's
predicate and namespace, `Meas` is the type of L1 (`NAMES.md`, Section 6, item 6), `EventGame` is
reserved. The default `D := ProbabilityMeasure ℝ≥0` mirrors the default `WaitLaw K` of the finite
form.

### 2.4 Laws

A single move has probability 0 in general, so `IsMove` has no counterpart as a predicate. Every
law that the finite layer states as `∀ m, G.IsMove m → P m` is stated with [proposed]:

```lean
/-- `P` holds at almost every move: at almost every draw from every state, for every action of
the menu, at almost every landing state -/
def ForAEMove (P : Move S X → Prop) : Prop :=
  ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    ∀ᵐ x' ∂(G.land p.1 (p.2, a)), P ⟨x, p.1, p.2, a, x'⟩

def RankLaw : Prop := G.ForAEMove fun m => G.rank m.dst < G.rank m.src

/-- a state is terminal when the pre-event kernel has no mass there -/
def IsTerminal (x : X) : Prop := G.pre x = 0

/-- **Well-formedness**: the clauses of `EventGameForm.WF`, at almost every draw -/
structure WF [WaitWF D] : Prop where
  pre_mass : ∀ x, IsZeroOrProbabilityMeasure (G.pre x)
  menu_ok : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup
  chance_forced : ∀ x, ∀ᵐ p ∂(G.pre x),
    S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1
  land_prob : ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    IsProbabilityMeasure (G.land p.1 (p.2, a))
  rank_lt : G.RankLaw
  hold_wf : G.ForAEMove fun m => WaitWF.WF (G.hold m)

/-- the measurability of the fields that are not kernels -/
structure MeasurableData [MeasurableSpace D] : Prop where
  info : ∀ i, Measurable (G.info i)
  hold : Measurable G.hold
  wp : ∀ e, Measurable (G.wp e)
  rank : Measurable G.rank
```

- `pre_nonneg` has no counterpart: a measure is not negative. `pre_mass` is "terminal or mass
  one" at each state. Mathlib's `IsMarkovKernel` (every point a probability) and
  `IsZeroOrMarkovKernel` (the kernel is 0, or Markov) are global and fit neither; the pointwise
  class `IsZeroOrProbabilityMeasure` does [read off: `Probability/Kernel/Defs.lean`,
  `MeasureTheory/Measure/Typeclasses/Probability.lean`]. Finding 1.
- `IsTerminal` is a proposition, not a Boolean; definitions that branch on it use classical
  decidability. The set of terminal states is measurable for every kernel (it is
  `{x | G.pre x Set.univ = 0}`; `Kernel.measurable_coe`) [by hand].
- `infoAt`, `label`, `menuAt`, `labelOf` and `weight` have the bodies of the finite layer.
- **Junk values.** The definitions of Sections 2.5 to 2.8 are total. Where `MeasurableData`, the
  measurability of a policy or of a weight fails, Mathlib's constructions give junk values;
  statements that compute a law or a value ask these predicates. The finite layer has no junk
  values (finding 4).

### 2.5 Policies

- **(p1)** The finite types unchanged, `Profile S ℝ`, `StatePolicy S X ℝ`, `InfoPolicy S ℝ`,
  with a measurability predicate on state policies.
- **(p2)** Mathlib kernels, `S.E → Kernel X S.A` for state policies.

**Recommendation: (p1).** A policy charges only actions of the menu, and a menu is a finite list,
so the law at a label or at a pair (e, y) is finitely supported, and a weighted list loses
nothing. A finite policy is then a policy of the embedded form as it is, and `lift`, `liftInfo`,
`closeWith` and `believed` keep their bodies. The kernel of a policy is built inside the step law
[proposed]:

```lean
/-- the weight of every action is measurable in the pre-event state -/
def StatePolicy.MeasurableIn (σ : StatePolicy S X ℝ) : Prop :=
  ∀ e a, Measurable fun y => (σ e y).toFinsupp a

/-- the kernel of a state policy: `(σ e y).toFinsupp.toMeasure` at `(x, (e, y))` where
`σ.MeasurableIn`, the junk value 0 elsewhere -/
noncomputable def StatePolicy.toKernel (σ : StatePolicy S X ℝ) : Kernel (X × (S.E × X)) S.A

namespace KernelForm
def OnMenu (σ : StatePolicy S X ℝ) : Prop := ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y
structure IsPolicyAtDraws (σ : StatePolicy S X ℝ) : Prop where
  onMenu : G.OnMenu σ
  prob : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb
end KernelForm
```

`Meas.toMeasure` is the measure of Section 3.1. `G.lift π` satisfies `MeasurableIn` when the
information maps are measurable and `S.B` is countable (P). `OnMenu`, `IsPolicy` and
`IsPolicyAtDraws` live in the namespace `StatePolicy` with an `EventGameForm` argument, so their
counterparts take the namespace `KernelForm` (`G.OnMenu σ` against `σ.OnMenu G`); finding 6.

### 2.6 The step law and the weights

```lean
/-- the landing kernel as one kernel from the pair of a source and a pending move -/
noncomputable def landKernel [Countable S.E] : Kernel (X × ((S.E × X) × S.A)) X

/-- the undiscounted law of one move: R⁰ · σ · L, a kernel from states to moves -/
noncomputable def moveLaw [Countable S.E] (σ : StatePolicy S X ℝ) : Kernel X (Move S X) :=
  ((G.pre ⊗ₖ σ.toKernel) ⊗ₖ G.landKernel).map Move.ofTuple

/-- the law of one move, every move weighted by `w` (a density; weights are not negative) -/
noncomputable def moveLawAt [Countable S.E] (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) :
    Kernel X (Move S X) :=
  (G.moveLaw σ).withDensity fun _ m => ENNReal.ofReal (w m)

noncomputable def step [Countable S.E] (σ : StatePolicy S X ℝ) : Kernel X X :=
  (G.moveLaw σ).map Move.dst
noncomputable def stepAt [Countable S.E] (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) :
    Kernel X X :=
  (G.moveLawAt w σ).map Move.dst

def UnitWeight (w : Move S X → ℝ) : Prop := G.ForAEMove fun m => 0 ≤ w m ∧ w m ≤ 1
```

- `landKernel` maps `(x, ((e, y), a))` to `G.land e (y, a)`; it is a kernel because `S.E` is
  countable and discrete (`measurable_from_prod_countable_left`) [read off]. `Move.ofTuple` is the
  inverse of `Move.equivProd`, rearranged (P).
- A weight is `G.weight δ` with `δ : D → ℝ`, the finite body. The density `ENNReal.ofReal (w m)`
  is the finite `reweight` for weights that are not negative; a negative weight becomes 0. No
  metric of the repository uses negative weights (`UnitWeight`), and the values of Section 2.8
  take any real weight. `laplaceWeight_unitWeight` has its counterpart (P).
- Statements: `moveLaw_apply` (for `σ.MeasurableIn`, the law as the iterated integral; P);
  `isProbabilityMeasure_moveLaw` (for a well-formed form, a policy at the draws and a state that
  is not terminal; S); `stepAt_le_one` (sub-probability under `UnitWeight`; S).

### 2.7 The path law

- **(h1)** Histories as lists, `List (Move S X)`, with a σ-algebra on lists through
  `Σ n, Fin n → α`; the path law a kernel into lists, by recursion on the fuel.
- **(h2)** Paths of a fixed length through `Kernel.partialTraj` (the Ionescu-Tulcea construction
  of Mathlib, which plan Section 5.2 names), with a marker for the stop at a terminal state, for
  example steps in `Move S X ⊕ X`.
- **(h3)** No path law in the trial; values by the recursion only.

**Recommendation: (h1)** [proposed]:

```lean
/-- lists as the sum of their lengths: a σ-algebra on histories (Mathlib has none on `List`) -/
instance List.instMeasurableSpaceLengths [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l => (⟨l.length, l.get⟩ : Σ n, Fin n → α)) inferInstance

/-- **the path law** with fuel `n`: it stops at terminal states -/
noncomputable def pathLaw [Countable S.E] (σ : StatePolicy S X ℝ) :
    ℕ → Kernel X (List (Move S X))
  | 0 => Kernel.const X (Measure.dirac [])
  | n + 1 => Kernel.piecewise G.measurableSet_isTerminal (Kernel.const X (Measure.dirac []))
      ((G.moveLaw σ ⊗ₖ (G.pathLaw σ n).comap (fun p => p.2.dst) measurable_dst_snd).map
        fun p => p.2 :: p.2.2)  -- the move, then the rest of the history
```

(The last line is schematic: the composition-product gives pairs of the source and the pair of a
move and a history; phase 2 writes the map.) `pathLawFrom σ x := G.pathLaw σ (G.rank x) x`, a
function to measures, as on the finite layer. Reasons: the type of the finite path law, so that
the agreement of Section 3 is an equality of kernels into one type; Mathlib has `Sigma` and
products but no σ-algebra on `List` or `Option` [read off:
`MeasureTheory/MeasurableSpace/Constructions.lean`]; `partialTraj` composes kernels on paths of
one length, while the finite path law has histories of every length up to the fuel. Costs: one
instance, which is a candidate for Mathlib (ruling 60), and the measurability of `List.cons` for
it (P; free on a countable discrete space). Statements: `measurable_cons` (P); `pathLaw_isProb`
(for a well-formed form, every fuel and every state, a probability; S).

### 2.8 Values

- **(k1)** Values in `ℝ≥0∞`, by the Lebesgue integral `∫⁻`, Mathlib's native kernel calculus.
- **(k2)** Values in a real Banach space `V`, by the Bochner integral, with the finite signature
  at `K = ℝ`.
- **(k3)** A counterpart of `Staged`, with the three stages as kernels.

**Recommendation: (k2)** [proposed]:

```lean
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **a linear metric** on a measurable form: every move contributes `w m • cm m` and passes on
the value of its landing state with the factor `w m * κ m`; `cont` at terminal states -/
noncomputable def linValue [Countable S.E] (w : Move S X → ℝ) (σ : StatePolicy S X ℝ)
    (cm : Move S X → V) (κ : Move S X → ℝ) (cont : X → V) : X → V :=
  open Classical in
  rankFix G.rank (fun x v => (if G.IsTerminal x then cont x else 0) +
    ∫ m, w m • (cm m + κ m • v m.dst) ∂(G.moveLaw σ x)) 0

theorem linValue_eq [Countable S.E] (hG : G.RankLaw) (hσ : G.OnMenu σ) (x : X) :
    G.linValue w σ cm κ cont x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m • (cm m + κ m • G.linValue w σ cm κ cont m.dst) ∂(G.moveLaw σ x)
```

`linValue_unique` follows in the same way, and `gacBelow`, `gac` and `hit` keep their bodies.
`linValue_eq'`, the form with `moveLawAt` of the finite `linValue_eq`, holds for weights that are
not negative (P). Reasons:

1. **The finite signature**: values in a module (L5), here a real Banach space, so that vectors of
   metrics need no second implementation, and signed values. The embedding of Section 3 is an
   equality of values without casts.
2. **The defining equation and uniqueness need no integrability** [by hand]: `RankLocal` holds
   for the one-step operator, since two functions that agree on the states of lower rank agree
   almost everywhere under `moveLaw σ x` (by `RankLaw` and `OnMenu`), and the Bochner integrals of
   functions equal almost everywhere are equal; then `rankFix_eq` and `rankFix_unique` of the core
   apply verbatim. With the fuel of `rankFix` (rank plus one) the recursion is the finite one.
3. **Costs**: the integral of a function that is not integrable is the junk value 0, so
   additivity, monotonicity and bounds need integrability (for example bounded contributions and
   factors); and a value that is not measurable makes the next step's integral junk. Hence
   `measurable_linValue` (S): under `MeasurableData`, `σ.MeasurableIn` and measurable data of the
   metric, the value is measurable (each fuel step is measurable by
   `StronglyMeasurable.integral_kernel_prod_right`; the fuel is a measurable function to ℕ, and
   `measurable_from_prod_countable_left` joins the pieces) [a sketch]. (k1) has no junk 0 and no
   integrability conditions, at the price of casts and of non-negative values only: a variant
   for the non-negative metrics (V). (k3) is task 7.1's: the generic recursion is `rankFix`
   itself, and the trial needs no optima.

### 2.9 The laws of waits and κ

- `NoWait (ProbabilityMeasure ℝ≥0)` and `WaitWF (ProbabilityMeasure ℝ≥0)` are reused. Added
  (P): `measurable_fixedWait : Measurable ProbabilityMeasure.fixedWait` (the point mass is
  measurable, `Measure.measurable_dirac`); `fixedWait_zero : fixedWait 0 = NoWait.noWait`
  (expected by `rfl`); `measurable_laplaceWeight : 0 ≤ ω → Measurable (laplaceWeight ω)` (the
  integrand is bounded and continuous).
- **κ** [proposed]. The counterpart of `DrawOnly` is a function of the draw, since the finite
  form compares pairs of moves:

```lean
/-- the law of the wait of every move is that of its draw -/
def HoldOnDraws (h : X × (S.E × X) → D) : Prop :=
  G.ForAEMove fun m => G.hold m = h (m.src, (m.e, m.y))

/-- **the pre-event kernel of ruling 34**, κ(x; de, dy, dτ), of a form whose waits depend on the
draw: the draw, then its wait -/
noncomputable def kappa (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) :
    Kernel X ((S.E × X) × ℝ≥0) :=
  G.pre ⊗ₖ holdKernel h

theorem kappa_fst (hh : Measurable h) : (G.kappa h).fst = G.pre   -- P: `Kernel.fst_compProd`

theorem kappa_disintegrate [StandardBorelSpace X] (κ : Kernel X ((S.E × X) × ℝ≥0))
    [IsFiniteKernel κ] : κ.fst ⊗ₖ κ.condKernel = κ   -- P: `Kernel.disintegrate`
```

`holdKernel h` is the Markov kernel `p ↦ h p` (P). The factors are in the order ((e, y), τ),
since Mathlib's `condKernel` conditions the last factor on the others; the plan's κ(x; dτ, de, dy)
is the same law. `kappa_disintegrate` says that every κ of ruling 34 on a standard Borel space is
`kappa` of the form with `pre := κ.fst` and the law of the draw `κ.condKernel`, and Mathlib's
`condKernel` is a Markov kernel [read off: `Probability/Kernel/Disintegration/StandardBorel.lean`];
its uniqueness almost everywhere is S (V).
- **The occupation kernel** of ruling 34, as a signature (S):

```lean
/-- an occupation kernel: the expected time spent in each set of states at each time after `x`,
before the next event; it holds no rate (ruling 34) -/
structure Occupation (G : KernelForm S X) where
  occ : Kernel X (ℝ≥0 × X)

/-- named property 2 of `notes/model-design.md`, Section 2.13: the time spent before the event,
near the time s, is the probability that no event has come by s -/
def Occupation.Agrees (O : G.Occupation) (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) : Prop :=
  ∀ x, (O.occ x).map Prod.fst = volume.withDensity fun s => G.kappa h x {p | s < p.2}
```

It is stated for forms with `HoldOnDraws h`: the occupation before the next event is a function
of the state only if the wait does not depend on the action that follows it (Section 5.5).

---

## 3. How the finite layer embeds (point 2)

### 3.1 The embedding

- **(e1)** The discrete σ-algebra on the states (`[MeasurableSpace X] [DiscreteMeasurableSpace
  X]`), and every weighted list as the sum of point masses of its denotation; the law type `D`
  unchanged.
- **(e2)** Countable states with measurable singletons.
- **(e3)** Through the bridges to `PMF` (`Meas.toPMFReal`, `Meas.toPMFOption`) and
  `PMF.toMeasure`.

**Recommendation: (e1)** [proposed]:

```lean
/-- the measure of a finite measure of the reference layer (L1): a sum of point masses -/
noncomputable def Meas.toMeasure [MeasurableSpace α] (d : Meas ℝ α) : Measure α :=
  ∑ a ∈ d.support, ENNReal.ofReal (d a) • Measure.dirac a

/-- **the measurable form of a finite form over ℝ**, on the discrete σ-algebra -/
noncomputable def EventGameForm.toKernelForm [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable S.A] (G : EventGameForm S X ℝ D) : KernelForm S X D where
  info := G.info
  pre := ⟨fun x => (G.pre x).toFinsupp.toMeasure, Measurable.of_discrete⟩
  land e := ⟨fun p => (G.land e p.1 p.2).toFinsupp.toMeasure, Measurable.of_discrete⟩
  hold := G.hold
  wp := G.wp
  rank := G.rank
```

Reasons: on a discrete space every map is measurable, so the kernels exist with no hypothesis on
`X` (the product of `X` with the countable discrete `S.A` is discrete again, which the landing
kernel needs) [by hand]; measurable singletons make the integral of any function against a sum of
point masses the finite sum (`integrable_dirac`, `aestronglyMeasurable_dirac`) [read off]; and the
measure depends only on the denotation `toFinsupp`, so two lists with one denotation give one
kernel (L1). (e2) is (e1) with more hypotheses. (e3) puts the laws of probability into the
definition and handles terminal states through `Option`, which has no σ-algebra in Mathlib.
Countability enters only `MeasurableData`: `Move S X` is discrete when `X`, `S.E` and `S.A` are
countable, and then `hold` is measurable into any `D` [by hand].

### 3.2 Statements

For `G : EventGameForm S X ℝ D` with `hG : G.WF`, a state policy `σ` with
`hσ : σ.IsPolicyAtDraws G`, and `X` discrete; all P, signatures abbreviated:

| Name | Statement |
|---|---|
| E1 `toKernelForm_wf` | `G.WF → G.toKernelForm.WF` |
| E2 `toKernelForm_isTerminal` | `G.WF → (G.toKernelForm.IsTerminal x ↔ G.isTerminal x = true)` |
| E3 `forAEMove_toKernelForm_iff` | `G.WF → (G.toKernelForm.ForAEMove P ↔ ∀ m, G.IsMove m → P m)` |
| E4 `moveLaw_toKernelForm` | `G.toKernelForm.moveLaw σ x = (G.moveLaw σ x).toFinsupp.toMeasure` |
| E5 `stepAt_toKernelForm` | for weights that are not negative, `G.toKernelForm.stepAt w σ x = (G.stepAt w σ x).toFinsupp.toMeasure` |
| E6 `pathLaw_toKernelForm` | with `X`, `S.E`, `S.A` countable, `G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure` for every fuel |
| E7 `linValue_toKernelForm` | `G.toKernelForm.linValue w σ cm κ cont = G.linValue w σ cm κ cont`, for every real Banach space `V` and all real `w`, `cm`, `κ`, `cont` |
| E8 `gac_toKernelForm` | the same for `gacBelow` and `gac` (from E7) |
| E9 `toKernelForm_measurableData` | with `X`, `S.E`, `S.A`, `S.B` countable, `MeasurableData` for every `[MeasurableSpace D]` |
| E10 `lift_measurableIn` | `(G.toKernelForm.lift π).MeasurableIn` (every map from a discrete space is measurable) |

- **E3 carries the laws.** Through it the a.e. forms of `RankLaw`, `hold_wf`, `TimeInState`,
  `InstantSubmoves` and `EventTimes` of Section 4.1 hold for the embedded form exactly when the
  finite ones hold. The proof needs the weights to be not negative, so that "charged" (C9) and
  "of positive measure" agree: `pre_nonneg`, and the laws of probability of the landing kernels
  and of the policy at charged draws [by hand].
- **E7 is the one-step identity** [by hand]. Both values are `rankFix G.rank F 0` for one rank:
  the finite `linValue` is `linSolve`, which is `rankFix rank (linStep c k) 0` by definition
  (`Core/Linear.lean`). With E2 and E4 the two one-step operators agree at every state and every
  function (a sum against point masses is the finite sum, for any function), and then the two
  recursions agree. `rankFix_rel` with equality gives it; no rank law and no measurability is
  needed. E7 is the statement "the values agree" of the task.
- **The hypotheses.** E4 to E7 need `hG` and `hσ` only for the signs: `ENNReal.ofReal` of a
  product is the product of the `ofReal`s for factors that are not negative. A finite form that
  is not well-formed embeds as well, but its negative weights are cut to 0.

### 3.3 The change of the law type, and the finite family as measures

- `KernelForm.mapLaw (f : D → D') : KernelForm S X D'` puts `f ∘ G.hold` in place of `hold`, with
  `weight_mapLaw : (G.mapLaw f).weight δ = G.weight (δ ∘ f)` (P, by `rfl`): the measurable side of
  the two law types of `Staged.value_map`.
- **The finite family as measures** (plan task 7.2; `notes/model-design.md`, Section 2.14: "Not
  stated in Lean yet"). `WaitLaw.toMeasure : WaitLaw ℝ → Measure ℝ≥0`: a fixed duration is a point
  mass, a clock the exponential law, a cut clock `cut Λ d s` the exponential law conditioned on
  [0, d), a sequence the convolution of its pieces, a mixture the mixture. Statement (S):
  `laplaceWeight_toMeasure`, for a well-formed law whose cut pieces carry the exact survival
  probability s = e^(−Λd), the Laplace weight of `l.toMeasure` is `l.discount ω χ` with
  χ d = e^(−ωd) (the body of `expFactor ω` of `Trial/Models/Discount.lean`, not imported).
  Its case of one clock is proved in the example (Section 6.4): the Laplace weight of the
  exponential law is Λ/(Λ + ω), which is `WaitPiece.discount ω χ (.clock Λ)` [read off:
  `Core/Wait.lean`]. With `mapLaw WaitLaw.toMeasure` (once it gives probability measures) the
  embedded form of a finite form over `WaitLaw ℝ` becomes a form over Mathlib's laws.

---

## 4. The time as a continuous coordinate of the state (point 3)

### 4.1 Where the time sits

- **(t1)** The time as a component of a product type, `X × ℝ`.
- **(t2)** An opaque `X` with a measurable time `t : X → ℝ` (L2: components are read through
  functions), and the finite named predicates restated almost everywhere.
- **(t3)** No time in the state; durations only in the laws (the untimed members of the
  SemiMarkov domain).

**Recommendation: (t2)**, with (t1) as the way an example builds its states. It is option (1b) of
`notes/semi-markov-domain.md`, Section 2.2, with `fixed d = fixedWait d.toNNReal` as that note
gives for the measure instance [proposed]:

```lean
def TimeInState (fixed : ℝ → D) (t : X → ℝ) : Prop :=
  G.ForAEMove fun m => (G.wp m.e m.y = true → G.hold m = fixed (t m.dst - t m.src)) ∧
    (G.wp m.e m.y = false → t m.dst = t m.src)

structure EventTimes (t τ : X → ℝ) : Prop where
  land_time : G.ForAEMove fun m => G.wp m.e m.y = true → t m.dst = τ m.y
  keep : G.ForAEMove fun m => G.wp m.e m.y = false → ∀ᵐ p ∂(G.pre m.dst), τ p.2 = τ m.y
  not_past : ∀ x, ∀ᵐ p ∂(G.pre x), t x ≤ τ p.2

structure Timed (fixed : ℝ → D) (t τ : X → ℝ) : Prop where
  time : G.TimeInState fixed t
  events : G.EventTimes t τ
```

`InstantSubmoves` has the same form: at almost every move that is not a waypoint move the law is
`NoWait.noWait`, and almost every draw from its landing state keeps that state. Reasons: L2 and
the finite predicates (`TimeInState` in the core, `EventTimes` in `Trial/Parallel/Product.lean`)
take functions out of the state; the general-layer readings of part (e) already take times as
hypotheses (`notes/semi-markov-domain.md`, Section 2.2, reason 4); E3 transfers the finite
predicates to the embedded form. As on the finite layer, `TimeInState` does not stop the time
from falling for the measure instance (`toNNReal` cuts a negative difference to 0); `EventTimes`
does (`not_past` and `land_time`) [by hand, as `notes/semi-markov-domain.md`, Section 3.1,
item 5].

### 4.2 Where the continuous law sits

With `TimeInState` the law of every waypoint move is a point law, the fixed duration from its
source to its landing state. The randomness of the duration is then in the kernels:

- **(l1)** in the event time of the pre-event state: under `EventTimes` the duration of an event
  is τ y − t x, drawn with the first draw (e, y) of the event, and the landing is at τ y;
- **(l2)** in the time of the landing state: t x′ is random given (y, a), so the duration may
  depend on the action (ruling 20's coarse models).

**Recommendation**: no choice in the core. `TimeInState` allows both, and `Timed` asks (l1), as
on the finite layer: the races and products read event times fixed at the draw (`parA` races
the event times τ of the pending draws [read off: `Trial/Parallel/Product.lean`]), and (l1) is
ruling 34's κ (Section 2.9) with τ = τ y − t x.

What it gives [by hand]:

- **The duration law** of the next move, `G.durationLaw t σ x := (G.moveLaw σ x).map fun m =>
  t m.dst - t m.src`, is any law on [0, ∞) the kernels give; on the finite layer it is a finite
  mixture of point laws (`notes/semi-markov-domain.md`, Section 3.1, items 3 and 4).
- **The weight of a waypoint move** under `TimeInState` with the Laplace weight is
  `exp (−ω (t m.dst − t m.src))` (from `laplaceWeight_fixedWait`, where the time does not fall;
  P as `weight_timeInState`), the measurable counterpart of `Shape.weight_timeInState`. So a
  metric's discount reads the time that has passed, and the model holds no rate.
- **The SemiMarkov domain.** Its timed part (the members with a time, `Timed`) contains, on the
  measurable layer, members with exponential and other continuous laws; on the finite layer it
  contains only finite mixtures of fixed durations (`notes/semi-markov-domain.md`, Section 2.2,
  reason 2). The readings that read times (that note, Section 7) reach them once they are stated
  on `KernelForm`, which is not this step.

### 4.3 The timed clock

The example of Section 6.4 is the smallest member of this kind: one event, whose time is the
start time plus an exponential time of rate Λ, with the time in the state. Its pre-event state
records the event time, the landing state is at that time, and every move has the point law of
its duration. Its discounted GAC of the state after the event is
E e^(−ωT) = Λ/(Λ + ω) for T exponential of rate Λ and ω ≥ 0 [by hand], the weight of the clock
piece of the finite family. No finite form with the time in the state has a move whose duration
law is exponential (its moves are finitely many from each state) [by hand].

### 4.4 The race of a fixed wait against a clock (S2)

**The setting.** Component 1 waits for a fixed duration d from the time s at which its event
began; component 2 waits for a clock of rate Λ > 0. At the current time t of the product the age
of component 1's wait is a = t − s ∈ [0, d], both read from the state (ruling 48 (b)). If the
clock rings at u < d − a, component 1's wait has the age a + u and the rest d − a − u, a
continuum of values, so the finite layer has no finite product (S2 of
`notes/semi-markov-domain.md`, Section 3.3). On the measurable layer the age is a real coordinate
of the product state.

- **(r1)** A class `WaitRest D` with `rest : D → ℝ≥0 → D` (beside `NoWait` and `WaitWF`), with an
  instance for measures: the law of a wait given its age.
- **(r2)** The same operation as a function on measures in the trial, `restLaw`.
- **(r3)** No operation on laws: the product state holds the pending draw with its absolute
  event time, the measurable lift of `parA`.

**Recommendation: (r2)** for phase 2, and (r3) for a measurable `parA` later. Reasons: the
kernel on (state, age) that the task asks for needs the rest of a wait given its age; for
measures it is the conditional law, for every law; over ℚ the rest of a cut clock needs
e^(−Λ(d−a)), so the finite family has no such operation over a field without an exponential
(`notes/semi-markov-domain.md`, (S2) and (S3)). (r3) needs no operation on laws, as `parA` on the
finite layer, and `notes/model-design.md`, Section 2.14, checked that redrawing given the age and
keeping the pending draw give one law; it is the route of a general product, not of this
example. A class (r1) is wanted only when a statement is generic in the law type.

The definitions [proposed]:

```lean
/-- the law of what remains of a wait that has lasted `a` (ruling 48 (b)): the law of T − a
given T ≥ a -/
noncomputable def restLaw (μ : Measure ℝ≥0) (a : ℝ≥0) : Measure ℝ≥0 :=
  (μ[|Set.Ici a]).map fun u => u - a

/-- the race of two waits: the winner (`false`: the first) and the time until it; ties go to the
first (ruling 55 makes a tie one joint event; here a tie has probability 0) -/
noncomputable def race (μ₁ μ₂ : Measure ℝ≥0) : Measure (Bool × ℝ≥0) :=
  (μ₁.prod μ₂).map fun s => if s.1 ≤ s.2 then (false, s.1) else (true, s.2)

/-- the exponential wait of rate `Λ`, Mathlib's law on ℝ carried to `[0, ∞)` -/
noncomputable def expWait (Λ : ℝ) : Measure ℝ≥0 := (expMeasure Λ).map Real.toNNReal

/-- **the race of (S2) as a kernel on the age** of the fixed wait `d` against a clock of rate
`Λ` -/
noncomputable def raceKernel (d : ℝ≥0) (Λ : ℝ) : Kernel ℝ≥0 (Bool × ℝ≥0) :=
  (Kernel.deterministic (fun a => d - a) (by fun_prop) ×ₖ Kernel.const ℝ≥0 (expWait Λ)).map
    fun s => if s.1 ≤ s.2 then (false, s.1) else (true, s.2)
```

The product state is (x₁, x₂, a). From it, (w, u) is drawn from `raceKernel d Λ a`; if w is
`false`, component 1's event ends after d − a and lands, and its next wait starts at age 0; if w
is `true`, component 2's event happens after u, and component 1's wait has the age a + u. The
kernel is measurable in the age by construction, from Mathlib's kernels.

What holds [by hand], with d′ = d − a > 0:

- the fixed wait wins with the probability P(T ≥ d′) = e^(−Λd′);
- given that the clock wins, its time has the density Λe^(−Λu) / (1 − e^(−Λd′)) on [0, d′);
- `restLaw (dirac d) a = dirac (d − a)` for a ≤ d, and `restLaw (expWait Λ) a = expWait Λ`
  (memorylessness), so `raceKernel d Λ a = race (restLaw (dirac d) a) (restLaw (expWait Λ) a)`:
  the kernel is the race of the two rests, as ruling 48 (b) says;
- the Laplace weight of the time until the next event is
  E e^(−ω min(d′, T)) = Λ/(Λ + ω) · (1 − e^(−(Λ+ω)d′)) + e^(−(Λ+ω)d′); it is 1 at ω = 0 and at
  d′ = 0, and tends to Λ/(Λ + ω) as d′ grows.

---

## 5. The L4 half-test (point 4)

### 5.1 The question

L4 (plan Section 6.2) closes its test with: "the measurable layer must be able to share this
shape (task 2.11)". The amendment of L4 (rulings 1, 2, 7, 16, 20 and 38) replaced the shape: no
discount weight, no rate, no occupation kernel in the model, a law of the wait per move; the
tests of "Refuted if" on `Rate`, `disc` and `occ` lapsed with them (`DECISIONS.md`, L4). The
sentence on task 2.11 stands, and ruling 77 gives this half to the present trial. The other half
ran under task 2.1 (f): the shape test (S1) of `Trial/Power/Shape.lean`, holding times, passed on
12 December 2026 (a metric reads a law through functions of its own, `δ` and `ℓ`, for every law
type, and with the time in the state the weight of a path is a function of the time passed)
[read off: `notes/power-axiomatics.md`, Section 6.5; plan task 2.1 (f)]. This half asks whether
the measurable layer has the same shape, and whether ruling 34's interface for continuous models
(κ and the occupation kernel O) fits it.

### 5.2 The shape

[read off: plan Section 6.2, L4 and its amendment; `Core/Fin.lean`, `Core/Wait.lean`]

- **σ1.** The undiscounted pre-event kernel `pre`, zero or a probability at each state; a state
  is terminal when it has no mass there.
- **σ2.** One law of the wait for every move, `hold : Move S X → D`; the type of laws a parameter
  with `NoWait` and `WaitWF`.
- **σ3.** The other data are `info`, `land`, `wp`, `rank`; no rate, no discount weight and no
  occupation kernel in the model.
- **σ4.** The discount is the metric's: a weight per move, `w = G.weight δ` with `δ : D → K`;
  the machinery reads only `w` (`moveLawAt`, `stepAt`, `linValue`).
- **σ5.** The time, where it is in the state, is `TimeInState fixed t`: a point law on every
  waypoint move; a named predicate outside `WF`.

### 5.3 What is compared

1. **Counterparts.** For every declaration of σ1 to σ5 the trial's counterpart, in one of five
   classes: *same* (same name and body), *a.e.* (same name, the law at almost every draw or move),
   *kernel* (same name, a Mathlib kernel for a weighted list), *renamed* (another name or
   namespace), *none*. The table below is the expectation; phase 2 confirms it per declaration in
   the table of Section 6.5.
2. **Ruling 34's interface.** κ derived from `pre` and `hold` (`kappa`, `kappa_fst`) and
   recovered from any κ by disintegration (`kappa_disintegrate`); the occupation kernel O with
   its agreement to κ stated without a rate (`Occupation.Agrees`).
3. **The embedding**: E4, E5 and E7 of Section 3.2.
4. **Continuous laws with the time in the state**: the timed clock (Section 6.4) and the race on
   the age (Section 4.4).

| Item | Finite declaration | Counterpart | Class |
|---|---|---|---|
| σ1 | `pre` | `pre : Kernel X (S.E × X)` | kernel |
| σ1 | `isTerminal` (a Boolean) | `IsTerminal` (a proposition, `pre x = 0`) | renamed |
| σ1 | `WF.pre_nonneg`, `WF.pre_mass` | none (measures are not negative); `pre_mass` by `IsZeroOrProbabilityMeasure` | none; a.e. |
| σ2 | `hold`, `NoWait`, `WaitWF`, `weight` | the same | same |
| σ2 | `WF.hold_wf` | `ForAEMove` of the same | a.e. |
| σ3 | `info`, `wp`, `rank` | the same, with `MeasurableData` | same |
| σ3 | `land e y a` | `land e (y, a)`, a kernel | kernel |
| σ3 | `IsMove`, `RankLaw`, the other clauses of `WF` | `ForAEMove`, `RankLaw`, the clauses a.e. | a.e. |
| σ4 | `UnitWeight`, `laplaceWeight_unitWeight` | the same, a.e. | a.e. |
| σ4 | `moveLaw`, `moveLawAt`, `step`, `stepAt` | kernels; `moveLawAt` by a density | kernel |
| σ4 | `linValue`, `linValue_eq`, `gacBelow`, `gac` | the same bodies over `rankFix` | same |
| σ4 | `StatePolicy.OnMenu`, `IsPolicy`, `IsPolicyAtDraws` | `KernelForm.OnMenu` and so on | renamed |
| σ5 | `TimeInState`, `InstantSubmoves`, `EventTimes` | the same, a.e. | a.e. |
| σ5 | `DrawOnly` | `HoldOnDraws h` (a function of the draw) | renamed |
| σ5 | `Shape.weight_timeInState` | `weight_timeInState` | same |
| — | none | `kappa`, `Occupation` | new |

### 5.4 What refutes L4

**Options for reading "share this shape".** (a) Names only: every declaration of the shape has a
counterpart of the same name. (b) Names and signatures, up to the change from weighted lists to
kernels, and the embedding proved. (c) As (b), and ruling 34's interface derived from the shape,
and continuous laws with the time in the state.

**Recommendation: (c)**, with these five conditions; L4 is refuted if one holds:

- **R1 (a datum cannot be shared).** One of `pre`, `land`, `hold`, `wp`, `rank`, `info`, or one of
  `weight`, `moveLaw`, `moveLawAt`, `stepAt`, `linValue`, has no counterpart of the same role: in
  particular, if the law of the wait cannot be attached to the whole move (a measurable `hold`),
  or "terminal or mass one" has no measurable form; or the measurable form needs a datum that the
  finite one lacks for an object both layers have.
- **R2 (ruling 34's κ is not the shape's).** κ cannot be written from `pre` and the law of the
  draw (`kappa`, `kappa_fst`), or they cannot be recovered from κ on a standard Borel space
  (`kappa_disintegrate`), so that the two layers would describe a wait by different data.
- **R3 (a rate in the model).** A statement of the trial needs a rate, a discount weight or a
  law relating the occupation kernel to a rate: the weighted step law or a value needs more than
  a weight per move, the weight of a timed move more than its duration, or `Occupation.Agrees`
  a rate.
- **R4 (the embedding fails).** E4, E5 or E7 is false for a well-formed finite form over ℝ, a
  policy at its draws and weights that are not negative, or needs a hypothesis beyond the
  discrete σ-algebra and the countability of the signature's carriers.
- **R5 (time and continuous laws do not coexist).** The timed clock cannot be written as a
  `KernelForm` with `Timed` (a point law on every move, the exponential law in the kernel), or
  its discounted GAC is not Λ/(Λ + ω); or the race of (S2) needs a datum beyond the age as a
  coordinate of the state and the rests of the two laws.

**Reported, not counted.** The definitions duplicated with the same bodies and the predicates
renamed by namespaces (finding 6); the junk values and the hypotheses `MeasurableData` they cost
(finding 4); a statement marked P that is not proved within the step (reported as not run, as
in `notes/power-axiomatics.md`, Section 6.5: "the test then counts as written, not as passed").

**Reason.** L4's subject is where the laws of the waits and the discount sit; how definitions are
shared between two structures is a question of a common base, not of the shape. (a) passes even
if the values differ, and (b) leaves out ruling 34, whose κ is the measurable layer's own reading
of the law of a wait. The bars are of the kind that ruling 86 (c) delegated to the main session
for the half-tests of L1 and L3.

### 5.5 Expected result

[by hand, to be confirmed or refuted in phase 2] None of R1 to R5 is expected: the fields carry
over (Section 2.3), κ is the composition-product and Mathlib's disintegration recovers it
(Section 2.9), no statement needs a rate (the weight of a move is a function of its law, and of
its duration when the time is in the state), E7 is the one-step identity (Section 3.2), and the
clock's value is a single integral. If so, L4 holds for the measurable layer, and the second half
of its test is passed. Qualifications, recorded with the result:

1. **κ is the finest model.** Ruling 34's κ is the case `HoldOnDraws` of the shape, the finest
   model of ruling 20 (the wait depends on the state and the draw, and comes before the action).
   The shape is more general: the law of a move may depend on the action and on the landing, as
   ruling 20 asks for coarse models. Question MS1 (Section 7.1).
2. **The occupation kernel** is a kernel from states only under `HoldOnDraws`: otherwise the
   occupation before the next event depends on the action of the move whose wait it is, and would
   be a kernel from moves (open, Stage 7). For a form whose state does not move between events, O
   is P(τ > s) ds times the point mass at x, and the time integral of (S1) (`Shape.timeIntegral`,
   with "during the wait of a move the world is in the source state") is its case [by hand].
3. **Weights are densities.** `moveLawAt` and `stepAt` take weights that are not negative; the
   values take any real weight. No metric uses negative weights.
4. **Limitation.** One continuous example; flows with guards (task 7.3), assumed kernels
   (diffusions) and ruling 34's properties 3 and 4 (time consistency, no accumulation of events)
   are not tested. The note of Checkpoint 2 should say so. (25 December 2026: the properties 3
   and 4 are stated, and proved for flows without guards, Section 12; guards and assumed kernels
   are still not in Lean.)

---

## 6. The trial files of phase 2 (point 5)

### 6.1 Files

| File | Content | Estimate [by hand] |
|---|---|---|
| `SafeAgents/Measurable/Form.lean` | σ-algebras on the carriers, moves and lists; `KernelForm`, its laws and named predicates; policies; step laws; path law; values; κ; the occupation kernel | 500 to 700 lines |
| `SafeAgents/Measurable/Embed.lean` | `Meas.toMeasure`, `toKernelForm`, E1 to E10, `mapLaw` | 250 to 400 lines |
| `SafeAgents/Measurable/Clock.lean` | `expWait` and its Laplace weight; the timed clock; `restLaw`, `race`, `raceKernel` | 250 to 400 lines |
| `SafeAgents/Measurable/Stated.lean` | the statements marked S, so that the three files above are free of `sorry` and enter the axiom audit (`Audit/Sketch.lean`) | under 100 lines |

The registers of rule 39 are updated in the commit of phase 2: the row of `Trial/README.md`, the
names in `NAMES.md` (Section 5.3), `HANDOVER.md`, plan task 2.11 and the result in this note.
Every Lean process runs under the lock of plan rule 9; each file is checked with
`scripts/check.sh`, and the commit is made through `scripts/gate.sh`.

### 6.2 `SafeAgents/Measurable/Form.lean`

Instances and carriers: `GameSig.instMeasurableSpaceE`, `…B`, `…A` (the discrete σ-algebra) with
their `DiscreteMeasurableSpace` instances; `Move.instMeasurableSpace`, `Move.equivProd` (P),
`Move.ofTuple` with its measurability (P); `List.instMeasurableSpaceLengths` and
`measurable_cons` (P).

The form (Sections 2.3 and 2.4): `KernelForm`; `infoAt`, `label`, `menuAt`, `labelOf`, `weight`
(the finite bodies); `IsTerminal`, `measurableSet_isTerminal` (P); `ForAEMove`, `RankLaw`, `WF`,
`MeasurableData`; `TimeInState`, `InstantSubmoves`, `HoldOnDraws`, `EventTimes`, `Timed`.

Policies (Section 2.5): `StatePolicy.MeasurableIn`, `StatePolicy.toKernel`, `toKernel_apply`
(P); `KernelForm.lift`, `liftInfo`, `closeWith` (the finite bodies); `lift_measurableIn` (P, for
measurable information maps and countable `S.B`); `OnMenu`, `IsPolicy`, `IsPolicyAtDraws`.

The step law (Section 2.6): `landKernel`, `landKernel_apply` (P); `moveLaw`, `lintegral_moveLaw`
(P: the iterated integral over the draw, the action and the landing, for `σ.MeasurableIn`);
`moveLawAt`, `step`, `stepAt`, `UnitWeight`; `laplaceWeight_unitWeight` (P).

The path law (Section 2.7): `pathLaw`, `pathLawFrom`.

Values (Section 2.8): `linValue`, `linValue_local` (P: the one-step operator is `RankLocal` under
`RankLaw` and `OnMenu`), `linValue_eq`, `linValue_unique` (P, from `rankFix_eq` and
`rankFix_unique`), `linValue_eq'` (P, with `moveLawAt`, weights not negative); `hit`,
`gacBelow`, `gac` (the finite bodies), `gacBelow_eq` (P).

Laws of waits and κ (Section 2.9): `measurable_fixedWait`, `fixedWait_zero`,
`measurable_laplaceWeight`, `weight_timeInState` (P); `holdKernel` with `holdKernel_apply` (P),
`kappa`, `kappa_fst`, `kappa_disintegrate` (P); `Occupation`, `Occupation.Agrees`.

### 6.3 `SafeAgents/Measurable/Embed.lean`

`Meas.toMeasure`; `lintegral_toMeasure`, `integral_toMeasure` (P: against point masses, for any
function, with measurable singletons); `EventGameForm.toKernelForm`; E1 to E10 of Section 3.2
(P); `KernelForm.mapLaw`, `weight_mapLaw` (P).

### 6.4 `SafeAgents/Measurable/Clock.lean`: the example

**The clock as a law.** `expWait Λ` (Section 4.4); `isProbabilityMeasure_expWait` (P, for
0 < Λ); `laplaceWeight_expWait`: for 0 < Λ and 0 ≤ ω,
`laplaceWeight ω ⟨expWait Λ, _⟩ = Λ / (Λ + ω)` (P: the integral of e^(−ωt) Λ e^(−Λt) over
(0, ∞), from `integral_exp_mul_Ioi` and the density of `expMeasure` [read off:
`Analysis/SpecialFunctions/ImproperIntegrals.lean`, `Probability/Distributions/Exponential.lean`;
the pinned Mathlib has no moment generating function of the law]); `discount_clock_eq`: the
finite family's weight of the piece `clock Λ`, `WaitPiece.discount ω χ (.clock Λ)` for any χ,
is that Laplace weight (P).

**The timed clock** (proposed namespace `ClockExample`) [proposed]:

- the signature: one mover of kind chance, one event type, one information state, one action;
- the states `Bool × ℝ`: `(false, s)` waits, `(true, s)` is after the event; `t` and `τ` are
  both `Prod.snd` (as a state the time, as a pre-event state the time of the event);
- `pre (false, s)` is the law of `((), (false, s + T))` for T of the law `expMeasure Λ`, and
  `pre (true, s) = 0`; built as the map of `Kernel.deterministic id ×ₖ Kernel.const`, with
  `Kernel.piecewise` on the first component, so that it is a kernel by construction;
- `land () ((false, r), ()) = dirac (true, r)`; `hold m = fixedWait (m.dst.2 − m.src.2).toNNReal`;
  `wp = true`; `rank (false, _) = 1`, `rank (true, _) = 0`; `info` constant.

Statements (all P): `wf` (well-formed); `measurableData`; `timed` (`Timed` with
`fixed d = fixedWait d.toNNReal`, `t = τ = Prod.snd`: `not_past` holds almost everywhere since
T ≥ 0 almost surely); `durationLaw_eq` (the duration law from `(false, s)` is `expMeasure Λ`);
`gac_eq`: with the weight `G.weight (laplaceWeight ω)`, the policy that plays the action, the
goal "after the event" and the continuation value 0, GAC at `(false, s)` is Λ/(Λ + ω), for
0 < Λ and 0 ≤ ω.

**The race on the age** (Section 4.4): `restLaw`, `race`, `raceKernel`; `restLaw_dirac` (P:
`restLaw (dirac d) a = dirac (d − a)` for a ≤ d); `raceKernel_fixed` (P: for 0 < Λ and a ≤ d,
`raceKernel d Λ a {p | p.1 = false} = ENNReal.ofReal (exp (−Λ (d − a)))`, from
`cdf_expMeasure_eq`); `restLaw_expWait` (S: memorylessness, by `Measure.ext_of_Ici`);
`raceKernel_eq_race` (S: the kernel is the race of the two rests); `race_laplace` (V: the
Laplace weight of the time until the next event, the formula of Section 4.4).

### 6.5 What is proved, and what stays `sorry`

| Mark | Statements |
|---|---|
| P | the measurability lemmas of the carriers, `measurable_cons`, `measurableSet_isTerminal`; `toKernel_apply`, `lift_measurableIn`, `landKernel_apply`, `lintegral_moveLaw`, `holdKernel_apply`; `linValue_local`, `linValue_eq`, `linValue_unique`, `linValue_eq'`, `gacBelow_eq`; `laplaceWeight_unitWeight`, `measurable_fixedWait`, `fixedWait_zero`, `measurable_laplaceWeight`, `weight_timeInState`; `kappa_fst`, `kappa_disintegrate`; `lintegral_toMeasure`, `integral_toMeasure`, E1 to E10, `weight_mapLaw`; `isProbabilityMeasure_expWait`, `laplaceWeight_expWait`, `discount_clock_eq`; the five statements of the timed clock; `restLaw_dirac`, `raceKernel_fixed` |
| S | `isProbabilityMeasure_moveLaw`, `stepAt_le_one`, `pathLaw_isProb`, `measurable_linValue`, `restLaw_expWait`, `raceKernel_eq_race`, `WaitLaw.toMeasure` being a probability and `laplaceWeight_toMeasure` (Section 3.3) |
| V | the values in `ℝ≥0∞` (option (k1)); the uniqueness of `condKernel` almost everywhere; `race_laplace`; `Occupation.agrees_of_still` (the occupation kernel of a form whose state does not move between events agrees) |

For the half-test, phase 2 adds to this table the class of Section 5.3 for every counterpart and
the number of definitions duplicated with the same bodies. (25 December 2026: every statement of
the row S is proved, Section 11.1.)

---

## 7. Open points

### 7.1 Questions for the user (rule 36)

- **MS1. May the law of a wait on the measurable layer depend on what is done and where the move
  lands?** On the finite layer the law of a wait belongs to the whole move, its start, event,
  action and end (ruling 20); ruling 34 describes continuous models by the joint law of the wait
  and the event, so that the wait comes before the action and does not depend on it.
  (a) *Both* (recommended; the working default of the trial): the measurable form stores, as the
  finite one, the law of the event and a law for every move; ruling 34's kernel and the
  occupation kernel are derived for the models in which the wait depends on the state and the
  event only, which are the finest models of ruling 20. (b) *Only the event*: the form stores
  ruling 34's kernel; a coarse model whose actions run for a random, continuously distributed
  time has no measurable form, and the finite models with several moves per event do not embed.
  Under (a), plan task 7.1 ("the core reads the laws of motion only through κ and O") and the row
  `Core/Measurable` of plan Section 7.3 hold for the finest models, and coarse models read the law
  per move. The trial can run under (a) and does not wait for the answer; Stage 7 does.

The bars of the half-test (Section 5.4) are of the kind ruling 86 (c) delegated; they are not put
to the user.

### 7.2 Choices to revisit (made by this note; easy to reverse)

1. The name `KernelForm` (Section 2.3).
2. The discrete σ-algebras on the carriers of a signature, as instances (Section 2.2).
3. `land : S.E → Kernel (X × S.A) X`, against `S.E → S.A → Kernel X X` (Section 2.3).
4. Policies as weighted lists with a measurability predicate (Section 2.5).
5. Values in a real Banach space by the Bochner integral, against `ℝ≥0∞` (Section 2.8).
6. The σ-algebra on lists through their lengths (Section 2.7).
7. `restLaw` conditions on T ≥ a, so that a fixed wait at its own length has the rest 0 (the
   condition T > a of `notes/semi-markov-domain.md`, Section 3.3, gives the zero measure there);
   a function, not a class (Section 4.4).
8. Ties of the race go to the first wait (Section 4.4).
9. The statements marked S in a file of their own (Section 6.1).

---

## 8. What is not in this step

The modeller's record (`WorldModel`, `HumanModel`) and the objects and readings of part (e) on
the measurable layer; the predicates of the domains (`IsSemiMarkov`, `IsTick`, `IsRound`) on it;
`parA` and `parC` on it; the class of flows with guards (task 7.3) and assumed kernels; the
truncation bounds (task 7.4); a counterpart of `Staged`, `withChoice` and the optima; the views
and bridges; Boolean checkers (a checker needs an enumeration of the states); the proof of
`laplaceWeight_toMeasure` (task 7.2); infinite paths (`Kernel.traj`); ruling 34's properties 3
and 4. (25 December 2026: done since are the truncation bounds, `notes/error-bounds.md`, Section
5; `laplaceWeight_toMeasure`; and, for flows without guards, the properties 3 and 4, Section 12.)

---

## 9. Findings

1. **"Markov kernels" in plan task 2.11.** The pre-event kernel is zero at terminal states and a
   probability elsewhere, so it is neither a Markov kernel of Mathlib (`IsMarkovKernel`) nor zero
   or Markov as a whole (`IsZeroOrMarkovKernel`); the pointwise class
   `IsZeroOrProbabilityMeasure` fits. The landing kernels are Markov at the draws, and so are the
   kernels of policies.
2. **Path laws and `partialTraj`.** Plan Section 5.2 names `partialTraj` (Marion 2025) for the
   path laws of the measurable layer. It composes kernels along paths of one length, while the
   finite path law stops at terminal states and has histories of every length up to the fuel;
   and the pinned Mathlib has no σ-algebra on `List` or `Option` (it has `Sigma`, `Sum` and
   products). Section 2.7 takes lists with a σ-algebra through their lengths.
3. **The exponential law in the pinned Mathlib** lives on ℝ (`expMeasure`, the gamma law with
   shape 1) and has its distribution function, but no moment generating function, Laplace
   transform or memorylessness lemma. The clock's weight Λ/(Λ + ω) and the memorylessness are
   proved or stated in the trial (Section 6.4).
4. **Junk values.** `Kernel.map`, `Kernel.withDensity` and `Kernel.compProd` give 0 outside their
   hypotheses, and the Bochner integral of a function that is not integrable is 0; the finite
   layer has no junk values. Statements on the measurable layer that compute a law or a value
   carry `MeasurableData` and the measurability of the policy and the metric's data.
5. **Ruling 34 and ruling 20.** Plan Section 5.1 (the entry for κ), task 7.1 and the row
   `Core/Measurable` of Section 7.3 describe the measurable layer by κ, in which the wait precedes
   the action; ruling 20 attaches the law to the whole move. κ covers the finest models only.
   Question MS1.
6. **The cost of sharing names.** `StatePolicy.OnMenu`, `IsPolicy` and `IsPolicyAtDraws` take an
   `EventGameForm`, so their counterparts move to the namespace `KernelForm`; eleven definitions
   are duplicated with the same bodies (`infoAt`, `label`, `menuAt`, `labelOf`, `weight`, `lift`,
   `liftInfo`, `closeWith`, `hit`, `gacBelow`, `gac`). A common base structure of `info`, `wp`
   and `rank`, or predicates on a menu function (`OnMenu` of `menuAt`), would remove most of the
   duplicates; that is a change of the core, to be weighed before the freeze only if the two
   layers are to share these definitions literally.
7. **Conditions of Mathlib's disintegration.** `notes/model-design.md`, Section 2.13, says that
   Mathlib constructs conditional kernels when the conditioned component is standard Borel.
   Mathlib's `Kernel.condKernel` asks in addition that the source be countable or the other
   component countably generated (`CountableOrCountablyGenerated`) [read off:
   `Probability/Kernel/Disintegration/StandardBorel.lean`]. For κ on a standard Borel space of
   states with countable event types this holds, so nothing changes; the sentence is incomplete.
8. **Embedded forms and standard Borel spaces.** Ruling 34 asks standard Borel state spaces. An
   embedded finite form is standard Borel when its states are countable (a countable discrete
   space is); the embedding of Section 3 needs no such hypothesis, and only the disintegration
   asks it.

---

## 10. Answer of 14 December 2026 (ruling 87)

Added on 14 December 2026, before the trial files of phase 2 (plan rule 35). The user answered
MS1 by ruling 87, option (a): on the measurable layer the law of a wait may depend on the action
and on the landing, and each whole move carries its own law, as on the finite layer (ruling 20);
κ and the occupation kernel of ruling 34 are derived, and exist for the finest models, where the
wait is fixed before the action. Where this section differs from Sections 1 to 9, it prevails;
those sections keep their phase-1 text.

1. **The design stands.** Option (f1) was the working default of the trial (Section 2.3): `hold :
   Move S X → D` is a field, κ (`kappa`) and the occupation kernel (`Occupation`) are definitions
   on the forms with `HoldOnDraws h`, which are the finest models of ruling 20. Qualification 1 of
   Section 5.5 is now the ruling, not a question: a form without `HoldOnDraws` has no κ by design,
   and that is not a failure under R2. R2 asks κ of the finest models only.
2. **The core since phase 1.** Ruling 76 added `GameSig.withMemoryFor`, its lemma and
   `Move.forgetMem` (`Core/Fin.lean`) and the trie, `tableValueT` and the listing `rankSearch`
   under `reachableStates` (`Core/Eval.lean`) [read off]. No declaration of the table of Section 0
   changed its statement: `Move` keeps its five fields, and `EventGameForm`, `WF`, the policies,
   `moveLaw`, `pathLaw`, `linValue`, `linSolve` and `rankFix` are as phase 1 read them. The table
   evaluator and `reachableStates` have no counterpart (Section 8). The design needs no change.
3. **The plan.** The rewording that ruling 87 asks of plan Section 5.1, task 7.1 and the row
   `Core/Measurable` of Section 7.3 is already in the plan (a dated sentence in each). Two
   sentences still read "only through κ and O" (Section 5.1, "and through nothing else"; task
   7.1, "reads the laws of motion only through"); under ruling 87 they hold for the finest models
   only, and the coarse models are read through the law of each move. The main session words it.

---

## 11. Result of phase 2 (14 December 2026)

The four files of Section 6.1 are written; `lake build SafeAgents.Measurable.Clock
SafeAgents.Measurable.Stated` passes [checked]. `Form.lean` (738 lines), `Embed.lean` (401) and
`Clock.lean` (377) have no `sorry`; `Stated.lean` (125) has 10, one per statement it lists.

### 11.1 What is proved, against Section 6.5

- **Proved (P as planned)** [checked]: every item of the row P except two; `linValue_local` is named
  `linOp_local` (the one-step operator is `linOp`), and E10 on the embedded form
  `lift_toKernelForm_measurableIn` (`lift_measurableIn` is the general lemma). Beyond the list:
  `toMeasure_eq_sum`, `ae_toMeasure_iff`, `lintegral_toMeasure_bind` and `_map`,
  `isSFiniteKernel_of_discrete`, `kappa_condKernel` (every finite κ on a standard Borel space is
  `kappa h` of the form with `pre := κ.fst`), `laplaceWeight_timeInState`, `ae_moveLaw`,
  `expMeasure_singleton`.
- **Marked P, not proved** (reported as not run): `measurable_cons` and E6 `pathLaw_toKernelForm`,
  now statements of `Stated.lean`. Without `measurable_cons` the path law of Section 2.7 may be
  the junk value 0 from its first step; the path law is not part of the shape (σ1 to σ5).
- **S**: the eight statements of Section 6.5, with `WaitLaw.toMeasure` defined (a cut clock is
  `expWait Λ` conditioned on `[0, d)`; a sequence the image of the product under the sum).

*Status (24 December 2026).* Seven of the ten statements are proved under their names and have left
`Stated.lean`, which has 3 `sorry`: `measurable_cons` (`SafeAgents/Measurable/ProofsCons.lean`), so
the path law is not the junk value 0; `restLaw_expWait` and `raceKernel_eq_race`
(`ProofsClock.lean`); `WaitLaw.isProbabilityMeasure_toMeasure` (`ProofsFamily.lean`);
`isProbabilityMeasure_moveLaw`, `stepAt_le_one` and `pathLaw_isProb`
(`Trial/Measurable/ProofsLaws.lean`). Open: `measurable_linValue`, `pathLaw_toKernelForm` (E6) and
`WaitLaw.laplaceWeight_toMeasure`.

*Status (25 December 2026).* These three are proved, too, under their names (`ProofsValue.lean`,
`ProofsPath.lean`, `ProofsLaplace.lean`). `Stated.lean` holds definitions only, and no file of
`Trial/Measurable/` has a `sorry`.

### 11.2 The half-test (Section 5.3), as found

| Item | Finite | Counterpart found | Class |
|---|---|---|---|
| σ1 | `pre` | `pre : Kernel X (S.E × X)` | kernel |
| σ1 | `isTerminal` | `IsTerminal` (`pre x = 0`); E2 proves they agree | renamed |
| σ1 | `pre_nonneg`, `pre_mass` | none; `pre_mass` at every state (Mathlib's class) | none; kernel |
| σ2 | `hold`, `NoWait`, `WaitWF`, `weight` | the same | same |
| σ2 | `WF.hold_wf` | `ForAEMove` of the same | a.e. |
| σ3 | `info`, `wp`, `rank` | the same; measurability in `MeasurableData` | same |
| σ3 | `land e y a` | `land e (y, a)`; one kernel `landKernel` | kernel |
| σ3 | `IsMove`, `RankLaw`, clauses of `WF` | `ForAEMove`, `RankLaw`, clauses a.e. | a.e. |
| σ4 | `UnitWeight`, `laplaceWeight_unitWeight` | the same, a.e. | a.e. |
| σ4 | `moveLaw`, `moveLawAt`, `step`, `stepAt` | kernels; `moveLawAt` by a density | kernel |
| σ4 | `linValue`, `linValue_eq` | `rankFix` of `linOp`, an integral | kernel |
| σ4 | `gacBelow`, `gac` | the same bodies | same |
| σ4 | `OnMenu`, `IsPolicy`, `IsPolicyAtDraws` | in `KernelForm`; the last a.e. | renamed |
| σ5 | `TimeInState`, `InstantSubmoves`, `EventTimes` | the same, a.e.; `Timed` | a.e. |
| σ5 | `DrawOnly` | `HoldOnDraws h` | renamed |
| σ5 | `Shape.weight_timeInState` | `weight_timeInState` (a.e.) | same |
| — | none | `holdKernel`, `kappa`, `Occupation` | new |

Against the expectation: `pre_mass` holds at every state (not a.e.), and `linValue` is not the
finite body (`linSolve` of `linConst` and `linKernel`) but `rankFix` of a one-step operator that
integrates against `moveLaw`; E7 proves the two equal.

- **Ruling 34's interface** [checked]: `kappa h := G.pre ⊗ₖ holdKernel h`; `kappa_fst`
  (s-finite `pre`, measurable `h`); `kappa_disintegrate` and `kappa_condKernel` (standard Borel
  states, countable event types, finite κ). `Occupation.Agrees` reads `kappa` and `lebNN`; no
  rate.
- **The embedding** [checked]: E1 to E5 and E7 to E10. E4 and E7 need `hG` and `hσ` only, for
  the signs; E7 also a complete `V`. E5 needs `Measurable w` besides: `Move S X` is not discrete
  for an uncountable discrete `X`, and `Kernel.withDensity` is 0 for a weight that is not
  measurable; with countable states every weight is measurable. E9 needs countable `X`, `S.E`,
  `S.A`, not `S.B`.
- **Continuous laws with the time in the state** [checked]: `ClockExample.form` is a
  `KernelForm` with `wf`, `measurableData`, `timed`; `durationLaw_eq` (the duration from a
  waiting state has the law `expMeasure Λ`); `gac_eq` (GAC Λ/(Λ + ω) for 0 < Λ, 0 ≤ ω);
  `raceKernel` from the age, `d` and Λ only, with `restLaw_dirac` and `raceKernel_fixed`.

### 11.3 Reported, not counted

- **Duplicated definitions with the same bodies**: twelve, the eleven of finding 6 and
  `infoTuple`.
- **Hypotheses from junk values** (finding 4): s-finite landing kernels (`[∀ e, IsSFiniteKernel
  (G.land e)]`) for `lintegral_moveLaw`, `ae_moveLaw` and every value lemma; s-finite `pre` for
  `lintegral_moveLaw` and `kappa_fst`; `Measurable G.rank` for `linValue_eq`, `linValue_unique`,
  `linValue_eq'`, `gacBelow_eq`; measurable weights that are not negative for `linValue_eq'` and
  E5; `σ.MeasurableIn` for `toKernel_apply`; `[CompleteSpace V]` for E7. Countability: `S.A` for
  the policy kernel, `S.E` for `landKernel`.
- **Deviations from Section 2** [checked]: `Meas.toMeasure` is `Measure.sum` over all points (equal
  to the finite sum, `toMeasure_eq_sum`) and sits in `Form.lean`; the policy kernel has the
  source `S.E × X`, `landKernel` the source `(S.E × X) × S.A`; `moveLaw` is the image of
  `Kernel.id ×ₖ stages σ` under `moveOf`.

### 11.4 Verdict

None of R1 to R5 holds [checked, with one reading by hand]. R1: every datum and machine of the
list has a counterpart of the same role, and the law of the wait is a measurable `hold` of the
whole move. R2: `kappa`, `kappa_fst` and `kappa_disintegrate` are proved, for the finest models
(ruling 87). R3: no statement needs a rate; the weight of a timed move is `e^(−ω d)` of its
duration. R4: E4, E5 and E7 hold; E5's `Measurable w` is the cost of a junk value, reported
under Section 5.4 and automatic for countable states [by hand: if R4's "beyond the discrete
σ-algebra and the countability of the signature's carriers" is read strictly, this hypothesis is
beyond them for uncountable states; the main session decides]. R5: the timed clock and the race
are written and their values proved.

**L4 holds for the measurable layer**, and the second half of its test is passed, with the
qualifications of Section 5.5 (the first is now ruling 87) and these: E5 takes measurable
weights; `measurable_cons` and E6 are not proved, so the path law is untested; the race's
identity with the race of the two rests (`raceKernel_eq_race`) and memorylessness are statements
only (all of these are proved since, so the path law is tested: the status in 11.1).

## 12. Agreement of the power quantities, motion, an example (25 December 2026)

All statements of this section are proved in `Trial/Measurable/`, unless marked.

### 12.1 Agreement

`PowerSpec` lists what the power quantities read besides the model: goals, weights, exponents,
discounts, behaviours, values at the end. `powerCap`, `countOf`, `indivOf`, `presentOf`, `powerLow`
and `powerLong` are the same formulas for both kinds of forms (`Agree.lean`). `Agreement` collects
the equalities; `agreement` proves them for `G` and `G.toKernelForm` with any type of laws,
`agreement_laws` for the finite family of laws and Mathlib's probability measures
(`WaitLaw.toProb`), if every cut clock carries the exact number `e^(−Λ d)`. Both are for a
well-formed `G` with countably many states and for behaviours that are policies at its draws.
`KernelForm.powerLow_eq` is the recursion `V(x) = E[κ (1 − w) 2^(−η P(x)) + w V(x′)]`.

### 12.2 The two kernels and the four properties (`Occupation.lean`)

`Motion` has the event kernel `κ(x; (e, y), τ)` and the occupation kernel `O(x; ds, dz)`; both are 0
where the play has ended. `Meas`, `Agrees` (for a form: `Occupation.Agrees`, by definition),
`TimeConsistent`, `NoAccumulation` (for a landing kernel, `P(at least n events by T) → 0`). The
family `M_s` is not a third kernel: time consistency asks that one exists, with its laws at all
times (`IsFamily`). Rates of at most `Λ` exclude accumulation (`noAccumulation_of_rateLE`). Two
examples (`OccupationNot.lean`): a fixed wait whose elapsed time is not in the state has the first
two properties and is not time consistent (`fixedWait_meas_agrees`, `fixedWait_not_consistent`);
events without any wait accumulate (`atOnce_accumulates`).

### 12.3 Flows (`FlowModel.lean`)

A jointly measurable flow, a measurable intensity `≤ Λ` with `Λ > 0`, a law of the type of event, no
guards; the flow does not leave the states where the play goes on, so the play ends at events only.
The wait has the survival function `e^(−H(x, t))` with `H` the intensity met so far; `M_s(x; ·)` is
the point mass at `φ_s x` with this weight. All four properties hold (`FlowModel.WF.properties`). An
event comes almost surely by hypothesis (`exhaust`); otherwise the wait may be infinite, and
property 2 in the form of the note fails [by hand].

With guards [not in Lean]: at the first entry `t*` of the flow into a closed set an event is forced,
the wait is the minimum of `t*` and the wait above, and `M_s = 0` for `s > t*`. Forced events that
have a least distance `δ` in time are at most `T/δ + 1` in a time `T`.

### 12.4 Example and real time

`WalkForm.lean`, `WalkPower.lean`: a ride on a line, the position in `ℝ`. For goals "end in an
interval to the right of the start" and one fixed behaviour, in which the person gets off at the
bell, closed expressions for capability, count, individual and present power (`cap_choice`,
`powers_choice`); that for long-term power is by hand. This behaviour is a best one for a goal that
does not contain the position 0 [by hand].

`LongTerm.lean`: for `ρ = 1`, along one path on which power is constant between its finitely many
events, the integral over real time of the discounted powerlessness is the sum over the stays
(`integral_path`), so `κ = 1/ω`.

### 12.5 Actions from a compact space (26 December 2026)

**[Lean]**, `Trial/Measurable/VersionsCompact.lean` and `VersionsCompactAhead.lean`. States are
discrete and at most countably many, the number of moves is bounded, and the actions form a compact
metric space; chances, rewards and discounts are continuous in the action, and rewards are bounded
(`CompactMenu`). Then a best behaviour exists. It draws no lots and reads only the state and the
number of moves left (`CompactMenu.exists_best`), and no behaviour gets more, also with lots and
with a memory for all that has happened (`behave_le_best`). Finite menus whose greatest distance to
an action tends to 0 have best values that tend to the best value (`tendsto_bestOn`).
