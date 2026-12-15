import SafeAgents.Axiomatics.Classical
import SafeAgents.Power.Axioms.TickReadings
import Trial.Parallel.TickProduct
import Trial.Power.TickModel

/-!
# Trial: the readings of part (e) on the Tick domain (plan task 2.20)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/TickReadings.lean`. What stays here: the theorems whose
proofs are left as `sorry` and the claims (`def … : Prop`), which move once proved.

The specification is `notes/tick-domain.md`, Sections 1.4, 3 and 4, with rulings 56, 59, 62 and
63.  The readings are predicates on the general objects of `Trial/Power/Objects.lean`
(`GACObject`, `IPObject`, `PPObject`, `TPObject`, `LPObject`), over the situations of the Tick
domain (`TickSit`): a model with the witnesses of `IsTick`, and the robot's profile.  The profile
is the robot's planned policy, the basis of the readings under ruling 63; the other bases are
stated in `Trial/Power/Bases.lean`, not here.  A situation is admissible (`TickSit.Adm`) if the
clauses of `IsTick` hold, the profile is a policy and weak coverage holds under it.  The discount
rule is the object's own (ruling 57).

*14 December 2026, rulings 57 and 58* (`notes/model-design.md`, Section 8.1a).  The family of
discount rules that the readings fixed (`RuleFamily`, one rule for each signature and type of
states) is gone: the rule is a part of each object, and every reading and claim lost its argument
`ρ`; they say the same.  The record's weights (ruling 58), which P, T and L may read, are 1 on
the Tick domain: `IsTick` repeats the record clauses of `IsRound`, which now include unit weights
(`unitWeights`), so every reading here is the paper's unweighted reading; the weighted forms are
those of `Trial/Power/Axioms/Weighted.lean`.

*14 December 2026, the finding of `notes/semi-markov-domain.md`, Section 10, item 1* (fixed as
its Section 11.5 says).  `TickSit.par` has the start states `parStart`, so the admissibility of a
product (`(σ₁.par σ₂ μ κ).Adm`) asked weak coverage at every start state of the product, with a
pending draw or with a component inside an event, reachable or not, where the closure gives none
(`parA_weak_of_persistent` gives it at `parFreshStart`; `TickExample.PendingExample` fails at a
pending start state).  Now `TickSit.AdmAt σ wc` asks weak coverage at the states `wc`;
`TickSit.Adm σ` is `σ.AdmAt σ.start`, as before; and `TickSit.ParAdm` is the admissibility of a
product with weak coverage at `parFreshStart`.  **The scope changed** of `AxiomI7Z` and `AxiomP8Z`
(the hypothesis `(σ₁.par σ₂ μ κ).Adm` became `σ₁.ParAdm σ₂ μ κ`) and of `AxiomT8w` and `AxiomL5w`
(the same, and weak coverage of the product at the start states of its plays from the pair,
`playStarts`, where T and L read P): they speak of more products, those that (M13) uses.  The
claims `TickZ2` and `TickP8Z`, which take `AxiomI7Z` and `AxiomP8Z` as hypotheses, change with
them.  No other reading changed.

The helpers for laws and sequences of values (`valueLaw`, `RaisesLaw`, `NearLaw`, `NearList`,
`NearProfile`) are those of `Trial/Power/Axioms/Common.lean`.  Every reading is a predicate of its
own (ruling 46); a claim whose argument in the specification is a sketch or cites a theorem is
stated as a proposition (as the first theorems of part (e) are); a claim argued by hand in full is
a theorem, without proof.

## What is here

* The situations: `TickSit` (`AdmAt`, `Adm`, `target`, `law`, `capv`, `ipv`, `ppv`, `tpv`,
  `lpv`, `playStarts`), `TickSit.par` (the race product of two situations) and `TickSit.ParAdm`
  (its admissibility), `TickModel.sit`.
* Level C: `EventGameForm.startSeq`, `EventGameForm.hitTime`, `TickSit.hitTimeLaw`,
  `TickSit.EventDuration`, `TickSit.nextLaw`, `TickSit.AttainedNow`, `TickGACStep`;
  `AxiomC1cTick`, `AxiomC2aTick`, `AxiomC3Tick` (at states), `AxiomC3t` (in time),
  `AxiomC4aTick` (one dependence), `AxiomC4t` (one for each duration), `AxiomC5aTick`,
  `TickGACForm`; `FindingC3StatesC1c` (M2), `FindingC4aC3t` (M3), `TickFirstTheoremGAC` (M4);
  `TickGACPowForm` (that form with `f` a power, the level below `FindingI6aPowerWC`, `TickZ2`
  and the claims of the level P).
* Level I and P: `TickIPAt`, `AxiomI1aTick`, `AxiomI2aTick`, `AxiomI4bTick`, `AxiomI5aTick`,
  `AxiomI6aTick`, `AxiomI6nTick`, `ScaledRealised`, `TickIPSumForm`, `AxiomI7Z`; `TickPPAt`,
  `AxiomP5aTick`, `TickPPSumForm`, `AxiomP8Z`; `TickIPPaperForm` (formula (2), the level below
  the claims of the level P); `FindingI6nI2aTick` (M7), `FindingI6aPowerWC`, `FindingP5aExpWC`
  (M8), `TickIPSumFormPar` (the sum form at the pairs of `AxiomI7Z`), `TickPPOfIPPar`
  (`P = Ψ(I)` at the pairs of `AxiomP8Z`), `TickZ2`, `TickP8Z` (M13).
* Level T and L: `tickPairs`, `ticks`, `tickSeq`, `TickTPAtW`, `TickTPAt`; `AxiomT0w`,
  `AxiomT1w`, `AxiomT2w` … `AxiomT7w`, `OneUnitAt`, `parHist₁`, `parHist₂`, `AxiomT8w`,
  `AxiomL5w`.
* Refinement: `TickModel.insertHumanPolicy` (the humans' policies transported), `AxiomR0`
  (insertion, ruling 62), `FindingSplitConflict` (M11, at level C).

## Statements

* Proved: `FindingSplitConflict` (a strictly increasing dependence with `ψ 1 < 1` puts the copy
  inside a wait above the start of the wait).
* Stated, without proof: `FindingC3StatesC1c`, `FindingC4aC3t`.
* Stated as propositions (claims whose argument is a sketch or cites a theorem):
  `TickFirstTheoremGAC`, `FindingI6nI2aTick`, `FindingI6aPowerWC`, `FindingP5aExpWC`, `TickZ2`,
  `TickP8Z`.

## Choices to revisit

* The readings are on the general objects with the situations of `IsTick`, so that the race
  product (`TickSit.par`) is available for (T8-w), (L5-w), (I7-Z) and (P8-Z); the operations on
  the type `TickModel` enter through `TickModel.sit`.
* The discount rule is the object's (ruling 57); no reading ties it to the situation.
* The Tick domain asks unit weights (ruling 58, through `IsTick.unitWeights`); a Tick domain
  with weights, for coarse models, is not defined.
* The counted humans are the record's `relevant` (the list `humans` of `IsTick`), not empty where
  an aggregate is read.
* The duration of the last state of a play (a terminal state) is one unit of time.
* (R0) is stated at the levels C, I, P (at the state and its copy) and L (at the state); its part
  at level T needs the image of a play of the original in the refined model, which is not defined.
* (M11) is stated at level C, as the inequality of the dependence that it rests on; the variant
  with waits in ℕ is not a domain of the trial.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level C -/

/-- **(M2): (C1c) and the strict part of (C3) read at states conflict on the Tick domain**.  A
start state outside the goal whose one event, of duration 0, leads into the goal has the hitting
time 0, as a state in the goal has.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C1c) on the Tick domain (`AxiomC1cTick`), it fails (C3) read at states
(`AxiomC3Tick`). -/
theorem FindingC3StatesC1c (C : GACObject K) :
    AxiomC1cTick C → ¬ AxiomC3Tick C := by
  sorry

/-- **(M3): (C4a), one dependence for all durations, conflicts with (C3-t)**.  A state with a
sure event of duration 0 and a state with a sure event of duration 1 to the same state of
capability 1 have the same law of the next capability.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the capability object on the general layer (level C)

The result: if `C` meets (C4a) on the Tick domain (`AxiomC4aTick`), it fails (C3-t) (`AxiomC3t`). -/
theorem FindingC4aC3t (C : GACObject K) :
    AxiomC4aTick C → ¬ AxiomC3t C := by
  sorry

/-- **(M4), the first theorem at level C on the Tick domain**, as a claim: (C1c), (C2a), (C3-t),
(C4-t) and (C5a) give the form `TickGACForm`.  The argument of the specification is a sketch and
cites the theorem on quasi-arithmetic means (step 2 of (M4), the steps of duration 0, whose
values fill `[0, 1]`), which enters as the named hypothesis `QuasiArithRepLottery` (plan rule 8a;
added 15 December 2026).

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`) comes first, then for every capability object `C` on the general layer
over ℝ the readings (C1c), (C2a), (C3-t), (C4-t) and (C5a) on the Tick domain (`AxiomC1cTick`,
`AxiomC2aTick`, `AxiomC3t`, `AxiomC4t`, `AxiomC5aTick`).  Its conclusion is the form of (M4),
`TickGACForm C`. -/
def TickFirstTheoremGAC : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4t C → AxiomC5aTick C → TickGACForm C

/-- **the form of (M4) with `f` a power** (added 15 December 2026, for review, rule 37): the
capability is the `s`-th power of formula (1) in time, `C = (E a^(τ_g − t))^s`, at every start
state of every admissible situation.  This is `TickGACForm` with `f x = x^(1/s)` [by hand];
`s = 1` is the EMPO paper's capability with `γ_h = a`.  The claims of the levels I and P below
are stated on it, the form below them (plan task 3.8 (d)): for `f` of `TickGACForm` not a
power, a wait multiplies `f(C)` by its factor but not `C`, and `TickZ2` fails [a sketch]
(`notes/phase-a-gac-ip.md`, Section 12).
In a formula: there are `s > 0` and `a ∈ (0, 1)` with `C_h^g(x) = (E[a^(τ_g − t(x))])^s` for every
admissible situation `σ` of the Tick domain, every human `h` and goal `g` of `h` (`IsGoal`) and
every start state `x`; the expectation is over the law of the hitting time (`hitTimeLaw`, an integer
number of units), a play that does not hit the goal counting 0.

* `C`: the capability object on the general layer over ℝ, whose form is claimed

The result is the proposition that `C` has this form for some `s` and `a`. -/
def TickGACPowForm (C : GACObject ℝ) : Prop :=
  ∃ (s a : ℝ), 0 < s ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      σ.capv C h g x = ((σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => a ^ k.toNat
        | none => 0) ^ s

/-! ### Level I -/

/-- **(M7): (I6n) conflicts with (I2a) on the Tick domain**, as a claim: with (I1a), (I4b) and
scaled profiles realised, and the profiles `(1, y, y)` for `y` in `(0, 1)`, `(1, 1, 1)` and
`(1, 1)` realised, no individual power satisfies (I2a) and (I6n).  The argument of the
specification is a sketch of the lexicographic form.

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are (I1a) and (I4b) on the Tick domain
(`AxiomI1aTick`, `AxiomI4bTick`), `ScaledRealised`, and the realised profiles named above
(`TickIPAt`).  Its conclusion: (I2a) and (I6n) (`AxiomI2aTick`, `AxiomI6nTick`) do not both hold. -/
def FindingI6nI2aTick : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI1aTick C I →
    AxiomI4bTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, TickIPAt C I {1, y, y} v) →
    (∃ v, TickIPAt C I {1, 1, 1} v) → (∃ v, TickIPAt C I {1, 1} v) →
    ¬ (AxiomI2aTick C I ∧ AxiomI6nTick C I)

/-- **(M8) at level I: under weak coverage (I6a) with (A-I) gives the power form**, as a claim:
the inner function is `α x^ζ` on `[0, 1]`.  The level C enters as the form `TickGACPowForm`
(plan task 3.8 (d); added 15 December 2026): the gadget of (M8) (`notes/tick-domain.md`,
Section 3.3), a random wait before a state, scales every capability of the state alike where `C`
is a power of formula (1) in time; for `f` of `TickGACForm` not a power the premise of (I6a) is
met only for special profiles [open].  The argument of the specification cites the scaling
theorem; no named hypothesis is taken for it: the scaling step is to be proved directly, as in
`notes/phase-a-gac-ip.md`, Section 6, steps 2 to 4, with F2 and F3
(`SafeAgents/Axiomatics/Steps.lean`); the trial's `InvariantGeneratorScale` is excluded (rule 8a,
ruling 99).

The claim has no parameters; inside it, for every capability object `C`, individual power `I` and
functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `TickGACPowForm`, `I` the sum
form (A-I) `I = F(∑ f(C))` (`TickIPSumForm C I f F`), (I6a) on the Tick domain (`AxiomI6aTick`),
`ScaledRealised`, and every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there
are `α` and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerWC : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPSumForm C I f F → AxiomI6aTick C I → ScaledRealised C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-! ### Level P -/

/-- **formula (2) on the Tick domain** (added 15 December 2026, for review, rule 37):
`I = λ ld ∑ C^ζ` with `λ > 0` and `ζ > 1` on every realised profile, the conclusion of `TickZ2`
(with (I5a)); the form of the level I below the claims of the level P (plan task 3.8 (d)), as
`IPPaperForm` is on the Round domain.
In a formula: there are `λ > 0` and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair
(`TickIPAt C I m v`) of a profile `m` of capabilities and an individual power `v`.

* `C`: the capability object on the general layer over ℝ (level C)
* `I`: the individual power object over ℝ (level I), whose form is claimed

The result is the proposition that `I` has formula (2) on the realised profiles. -/
def TickIPPaperForm (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
    v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M8) at level P: under weak coverage (P5a) with (A-P) leaves `f^P` affine or
exponential**, as a claim.  The range of the individual powers is the whole line under weak
coverage, and the shifts are realised.  Stated on the forms below (plan task 3.8 (d); added
15 December 2026): `TickGACPowForm`, with one `a` for every human, so that the gadget of (M8)
(`notes/tick-domain.md`, Section 3.3) scales every capability of every counted human alike, and
`TickIPPaperForm`, under which it moves every `I_h` by the same `δ < 0`.  The argument of the
specification cites the translation theorem; no named hypothesis is taken for it: the
translation step is to be proved directly, by the shift equation on a half-line (F3,
`halfLine_affine` in `SafeAgents/Axiomatics/Steps.lean`), as step 4 of
`notes/phase-a-gac-ip.md`, Section 6, does; the continuity of `f` that it needs is part of
`TickPPSumForm` since its correction of 15 December 2026.  `InvariantGeneratorShift` is not
taken: it asks `f` strictly increasing on the line, which `TickPPSumForm` does not give
(`notes/phase-a-gac-ip.md`, Section 12).

The claim has no parameters; inside it, for every `C`, `I`, aggregate `P` and functions `f`, `F`
over ℝ, the hypotheses are: `TickGACPowForm C`, `TickIPPaperForm C I`, the sum form (A-P)
`P = F(∑ f(I_h))` (`TickPPSumForm I P f F`), (P5a) (`AxiomP5aTick C P`), and the realised
profiles of individual powers are closed under shifts by every `δ < 0` (`TickPPAt`).  Its
conclusion: `f` is affine, `f x = a x + b`, or exponential, `f x = a e^(r x) + b`, for some
`a ≠ 0`, `b`, `r`. -/
def FindingP5aExpWC : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
      ∃ w, TickPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-! ### (I7-Z), (PE3) and (P8-Z) on the Tick domain -/

/-- **the sum form at the pairs of (I7-Z)** (added 15 December 2026, for review, rule 37): at the
states of the proviso of every `ParAdm` race product of admissible situations, the power of a
counted human of the first component is `F (∑ f(C))` over its goals in the product.
`TickIPSumForm` gives this only where the product is admissible (`Adm`: weak coverage at every
`parStart` state), which a `ParAdm` product need not be (`TickExample.PendingExample`); whether
the products of (M13) are is open in general (`notes/semi-markov-domain.md`, Section 10,
item 1).
In a formula: for admissible situations `σ₁`, `σ₂` of the Tick domain with a matching `μ`, `κ` of
movers whose race product is admissible (`ParAdm`), a counted human `h` of `σ₁`, a pair `(x₁, r)` of
the proviso (`DecidedPair`) and the list `gl` without repetitions of the goals of `h` in the
product: `I_h(x₁, r, fresh) = F(∑_{g ∈ gl} f(C_h^g(x₁, r, fresh)))` in the product `σ₁.par σ₂ μ κ`.

* `C`: the capability object on the general layer over ℝ (level C)
* `I`: the individual power object over ℝ (level I), whose form is claimed
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum

The result is the proposition that `I` has the sum form with `f`, `F` at those pairs. -/
def TickIPSumFormPar (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ∀ (σ₁ σ₂ : TickSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (gl : List (σ₁.par σ₂ μ κ).Γ), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ →
    h ∈ σ₁.humans → DecidedPair σ₁ σ₂ x₁ r → gl.Nodup →
    (∀ g, ((σ₁.par σ₂ μ κ).H.goals h).carrier g ↔ g ∈ gl) →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh)
      = F (gl.map fun g => f ((σ₁.par σ₂ μ κ).capv C h g (x₁, r, .fresh))).sum

/-- **(M13), (PE3) on the Tick domain**, as a claim: (A-I) with (I7-Z) and (I5a) give
`I = λ ld Σ C^ζ` with `ζ > 1` on every realised profile.  The argument (the change of step 2:
the inner function is first multiplicative on `(0, γ_h]`) is by hand; its step 3, the outer
function, is the logarithmic equation, which enters as the named hypothesis `AdditiveOuter`
(plan rule 8a; added 15 December 2026).  Added the same day (`notes/phase-a-gac-ip.md`,
Section 12), as for `SMZ2`: the level C as the form `TickGACPowForm` (plan task 3.8 (d)), under
which the capabilities at the pair multiply [by hand]; and the sum form at the `ParAdm` products
of `AxiomI7Z`, `TickIPSumFormPar`.  `TickIPSumForm` asked `F` strictly increasing on the whole
line until 15 December 2026, against the conclusion where profiles `{y}` with `y` near 0 are
realised; corrected to the positive reals (ruling 100).

The claim has no parameters; inside it, the named hypothesis Q3 (`AdditiveOuter`) comes first,
then for every `C`, `I`, `f`, `F` over ℝ: `TickGACPowForm C`, the sum form (`TickIPSumForm`), the
sum form at the pairs (`TickIPSumFormPar`), (I7-Z) (`AxiomI7Z I`) and (I5a) (`AxiomI5aTick C I`).
Its conclusion is formula (2): there are `λ > 0` and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for
every realised pair `(m, v)`. -/
def TickZ2 : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7Z I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **the relation `P = Ψ(I)` at the pairs of (P8-Z)** (added 15 December 2026, for review, rule
37): at the states of the proviso of every `ParAdm` race product of admissible situations with
one counted human, the aggregate is `Ψ` of the individual power.  A relation asked at admissible
situations (`Adm`) gives this only where the product is admissible, which a `ParAdm` product
need not be (`TickExample.PendingExample`); as `TickIPSumFormPar` at the level I.
In a formula: for admissible situations `σ₁`, `σ₂` of the Tick domain, a matching `μ`, `κ` whose
race product is admissible (`ParAdm`), the single counted human `h` of `σ₁` and a pair `(x₁, r)` of
the proviso (`DecidedPair`): `P(x₁, r, fresh) = Ψ(I_h(x₁, r, fresh))` in the product
`σ₁.par σ₂ μ κ`.

* `I`: the individual power object over ℝ (level I)
* `P`: the aggregate object over ℝ (level P)
* `Ψ`: the function of the individual power that gives the aggregate

The result is the proposition that `P = Ψ(I)` at those pairs. -/
def TickPPOfIPPar (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ (σ₁ σ₂ : TickSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.humans = [h] →
    DecidedPair σ₁ σ₂ x₁ r →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = Ψ ((σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh))

/-- **(M13), (P8-Z) on the Tick domain**, as a claim: with one counted human, if the aggregate is
a function of the individual power and (P8-Z) holds, the aggregate is `μ I`; under weak coverage
the individual powers fill the whole line.  Stated on the forms below (plan task 3.8 (d); added
15 December 2026): `TickGACPowForm` and `TickIPPaperForm`, under which the individual powers at
the states of the proviso fill the line and those of the second component an interval `(0, λ)`
(`notes/tick-domain.md`, Section 3.6) [a sketch]; and the relation at the `ParAdm` products of
`AxiomP8Z`, `TickPPOfIPPar`, since the relation asked here at admissible situations does not
reach them.

The claim has no parameters; inside it, for every `C`, `I`, `P` and `Ψ : ℝ → ℝ`, the hypotheses
are: `TickGACPowForm C`, `TickIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start state `x` of
every admissible situation with the single counted human `h`, the same at the pairs of the race
products (`TickPPOfIPPar I P Ψ`), (I7-Z) (`AxiomI7Z I`), (P8-Z) (`AxiomP8Z P`) and `Ψ`
continuous.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def TickP8Z : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), TickGACPowForm C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7Z I → AxiomP8Z P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

end SafeAgents
