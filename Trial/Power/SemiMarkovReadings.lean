import SafeAgents.Power.Axioms.SemiMarkovReadings
import SafeAgents.Power.Axioms.TickFindingsC
import Trial.Parallel.SemiMarkovProduct
import Trial.Power.Axioms.Parallel
import Trial.Power.SemiMarkovModel
import Trial.Power.TickReadings

/-!
# Trial: the readings of part (e) on the SemiMarkov domain (plan tasks 2.20 and 2.1 (b))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/SemiMarkovReadings.lean`. What stays here: the claims
(`def … : Prop`), which move once proved; and the paper's formulas and what reads them (Phase B).
Phase A (plan task 3.8 (b)) proved the two theorems that were open here, `FindingC3StatesC1cSM` and
`FindingC4aC3tSM`, and moved them unchanged to `SafeAgents/Power/Axioms/TickFindingsC.lean`.

The specification is `notes/semi-markov-domain.md`, Sections 6, 8.4, 11.4 and 11.5, with rulings
84 and 85.  The readings are predicates on the general objects of `Trial/Power/Objects.lean`, as
on the Tick domain (`Trial/Power/TickReadings.lean`), over two kinds of situations: those of the
SemiMarkov domain (`SemiMarkovSit`: a model with the witnesses of `IsSemiMarkov` and the robot's
profile) and the timed ones (`TimedSit`: with the time in the state and the event times, in the
scalars, and `EventGameForm.Timed` in the admissibility).  The readings that read times are on
`TimedSit`; the others on `SemiMarkovSit`.  Weak coverage is asked at given states
(`AdmAt`), at the start states of a member (`Adm`) and at `parFreshStart` for a race product
(`ParAdm`), as on the Tick domain since the fix of 14 December 2026.  The objects stay at the
finite family of laws (ruling 85 (a)).

**Unit weights** (ruling 85 (b)).  The SemiMarkov domain asks positive weights; the unweighted
readings of the levels P, T and L (the paper's) ask unit weights of the situations they read
(`SemiMarkovSit.Unit`); the weighted forms are those of `Trial/Power/Axioms/Weighted.lean`.

**Two readings of T** (ruling 85 (c)).  The per-event reading (suffix `Ev`) reads the pairs of
the value of P at a start state and the duration of its event (`eventPairs`); the instant reading
(suffix `Inst`) reads P at the instant states inside the waits.  Every axiom of the levels T and
L says which reading it is stated for; L reads T, so its axioms take the suffix of the reading of
T that they read.

## What is here

* The situations: `SemiMarkovSit` (`AdmAt`, `Adm`, `Unit`, `target`, `IsGoal`, `law`,
  `plainLaw`, `capv`, `ipv`, `ppv`, `tpv`, `lpv`, `IsPlay`, `playStarts`), `TimedSit` (`AdmAt`,
  `Adm`, `hitTimeLaw`, `nextLaw`, `EventDuration`, `AttainedNow`, `par`, `ParAdm`,
  `startTimesLaw`, `SplitOf`); `EventGameForm.hitTimeIn` (the hitting time in the scalars).
* Level C: `SMGACStep`, `AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3SM`, `AxiomC3tSM`, `AxiomC4aSM`,
  `AxiomC4tSM`, `AxiomC5aSM`, `SMGACForm` (with `Real.rpow`); `SMFirstTheoremGAC` (the claim
  (S4)); `SMGACPowForm` (that form with `f` a power, the level below the claims of the levels I and
  P).
* Levels I and P: `SMIPAt`, `AxiomI1aSM`, `AxiomI2aSM`, `AxiomI4bSM`, `AxiomI5aSM`,
  `AxiomI6aSM`, `AxiomI6nSM`, `ScaledRealisedSM`, `SMIPSumForm`, `FindingI6nI2aSM`,
  `FindingI6aPowerSM`, `AxiomI6dSM` (a sure wait of every duration, `AxiomI6D` on
  `semiMarkovDomain`), `FindingI6dPowerSM` (the claim (S5)); `SMPPAt`, `AxiomP5aSM`,
  `SMPPSumForm`, `SMIPPaperForm` (formula (2), the level below the claims of the level P),
  `FindingP5aExpSM`.
* Products: `DecidedPairSM`, `AxiomI7ZSM`, `AxiomP8ZSM`, `SMIPSumFormPar` (the sum form at the
  pairs of `AxiomI7ZSM`), `SMPPOfIPPar` (`P = Ψ(I)` at the pairs of `AxiomP8ZSM`), `SMZ2`,
  `SMP8Z`.
* Levels T and L, per event: `eventPairs`, `SMTPAtEv`; `AxiomT1wEv`, `AxiomT0wEv`,
  `AxiomTMergeEv`, `OneEventAt`, `AxiomT8wEv`, `AxiomL5wEv`; instant: `AxiomR0SplitInst`,
  `AxiomL0SplitInst`.  The readings (T2) to (T8) and (L5) on paths of P under the instant reading
  are not stated (the specification, Section 6.3, an open item).
* Refinement: `AxiomR0SM` (the insertion of `SemiMarkovModel.insertCopy`, at the levels C, I, P
  and L), `FindingSplitConflictSM` (M11).
* The concrete forms, over ℝ (`SMConcrete`): `smC`, `smIP`, `aggr`, `smPP`, `evFold`, `tv`,
  `smTPEv`, `fixedDur?`, `instCap`, `instP`, `expWeight`, `instTerm`, `smTPInst`, `smLP`: the
  paper's formulas on the general layer, the durations read from the laws through weights on laws
  (Section 11.4 of the specification).

## Statements

* Proved: `FindingSplitConflictSM`.
* Proved and moved to `SafeAgents/Power/Axioms/TickFindingsC.lean`: `FindingC3StatesC1cSM`,
  `FindingC4aC3tSM`.
* Stated as propositions: `SMFirstTheoremGAC`, `FindingI6nI2aSM`, `FindingI6aPowerSM`,
  `FindingI6dPowerSM`, `FindingP5aExpSM`, `SMZ2`, `SMP8Z`.  Since 15 December 2026
  (`notes/phase-a-gac-ip.md`, Section 12) `FindingI6aPowerSM`, `FindingI6dPowerSM` and `SMZ2`
  take `SMGACPowForm`, and `SMZ2` also `SMIPSumFormPar`; `FindingP5aExpSM` and `SMP8Z` take
  `SMGACPowForm` and `SMIPPaperForm`, and `SMP8Z` also `SMPPOfIPPar`.

## Choices to revisit

* `AxiomR0SplitInst` is stated on the laws of T and of the start states over the plays
  (`TimedSit.SplitOf`), since the image of a play in the model with a split wait is not defined.
* (C1c) is read on timed situations; the reading without time through the Laplace transform (the
  specification, Section 6.1) is not stated.
* `smTPInst` reads a wait as instants only where its law is one fixed piece; another law (a
  clock) contributes its per-event term.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level C -/

/-- **(S4), the first theorem at level C on the timed part**, as a claim; it needs the events of
every duration that the domain has.  The argument [a sketch] (`notes/phase-a-gac-ip.md`,
Section 8) applies the lottery representation to the steps of duration 0, whose values fill
`[0, 1]`, and the logarithmic equation, after a change of variable, to the factors of the sure
steps (`a_d = a^d`); both enter as named hypotheses (plan rule 8a), `QuasiArithRepLottery` and
`AdditiveOuter` (added 15 December 2026).

The claim has no parameters; inside it, the named hypotheses Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) come first, then for every capability object
`C` on the general layer over ℝ the readings (C1c), (C2a), (C3-t), (C4-t) and (C5a) on the timed
part (`AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3tSM`, `AxiomC4tSM`, `AxiomC5aSM`).  Its conclusion is
the form of (S4), `SMGACForm C`.

Status (wave 9): holds emptily, since no object meets (C1c), (C2a) and (C5a) on the timed part
(`not_axiomsC1cC2aC5aSM`); proved so as `smFirstTheoremGAC` (`Trial/Power/LevelCEnd.lean`), and
restated with the steps read at the end of the event as `SMFirstTheoremGACEnd`. -/
def SMFirstTheoremGAC : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSM C →
    AxiomC5aSM C → SMGACForm C

/-- **the form of (S4) with `f` a power** (added 15 December 2026, for review, rule 37): the
capability is the `s`-th power of formula (1) in time, `C = (E a^(τ_g − t))^s`, at every start
state of every admissible timed situation.  This is `SMGACForm` with `f x = x^(1/s)` [by hand];
`s = 1` is the EMPO paper's capability with `γ_h = a`.  The claims of the levels I and P below
are stated on it, the form below them (plan task 3.8 (d)): for `f` of `SMGACForm` not a
power, a wait multiplies `f(C)` by its factor but not `C`, and `FindingI6dPowerSM` and `SMZ2`
fail [a sketch] (`notes/phase-a-gac-ip.md`, Section 12).
In a formula: there are `s > 0` and `a ∈ (0, 1)` with `C_h^g(x) = (E[a^(τ_g − t(x))])^s` for every
admissible timed situation `σ`, every human `h` and goal `g` of `h` (`IsGoal`) and every start state
`x`; the expectation is over the law of the hitting time (`hitTimeLaw`), a play that does not hit
the goal counting 0.

* `C`: the capability object on the general layer over ℝ, whose form is claimed

The result is the proposition that `C` has this form for some `s` and `a`. -/
def SMGACPowForm (C : GACObject ℝ) : Prop :=
  ∃ (s a : ℝ), 0 < s ∧ 0 < a ∧ a < 1 ∧
    ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      σ.capv C h g x = ((σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0) ^ s

/-! ### Level I -/

/-- **(M7) on the domain**, as a claim: (I6n) conflicts with (I2a).

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are: (I1a) and (I4b) on the domain (`AxiomI1aSM`,
`AxiomI4bSM`), the scaled profiles are realised (`ScaledRealisedSM`), and the profiles `{1, y,
y}` for every `y ∈ (0, 1)`, `{1, 1, 1}` and `{1, 1}` are realised (`SMIPAt`). Its conclusion:
(I2a) and (I6n) (`AxiomI2aSM`, `AxiomI6nSM`) do not both hold. -/
def FindingI6nI2aSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI1aSM C I → AxiomI4bSM C I →
    ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, SMIPAt C I {1, y, y} v) →
    (∃ v, SMIPAt C I {1, 1, 1} v) → (∃ v, SMIPAt C I {1, 1} v) →
    ¬ (AxiomI2aSM C I ∧ AxiomI6nSM C I)

/-- **(M8) at level I on the domain**, as a claim: (I6a) with (A-I) gives the power form. The level
C enters as the form `SMGACPowForm` (plan task 3.8 (d); added 15 December 2026): the argument scales
every capability of a state alike by a wait before it (`notes/tick-domain.md`, Section 3.3, (M8);
`notes/semi-markov-domain.md`, Section 6.1, (S5)), which a wait does where `C` is a power of formula
(1) in time; for `f` of `SMGACForm` not a power the premise of (I6a) is met only for special
profiles [open]. No named hypothesis: the scaling step is to be proved directly, as in
`notes/phase-a-gac-ip.md`, Section 6, steps 2 to 4, with F2 and F3
(`SafeAgents/Axiomatics/Steps.lean`); the trial's `InvariantGeneratorScale` is excluded (rule 8a,
ruling 99). **Status (wave 11)**: false if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerSM_of`, `Trial/Power/SMFirstIPPow.lean`; that premise holds [by hand]):
`SMIPSumForm` does not ask `f` increasing; the repair is `FindingI6aPowerSMMono` [open].

The claim has no parameters; inside it, for every capability object `C`, individual power `I` and
functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `SMGACPowForm`, `I` the sum form
(A-I) `I = F(∑ f(C))` (`SMIPSumForm C I f F`), (I6a) on the domain (`AxiomI6aSM`), the scaled
profiles are realised, and every profile `{y}` with `y ∈ (0, 1]` is realised.  Its conclusion:
there are `α` and `ζ > 0` with `f x = α x^ζ` on `[0, 1]`. -/
def FindingI6aPowerSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → AxiomI6aSM C I → ScaledRealisedSM C I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **(S5)**, as a claim: with (A-I), (I6d) and the sure waits of every duration whose factors fill
`(0, 1]`, the inner function is a power. The level C enters as the form `SMGACPowForm` (plan task
3.8 (d); added 15 December 2026): a sure wait of duration `d` before a state multiplies its
capabilities by `a^(s d)`. Without it the claim fails [a sketch]: with `C = g⁻¹(E a^(τ_g − t))`,
`g x = (x + x²) / 2`, and `I = ∑ g(C)²`, the inner function is `g²` (`notes/phase-a-gac-ip.md`,
Section 12). No named hypothesis: the scaling step is to be proved directly, as in
`notes/phase-a-gac-ip.md`, Section 6, steps 2 to 4, with F2 and F3
(`SafeAgents/Axiomatics/Steps.lean`); the trial's `InvariantGeneratorScale` is excluded (rule 8a,
ruling 99). **Status (wave 11)**: false (`not_findingI6dPowerSM`, `Trial/Power/SMFirstIPPow.lean`):
`SMIPSumForm` does not ask `f` increasing, so the zero power has it with `f x = −(x − x²)²`; the
repair is `FindingI6dPowerSMMono` [open].

The claim has no parameters; inside it, for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are:
`SMGACPowForm C`, the sum form `SMIPSumForm C I f F`, (I6d) (`AxiomI6dSM I`), and every profile
`{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0` with `f x = α
x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-! ### Level P (unit weights) -/

/-- **formula (2) on the domain** (added 15 December 2026, for review, rule 37):
`I = λ ld ∑ C^ζ` with `λ > 0` and `ζ > 1` on every realised profile, the conclusion of `SMZ2`
(with (I5a)); the form of the level I below the claims of the level P (plan task 3.8 (d)), as
`IPPaperForm` is on the Round domain.
In a formula: there are `λ > 0` and `ζ > 1` with `v = λ log₂ ∑_{a ∈ m} a^ζ` for every realised pair
(`SMIPAt C I m v`) of a profile `m` of capabilities and an individual power `v`.

* `C`: the capability object on the general layer over ℝ (level C)
* `I`: the individual power object over ℝ (level I), whose form is claimed

The result is the proposition that `I` has formula (2) on the realised profiles. -/
def SMIPPaperForm (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
    v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M8) at level P on the domain**, as a claim: (P5a) with (A-P) leaves `f^P` affine or
exponential.  Stated on the forms below (plan task 3.8 (d); added 15 December 2026):
`SMGACPowForm`, with one `a` for every human, so that a wait scales every capability of every
counted human alike, and `SMIPPaperForm`, under which it moves every `I_h` by the same `δ < 0`
(`notes/tick-domain.md`, Section 3.3, (M8); `notes/semi-markov-domain.md`, Section 6.1, (S5)).
No named hypothesis: the translation step is to be proved directly, by the shift equation on a
half-line (F3, `halfLine_affine` in `SafeAgents/Axiomatics/Steps.lean`), as step 4 of
`notes/phase-a-gac-ip.md`, Section 6, does; the continuity of `f` that it needs is part of
`SMPPSumForm` since its correction of 15 December 2026.  The translation theorem
`InvariantGeneratorShift` is not taken: it asks `f` strictly increasing on the line, which
`SMPPSumForm` does not give (`notes/phase-a-gac-ip.md`, Section 12).

The claim has no parameters; inside it, for every `C`, `I`, aggregate `P` and functions `f`, `F`
over ℝ, the hypotheses are: `SMGACPowForm C`, `SMIPPaperForm C I`, the sum form (A-P) `P = F(∑
f(I_h))` (`SMPPSumForm I P f F`), (P5a) (`AxiomP5aSM C P`), and the realised profiles of
individual powers are closed under shifts by every `δ < 0` (`SMPPAt`).  Its conclusion: `f` is
affine, `f x = a x + b`, or exponential, `f x = a e^(r x) + b`, for some `a ≠ 0`, `b`, `r`. -/
def FindingP5aExpSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    (∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
      ∃ w, SMPPAt I P (m.map fun a => a + δ) w) →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-! ### (I7-Z), (PE3) and (P8-Z) on the timed part -/

/-- **the sum form at the pairs of (I7-Z)** (added 15 December 2026, for review, rule 37): at the
states of the proviso of every `ParAdm` race product of admissible timed situations, the power
of a counted human of the first component is `F (∑ f(C))` over its goals in the product.
`SMIPSumForm` gives this only where the product is admissible (`Adm`: weak coverage at every
`parStart` state), which a `ParAdm` product need not be; whether the products of (M13) are is
open in general (`notes/semi-markov-domain.md`, Section 10, item 1).
In a formula: for admissible timed situations `σ₁`, `σ₂` with a matching `μ`, `κ` of movers whose
race product is admissible (`ParAdm`), a counted human `h` of `σ₁`, a pair `(x₁, r)` of the proviso
(`DecidedPairSM` with the duration `d`) and the list `gl` without repetitions of the goals of `h` in
the product: `I_h(x₁, r, fresh) = F(∑_{g ∈ gl} f(C_h^g(x₁, r, fresh)))` in the product `σ₁.par σ₂ μ
κ`.

* `C`: the capability object on the general layer over ℝ (level C)
* `I`: the individual power object over ℝ (level I), whose form is claimed
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum

The result is the proposition that `I` has the sum form with `f`, `F` at those pairs. -/
def SMIPSumFormPar (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : ℝ) (gl : List (σ₁.par σ₂ μ κ).Γ), σ₁.Adm → σ₂.Adm →
    σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans → DecidedPairSM σ₁ σ₂ x₁ r d → gl.Nodup →
    (∀ g, ((σ₁.par σ₂ μ κ).H.goals h).carrier g ↔ g ∈ gl) →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh)
      = F (gl.map fun g => f ((σ₁.par σ₂ μ κ).capv C h g (x₁, r, .fresh))).sum

/-- **(M13), (PE3) on the domain**, as a claim.  The outer function is fixed by the logarithmic
equation, as in step 3 of (M13) (`notes/tick-domain.md`, Section 3.6), which enters as the named
hypothesis `AdditiveOuter` (plan rule 8a; added 15 December 2026).  Added the same day
(`notes/phase-a-gac-ip.md`, Section 12): the level C as the form `SMGACPowForm` (plan task
3.8 (d)), under which the capabilities at the pair multiply, `C^(g₁ × g₂) = C^(g₁) · C^(g₂)`
[by hand]; and the sum form at the `ParAdm` products of `AxiomI7ZSM`, `SMIPSumFormPar`, since
`SMIPSumForm` gives it only at admissible ones (`Adm`).  Until 15 December 2026 `SMIPSumForm`
asked `F` strictly increasing on the whole line, which made this claim hold only emptily where
profiles `{y}` with `y` near 0 are realised; corrected to the positive reals (ruling 100).

The claim has no parameters; inside it, the named hypothesis Q3 (`AdditiveOuter`) comes first,
then for every `C`, `I`, `f`, `F` over ℝ: `SMGACPowForm C`, the sum form (`SMIPSumForm`), the sum
form at the pairs (`SMIPSumFormPar`), (I7-Z) on the domain (`AxiomI7ZSM I`) and (I5a)
(`AxiomI5aSM C I`).  Its conclusion is formula (2): there are `λ > 0` and `ζ > 1` with `v = λ
log₂ ∑_{a ∈ m} a^ζ` for every realised pair `(m, v)`. -/
def SMZ2 : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSM I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **the relation `P = Ψ(I)` at the pairs of (P8-Z)** (added 15 December 2026, for review, rule
37): at the states of the proviso of every `ParAdm` race product of admissible timed situations
with unit weights and one counted human, the aggregate is `Ψ` of the individual power.  A
relation asked at admissible situations (`Adm`) gives this only where the product is admissible,
which a `ParAdm` product need not be; as `SMIPSumFormPar` at the level I.
In a formula: for admissible timed situations `σ₁`, `σ₂` with unit weights, a matching `μ`, `κ`
whose race product is admissible (`ParAdm`), the single counted human `h` of `σ₁` and a pair `(x₁,
r)` of the proviso (`DecidedPairSM`): `P(x₁, r, fresh) = Ψ(I_h(x₁, r, fresh))` in the product
`σ₁.par σ₂ μ κ`.

* `I`: the individual power object over ℝ (level I)
* `P`: the aggregate object over ℝ (level P)
* `Ψ`: the function of the individual power that gives the aggregate

The result is the proposition that `P = Ψ(I)` at those pairs. -/
def SMPPOfIPPar (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : ℝ), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    σ₁.humans = [h] → DecidedPairSM σ₁ σ₂ x₁ r d →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = Ψ ((σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh))

/-- **(M13), (P8-Z) on the domain**, as a claim: with one counted human, if the aggregate is a
function `Ψ` of the individual power and (P8-Z) holds, the aggregate is `μ I`.  Stated on the
forms below (plan task 3.8 (d); added 15 December 2026): `SMGACPowForm` and `SMIPPaperForm`,
under which the individual powers at the states of the proviso fill the line and those of the
second component an interval `(0, λ)` (`notes/tick-domain.md`, Section 3.6) [a sketch]; and the
relation at the `ParAdm` products of `AxiomP8ZSM`, `SMPPOfIPPar`, since the relation asked here
at admissible situations does not reach them.

The claim has no parameters; inside it, for every `C`, `I`, `P` and `Ψ : ℝ → ℝ`, the hypotheses
are: `SMGACPowForm C`, `SMIPPaperForm C I`, `P(x) = Ψ(I_h(x))` at every start state `x` of every
admissible situation with unit weights and the single counted human `h`, the same at the pairs of
the race products (`SMPPOfIPPar I P Ψ`), (I7-Z) (`AxiomI7ZSM I`), (P8-Z) (`AxiomP8ZSM P`) and `Ψ`
continuous.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def SMP8Z : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), SMGACPowForm C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSM I → AxiomP8ZSM P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### The concrete forms, over ℝ -/

namespace SMConcrete

variable {S : GameSig} {Γ X : Type}

/-- **the capability** (formula (1) in time): with the weight `δ` on the laws of the waits.
In a formula: `C_h^g(x)` is `H.cap` at `x` with the weight `δ(ℓ_m)` of the law `ℓ_m` of the wait of
every move `m` (`W.weight δ`) and the continuation 0.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is the capability, a real number. -/
noncomputable def smC (δ : WaitLaw ℝ → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X) : ℝ :=
  H.cap W.toEventGameForm (W.weight δ) π h (fun _ _ => 0) g x

/-- **individual power** (formula (2)): `ld Σ_g C^ζ` over the listed goals `gl h`.
In a formula: `I_h(x) = log₂ ∑_{g ∈ gl h} C_h^g(x)^ζ` with `C` of `smC`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `h`: the human
* `x`: the state

The result is the individual power, a real number. -/
noncomputable def smIP (δ : WaitLaw ℝ → ℝ) (ζ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X) : ℝ :=
  Real.logb 2 ((gl h).map fun g => smC δ W H π h g x ^ ζ).sum

/-- the aggregate of individual powers: `−ld Σ_h 2^(−ξ I_h)`.
In a formula: `−log₂ ∑_{h ∈ who} 2^(−ξ ip(h))`.

* `S`: the signature (for its movers)
* `ξ`: the weight of individual power
* `who`: the counted humans, a list
* `ip`: the individual power of each mover

The result is the aggregate, a real number. -/
noncomputable def aggr (ξ : ℝ) (who : List S.M) (ip : S.M → ℝ) : ℝ :=
  -Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * ip h))).sum)

/-- **present aggregate power** (formula (3)), unweighted.
In a formula: `P(x) = −log₂ ∑_{h ∈ who x} 2^(−ξ I_h(x))` (`aggr`) with `I` of `smIP`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `x`: the state

The result is the present aggregate power, a real number. -/
noncomputable def smPP (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M) (x : X) :
    ℝ :=
  aggr ξ (who x) fun h => smIP δ ζ gl W H π h x

/-- **the sum over the events of a play**: along the moves that end the events (`ms`), from the
start state `x`, each event adds its term and discounts what follows by its weight; the last
start state adds `last`.
In a formula: `evFold x [] = last x` and `evFold x (m :: ms) = term x m + w(m) · evFold m.dst ms`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `w`: the weight of each move, by which it discounts what follows
* `term`: the term of an event, from its start state and the move that ends it
* `last`: the value at the last start state

The result is a function of the start state and the list of moves, a real number. -/
noncomputable def evFold (w : Move S X → ℝ) (term : X → Move S X → ℝ) (last : X → ℝ) :
    X → List (Move S X) → ℝ
  | x, [] => last x
  | x, m :: ms => term x m + w m * evFold w term last m.dst ms

/-- the value of a start state in T: `2^(−η P)`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `η`: the weight of present power in the exponent
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `y`: the start state

The result is `2^(−η P(y))`, with `P` of `smPP`, a real number. -/
noncomputable def tv (δ : WaitLaw ℝ → ℝ) (ζ ξ η : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M) (y : X) :
    ℝ :=
  (2 : ℝ) ^ (-(η * smPP δ ζ ξ gl W H π who y))

/-- **trajectory-specific power, per event**: `−ld Σ_k (Π_(j<k) δ(ℓ_j)) [ℓ_k] 2^(−η P(s_k))`
with `[ℓ] = (1 − δ(ℓ)) / (1 − δ(fixed 1))` and `[1]` for the last state; on the Round domain the
paper's (4).
Here `δ` in the formula is the robot's weight `δr`, `ℓ_j` the law of the wait of the `j`-th event
(the moves of `hist` that end an event, `W.wp`), and `s_k` the start states along them (`evFold`
from `x`).

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `δr`: the robot's weight of a law of waiting time (its discount)
* `η`: the weight of present power in the exponent
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `x`: the start state of the play
* `hist`: the moves of the play (only those that end an event are read)

The result is the value of T, a real number. -/
noncomputable def smTPEv (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (δr : WaitLaw ℝ → ℝ) (η : ℝ)
    (gl : S.M → List Γ) (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) (who : X → List S.M) (x : X) (hist : List (Move S X)) : ℝ :=
  -Real.logb 2 (evFold (fun m => δr (W.hold m))
    (fun y m => (1 - δr (W.hold m)) / (1 - δr (WaitLaw.fixed 1)) * tv δ ζ ξ η gl W H π who y)
    (tv δ ζ ξ η gl W H π who) x (hist.filter fun m => W.wp m.e m.y))

/-- the duration of a law that is one fixed piece.

* `l`: the law of waiting time

The result is `some d` if `l` is the single fixed piece of duration `d`, otherwise `none`. -/
def fixedDur? (l : WaitLaw ℝ) : Option ℝ :=
  match l.entries with
  | [([WaitPiece.fixed d], _)] => some d
  | _ => none

/-- **the capability at an instant state** of age `u` inside the wait of the move `m` of a fixed
duration `d`, after the event's actions: the factor `δ (fixed (d − u))` of the rest of the wait
times the expectation over the landing of 1 in the goal and the capability elsewhere.
In a formula: `δ(fixed(d − u)) · E_{x' ∼ land(m)}[1 if x' ∈ g else C_h^g(x')]`, with `C` of `smC`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `h`: the human
* `g`: the goal label
* `m`: the move whose wait is read (its landing law `W.land m.e m.y m.a`)
* `d`: the fixed duration of the wait
* `u`: the age of the instant state inside the wait

The result is the capability at that instant, a real number. -/
noncomputable def instCap (δ : WaitLaw ℝ → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ)
    (m : Move S X) (d u : ℝ) : ℝ :=
  δ (WaitLaw.fixed (d - u)) * (W.land m.e m.y m.a).expect fun x' =>
    if ((H.goals h).meaning g).reachTarget x' then 1 else smC δ W H π h g x'

/-- P at the instant state of age `u` inside the wait of `m` of duration `d`.
In a formula: `aggr ξ (who m.y)` of `h ↦ log₂ ∑_{g ∈ gl h} instCap(h, g, m, d, u)^ζ`, the counted
humans read at the pre-event state `m.y`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `m`: the move whose wait is read
* `d`: the fixed duration of the wait
* `u`: the age of the instant state

The result is the value of P at that instant, a real number. -/
noncomputable def instP (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ) (gl : S.M → List Γ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (who : X → List S.M)
    (m : Move S X) (d u : ℝ) : ℝ :=
  aggr ξ (who m.y) fun h => Real.logb 2 ((gl h).map fun g => instCap δ W H π h g m d u ^ ζ).sum

/-- the weight of the robot for the rate `ω`: `e^(−ω d)` for a fixed duration `d`.

* `ω`: the robot's discount rate

The result is the weight on laws of waiting time `WaitLaw.discount ω (d ↦ e^(−ω d))`, a function
`WaitLaw ℝ → ℝ`. -/
noncomputable def expWeight (ω : ℝ) : WaitLaw ℝ → ℝ :=
  WaitLaw.discount ω fun d => Real.exp (-(ω * d))

/-- **the term of an event under the instant reading**: P integrated over the instants of a wait
of a fixed duration `d` with the factor `e^(−ω u)`, normalised by `ω / (1 − e^(−ω))`; a wait
whose law is not one fixed piece contributes its per-event term.
In a formula: for a wait of fixed duration `d`, `ω / (1 − e^(−ω)) · ∫_0^d e^(−ω u) 2^(−η P_u) du`
with `P_u` of `instP`; otherwise `(1 − e_ω(ℓ)) / (1 − e^(−ω)) · 2^(−η P(y))` with `e_ω = expWeight
ω` and `ℓ` the law of the wait.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `ω`: the robot's discount rate
* `η`: the weight of present power in the exponent
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `y`: the start state of the event
* `m`: the move that ends the event

The result is the term of the event, a real number. -/
noncomputable def instTerm (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ) (gl : S.M → List Γ)
    (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ)
    (who : X → List S.M) (y : X) (m : Move S X) : ℝ :=
  match fixedDur? (W.hold m) with
  | some d => ω / (1 - Real.exp (-ω)) *
      ∫ u in (0 : ℝ)..d, Real.exp (-(ω * u)) * (2 : ℝ) ^ (-(η * instP δ ζ ξ gl W H π who m d u))
  | none => (1 - expWeight ω (W.hold m)) / (1 - Real.exp (-ω)) * tv δ ζ ξ η gl W H π who y

/-- **trajectory-specific power, instant reading** (ruling 62): the instant states are those after
the event's actions; the last state counts one unit.
In a formula: `−log₂` of `evFold` along the moves of `hist` that end an event, with the weight
`expWeight ω` of their waits, the terms `instTerm` and the last value `2^(−η P)` (`tv`).

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `δ`: the weight of a law of waiting time (the discount of a wait, for example `expWeight ω`)
* `ζ`: the exponent of the capabilities in individual power
* `ξ`: the weight of individual power in the aggregate
* `ω`: the robot's discount rate
* `η`: the weight of present power in the exponent
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `who`: the counted humans at each state
* `x`: the start state of the play
* `hist`: the moves of the play

The result is the value of T, a real number. -/
noncomputable def smTPInst (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ) (gl : S.M → List Γ)
    (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ)
    (who : X → List S.M) (x : X) (hist : List (Move S X)) : ℝ :=
  -Real.logb 2 (evFold (fun m => expWeight ω (W.hold m)) (instTerm δ ζ ξ ω η gl W H π who)
    (tv δ ζ ξ η gl W H π who) x (hist.filter fun m => W.wp m.e m.y))

/-- **long-term power**: `−ld E 2^(−ρ T)` over the paths under the robot's policy and the believed
behaviour without a goal, for either reading of T.
In a formula: `L(x) = −log₂ E[2^(−ρ T(x, hist))]`, the expectation under the path law from `x`
(`pathLawFrom`) of the policy `H.plain π`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `ρ`: the weight of trajectory power in the exponent
* `tp`: the reading of T, its value from a start state along the moves of a path
* `W`: the world model over ℝ
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's profile (the modeller's own policy)
* `x`: the state

The result is the long-term power, a real number. -/
noncomputable def smLP (ρ : ℝ) (tp : X → List (Move S X) → ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (x : X) : ℝ :=
  -Real.logb 2 ((W.pathLawFrom (H.plain W.toEventGameForm π) x).expect fun hist =>
    (2 : ℝ) ^ (-(ρ * tp x hist)))

end SMConcrete

end SafeAgents
