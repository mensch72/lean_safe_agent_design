import SafeAgents.Power.Axioms.PaperGAC
import SafeAgents.Power.Axioms.LevelCEndPow

/-!
# Shared forms for the level-C selection and I6 claims

The definitions and proved supporting lemmas in this file are the fully proved trial closure of
the I6 claims migrated in `LevelCEndClaims`, `SMFirstIPPowClaim`, and `I6VerdictsClaim`.
Their definitions, statements and proofs are moved verbatim from the trial modules, with the
status comments made current; open claims remain in the trial.
-/

namespace SafeAgents

/-! ### Power forms -/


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

/-! ### Waits and risks -/

namespace TimedSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- **a sure wait of duration `d` before `x`**: `x₀` is a start state outside the goal `g` of `h`,
not terminal, whose event has the duration `d` and whose next start state is `x` for sure.
Then the hitting time from `x₀` is `d` plus that from `x` [by hand]; `SemiMarkovModel.delay`
realises the relation (`SemiMarkovModel.delay_sureWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x₀`: the state with the wait
* `x`: the state after the wait
* `d`: the duration of the wait, a scalar

The result is the proposition that `x₀` is a sure wait of duration `d` before `x` for `g`. -/
def SureWait (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ d ∧
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x

/-- **an independent risk `1 − p` of failure before `x`**: `x₀` is a start state outside the goal
`g` of `h`, not terminal, whose event has the duration 0 and whose next start state is `x` with
probability `p` and else a terminal state `z` outside the goal.  Then the law of the hitting time
from `x₀` is `p` times that from `x` and `1 − p` on `none` [by hand];
`SemiMarkovModel.failRisk` realises the relation (`SemiMarkovModel.FailRiskFailRisk`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x₀`: the state with the risk
* `x`: the state reached without failure
* `p`: the probability of no failure

The result is the proposition that `x₀` puts a risk `1 − p` of failure before `x` for `g`. -/
def FailRisk (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ z, z ≠ x ∧ σ.W.isTerminal z = true ∧ σ.target h g z = false ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x p + Finsupp.single z (1 - p)

end TimedSit

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- **a sure wait of duration `d` before `x` on the Tick domain**: as `TimedSit.SureWait`, with an
integer duration (0 or 1 in an admissible situation, the durations the domain allows);
`TickModel.delay` realises it (`TickModel.delay_sureWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the wait
* `x`: the state after the wait
* `d`: the duration of the wait, an integer

The result is the proposition that `x₀` is a sure wait of duration `d` before `x` for `g`. -/
def SureWait (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : ℤ) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ d ∧
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x

/-- **an independent risk `1 − p` of failure before `x` on the Tick domain**: as
`TimedSit.FailRisk`, the event of the risk of duration 0; `TickModel.failRisk` realises it
(`TickModel.FailRiskFailRisk`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the risk
* `x`: the state reached without failure
* `p`: the probability of no failure

The result is the proposition that `x₀` puts a risk `1 − p` of failure before `x` for `g`. -/
def FailRisk (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ z, z ≠ x ∧ σ.W.isTerminal z = true ∧ σ.target h g z = false ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x p + Finsupp.single z (1 - p)

/-- **a wait of a random duration before `x` on the Tick domain** (ruling 104): `x₀` is a start
state outside the goal `g` of `h`, not terminal, whose event has the duration 0 and leads by
chance to a state `w` with probability `q` and to `x` with probability `1 − q`; `w` is a sure wait
of one unit before a state `x'` with the law of the hitting time of `x`.  The wait is 1 with
probability `q` and 0 else, independent of the rest; `x'` is a copy of `x` one unit later, since
the time is in the state.  The law of the hitting time from `x₀` is `(1 − q) L + q L(· − 1)`, `L`
that from `x` [by hand]; `TickModel.randWait` realises the relation
(`TickModel.RandWaitRandWait`).

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the situation of the Tick domain
* `h`: the human
* `g`: the goal
* `x₀`: the state with the random wait
* `x`: the state reached at once
* `q`: the probability of the wait of one unit

The result is the proposition that `x₀` puts a wait of law `q` before `x` for `g`. -/
def RandWait (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (q : K) : Prop :=
  σ.start x₀ = true ∧ σ.start x = true ∧ σ.target h g x₀ = false ∧
    σ.W.isTerminal x₀ = false ∧ σ.EventDuration x₀ 0 ∧
    ∃ w x', w ≠ x ∧ σ.SureWait h g w x' 1 ∧
      (σ.hitTimeLaw h g x').toFinsupp = (σ.hitTimeLaw h g x).toFinsupp ∧
      (σ.nextLaw h g x₀).toFinsupp = Finsupp.single w q + Finsupp.single x (1 - q)

end TickSit

/-! ### Selection axioms and the identity form -/

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- **(CD-t), consistent delay in time, on the timed part**: a sure wait of duration `d` before a
state multiplies the capability by a factor `φ d` that depends on `d` only.
In a formula: there is `φ` with `C_h^g(x₀) = φ(d) C_h^g(x)` whenever `x₀` is a sure wait of
duration `d` before `x` (`TimedSit.SureWait`) for a goal `g` of a counted human `h` of an
admissible timed situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-t) on the timed part. -/
def AxiomCDtSM (C : GACObject K) : Prop :=
  ∃ φ : K → K, ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : K), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x d → σ.capv C h g x₀ = φ d * σ.capv C h g x

/-- **(CF-t), failure scaling in time, on the timed part**: an independent risk `1 − p` of
failure at the start multiplies the capability by `p`.
In a formula: `C_h^g(x₀) = p C_h^g(x)` whenever `x₀` puts the risk `1 − p` of failure before `x`
(`TimedSit.FailRisk`) for a goal `g` of a counted human `h` of an admissible timed situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CF-t) on the timed part. -/
def AxiomCFtSM (C : GACObject K) : Prop :=
  ∀ (σ : TimedSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (p : K), σ.Adm → σ.IsGoal h g →
    σ.FailRisk h g x₀ x p → σ.capv C h g x₀ = p * σ.capv C h g x

/-- **(CD-t) on the Tick domain**: a sure wait of duration `d` (0 or 1, the durations the domain
allows) before a state multiplies the capability by a factor `φ d` that depends on `d` only.
In a formula: there is `φ` with `C_h^g(x₀) = φ(d) C_h^g(x)` whenever `x₀` is a sure wait of
duration `d` before `x` (`TickSit.SureWait`) for a goal `g` of a counted human `h` of an
admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-t) on the Tick domain. -/
def AxiomCDtTick (C : GACObject K) : Prop :=
  ∃ φ : ℤ → K, ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : ℤ), σ.Adm →
    σ.IsGoal h g → σ.SureWait h g x₀ x d → σ.capv C h g x₀ = φ d * σ.capv C h g x

/-- **(CD-tr), consistent delay for waits of a random duration, on the Tick domain** (ruling
104): a wait of one unit with probability `q`, none else, independent of the rest, multiplies the
capability by a factor `φ q` that depends only on the law of the wait.
In a formula: there is `φ` with `C_h^g(x₀) = φ(q) C_h^g(x)` whenever `x₀` puts the wait of law `q`
before `x` (`TickSit.RandWait`) for a goal `g` of a counted human `h` of an admissible situation.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (CD-tr) on the Tick domain. -/
def AxiomCDtrTick (C : GACObject K) : Prop :=
  ∃ φ : K → K, ∀ (σ : TickSit K) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (q : K), σ.Adm →
    σ.IsGoal h g → σ.RandWait h g x₀ x q → σ.capv C h g x₀ = φ q * σ.capv C h g x

/-- **the form of (S4) with `f = id`**: the capability is formula (1) in time, `C = E a^(τ_g − t)`
with `0 < a < 1`, at every start state of every admissible timed situation; the EMPO paper's
capability with `γ_h = a`, and `SMGACPowForm` with `s = 1`.
In a formula: there is `a ∈ (0, 1)` with `C_h^g(x) = E[a^(τ_g − t(x))]` for every admissible timed
situation `σ`, every goal `g` of a counted human `h` (`IsGoal`) and every start state `x`; the
expectation is over the law of the hitting time (`hitTimeLaw`), no hit counting 0.

* `C`: the capability object on the general layer over ℝ, whose form is claimed

The result is the proposition that `C` has this form for some `a`. -/
def SMGACIdForm (C : GACObject ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      σ.capv C h g x = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0

/-! ### The original I6 claims -/


/-- **(M8) at level I on the domain**, as a claim: (I6a) with (A-I) gives the power form. The level
C enters as the form `SMGACPowForm` (plan task 3.8 (d); added 15 December 2026): the argument scales
every capability of a state alike by a wait before it (`notes/tick-domain.md`, Section 3.3, (M8);
`notes/semi-markov-domain.md`, Section 6.1, (S5)), which a wait does where `C` is a power of formula
(1) in time; for `f` of `SMGACForm` not a power the premise of (I6a) is met only for special
profiles [open]. No named hypothesis: the scaling step is to be proved directly, as in
`notes/phase-a-gac-ip.md`, Section 6, steps 2 to 4, with F2 and F3
(`SafeAgents/Axiomatics/Steps.lean`); `InvariantGeneratorScale` was excluded (rule 8a, ruling 99;
now a theorem). **Status (wave 11)**: false if the scaled profiles of `levelCEndGAC 1` are realised
(`not_findingI6aPowerSM_of`, `Trial/Power/SMFirstIPPow.lean`; that premise holds [by hand]):
`SMIPSumForm` does not ask `f` increasing; the repair is `FindingI6aPowerSMMono` [proved].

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
(`SafeAgents/Axiomatics/Steps.lean`); `InvariantGeneratorScale` was excluded (rule 8a, ruling 99;
now a theorem). **Status (wave 11)**: false (`not_findingI6dPowerSM`,
`Trial/Power/SMFirstIPPow.lean`):
`SMIPSumForm` does not ask `f` increasing, so the zero power has it with `f x = −(x − x²)²`; the
repair is `FindingI6dPowerSMMono` [proved].

The claim has no parameters; inside it, for every `C`, `I`, `f`, `F` over ℝ, the hypotheses are:
`SMGACPowForm C`, the sum form `SMIPSumForm C I f F`, (I6d) (`AxiomI6dSM I`), and every profile
`{y}` with `y ∈ (0, 1]` is realised.  Its conclusion: there are `α` and `ζ > 0` with `f x = α
x^ζ` on `[0, 1]`. -/
def FindingI6dPowerSM : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → AxiomI6dSM I →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v) →
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ

/-- **(M8) at level I: under weak coverage (I6a) with (A-I) gives the power form**, as a claim: the
inner function is `α x^ζ` on `[0, 1]`. The level C enters as the form `TickGACPowForm` (plan task
3.8 (d); added 15 December 2026): the gadget of (M8) (`notes/tick-domain.md`, Section 3.3), a random
wait before a state, scales every capability of the state alike where `C` is a power of formula (1)
in time; for `f` of `TickGACForm` not a power the premise of (I6a) is met only for special profiles
[open]. The argument of the specification cites the scaling theorem; no named hypothesis is taken
for it: the scaling step is to be proved directly, as in `notes/phase-a-gac-ip.md`, Section 6, steps
2 to 4, with F2 and F3 (`SafeAgents/Axiomatics/Steps.lean`); `InvariantGeneratorScale` was
excluded (rule 8a, ruling 99; now a theorem). **Status (wave 11)**: false if the scaled profiles of
`levelCEndGAC 1` are realised (`not_findingI6aPowerWC_of`, `Trial/Power/I6Verdicts.lean`; that
premise [by hand]): `TickIPSumForm` does not ask `f` increasing; the repair is
`FindingI6aPowerWCMono` [proved].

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

/-! ### The paper candidate and its selection laws -/


/-- **the candidate with `f = id`**: the EMPO paper's capability (`paperGAC`) with the rate `ω`
for the robot and every human, at every state.  On an admissible timed situation it is
`E e^(−ω (τ_g − t))`, formula (1) in time with `a = e^(−ω)`, at the start states [proved in Lean:
`TimedSit.selCPaper_capv`, `TickSit.selCPaper_capv`].

* `ω`: the rate of discount per unit of time

The result is a capability object over ℝ. -/
noncomputable def selCPaper (ω : ℝ) : GACObject ℝ :=
  paperGAC (RuleFamily.paper (Discount.ofRate ω) (Discount.ofRate ω))

/-- **`selCPaper` is `levelCEndGAC` at a state where no move inside an event lands**: there both
are the capability with the discount of the hold as the weight.

* `ω`: the rate of discount
* `S`: the signature (implicit)
* `Γ`, `X`: the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state (implicit)
* `hx`: no move inside an event lands at `x`

The result is `(selCPaper ω).val W H π h g x = (levelCEndGAC ω).val W H π h g x`. -/
theorem selCPaper_val_eq_levelCEnd (ω : ℝ) {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) {x : X}
    (hx : ¬ ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x) :
    (selCPaper ω).val W H π h g x = (levelCEndGAC ω).val W H π h g x := by
  simp only [selCPaper, paperGAC, levelCEndGAC, hx, ↓reduceIte]
  rfl

/-- **`selCPaper` is `E e^(−ω τ)` at a start state of the timed part** [proved]: for a goal of a
counted human of an admissible timed situation, with `τ` the hitting time and `e^(−ω τ)` read as
0 where the goal is not hit (from `levelCEnd_capv_hitTime`).

* `σ`: the timed situation over ℝ
* `ω`: the rate of discount
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (selCPaper ω) h g x = E[e^(−ω τ)]` under `σ.hitTimeLaw h g x`. -/
theorem TimedSit.selCPaper_capv (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (selCPaper ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map (expFactor ω)).getD 0 := by
  rw [← σ.levelCEnd_capv_hitTime ω hA hg hx]
  exact selCPaper_val_eq_levelCEnd ω σ.W σ.H σ.π h g
    (levelCEnd_not_sub_of_start σ.W hA.1.1.starts hx)

/-- **`selCPaper` is `E e^(−ω τ)` at a start state of the Tick domain** [proved]: as
`TimedSit.selCPaper_capv`, with integer times.

* `σ`: the situation of the Tick domain over ℝ
* `ω`: the rate of discount
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (selCPaper ω) h g x = E[e^(−ω τ)]` under `σ.hitTimeLaw h g x`. -/
theorem TickSit.selCPaper_capv (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (selCPaper ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  rw [← σ.levelCEnd_capv_hitTime ω hA hg hx]
  exact selCPaper_val_eq_levelCEnd ω σ.W σ.H σ.π h g
    (levelCEnd_not_sub_of_start σ.W hA.1.starts hx)

/-- **(CD-t) on the timed part for a function of `selCPaper`** [proved]: if the capability of `C`
is `F` of that of `selCPaper ω` and `F (e^(−ω d) c) = φ d · F c` for `c ≥ 0`, then `C` meets
(CD-t) with the factor `φ`; a sure wait of duration `d` multiplies `selCPaper ω` by `e^(−ω d)`
(`TimedSit.levelCRt_disc_sureWait`).

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the duration of the wait
* `hC`: in every timed situation the capability of `C` is `F` of that of `selCPaper ω`
* `hF`: `F (expFactor ω d * c) = φ d * F c` for every duration `d` and every `c ≥ 0`

The result is `AxiomCDtSM C`. -/
theorem axiomCDtSM_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F φ : ℝ → ℝ)
    (hC : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ d c, 0 ≤ c → F (expFactor ω d * c) = φ d * F c) : AxiomCDtSM C := by
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  obtain ⟨hs₀, hs, hT₀, -, hd, hv⟩ := hw
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_sureWait ω hA hg hT₀ hd hv]
  exact hF d _ (σ.levelCRt_disc_nonneg ω hA hg x)

/-- **(CD-t) on the Tick domain for a function of `selCPaper`** [proved]: as
`axiomCDtSM_of_selCPaper`, with integer durations (`TickSit.levelCRt_disc_sureWait`).

* `ω`: the rate of discount
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the duration of the wait
* `hC`: in every situation of the Tick domain the capability of `C` is `F` of that of
  `selCPaper ω`
* `hF`: `F (expFactor ω d * c) = φ d * F c` for every integer `d` and every `c ≥ 0`

The result is `AxiomCDtTick C`. -/
theorem axiomCDtTick_of_selCPaper (ω : ℝ) (C : GACObject ℝ) (F : ℝ → ℝ) (φ : ℤ → ℝ)
    (hC : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ (d : ℤ) c, 0 ≤ c → F (expFactor ω d * c) = φ d * F c) : AxiomCDtTick C := by
  refine ⟨φ, fun σ h g x₀ x d hA hg hw => ?_⟩
  obtain ⟨hs₀, hs, hT₀, -, hd, hv⟩ := hw
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_sureWait ω hA hg hT₀ hd hv]
  exact hF d _ (σ.levelCRt_disc_nonneg ω hA hg x)

/-- **`selCPaper` meets (CF-t) on the timed part** [proved]: a risk `1 − p` of failure
multiplies `E e^(−ω τ)` by `p` (`TimedSit.levelCRt_disc_failRisk`).

* `ω`: the rate of discount

The result is `AxiomCFtSM (selCPaper ω)`. -/
theorem selCPaper_axiomCFtSM (ω : ℝ) : AxiomCFtSM (selCPaper ω) := by
  intro σ h g x₀ x p hA hg hr
  obtain ⟨hs₀, hs, hT₀, hnt, hd, z, -, hz, hTz, hN⟩ := hr
  rw [σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs,
    σ.levelCRt_disc_failRisk ω hA hg hT₀ hnt hd hz hTz hN]

/-- **`selCPaper` meets (CD-t) on the timed part** [proved], with the factor `e^(−ω d)`.

* `ω`: the rate of discount

The result is `AxiomCDtSM (selCPaper ω)`. -/
theorem selCPaper_axiomCDtSM (ω : ℝ) : AxiomCDtSM (selCPaper ω) :=
  axiomCDtSM_of_selCPaper ω _ id (expFactor ω) (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- **`selCPaper` meets (CD-t) on the Tick domain** [proved], with the factor `e^(−ω d)`.

* `ω`: the rate of discount

The result is `AxiomCDtTick (selCPaper ω)`. -/
theorem selCPaper_axiomCDtTick (ω : ℝ) : AxiomCDtTick (selCPaper ω) :=
  axiomCDtTick_of_selCPaper ω _ id (fun d => expFactor ω d) (fun _ _ _ _ => rfl)
    fun _ _ _ => rfl

/-- **(CD-tr) for a function of `selCPaper`** [proved]: if the capability of `C` is `F` of that
of `selCPaper ω`, `F (m(q) c) = φ q · F c` for `q ≤ 1` and `c ≥ 0` with `m(q) = 1 − q (1 − e^(−ω))`,
and `F 0 = 0`, then `C` meets (CD-tr) with the factor `φ`.  By the split at the first event, a
wait of law `q` before `x` multiplies `E e^(−ω τ)` by `m(q)`: the wait of one unit (from `w`)
gives `e^(−ω)`, the wait of none goes on to `x` directly; `w ≠ x₀` (their events have the
durations 1 and 0) and `q ≤ 1` (the weight `1 − q` of `x`).  Where `x = x₀` the split gives
`(1 − q e^(−ω)) c(x₀) = 0`, so `c(x₀) = 0`, and `F 0 = 0` closes the case.

* `ω`: the rate of discount
* `hω`: `0 < ω`
* `C`: the capability object
* `F`: the function of the capability of `selCPaper ω`
* `φ`: the factor, by the probability of the wait
* `hC`: in every situation of the Tick domain the capability of `C` is `F` of that of
  `selCPaper ω`
* `hF`: `F ((1 − q (1 − expFactor ω 1)) c) = φ q * F c` for every `q ≤ 1` and every `c ≥ 0`
* `hF0`: `F 0 = 0`

The result is `AxiomCDtrTick C`. -/
theorem axiomCDtrTick_of_selCPaper (ω : ℝ) (hω : 0 < ω) (C : GACObject ℝ) (F φ : ℝ → ℝ)
    (hC : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X),
      σ.capv C h g x = F (σ.capv (selCPaper ω) h g x))
    (hF : ∀ q c, q ≤ 1 → 0 ≤ c → F ((1 - q * (1 - expFactor ω 1)) * c) = φ q * F c)
    (hF0 : F 0 = 0) : AxiomCDtrTick C := by
  refine ⟨φ, fun σ h g x₀ x q hA hg hR => ?_⟩
  obtain ⟨hs₀, hs, hT₀, hnt₀, hd₀, w, x', hwx, hW, hx'x, hN⟩ := hR
  obtain ⟨hsw, -, hTw, -, hdw, hvw⟩ := hW
  have hσ := (TickSit.levelCEnd_goal hA hg x₀).2.2
  set φω : Option ℤ → ℝ := fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 with hφω
  -- `w ≠ x₀`: their events have the durations 1 and 0
  have hwx₀ : w ≠ x₀ := by
    rintro rfl
    obtain ⟨m, hm, hms⟩ := σ.W.exists_move hA.1.gameWF hσ hnt₀
    have hp : (σ.W.pre w).Charges (m.e, m.y) := hms ▸ hm.1
    have h0 := hd₀ _ hp
    have h1 := hdw _ hp
    omega
  -- `q ≤ 1`: the weight of `x` is `1 − q`
  have hq : q ≤ 1 := by
    have hP := (σ.W.pathLaw_isProb hA.1.gameWF _ hσ (σ.W.rank x₀) x₀).map
      (fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x₀)
    have h0 : 0 ≤ (σ.nextLaw h g x₀).toFinsupp x := (Meas.nonNeg_iff _).1 hP.1.toFinsupp x
    rw [hN] at h0
    simp [hwx] at h0
    linarith
  -- the value at `w`
  have hcw : (σ.hitTimeLaw h g w).expect φω =
      expFactor ω 1 * (σ.hitTimeLaw h g x).expect φω := by
    rw [σ.levelCRt_disc_sureWait ω hA hg hTw hdw hvw, ← FinDist.expect_toFinsupp, hx'x,
      FinDist.expect_toFinsupp]
    simp [hφω]
  -- the split at `x₀`
  have hsplit := σ.levelCRt_split hA hg hT₀ hd₀ φω
  rw [← FinDist.expect_toFinsupp (σ.nextLaw h g x₀), hN, Meas.expect_add,
    levelCRt_meas_expect_single, levelCRt_meas_expect_single] at hsplit
  simp only [add_zero, Option.map_id', hwx₀, ↓reduceIte, smul_eq_mul, hcw] at hsplit
  rw [hC, hC, σ.selCPaper_capv ω hA hg hs₀, σ.selCPaper_capv ω hA hg hs]
  have hc := σ.levelCRt_disc_nonneg ω hA hg x
  by_cases hxx : x = x₀
  · subst hxx
    simp only [↓reduceIte, hφω, Option.map_none, Option.getD_none, mul_zero, add_zero]
      at hsplit
    have hlt : q * expFactor ω 1 < 1 := by
      have he : expFactor ω 1 < 1 := by
        unfold expFactor
        exact Real.exp_lt_one_iff.2 (by linarith)
      have he0 := expFactor_pos ω 1
      nlinarith
    have h0 : (σ.hitTimeLaw h g x).expect φω = 0 := by
      have : (1 - q * expFactor ω 1) * (σ.hitTimeLaw h g x).expect φω = 0 := by
        linear_combination hsplit
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rw [h0, hF0, mul_zero]
  · simp only [hxx, ↓reduceIte] at hsplit
    rw [hsplit, ← hF q _ hq hc]
    congr 1
    ring


end SafeAgents
