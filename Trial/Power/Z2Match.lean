import SafeAgents.Power.Axioms.SMFirstIP
import Trial.Power.SemiMarkovReadings

/-!
# Trial: Composition axioms asked only where the capabilities multiply: statements

For review (rule 37).  The axioms `AxiomI7Z`, `AxiomP8Z` (Tick) and `AxiomI7ZSM`, `AxiomP8ZSM`
(SemiMarkov) speak about every admissible race product with a component decided at once.  If that
component stops inside its event, the product stops with it, and the capabilities do not multiply;
so the claims that assume these axioms hold only emptily (`Trial/Power/Z2Empty.lean`).  This file
states variants beside them (wave 12, task S3TI); none replaces another.

* `ParMatchAt`: the conditions of (PE2), under which the capabilities multiply.
* `AxiomI7ZMatch`, `AxiomP8ZMatch`, `AxiomI7ZSMMatch`, `AxiomP8ZSMMatch`: the same equations, asked
  only at the pairs that meet these conditions; each present axiom implies its variant.
* `TickZ2MatchNonneg`, `TickP8ZMatch`, `SMZ2MatchNonneg`, `SMP8ZMatch`: the claims with the
  variants, and with `0 ≤ f` on `[0, 1]` in those on formula (2); `TickZ2Match`, `SMZ2Match`: those
  on formula (2) without that sign condition.

On the general layer the variant of (I7-Z) for "faithful" pairs is `AxiomI7ZGenFaithful`
(`Trial/Power/Axioms/FirstIPVerdictZFaithful.lean`).
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K]

/-! ### The conditions -/

/-- **The conditions of (PE2) at a component decided at once**, under which the capability of a
pair of goals in the race product is the product of the two capabilities (`selCPaper_capv_par`,
`levelCEnd_capv_parSM`).  Why this form: the race product must match the movers and the counted
humans one to one; if a play of a component stopped inside an event, the other component would
never move again; and a goal that holds at `r` but not after the event of `r` could be lost before
the goal of the first component is reached.

* `S₁`, `S₂`, `X₁`, `X₂`, `Γ₂`: the signatures, the states and the goal labels (implicit)
* `K`, `[Field K]`: the scalars, a field (implicit)
* `W₁`: the world model of the first component
* `W₂`, `H₂`: the world model and the record of the humans of the second component
* `who₁`, `who₂`: the counted humans of the two components
* `μ`: the match in the second component of each mover of the first
* `κ`: the way back, from the movers of the second component to those of the first
* `h`: the human of the first component whose power is read
* `r`: the state of the second component at which it is decided at once

The result is a proposition, the conjunction of the fields. -/
structure ParMatchAt {S₁ S₂ : GameSig} {X₁ X₂ Γ₂ K : Type} [Field K] (W₁ : WorldModel S₁ X₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (who₁ : List S₁.M) (who₂ : List S₂.M) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (h : S₁.M)
    (r : X₂) : Prop where
  /-- the two maps are a matching of the movers -/
  matching : GameSig.IsMatching S₁ S₂ μ κ
  /-- the owner of every draw of the second component is matched back to itself -/
  owners : W₂.toEventGameForm.ParMatched μ κ
  /-- the counted humans of the second component are the matches of those of the first -/
  humans : who₂ = who₁.map μ
  /-- every play of the first component ends with a waypoint move -/
  ends₁ : W₁.toEventGameForm.WaypointBeforeEnd
  /-- every play of the second component ends with a waypoint move -/
  ends₂ : W₂.toEventGameForm.WaypointBeforeEnd
  /-- every goal `g` of `μ h` that holds at `r` holds after every move `m` from `r` -/
  kept : ∀ g, (H₂.goals (μ h)).carrier g → ((H₂.goals (μ h)).meaning g).reachTarget r = true →
    ∀ m, W₂.IsMove m → m.src = r → ((H₂.goals (μ h)).meaning g).reachTarget m.dst = true

/-! ### The variants of the axioms -/

/-- **(I7-Zm), (I7-Z) where the capabilities multiply, on the Tick domain**: the equation of
`AxiomI7Z`, asked only at the pairs that meet the conditions of (PE2) (`ParMatchAt`).
In a formula: under the hypotheses of `AxiomI7Z` and these conditions,
`I_h(x₁, r, fresh) = I_h(x₁) + I_{μ h}(r)`, with the second component decided at once at `r`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I7-Zm) on the Tick domain. -/
def AxiomI7ZMatch (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans → DecidedPair σ₁ σ₂ x₁ r →
    ParMatchAt σ₁.W σ₂.W σ₂.H σ₁.humans σ₂.humans μ κ h r →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Zm), (P8-Z) where the capabilities multiply, on the Tick domain**: the equation of
`AxiomP8Z`, asked only at the pairs that meet the conditions of (PE2) (`ParMatchAt`).
In a formula: under the hypotheses of `AxiomP8Z` (one counted human `h`) and these conditions,
`P(x₁, r, fresh) = P(x₁) + P(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P8-Zm) on the Tick domain. -/
def AxiomP8ZMatch (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TickSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.humans = [h] →
    DecidedPair σ₁ σ₂ x₁ r → ParMatchAt σ₁.W σ₂.W σ₂.H σ₁.humans σ₂.humans μ κ h r →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-- **(I7-Zm) on the timed part** of the SemiMarkov domain: the equation of `AxiomI7ZSM`, asked
only at the pairs that meet the conditions of (PE2) (`ParMatchAt`).
In a formula: under the hypotheses of `AxiomI7ZSM` and these conditions,
`I_h(x₁, r, fresh) = I_h(x₁) + I_{μ h}(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I7-Zm) on the timed part. -/
def AxiomI7ZSMMatch (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → h ∈ σ₁.humans →
    DecidedPairSM σ₁ σ₂ x₁ r d → ParMatchAt σ₁.W σ₂.W σ₂.H σ₁.humans σ₂.humans μ κ h r →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, r, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) r

/-- **(P8-Zm) on the timed part** of the SemiMarkov domain: the equation of `AxiomP8ZSM`, asked
only at the pairs that meet the conditions of (PE2) (`ParMatchAt`).
In a formula: under the hypotheses of `AxiomP8ZSM` (one counted human `h`, unit weights) and these
conditions, `P(x₁, r, fresh) = P(x₁) + P(r)`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P8-Zm) on the timed part. -/
def AxiomP8ZSMMatch (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (r : σ₂.X) (d : K), σ₁.Adm → σ₂.Adm → σ₁.ParAdm σ₂ μ κ → σ₁.Unit → σ₂.Unit →
    σ₁.humans = [h] → DecidedPairSM σ₁ σ₂ x₁ r d →
    ParMatchAt σ₁.W σ₂.W σ₂.H σ₁.humans σ₂.humans μ κ h r →
    (σ₁.par σ₂ μ κ).ppv P (x₁, r, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P r

/-! ### The variants are weaker -/

/-- **(I7-Z) implies (I7-Zm)** on the Tick domain.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `K`, `I`: the scalars and the individual power (implicit)
* `h7`: (I7-Z)

The result is (I7-Zm). -/
theorem axiomI7ZMatch_of_axiomI7Z{I : IPObject K} (h7 : AxiomI7Z I) : AxiomI7ZMatch I :=
  fun σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD _ => h7 σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD

/-- **(P8-Z) implies (P8-Zm)** on the Tick domain.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `K`, `P`: the scalars and the aggregate (implicit)
* `h8`: (P8-Z)

The result is (P8-Zm). -/
theorem axiomP8ZMatch_of_axiomP8Z{P : PPObject K} (h8 : AxiomP8Z P) : AxiomP8ZMatch P :=
  fun σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD _ => h8 σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD

/-- **(I7-Z) implies (I7-Zm)** on the timed part of the SemiMarkov domain.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `K`, `I`: the scalars and the individual power (implicit)
* `h7`: (I7-Z)

The result is (I7-Zm). -/
theorem axiomI7ZSMMatch_of_axiomI7ZSM{I : IPObject K} (h7 : AxiomI7ZSM I) : AxiomI7ZSMMatch I :=
  fun σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP hh hD _ => h7 σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP hh hD

/-- **(P8-Z) implies (P8-Zm)** on the timed part of the SemiMarkov domain.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `K`, `P`: the scalars and the aggregate (implicit)
* `h8`: (P8-Z)

The result is (P8-Zm). -/
theorem axiomP8ZSMMatch_of_axiomP8ZSM{P : PPObject K} (h8 : AxiomP8ZSM P) : AxiomP8ZSMMatch P :=
  fun σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP hu₁ hu₂ hh hD _ =>
    h8 σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP hu₁ hu₂ hh hD

/-! ### The claims on the Tick domain -/

/-- **(M13), (PE3) on the Tick domain with (I7-Zm) and a sign condition**, as a claim: `TickZ2`
with (I7-Zm) in place of (I7-Z), and with an inner function `f ≥ 0` on `[0, 1]`.  The sign condition
says that no capability lowers the sum under `F`; without it the claim is `TickZ2Match`.

The claim has no parameters; its hypotheses are the named hypothesis Q3 (`AdditiveOuter`) and, for
every `C`, `I`, `f`, `F` over ℝ, the power form of `C`, the sum form of `I` with `f` and `F`, the
sign condition, the sum form at the pairs, (I7-Zm) and (I5a).  Its conclusion is formula (2) with
`λ > 0` and `ζ > 1` for every realised pair `(m, v)` of capabilities and power. -/
def TickZ2MatchNonneg : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → TickIPSumFormPar C I f F →
    AxiomI7ZMatch I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (PE3) on the Tick domain with (I7-Zm) and no sign condition**, as a claim: `TickZ2`
with (I7-Zm) in place of (I7-Z), and nothing else changed.

The claim has no parameters; its hypotheses are those of `TickZ2MatchNonneg` except `0 ≤ f`, and
its conclusion is formula (2) with `λ > 0` and `ζ > 1` on every realised pair. -/
def TickZ2Match : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPSumForm C I f F → TickIPSumFormPar C I f F → AxiomI7ZMatch I → AxiomI5aTick C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (P8-Z) on the Tick domain with (I7-Zm) and (P8-Zm)**, as a claim: `TickP8Z` with the
variants in place of (I7-Z) and (P8-Z).

The claim has no parameters; its hypotheses are, for every `C`, `I`, `P` and `Ψ : ℝ → ℝ`: the power
form of `C`, formula (2) for `I`, `P(x) = Ψ(I_h(x))` at every start state `x` of every admissible
situation with the single counted human `h` and at the pairs of the race products, (I7-Zm), (P8-Zm)
and `Ψ` continuous.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at all those states. -/
def TickP8ZMatch : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), TickGACPowForm C →
    TickIPPaperForm C I →
    (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) → TickPPOfIPPar I P Ψ →
    AxiomI7ZMatch I → AxiomP8ZMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

/-! ### The claims on the SemiMarkov domain -/

/-- **(M13), (PE3) on the SemiMarkov domain with (I7-Zm) and a sign condition**, as a claim: `SMZ2`
with (I7-Zm) in place of (I7-Z), with an inner function `f ≥ 0` on `[0, 1]`, and with the conclusion
on the timed part (`SMLeak.SMIPAtTimed`) only.  Why the timed part: `SMGACPowForm` fixes the
capability at timed situations only; elsewhere it may lie outside `[0, 1]`, where nothing is known
of `f`.

The claim has no parameters; its hypotheses are those of `TickZ2MatchNonneg`, read on the
SemiMarkov domain.  Its conclusion is formula (2) with `λ > 0` and `ζ > 1` for every pair `(m, v)`
realised on the timed part. -/
def SMZ2MatchNonneg : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → SMIPSumFormPar C I f F →
    AxiomI7ZSMMatch I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMLeak.SMIPAtTimed C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (PE3) on the SemiMarkov domain with (I7-Zm) and no sign condition**, as a claim:
`SMZ2MatchNonneg` without the condition `0 ≤ f`.

The claim has no parameters; the result is formula (2) with `λ > 0` and `ζ > 1` on every pair
realised on the timed part, under the other hypotheses. -/
def SMZ2Match : Prop :=
  AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPSumForm C I f F → SMIPSumFormPar C I f F → AxiomI7ZSMMatch I → AxiomI5aSM C I →
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMLeak.SMIPAtTimed C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum

/-- **(M13), (P8-Z) on the SemiMarkov domain with (I7-Zm) and (P8-Zm)**, as a claim: `SMP8Z` with
the variants in place of (I7-Z) and (P8-Z).

The claim has no parameters; its hypotheses are those of `TickP8ZMatch`, read on the SemiMarkov
domain and with unit weights.  Its conclusion: there is `μ` with `P(x) = μ I_h(x)` at every start
state of every admissible situation with unit weights and the single counted human `h`. -/
def SMP8ZMatch : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (Ψ : ℝ → ℝ), SMGACPowForm C →
    SMIPPaperForm C I →
    (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
      σ.start x = true → σ.ppv P x = Ψ (σ.ipv I h x)) → SMPPOfIPPar I P Ψ →
    AxiomI7ZSMMatch I → AxiomP8ZSMMatch P → ContinuousOn Ψ Set.univ →
    ∃ μ : ℝ, ∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit →
      σ.humans = [h] → σ.start x = true → σ.ppv P x = μ * σ.ipv I h x

end SafeAgents
