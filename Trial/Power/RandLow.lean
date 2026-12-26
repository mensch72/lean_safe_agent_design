import Trial.Power.RandDisc
import Trial.Power.WholeLowUnit

/-!
# Trial: long-term power where a move may take a random time with any law

The rules for one move of `WholeLowRule.lean` are generic in the durations. Here the durations are
random (`RandTime`): the law of a move is a law on pairs (random duration, later value). So a move
is described in two stages, first a branch with its later value, then the time that passes in this
branch, which may have any law. One axiom is added to (L1) to (L6):

* (L7) `AxiomLawOnly`: only the joint law of the time and of the later value counts (`timeLaw`), not
  its description in two stages.

**The theorem** (`lowRand_iff`): a rule meets (L1) to (L4), (L5′), (L6) and (L7) if and only if, on
every law of a move, it is
`L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`.
Without (L7) the discount is any multiplicative function of random durations
(`lowAxiomsUnit_iff` for `D = RandTime`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace RandTime

/-- **The stochastic order is kept by a further duration.** -/
instance : IsOrderedAddMonoid RandTime where
  add_le_add_left d d' h c := fun t => by
    have hB : MeasurableSet (Ici t) := measurableSet_Ici
    have key : ∀ e : RandTime, (e + c).law (Ici t) = ∫⁻ s, e.law (Ici (t - s)) ∂c.law := fun e => by
      have hf : Measurable ((Ici t).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
      rw [add_comm, law_add, ← lintegral_indicator_one hB, Measure.lintegral_conv hf]
      refine lintegral_congr fun s => ?_
      rw [← lintegral_indicator_one measurableSet_Ici]
      refine lintegral_congr fun x => ?_
      by_cases hx : t - s ≤ x
      · rw [indicator_of_mem (show s + x ∈ Ici t by simp only [mem_Ici]; linarith),
          indicator_of_mem (show x ∈ Ici (t - s) from hx), Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem (show s + x ∉ Ici t by simp only [mem_Ici]; linarith),
          indicator_of_notMem (show x ∉ Ici (t - s) from hx)]
    rw [key, key]
    exact lintegral_mono fun s => h (t - s)

end RandTime

namespace WholeLow

open RandTime

/-! ### The joint law of the time and of the later value -/

/-- **The joint law of the time that passes and of the later value**, of a move described in two
stages.

* `lam`: the law on the pairs (random duration, later value)

The result is a measure on the pairs (time, later value). -/
noncomputable def timeLaw (lam : Meas ℝ (RandTime × ℝ)) : Measure (ℝ × ℝ) :=
  lam.sum fun m w => ENNReal.ofReal w • m.1.law.map fun t => (t, m.2)

/-- **(L7), only the joint law counts**: two descriptions of a move with the same joint law of the
time and of the later value have the same long-term power. Why it is asked: whether a random time is
drawn at once or in two stages is a matter of description.

* `R`: the rule

The result is a proposition. -/
def AxiomLawOnly (R : MoveRule RandTime) : Prop :=
  ∀ (p : ℝ) (lam lam' : Meas ℝ (RandTime × ℝ)), IsMoveLaw lam → IsMoveLaw lam' →
    timeLaw lam = timeLaw lam' → R p lam = R p lam'

/-- the joint law of a sure description: one branch.

* `d`: the random duration
* `ℓ`: the later value

The result is the law of the time, with the value beside it. -/
theorem timeLaw_pure (d : RandTime) (ℓ : ℝ) :
    timeLaw (Meas.pure (d, ℓ)) = d.law.map fun t => (t, ℓ) := by
  rw [timeLaw, Meas.pure, Finsupp.sum_single_index (by rw [ENNReal.ofReal_zero, zero_smul]),
    ENNReal.ofReal_one, one_smul]

/-- the joint law of two branches with the same later value is that of the mixture.

* `w`: the probability of the first branch (implicit)
* `h0`, `h1`: `0 < w < 1`
* `d`, `d₁`, `d₂`: the mixture and the durations in the two branches (implicit)
* `h`: `d` is the mixture
* `ℓ`: the later value

The result is that both descriptions have the same joint law. -/
theorem timeLaw_mix {w : ℝ} (h0 : 0 < w) (h1 : w < 1) {d d₁ d₂ : RandTime} (h : IsMix w d d₁ d₂)
    (ℓ : ℝ) : timeLaw (Meas.pure (d, ℓ))
      = timeLaw (w • Meas.pure (d₁, ℓ) + (1 - w) • Meas.pure (d₂, ℓ)) := by
  have hm : Measurable fun t : ℝ => (t, ℓ) := by fun_prop
  have hw : 0 < 1 - w := sub_pos.2 h1
  by_cases hd : d₁ = d₂
  · subst hd
    have e : d = d₁ := RandTime.ext (by
      rw [h, ← add_smul, ← ENNReal.ofReal_add h0.le hw.le, add_sub_cancel, ENNReal.ofReal_one,
        one_smul])
    rw [e, ← add_smul, add_sub_cancel, one_smul]
  · have hne : (d₁, ℓ) ≠ (d₂, ℓ) := fun e => hd (congrArg Prod.fst e)
    rw [timeLaw_pure, h, timeLaw, Meas.pure, Meas.pure, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, Finsupp.sum_add_index_of_disjoint,
      Finsupp.sum_single_index (by rw [ENNReal.ofReal_zero, zero_smul]),
      Finsupp.sum_single_index (by rw [ENNReal.ofReal_zero, zero_smul]), Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable]
    rw [Finsupp.support_single _ h0.ne', Finsupp.support_single _ hw.ne',
      Finset.disjoint_singleton]
    exact hne

/-- an expectation over the branches is an integral against the joint law.

* `ω`: a discount rate (implicit)
* `hω`: `0 ≤ ω`
* `x`: a number
* `y`: a function of the later value (implicit)
* `hy`: it is measurable
* `lam`: the law of the move (implicit)
* `h`: its weights are not negative

The result is `∫ (e^(−ω t) y(ℓ) + (1 − e^(−ω t)) x) = E[disc ω D · y(ℓ) + (1 − disc ω D) x]`. -/
theorem integral_timeLaw {ω : ℝ} (hω : 0 ≤ ω) (x : ℝ) {y : ℝ → ℝ} (hy : Measurable y)
    {lam : Meas ℝ (RandTime × ℝ)} (h : ∀ m, 0 ≤ lam m) :
    ∫ z, (expFactor ω z.1 * y z.2 + (1 - expFactor ω z.1) * x) ∂timeLaw lam
      = Meas.expect lam fun m => disc ω m.1 * y m.2 + (1 - disc ω m.1) * x := by
  have hg : Measurable fun z : ℝ × ℝ => expFactor ω z.1 * y z.2 + (1 - expFactor ω z.1) * x := by
    unfold expFactor
    fun_prop
  have hφ : ∀ ℓ : ℝ, Measurable fun t : ℝ => (t, ℓ) := fun ℓ => by fun_prop
  have i1 : ∀ d : RandTime, Integrable (fun t => expFactor ω t) d.law := fun d =>
    d.isTimeLaw.integrable hω
  have i2 : ∀ d : RandTime, Integrable (fun t => 1 - expFactor ω t) d.law := fun d =>
    (integrable_const 1).sub (i1 d)
  have hi : ∀ m ∈ lam.support, Integrable
      (fun z : ℝ × ℝ => expFactor ω z.1 * y z.2 + (1 - expFactor ω z.1) * x)
        (ENNReal.ofReal (lam m) • m.1.law.map fun t => (t, m.2)) := fun m _ => by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_map_measure hg.aestronglyMeasurable (hφ m.2).aemeasurable).2 ?_
    exact ((i1 m.1).mul_const (y m.2)).add ((i2 m.1).mul_const x)
  rw [timeLaw, Finsupp.sum, integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h m),
    integral_map (hφ m.2).aemeasurable hg.aestronglyMeasurable]
  refine congrArg (lam m • ·) ?_
  have e1 : ∫ t, (expFactor ω t * y m.2 + (1 - expFactor ω t) * x) ∂m.1.law
      = (∫ t, expFactor ω t ∂m.1.law) * y m.2 + (∫ t, (1 - expFactor ω t) ∂m.1.law) * x := by
    rw [integral_add ((i1 m.1).mul_const (y m.2)) ((i2 m.1).mul_const x), integral_mul_const,
      integral_mul_const]
  have e2 : ∫ t, (1 - expFactor ω t) ∂m.1.law = 1 - ∫ t, expFactor ω t ∂m.1.law := by
    rw [integral_sub (integrable_const _) (i1 m.1), integral_const, smul_eq_mul, mul_one,
      probReal_univ]
  rw [e1, e2]
  rfl

/-! ### The theorem -/

/-- **The rule of the note meets (L7).**

* `η`, `κ`, `ω`: the exponent, the unit and the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomLawOnly`. -/
theorem lawOnly_lowRuleUnit {η κ ω : ℝ} (hω : 0 ≤ ω) :
    AxiomLawOnly (lowRuleUnit η κ (disc ω)) := fun p lam lam' h h' e => by
  have hy : Measurable (lowOf η) := by
    unfold lowOf
    fun_prop
  have key : ∀ l : Meas ℝ (RandTime × ℝ), IsMoveLaw l →
      (Meas.expect l fun m => κ * (1 - disc ω m.1) * lowOf η p + disc ω m.1 * lowOf η m.2)
        = ∫ z, (expFactor ω z.1 * lowOf η z.2
          + (1 - expFactor ω z.1) * (κ * lowOf η p)) ∂timeLaw l :=
    fun l hl => by
      rw [integral_timeLaw hω _ hy hl.prob.1]
      exact Meas.expect_congr fun m _ => by ring
  rw [lowRuleUnit, lowRuleUnit, key lam h, key lam' h', e]

/-- **The characterisation, for one move with random times**: a rule meets (L1) to (L4), (L5′), (L6)
and (L7) if and only if, on every law of a move, it is
`L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`, where
the durations may have any law.

* `R`: the rule

The result is the equivalence. -/
theorem lowRand_iff (R : MoveRule RandTime) : (LowAxiomsUnit R ∧ AxiomLawOnly R) ↔
    ∃ η κ ω : ℝ, 0 < η ∧ 0 < κ ∧ 0 < ω ∧ ∀ (p : ℝ) (lam : Meas ℝ (RandTime × ℝ)),
      IsMoveLaw lam → R p lam = lowRuleUnit η κ (disc ω) p lam := by
  have hD : ∃ d : RandTime, 0 < d := ⟨sure 1, sure_pos one_pos⟩
  constructor
  · rintro ⟨hR, h7⟩
    obtain ⟨η, κ, a, hη, hκ, ha, e⟩ := (lowAxiomsUnit_iff hD R).1 hR
    have hA : IsAffine a := fun w d d₁ d₂ h0 h1 h => by
      -- a later value whose powerlessness is `2 κ`, with the present power 0
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, lowOf η ℓ = 2 * κ := ⟨_, lowOf_levelL hη.ne' (by positivity)⟩
      have hw : 0 < 1 - w := sub_pos.2 h1
      have m1 : IsMoveLaw (Meas.pure (d, ℓ)) := isMoveLaw_pure (RandTime.zero_le d) ℓ
      have m2 : IsMoveLaw (w • Meas.pure (d₁, ℓ) + (1 - w) • Meas.pure (d₂, ℓ)) := by
        refine ⟨⟨fun m => ?_, ?_⟩, fun m _ => RandTime.zero_le _⟩
        · have i1 := (Meas.isProb_pure (K := ℝ) (d₁, ℓ)).1 m
          have i2 := (Meas.isProb_pure (K := ℝ) (d₂, ℓ)).1 m
          exact add_nonneg (mul_nonneg h0.le i1) (mul_nonneg hw.le i2)
        · rw [Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
            Meas.expect_pure, Meas.expect_pure]
          ring
      have e1 := h7 0 _ _ m1 m2 (timeLaw_mix h0 h1 h ℓ)
      rw [e 0 _ m1, e 0 _ m2, lowRuleUnit, lowRuleUnit, Meas.expect_add, Meas.expect_smul,
        Meas.expect_smul, Meas.expect_pure, Meas.expect_pure, Meas.expect_pure, lowOf_zero] at e1
      simp only [hℓ, smul_eq_mul] at e1
      have pos : ∀ d : RandTime, 0 < κ * (1 - a d) * 1 + a d * (2 * κ) := fun d => by
        have := ha.pos_rand d
        rw [show κ * (1 - a d) * 1 + a d * (2 * κ) = κ * (1 + a d) by ring]
        positivity
      have e2 := congrArg (lowOf η) e1
      rw [lowOf_levelL hη.ne' (pos d), lowOf_levelL hη.ne'
        (add_pos (mul_pos h0 (pos d₁)) (mul_pos hw (pos d₂)))] at e2
      have e3 : κ * a d = κ * (w * a d₁ + (1 - w) * a d₂) := by linear_combination e2
      exact mul_left_cancel₀ hκ.ne' e3
    obtain ⟨ω, hω, rfl⟩ := eq_disc ha hA
    exact ⟨η, κ, ω, hη, hκ, hω, e⟩
  · rintro ⟨η, κ, ω, hη, hκ, hω, e⟩
    refine ⟨(lowAxiomsUnit_iff hD R).2 ⟨η, κ, disc ω, hη, hκ, isDisc_disc hω, e⟩,
      fun p lam lam' h h' h2 => ?_⟩
    rw [e p lam h, e p lam' h']
    exact lawOnly_lowRuleUnit hω.le p lam lam' h h' h2

end WholeLow

end SafeAgents
