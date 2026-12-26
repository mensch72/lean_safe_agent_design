import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Independent readings: what a long record says about the hypotheses

Under each hypothesis the readings are independent and have one law (`Mind.ReadingLaws`); the law
has a density with respect to one measure that is common to all hypotheses.  So there may be
finitely many readings, countably many, or a continuum.

* `ReadingLaws.law`, `ReadingLaws.seqLaw`: the law of one reading and of the whole sequence.
* `tendsto_prod_zero`: a product of independent factors with a mean below 1 tends to 0 almost
  surely.
* `ReadingLaws.tendsto_ratio_zero`: **if the readings come from one hypothesis, then the likelihood
  of each hypothesis with another law becomes negligible, almost surely.**
* `ReadingLaws.ae_dens_eq`: hypotheses with the same law keep the same likelihood, almost surely.

The proof takes the square root of the ratio of the two likelihoods.  Its mean after `n` readings
is `ρ ^ n` with `ρ < 1`, so the sum of all these roots has a finite mean.  No logarithm is needed,
and likelihoods may be 0.
-/

open MeasureTheory Filter Topology ProbabilityTheory

open scoped ENNReal

namespace SafeAgents.Mind

/-! ### Products of independent factors -/

section Product

variable {Ω : Type} [MeasurableSpace Ω]

/-- **A product of independent factors with a mean below 1 tends to 0 almost surely.**

* `Ω`: the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `P`: the law of one reading
* `[IsProbabilityMeasure P]`: it is a probability measure
* `f`: the factor that a reading brings
* `hf`: the hypothesis that `f` is measurable
* `h`: the hypothesis that its mean is below 1

The result is that for almost all sequences of independent readings the product of the first `n`
factors tends to 0. -/
theorem tendsto_prod_zero (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (h : ∫⁻ ω, f ω ∂P < 1) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => P,
      Tendsto (fun n => ∏ i ∈ Finset.range n, f (ω i)) atTop (𝓝 0) := by
  have hm : ∀ i : ℕ, Measurable fun ω : ℕ → Ω => f (ω i) := fun i =>
    hf.comp (measurable_pi_apply i)
  have hmean : ∀ n : ℕ, ∫⁻ ω, ∏ i ∈ Finset.range n, f (ω i) ∂(Measure.infinitePi fun _ : ℕ => P)
      = (∫⁻ ω, f ω ∂P) ^ n := by
    intro n
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) (fun i (ω : ℕ → Ω) => f (ω i))
      (iIndepFun_infinitePi (X := fun _ => f) fun _ => hf) hm]
    have h1 : ∀ i : ℕ, ∫⁻ ω, f (ω i) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫⁻ ω, f ω ∂P :=
      fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).lintegral_comp hf
    simp only [h1, Finset.prod_const, Finset.card_range]
  have hsum : ∫⁻ ω, ∑' n, ∏ i ∈ Finset.range n, f (ω i) ∂(Measure.infinitePi fun _ : ℕ => P)
      ≠ ∞ := by
    rw [lintegral_tsum fun n => (Finset.measurable_prod _ fun i _ => hm i).aemeasurable]
    simp only [hmean]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt h).ne'
  refine (ae_lt_top (Measurable.tsum fun n => Finset.measurable_prod _ fun i _ => hm i)
    hsum).mono fun ω hω => ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end Product

/-! ### The laws of the readings -/

/-- **The laws of independent readings**, one for each hypothesis, given by densities.

* `Θ`: the hypotheses
* `Ω`: the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability

The result is the type of such families; for finitely many readings the density is the probability
of the reading (`ReadingLaws.ofFinite`). -/
structure ReadingLaws (Θ Ω : Type) [MeasurableSpace Ω] where
  /-- the measure to which all densities refer

  * `Θ`, `Ω`, `[MeasurableSpace Ω]`: as in `ReadingLaws`
  * `self`: the family -/
  base : Measure Ω
  /-- the density of the reading under each hypothesis

  * `Θ`, `Ω`, `[MeasurableSpace Ω]`: as in `ReadingLaws`
  * `self`: the family -/
  dens : Θ → Ω → ℝ
  /-- each density is measurable

  * `Θ`, `Ω`, `[MeasurableSpace Ω]`: as in `ReadingLaws`
  * `self`: the family
  * `θ`: the hypothesis -/
  meas : ∀ θ, Measurable (dens θ)
  /-- no density is negative

  * `Θ`, `Ω`, `[MeasurableSpace Ω]`: as in `ReadingLaws`
  * `self`: the family
  * `θ`: the hypothesis
  * `ω`: the reading -/
  nonneg : ∀ θ ω, 0 ≤ dens θ ω
  /-- the total probability is 1

  * `Θ`, `Ω`, `[MeasurableSpace Ω]`: as in `ReadingLaws`
  * `self`: the family
  * `θ`: the hypothesis -/
  total : ∀ θ, ∫⁻ ω, ENNReal.ofReal (dens θ ω) ∂base = 1

namespace ReadingLaws

variable {Θ Ω : Type} [MeasurableSpace Ω] (𝓛 : ReadingLaws Θ Ω)

/-- **The law of one reading** under a hypothesis.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis

The result is a measure on the readings. -/
noncomputable def law (θ : Θ) : Measure Ω :=
  𝓛.base.withDensity fun ω => ENNReal.ofReal (𝓛.dens θ ω)

/-- The law of one reading is a probability measure.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis

The result is the instance. -/
instance (θ : Θ) : IsProbabilityMeasure (𝓛.law θ) :=
  ⟨by rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, 𝓛.total]⟩

/-- **The law of the whole sequence of readings** under a hypothesis: the readings are independent,
and each has the law of the hypothesis.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis

The result is a measure on the sequences. -/
noncomputable def seqLaw (θ : Θ) : Measure (ℕ → Ω) := Measure.infinitePi fun _ => 𝓛.law θ

/-- The law of the sequence is a probability measure.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis

The result is the instance. -/
instance (θ : Θ) : IsProbabilityMeasure (𝓛.seqLaw θ) := by
  unfold seqLaw
  infer_instance

/-- What holds for almost all single readings holds, for almost all sequences, at each place.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis
* `p`: the property of a reading
* `h`: the hypothesis that it holds almost surely for one reading

The result is that almost surely it holds for all readings of the sequence. -/
theorem ae_forall {θ : Θ} {p : Ω → Prop} (h : ∀ᵐ ω ∂𝓛.law θ, p ω) :
    ∀ᵐ ω ∂𝓛.seqLaw θ, ∀ i, p (ω i) :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => 𝓛.law θ) i).quasiMeasurePreserving.ae h

/-- A reading that a hypothesis holds impossible does not occur under it.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`: the hypothesis

The result is that the density is positive at almost all readings under the hypothesis. -/
theorem ae_dens_pos (θ : Θ) : ∀ᵐ ω ∂𝓛.law θ, 0 < 𝓛.dens θ ω := by
  rw [law, ae_withDensity_iff (𝓛.meas θ).ennreal_ofReal]
  exact Eventually.of_forall fun ω hω => ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hω)

/-- **Hypotheses with the same law have the same density**, almost surely under it.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`, `θ₀`: the hypotheses
* `h`: the hypothesis that their laws are the same

The result is that the two densities agree at almost all readings under `θ₀`. -/
theorem ae_dens_eq {θ θ₀ : Θ} (h : 𝓛.law θ = 𝓛.law θ₀) :
    ∀ᵐ ω ∂𝓛.law θ₀, 𝓛.dens θ ω = 𝓛.dens θ₀ ω := by
  have h1 := (withDensity_eq_iff (𝓛.meas θ).ennreal_ofReal.aemeasurable
    (𝓛.meas θ₀).ennreal_ofReal.aemeasurable (by rw [𝓛.total]; exact ENNReal.one_ne_top)).1 h
  refine (withDensity_absolutelyContinuous 𝓛.base _).ae_le (h1.mono fun ω hω => ?_)
  exact (ENNReal.ofReal_eq_ofReal_iff (𝓛.nonneg θ ω) (𝓛.nonneg θ₀ ω)).1 hω

/-! ### Another law -/

/-- **The square root of the ratio of two likelihoods has a mean below 1**, if the two laws differ.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`, `θ₀`: the hypotheses; the readings come from `θ₀`
* `h`: the hypothesis that their laws differ

The result is the strict inequality for one reading. -/
theorem lintegral_sqrt_ratio_lt_one {θ θ₀ : Θ} (h : 𝓛.law θ ≠ 𝓛.law θ₀) :
    ∫⁻ ω, ENNReal.ofReal √(𝓛.dens θ ω / 𝓛.dens θ₀ ω) ∂𝓛.law θ₀ < 1 := by
  have ma := 𝓛.meas θ
  have mb := 𝓛.meas θ₀
  have ha := 𝓛.nonneg θ
  have hb := 𝓛.nonneg θ₀
  have mq : Measurable fun ω => ENNReal.ofReal √(𝓛.dens θ ω / 𝓛.dens θ₀ ω) :=
    (ma.div mb).sqrt.ennreal_ofReal
  have mp : Measurable fun ω => ENNReal.ofReal √(𝓛.dens θ ω * 𝓛.dens θ₀ ω) :=
    (ma.mul mb).sqrt.ennreal_ofReal
  have md : Measurable fun ω => ENNReal.ofReal ((√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2) :=
    ((ma.sqrt.sub mb.sqrt).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ ω, ENNReal.ofReal √(𝓛.dens θ ω / 𝓛.dens θ₀ ω) ∂𝓛.law θ₀
      = ∫⁻ ω, ENNReal.ofReal √(𝓛.dens θ ω * 𝓛.dens θ₀ ω) ∂𝓛.base := by
    rw [law, lintegral_withDensity_eq_lintegral_mul _ mb.ennreal_ofReal mq]
    refine lintegral_congr fun ω => ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hb ω)]
    congr 1
    rcases (hb ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h2 : 𝓛.dens θ ω * 𝓛.dens θ₀ ω
          = 𝓛.dens θ₀ ω ^ 2 * (𝓛.dens θ ω / 𝓛.dens θ₀ ω) := by field_simp
      rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hb ω)]
  have h2 : ∀ ω, ENNReal.ofReal (𝓛.dens θ ω) + ENNReal.ofReal (𝓛.dens θ₀ ω)
      = ENNReal.ofReal ((√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2)
        + 2 * ENNReal.ofReal √(𝓛.dens θ ω * 𝓛.dens θ₀ ω) := by
    intro ω
    rw [← ENNReal.ofReal_add (ha ω) (hb ω), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    congr 1
    rw [Real.sqrt_mul (ha ω), sub_sq, Real.sq_sqrt (ha ω), Real.sq_sqrt (hb ω)]
    ring
  have h3 : (2 : ℝ≥0∞) = (∫⁻ ω, ENNReal.ofReal ((√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2) ∂𝓛.base)
      + 2 * ∫⁻ ω, ENNReal.ofReal √(𝓛.dens θ ω * 𝓛.dens θ₀ ω) ∂𝓛.base := by
    rw [← lintegral_const_mul _ mp, ← lintegral_add_left md]
    simp only [← h2]
    rw [lintegral_add_left ma.ennreal_ofReal, 𝓛.total, 𝓛.total]
    norm_num
  rw [h1]
  by_contra hle
  have h4 : 1 ≤ ∫⁻ ω, ENNReal.ofReal √(𝓛.dens θ ω * 𝓛.dens θ₀ ω) ∂𝓛.base := not_lt.1 hle
  have h5 : ∫⁻ ω, ENNReal.ofReal ((√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2) ∂𝓛.base = 0 := by
    have h6 : (∫⁻ ω, ENNReal.ofReal ((√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2) ∂𝓛.base) + 2
        ≤ 0 + 2 := by
      rw [zero_add]
      refine le_trans ?_ h3.ge
      gcongr
      calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
    exact le_antisymm ((ENNReal.add_le_add_iff_right (by simp)).1 h6) bot_le
  rw [lintegral_eq_zero_iff md] at h5
  refine h (withDensity_congr_ae (h5.mono fun ω hω => ?_))
  have h7 : (√(𝓛.dens θ ω) - √(𝓛.dens θ₀ ω)) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have h8 : √(𝓛.dens θ ω) = √(𝓛.dens θ₀ ω) :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _)))
  exact congrArg ENNReal.ofReal ((Real.sqrt_inj (ha ω) (hb ω)).1 h8)

/-- **A hypothesis with another law becomes negligible**: if the readings come from `θ₀`, the ratio
of the likelihoods of the two hypotheses tends to 0 almost surely.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `θ`, `θ₀`: the hypotheses; the readings come from `θ₀`
* `h`: the hypothesis that their laws differ

The result is that for almost all sequences the product of the first `n` ratios tends to 0. -/
theorem tendsto_ratio_zero {θ θ₀ : Θ} (h : 𝓛.law θ ≠ 𝓛.law θ₀) :
    ∀ᵐ ω ∂𝓛.seqLaw θ₀, Tendsto
      (fun n => ∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i)) atTop (𝓝 0) := by
  have h0 : ∀ ω, 0 ≤ 𝓛.dens θ ω / 𝓛.dens θ₀ ω := fun ω =>
    div_nonneg (𝓛.nonneg θ ω) (𝓛.nonneg θ₀ ω)
  refine (tendsto_prod_zero (𝓛.law θ₀) ((𝓛.meas θ).div (𝓛.meas θ₀)).sqrt.ennreal_ofReal
    (𝓛.lintegral_sqrt_ratio_lt_one h)).mono fun ω hω => ?_
  have h1 : ∀ n, ∏ i ∈ Finset.range n, ENNReal.ofReal √(𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i))
      = ENNReal.ofReal √(∏ i ∈ Finset.range n, 𝓛.dens θ (ω i) / 𝓛.dens θ₀ (ω i)) := by
    intro n
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.sqrt_nonneg _,
      Real.sqrt_prod _ fun i _ => h0 (ω i)]
  simp only [Pi.div_apply, h1] at hω
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  simp only [Function.comp_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_zero]
    at h2
  have h3 := h2.pow 2
  simp only [Real.sq_sqrt (Finset.prod_nonneg fun i _ => h0 (ω i))] at h3
  simpa using h3

end ReadingLaws
end SafeAgents.Mind
