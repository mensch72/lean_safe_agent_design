import Trial.Power.RefineTimeMean
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Events that come as in a Poisson process

`ComesAtRate` says only how many events there are on the mean in each part of a stay. Here is what
the long-term power of a hierarchy needs beyond that (`RefineTimePoisson.lean`): how often few
events are left at a time `σ` of a stay of the length `ℓ`. Let `B` be their number (`eventsAfter`);
its mean is `λ (ℓ − σ)`.

* **`ComesRegularly`**: the mean of `1/(1 + B)` is at most one over the mean of `B`.
* **`comesRegularly_poisson`**: this holds for the Poisson process: a number of events by a Poisson
  law with the mean `λ ℓ`, at independent times that are spread evenly and do not depend on the
  number.
* **`comesRegularly_fixed`**: it also holds for a given number of such times.

Both follow from the mean of `z^B` for numbers `z` between 0 and 1 (`mul_mean_inv_le`), because
`1/(1 + B)` is the integral of `z^B` over these `z`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace SafeAgents

/-- **The number of events after a time.**

* `n`, `τ`: the number and the times of the events; only the first `n` times are read
* `σ`: the time

The result is a natural number. -/
noncomputable def eventsAfter (n : ℕ) (τ : ℕ → ℝ) (σ : ℝ) : ℕ :=
  ∑ k ∈ Finset.range n, if σ < τ k then 1 else 0

/-- A power with this number as the exponent is a product over the events.

* `z`: the base
* `n`, `τ`, `σ`: the events and the time

The result is an equality. -/
theorem pow_eventsAfter (z : ℝ) (n : ℕ) (τ : ℕ → ℝ) (σ : ℝ) :
    z ^ eventsAfter n τ σ = ∏ k ∈ Finset.range n, if σ < τ k then z else 1 := by
  rw [eventsAfter, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun k _ => by split_ifs <;> simp

/-- At most all events come after a time.

* `n`, `τ`, `σ`: the events and the time

The result is an inequality. -/
theorem eventsAfter_le (n : ℕ) (τ : ℕ → ℝ) (σ : ℝ) : eventsAfter n τ σ ≤ n := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans_eq ?_
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The number of events after a time is measurable.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `τ`, `hn`, `hτ`: the number and the times of the events, measurable (the first two implicit)
* `σ`: the time

The result is measurability. -/
theorem measurable_eventsAfter {n : Ω → ℕ} {τ : ℕ → Ω → ℝ} (hn : Measurable n)
    (hτ : ∀ k, Measurable (τ k)) (σ : ℝ) :
    Measurable fun ω => eventsAfter (n ω) (fun k => τ k ω) σ := by
  have key : ∀ N : ℕ, Measurable fun ω => eventsAfter N (fun k => τ k ω) σ := fun N =>
    Finset.measurable_sum (Finset.range N) fun k _ => Measurable.ite
      (measurableSet_lt measurable_const (hτ k)) measurable_const measurable_const
  have h : Measurable fun p : ℕ × Ω => eventsAfter p.1 (fun k => τ k p.2) σ :=
    measurable_from_prod_countable_right key
  exact h.comp (hn.prodMk measurable_id)

/-! ### The mean of one over the number of events -/

/-- **A bound for the mean of `1/(1 + B)`** from bounds for the means of the powers `z^B`.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `B`, `hB`: the random number, measurable (the first one implicit)
* `a`, `ha`: a number that is not negative (the first one implicit)
* `h`: for every `z` between 0 and 1 the mean of `z^B` is at most `e^(−a (1 − z))`, its value for a
  Poisson law with the mean `a`

The result is an inequality. -/
theorem mul_mean_inv_le [IsProbabilityMeasure μ] {B : Ω → ℕ} (hB : Measurable B) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∫ ω, z ^ B ω ∂μ ≤ Real.exp (-(a * (1 - z)))) :
    a * ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ ≤ 1 - Real.exp (-a) := by
  have e : ∀ ω, (1 + (B ω : ℝ))⁻¹ = ∫ z in Set.Ioc (0 : ℝ) 1, z ^ B ω := fun ω => by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp [add_comm]
  have hm : Measurable (Function.uncurry fun (ω : Ω) (z : ℝ) => z ^ B ω) := by
    have h1 : Measurable fun p : ℕ × ℝ => p.2 ^ p.1 :=
      measurable_from_prod_countable_right fun k => measurable_id.pow_const k
    exact h1.comp ((hB.comp measurable_fst).prodMk measurable_snd)
  have hF : Integrable (Function.uncurry fun (ω : Ω) (z : ℝ) => z ^ B ω)
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    have h1 := (Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with p hp
    show ‖p.2 ^ B p.1‖ ≤ 1
    rw [Real.norm_of_nonneg (pow_nonneg hp.1.le _)]
    exact pow_le_one₀ hp.1.le hp.2
  have hexp : ∀ z, HasDerivAt (fun z => Real.exp (-(a * (1 - z))))
      (a * Real.exp (-(a * (1 - z)))) z := fun z => by
      have h1 : HasDerivAt (fun z : ℝ => -(a * (1 - z))) a z := by
        have h2 : HasDerivAt (fun z : ℝ => a * z - a) a z := by
          simpa using ((hasDerivAt_id' z).const_mul a).sub_const a
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)
      simpa [mul_comm] using h1.exp
  have hc : Continuous fun z : ℝ => Real.exp (-(a * (1 - z))) := by fun_prop
  calc a * ∫ ω, (1 + (B ω : ℝ))⁻¹ ∂μ
      = a * ∫ z in Set.Ioc (0 : ℝ) 1, ∫ ω, z ^ B ω ∂μ := by
        simp only [e]
        rw [integral_integral_swap hF]
    _ ≤ a * ∫ z in Set.Ioc (0 : ℝ) 1, Real.exp (-(a * (1 - z))) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hF.integral_prod_right
          (hc.integrableOn_Ioc) measurableSet_Ioc fun z hz => ?_) ha
        exact h z ⟨hz.1.le, hz.2⟩
    _ = ∫ z in (0 : ℝ)..1, a * Real.exp (-(a * (1 - z))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    _ = 1 - Real.exp (-a) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hexp z)
          ((continuous_const.mul hc).intervalIntegrable _ _)]
        simp

/-! ### Independent times -/

/-- **The mean of `z^B` for a given number of independent times** that are spread evenly over a
stay.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `τ`, `hτ`: the times, measurable (the first one implicit)
* `ℓ`, `hℓ`: the length of the stay, positive (the first one implicit)
* `hlaw`, `hind`: each time is spread evenly over the stay, and they are independent
* `σ`, `hσ`: a time of the stay (the first one implicit)
* `z`: the base
* `n`: the number of the events

The result is an equality. -/
theorem mean_pow_eventsAfter [IsProbabilityMeasure μ] {τ : ℕ → Ω → ℝ} (hτ : ∀ k, Measurable (τ k))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlaw : ∀ k, μ.map (τ k) = ProbabilityTheory.cond volume (Set.Icc 0 ℓ))
    (hind : iIndepFun τ μ) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 ℓ) (z : ℝ) (n : ℕ) :
    ∫ ω, z ^ eventsAfter n (fun k => τ k ω) σ ∂μ = (1 - (ℓ - σ) / ℓ * (1 - z)) ^ n := by
  have hg : Measurable fun t : ℝ => if σ < t then z else 1 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  -- one event
  have h1 : ∀ k, ∫ ω, (if σ < τ k ω then z else 1) ∂μ = 1 - (ℓ - σ) / ℓ * (1 - z) := fun k => by
    have hS : MeasurableSet {ω | σ < τ k ω} := measurableSet_lt measurable_const (hτ k)
    have h2 : μ.real {ω | σ < τ k ω} = (ℓ - σ) / ℓ := by
      have h3 : μ {ω | σ < τ k ω} = ProbabilityTheory.cond volume (Set.Icc 0 ℓ) (Set.Ioi σ) := by
        rw [← hlaw k, Measure.map_apply (hτ k) measurableSet_Ioi]
        rfl
      have h4 : Set.Icc 0 ℓ ∩ Set.Ioi σ = Set.Ioc σ ℓ := by
        ext t
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hσ.1.trans h.1.le, h.2⟩, h.1⟩⟩
      rw [measureReal_def, h3, cond_apply measurableSet_Icc, h4, Real.volume_Icc, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hℓ.le,
        ENNReal.toReal_ofReal (sub_nonneg.2 hσ.2)]
      ring
    have e : (fun ω => if σ < τ k ω then z else 1) =
        fun ω => 1 - {ω | σ < τ k ω}.indicator (fun _ => 1 - z) ω := by
      funext ω
      by_cases h : σ < τ k ω
      · simp [h]
      · simp [h]
    rw [e, integral_sub (integrable_const _) ((integrable_const _).indicator hS),
      integral_indicator_const _ hS, h2, integral_const, probReal_univ, one_smul, smul_eq_mul]
  have h5 : ∀ ω, z ^ eventsAfter n (fun k => τ k ω) σ =
      ∏ k : Fin n, if σ < τ k ω then z else 1 := fun ω => by
    rw [pow_eventsAfter, Finset.prod_range]
  simp only [h5]
  rw [(hind.precomp Fin.val_injective).integral_fun_prod_comp
    (f := fun _ t => if σ < t then z else 1) (fun k => (hτ k).aemeasurable)
      fun k => hg.aestronglyMeasurable]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The mean of `z^B` for the Poisson process**: independent times that are spread evenly over a
stay, and a number of events that has a Poisson law and does not depend on the times.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `hn`, `r`, `hpo`: the number of the events, measurable, with the Poisson law of the mean `r`
  (the first and the third implicit)
* `τ`, `hτ`: the times, measurable (the first one implicit)
* `ℓ`, `hℓ`: the length of the stay, positive (the first one implicit)
* `hlaw`, `hind`: each time is spread evenly over the stay, and they are independent
* `hnτ`: the number is independent of all times together
* `σ`, `hσ`: a time of the stay (the first one implicit)
* `z`, `hz`: the base, between 0 and 1 (the first one implicit)

The result is an equality. -/
theorem mean_pow_eventsAfter_poisson [IsProbabilityMeasure μ] {n : Ω → ℕ} (hn : Measurable n)
    {r : ℝ≥0} (hpo : μ.map n = poissonMeasure r) {τ : ℕ → Ω → ℝ} (hτ : ∀ k, Measurable (τ k))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hlaw : ∀ k, μ.map (τ k) = ProbabilityTheory.cond volume (Set.Icc 0 ℓ))
    (hind : iIndepFun τ μ) (hnτ : IndepFun n (fun ω k => τ k ω) μ) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 ℓ)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, z ^ eventsAfter (n ω) (fun k => τ k ω) σ ∂μ =
      Real.exp (-(r * ((ℓ - σ) / ℓ) * (1 - z))) := by
  have hT : Measurable fun (ω : Ω) (k : ℕ) => τ k ω := Measurable.of_eval hτ
  have hF : Measurable fun p : ℕ × (ℕ → ℝ) => z ^ eventsAfter p.1 p.2 σ :=
    measurable_from_prod_countable_right fun N => measurable_const.pow
      (measurable_eventsAfter (Ω := ℕ → ℝ) (n := fun _ => N) (τ := fun k t => t k) measurable_const
        (fun k => measurable_pi_apply k) σ)
  have hb : ∀ p : ℕ × (ℕ → ℝ), ‖z ^ eventsAfter p.1 p.2 σ‖ ≤ 1 := fun p => by
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  set q := 1 - (ℓ - σ) / ℓ * (1 - z) with hq
  calc ∫ ω, z ^ eventsAfter (n ω) (fun k => τ k ω) σ ∂μ
      = ∫ p, z ^ eventsAfter p.1 p.2 σ ∂(μ.map fun ω => (n ω, fun k => τ k ω)) :=
        (integral_map (hn.prodMk hT).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, z ^ eventsAfter p.1 p.2 σ ∂((μ.map n).prod (μ.map fun ω k => τ k ω)) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hn.aemeasurable hT.aemeasurable).1 hnτ]
    _ = ∫ N, ∫ t, z ^ eventsAfter N t σ ∂(μ.map fun ω k => τ k ω) ∂(μ.map n) :=
        integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hb))
    _ = ∫ N, q ^ N ∂(poissonMeasure r) := by
        rw [hpo]
        refine integral_congr_ae (Eventually.of_forall fun N => ?_)
        have h1 : Measurable fun t : ℕ → ℝ => z ^ eventsAfter N t σ :=
          hF.comp (measurable_const.prodMk measurable_id)
        show ∫ t, z ^ eventsAfter N t σ ∂(μ.map fun ω k => τ k ω) = q ^ N
        rw [integral_map hT.aemeasurable h1.aestronglyMeasurable]
        exact mean_pow_eventsAfter hτ hℓ hlaw hind hσ z N
    _ = Real.exp (-(r * ((ℓ - σ) / ℓ) * (1 - z))) := by
        rw [integral_poissonMeasure]
        have h2 : HasSum (fun k : ℕ => (Real.exp (-r) * r ^ k / (k).factorial) • q ^ k)
            (Real.exp (-r) * Real.exp (r * q)) := by
          have h3 := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * q)).mul_left (Real.exp (-r))
          rw [← Real.exp_eq_exp_ℝ] at h3
          refine h3.congr_fun fun k => ?_
          rw [smul_eq_mul, mul_pow]
          ring
        rw [h2.tsum_eq, ← Real.exp_add, hq]
        congr 1
        ring

/-- The mean of a Poisson law.

* `r`: the parameter

The result is an equality. -/
theorem lintegral_poissonMeasure (r : ℝ≥0) :
    ∫⁻ k, (k : ENNReal) ∂(poissonMeasure r) = r := by
  have h1 : ∀ k : ℕ, 0 ≤ Real.exp (-r) * (r : ℝ) ^ k / k.factorial := fun k => by positivity
  have h2 : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / k.factorial) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg h1 (hasSum_one_poissonMeasure r).summable,
      (hasSum_one_poissonMeasure r).tsum_eq, ENNReal.ofReal_one]
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have h3 : ∀ k : ℕ, ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ (k + 1) / (k + 1).factorial) *
      ((k + 1 : ℕ) : ENNReal) =
        r * ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / k.factorial) := fun k => by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (h1 _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul r.coe_nonneg]
    congr 1
    rw [Nat.factorial_succ]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    push_cast at this ⊢
    field_simp
    ring
  simp only [h3, ENNReal.tsum_mul_left, h2]
  simp

/-! ### Regular events -/

/-- **Events at a rate that come regularly enough**: at every time of the stay the mean of
`1/(1 + B)`, for the number `B` of the events that are still to come, is at most one over the mean
of `B`.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `μ`: its law
* `n`, `τ`: the number and the times of the events
* `lam`, `ℓ`: the rate and the length of the stay

The result is a proposition: the events come at the rate, and the bound. -/
structure ComesRegularly (μ : Measure Ω) (n : Ω → ℕ) (τ : ℕ → Ω → ℝ) (lam ℓ : ℝ) : Prop extends
    ComesAtRate μ n τ lam ℓ where
  /-- the bound for the events that are still to come -/
  inv : ∀ σ ∈ Set.Icc 0 ℓ,
    lam * (ℓ - σ) * ∫ ω, (1 + (eventsAfter (n ω) (fun k => τ k ω) σ : ℝ))⁻¹ ∂μ ≤ 1

/-- Events come regularly enough if the mean of `z^B` is at most its value for a Poisson law.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`, `lam`, `ℓ`: the events, the rate and the length of the stay (implicit)
* `hr`: they come at this rate
* `hlam`: the rate is not negative
* `h`: the bound for every time of the stay and every `z` between 0 and 1

The result is `ComesRegularly μ n τ lam ℓ`. -/
theorem comesRegularly_of_pow [IsProbabilityMeasure μ] {n : Ω → ℕ} {τ : ℕ → Ω → ℝ} {lam ℓ : ℝ}
    (hr : ComesAtRate μ n τ lam ℓ) (hlam : 0 ≤ lam)
    (h : ∀ σ ∈ Set.Icc 0 ℓ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, z ^ eventsAfter (n ω) (fun k => τ k ω) σ ∂μ ≤ Real.exp (-(lam * (ℓ - σ) * (1 - z)))) :
    ComesRegularly μ n τ lam ℓ :=
  ⟨hr, fun σ hσ => (mul_mean_inv_le (measurable_eventsAfter hr.number hr.time σ)
    (mul_nonneg hlam (sub_nonneg.2 hσ.2)) (h σ hσ)).trans (sub_le_self _ (Real.exp_pos _).le)⟩

/-- **The events of a Poisson process come regularly enough.**

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `lam`, `ℓ`, `hlam`, `hℓ`: the rate, not negative, and the length of the stay, positive (the first
  two implicit)
* `n`, `hn`, `hpo`: the number of the events, measurable, with the Poisson law of the mean `lam * ℓ`
  (the first one implicit)
* `τ`, `hτ`, `hlaw`, `hind`: the times, measurable, spread evenly over the stay and independent (the
  first one implicit)
* `hnτ`: the number is independent of all times together

The result is `ComesRegularly μ n τ lam ℓ`. -/
theorem comesRegularly_poisson [IsProbabilityMeasure μ] {lam ℓ : ℝ} (hlam : 0 ≤ lam) (hℓ : 0 < ℓ)
    {n : Ω → ℕ} (hn : Measurable n) (hpo : μ.map n = poissonMeasure (lam * ℓ).toNNReal)
    {τ : ℕ → Ω → ℝ} (hτ : ∀ k, Measurable (τ k))
    (hlaw : ∀ k, μ.map (τ k) = ProbabilityTheory.cond volume (Set.Icc 0 ℓ)) (hind : iIndepFun τ μ)
    (hnτ : IndepFun n (fun ω k => τ k ω) μ) : ComesRegularly μ n τ lam ℓ := by
  have h0 : 0 ≤ lam * ℓ := mul_nonneg hlam hℓ.le
  refine comesRegularly_of_pow (comesAtRate_of_indep hℓ hn hτ hlaw (fun k =>
    hnτ.comp measurable_id (measurable_pi_apply k)) ?_) hlam fun σ hσ z hz => ?_
  · rw [← lintegral_map (μ := μ) (f := fun k : ℕ => (k : ENNReal)) (measurable_of_countable _) hn,
      hpo, lintegral_poissonMeasure]
    rfl
  · rw [mean_pow_eventsAfter_poisson hn hpo hτ hℓ hlaw hind hnτ hσ hz, Real.coe_toNNReal _ h0]
    refine le_of_eq (congrArg Real.exp ?_)
    field_simp

/-- **A given number of independent events, spread evenly over the stay, comes regularly enough.**

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `lam`, `ℓ`, `hℓ`: the rate and the length of the stay, which is positive (the first two implicit)
* `N`, `hN`: the number of the events is `lam * ℓ` (the first one implicit)
* `τ`, `hτ`, `hlaw`, `hind`: the times, measurable, spread evenly over the stay and independent (the
  first one implicit)

The result is `ComesRegularly μ (fun _ => N) τ lam ℓ`. -/
theorem comesRegularly_fixed [IsProbabilityMeasure μ] {lam ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hN : (N : ℝ) = lam * ℓ) {τ : ℕ → Ω → ℝ} (hτ : ∀ k, Measurable (τ k))
    (hlaw : ∀ k, μ.map (τ k) = ProbabilityTheory.cond volume (Set.Icc 0 ℓ)) (hind : iIndepFun τ μ) :
    ComesRegularly μ (fun _ => N) τ lam ℓ := by
  have hlam : 0 ≤ lam := nonneg_of_mul_nonneg_left (hN ▸ Nat.cast_nonneg N) hℓ
  refine comesRegularly_of_pow (comesAtRate_of_indep hℓ measurable_const hτ hlaw (fun k =>
    indepFun_const_left _ _) ?_) hlam fun σ hσ z hz => ?_
  · rw [lintegral_const, measure_univ, mul_one, ← hN, ENNReal.ofReal_natCast]
  · rw [mean_pow_eventsAfter hτ hℓ hlaw hind hσ z N]
    have h1 : 0 ≤ (ℓ - σ) / ℓ := div_nonneg (sub_nonneg.2 hσ.2) hℓ.le
    have h2 : (ℓ - σ) / ℓ ≤ 1 := (div_le_one hℓ).2 (sub_le_self _ hσ.1)
    have h3 : 0 ≤ 1 - (ℓ - σ) / ℓ * (1 - z) :=
      sub_nonneg.2 ((mul_le_of_le_one_left (sub_nonneg.2 hz.2) h2).trans (sub_le_self _ hz.1))
    have h4 : 1 - (ℓ - σ) / ℓ * (1 - z) ≤ Real.exp (-((ℓ - σ) / ℓ * (1 - z))) := by
      have := Real.add_one_le_exp (-((ℓ - σ) / ℓ * (1 - z)))
      linarith
    refine (pow_le_pow_left₀ h3 h4 N).trans_eq ?_
    rw [← Real.exp_nat_mul, hN]
    congr 1
    field_simp

end SafeAgents
