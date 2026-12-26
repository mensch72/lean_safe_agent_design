import Trial.Measurable.Clock
import Trial.Power.RandTime

/-!
# Trial: a wait in discretised time (task 6.3, one event per step)

A model in continuous time has events after random waits. Its discretisation with the step `δ` puts
every event at the end of the step in which it happens: the wait `T` becomes `⌈T/δ⌉ δ`.

* `roundUp`: the time rounded up. `laplace_roundUp_mem`: for *every* law of the wait the discounted
  probability of the event shrinks by a factor between `e^(-ω δ)` and 1.
* `gridWeight p g = p g / (1 - (1 - p) g)`: the discounted probability if the event happens in each
  step with the probability `p` and a step has the discount `g`; it is the only solution of the
  equation of one step (`gridWeight_step`, `gridWeight_unique`), and a geometric sum.
* `laplace_roundUp_exp`: for a clock of the rate `Λ` the rounded wait has this form, with
  `p = 1 - e^(-Λ δ)` and `g = e^(-ω δ)`; hence `gridWeight_clock_mem`.
* `tendsto_gridWeight_ratio`: the factor `e^(-ω δ)` cannot be improved for all rates at once.
* The Euler variant takes the probability `Λ δ` instead (`Λ δ ≤ 1`). `gridWeight_euler_mem`: the
  same bounds, for every discount per step between `1 - ω δ` and `1/(1 + ω δ)`.
  `gridWeight_euler_half`: with `e^(-ω δ)` the factor is at least `1 - ω δ / 2`.
  `gridWeight_euler_implicit`: with `1/(1 + ω δ)` there is no error at all.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.Discretise

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Λ ω δ : ℝ}

/-! ### Rounding up -/

/-- **The time rounded up to the grid** with the step `δ`: an event in the interval
`(k δ, (k + 1) δ]` is put at `(k + 1) δ`.

* `δ`: the step
* `t`: the time

The result is `⌈t / δ⌉ * δ`. -/
noncomputable def roundUp (δ t : ℝ) : ℝ := ⌈t / δ⌉ * δ

/-- rounding up adds less than one step.

* `hδ`: `0 < δ`
* `δ`: the step (implicit), with `hδ`: it is positive
* `t`: the time

The result is `t ≤ roundUp δ t < t + δ`. -/
theorem roundUp_mem (hδ : 0 < δ) (t : ℝ) : t ≤ roundUp δ t ∧ roundUp δ t < t + δ := by
  refine ⟨(div_le_iff₀ hδ).1 (Int.le_ceil _), ?_⟩
  calc roundUp δ t < (t / δ + 1) * δ := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) hδ
    _ = t + δ := by field_simp

/-- rounding up is measurable.

* `δ`: the step

The result is `Measurable (roundUp δ)`. -/
theorem measurable_roundUp (δ : ℝ) : Measurable (roundUp δ) :=
  (measurable_from_top.comp (measurable_id.div_const δ).ceil).mul_const δ

/-- a rounded wait is a wait.

* `hδ`, `h`: `0 < δ`; `IsTimeLaw m`
* `δ`: the step (implicit), with `hδ`: it is positive
* `m`: the law of the wait (implicit), with `h`: it is the law of a wait

The result is `IsTimeLaw (m.map (roundUp δ))`. -/
theorem isTimeLaw_roundUp (hδ : 0 < δ) {m : Measure ℝ} (h : IsTimeLaw m) :
    IsTimeLaw (m.map (roundUp δ)) where
  nonneg := by
    rw [Measure.map_apply (measurable_roundUp δ) measurableSet_Iio]
    exact measure_mono_null (fun t ht => (roundUp_mem hδ t).1.trans_lt ht) h.nonneg
  le_one := by
    rw [Measure.map_apply (measurable_roundUp δ) MeasurableSet.univ]
    exact h.le_one

/-- the discounted probability of the rounded wait, as an integral over the wait.

* `ω`: the discount rate
* `δ`: the step
* `m`: the law of the wait

The result is `laplace ω (m.map (roundUp δ)) = ∫ t, e^(-ω ⌈t/δ⌉ δ) dm(t)`. -/
theorem laplace_roundUp (ω δ : ℝ) (m : Measure ℝ) :
    laplace ω (m.map (roundUp δ)) = ∫ t, expFactor ω (roundUp δ t) ∂m :=
  integral_map (measurable_roundUp δ).aemeasurable (by unfold expFactor; fun_prop)

/-- **Rounding up the wait, for every law of the wait**: the discounted probability of the event
shrinks by a factor between `e^(-ω δ)` and 1.

* `hω`, `hδ`, `h`: `0 ≤ ω`; `0 < δ`; `IsTimeLaw m`
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `m`: the law of the wait (implicit), with `h`: it is the law of a wait

The result is `e^(-ω δ) L ≤ L_δ ≤ L`, with `L = laplace ω m` and `L_δ` the same for the rounded
wait. -/
theorem laplace_roundUp_mem (hω : 0 ≤ ω) (hδ : 0 < δ) {m : Measure ℝ} (h : IsTimeLaw m) :
    expFactor ω δ * laplace ω m ≤ laplace ω (m.map (roundUp δ)) ∧
      laplace ω (m.map (roundUp δ)) ≤ laplace ω m := by
  have hi : Integrable (fun t => expFactor ω (roundUp δ t)) m :=
    ((isTimeLaw_roundUp hδ h).integrable hω).comp_measurable (measurable_roundUp δ)
  rw [laplace_roundUp]
  constructor
  · rw [laplace, ← integral_const_mul]
    refine integral_mono ((h.integrable hω).const_mul _) hi fun t => ?_
    simp only [expFactor, ← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (roundUp_mem hδ t).2.le hω
    exact Real.exp_le_exp.2 (by linarith)
  · refine integral_mono hi (h.integrable hω) fun t => ?_
    simp only [expFactor]
    have := mul_le_mul_of_nonneg_left (roundUp_mem hδ t).1 hω
    exact Real.exp_le_exp.2 (by linarith)

/-! ### Steps until the event -/

/-- **The discounted probability of an event on a grid**, if it happens in each step with the
probability `p` as long as it has not happened, and is discounted by `g` per step.

* `p`: the probability of the event in one step
* `g`: the discount of one step

The result is `p g / (1 - (1 - p) g)`. -/
noncomputable def gridWeight (p g : ℝ) : ℝ := p * g / (1 - (1 - p) * g)

/-- the equation of one step: after one step the event has happened, or everything is as before.

* `p`: the probability of the event in one step (implicit)
* `g`: the discount of one step (implicit)
* `h`: `(1 - p) g < 1`

The result is `w = g (p + (1 - p) w)` for `w = gridWeight p g`. -/
theorem gridWeight_step {p g : ℝ} (h : (1 - p) * g < 1) :
    gridWeight p g = g * (p + (1 - p) * gridWeight p g) := by
  have : 1 - (1 - p) * g ≠ 0 := by linarith
  have hD : gridWeight p g * (1 - (1 - p) * g) = p * g := div_mul_cancel₀ _ this
  linear_combination hD

/-- the equation of one step has only this solution. So a model on the grid in which "nothing
happens" is a step back to the same state gives the event the weight `gridWeight p g`.

* `p`: the probability of the event in one step (implicit)
* `g`: the discount of one step (implicit)
* `w`: the solution (implicit)
* `h`: `(1 - p) g < 1`
* `hw`: `w = g (p + (1 - p) w)`

The result is `w = gridWeight p g`. -/
theorem gridWeight_unique {p g w : ℝ} (h : (1 - p) * g < 1) (hw : w = g * (p + (1 - p) * w)) :
    w = gridWeight p g := by
  rw [gridWeight, eq_div_iff (by linarith)]
  linear_combination hw

/-- the sum over the step in which the event happens.

* `hp`, `hg`: `p ≤ 1`; `0 ≤ g`
* `p`: the probability of the event in one step (implicit), with `hp`: `p ≤ 1`
* `g`: the discount of one step (implicit), with `hg`: `0 ≤ g`
* `h`: `(1 - p) g < 1`

The result is that `(1 - p) ^ k * p * g ^ (k + 1)`, `k = 0, 1, …`, add up to `gridWeight p g`. -/
theorem hasSum_gridWeight {p g : ℝ} (hp : p ≤ 1) (hg : 0 ≤ g) (h : (1 - p) * g < 1) :
    HasSum (fun k : ℕ => (1 - p) ^ k * p * g ^ (k + 1)) (gridWeight p g) := by
  have := (hasSum_geometric_of_lt_one (mul_nonneg (by linarith) hg) h).mul_left (p * g)
  refine (this.congr_fun fun k => ?_)
  rw [mul_pow]
  ring

/-! ### A clock -/

/-- the wait of a clock is a wait.

* `hΛ`: `0 < Λ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive

The result is `IsTimeLaw (expMeasure Λ)`. -/
theorem isTimeLaw_expMeasure (hΛ : 0 < Λ) : IsTimeLaw (expMeasure Λ) :=
  have := isProbabilityMeasure_expMeasure hΛ
  ⟨expMeasure_Iio_zero Λ, prob_le_one⟩

/-- the discounted probability of a clock.

* `hΛ`, `hω`: `0 < Λ`; `0 ≤ ω`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`

The result is `laplace ω (expMeasure Λ) = Λ / (Λ + ω)`. -/
theorem laplace_expMeasure (hΛ : 0 < Λ) (hω : 0 ≤ ω) :
    laplace ω (expMeasure Λ) = Λ / (Λ + ω) := by
  rw [← integral_exp_expMeasure hΛ hω]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure Λ] with t ht
  simp only [expFactor, Real.coe_toNNReal t ht]

/-- the probability that a clock rings by the time `t`.

* `hΛ`, `ht`: `0 < Λ`; `0 ≤ t`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `t`: the time (implicit), with `ht`: `0 ≤ t`

The result is `P(T ≤ t) = 1 - e^(-Λ t)`. -/
theorem expMeasure_real_Iic (hΛ : 0 < Λ) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure Λ).real (Iic t) = 1 - Real.exp (-(Λ * t)) := by
  have := isProbabilityMeasure_expMeasure hΛ
  rw [← cdf_eq_real, cdf_expMeasure_eq hΛ]
  simp [ht]

/-- the probability that a clock rings in the step `k + 1`.

* `hΛ`, `hδ`: `0 < Λ`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `δ`: the step (implicit), with `hδ`: it is positive
* `k`: the number of the steps before

The result is `P(k δ < T ≤ (k + 1) δ) = q ^ k (1 - q)` with `q = e^(-Λ δ)`. -/
theorem expMeasure_real_step (hΛ : 0 < Λ) (hδ : 0 < δ) (k : ℕ) :
    (expMeasure Λ).real (Ioc (k * δ) ((k + 1) * δ))
      = Real.exp (-(Λ * δ)) ^ k * (1 - Real.exp (-(Λ * δ))) := by
  have := isProbabilityMeasure_expMeasure hΛ
  have h0 : (0 : ℝ) ≤ k * δ := by positivity
  have hI : Ioc (k * δ) ((k + 1) * δ) = Iic ((k + 1) * δ) \ Iic (k * δ) := by
    ext x
    simp
  rw [hI, measureReal_sdiff (Iic_subset_Iic.2 (by nlinarith)) measurableSet_Iic,
    expMeasure_real_Iic hΛ (by positivity), expMeasure_real_Iic hΛ h0, ← Real.exp_nat_mul]
  have e : Real.exp (-(Λ * ((k + 1) * δ)))
      = Real.exp (k * -(Λ * δ)) * Real.exp (-(Λ * δ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e, show -(Λ * (k * δ)) = k * -(Λ * δ) by ring]
  ring

/-- **A clock in discretised time**: the discounted probability of the rounded wait
`⌈T/δ⌉ δ` of a clock.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 ≤ ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is `p g / (1 - (1 - p) g)` with `p = 1 - e^(-Λ δ)` and `g = e^(-ω δ)`. -/
theorem laplace_roundUp_exp (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) :
    laplace ω ((expMeasure Λ).map (roundUp δ))
      = gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ))) := by
  have := isProbabilityMeasure_expMeasure hΛ
  have hT := isTimeLaw_expMeasure hΛ
  have hpos : ∀ᵐ t ∂(expMeasure Λ), t ∈ Ioi (0 : ℝ) := by
    filter_upwards [ae_nonneg_expMeasure Λ,
      measure_eq_zero_iff_ae_notMem.1 (expMeasure_singleton Λ 0)] with t h0 h1
    exact lt_of_le_of_ne h0 fun h => h1 h.symm
  have hU : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (k * δ) ((k + 1) * δ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      have hc : ⌈x / δ⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
      have h1 := Nat.ceil_lt_add_one (a := x / δ) (by positivity)
      have h2 := Nat.le_ceil (x / δ)
      rw [hk, Nat.succ_eq_add_one, Nat.cast_add_one] at h1 h2
      exact ⟨k, (lt_div_iff₀ hδ).1 (by linarith), (div_le_iff₀ hδ).1 h2⟩
    · rintro ⟨k, hk, -⟩
      exact lt_of_le_of_lt (by positivity) hk
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc (k * δ) ((k + 1) * δ)) := by
    have hm : Monotone fun k : ℕ => (k : ℝ) * δ := fun a b h =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hδ.le
    simpa using hm.pairwise_disjoint_on_Ioc_succ
  have hi : Integrable (fun t => expFactor ω (roundUp δ t)) (expMeasure Λ) :=
    ((isTimeLaw_roundUp hδ hT).integrable hω).comp_measurable (measurable_roundUp δ)
  have hs := hasSum_integral_iUnion (μ := expMeasure Λ) (fun k : ℕ => measurableSet_Ioc) hdisj
    (hi.integrableOn (s := ⋃ k : ℕ, Ioc (k * δ) ((k + 1) * δ)))
  rw [← hU, Measure.restrict_eq_self_of_ae_mem hpos, ← laplace_roundUp] at hs
  have hq : Real.exp (-(Λ * δ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hg : Real.exp (-(ω * δ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine hs.unique ((hasSum_gridWeight (by linarith [Real.exp_pos (-(Λ * δ))])
    (Real.exp_pos _).le ?_).congr_fun fun k => ?_)
  · nlinarith [Real.exp_pos (-(Λ * δ)), Real.exp_pos (-(ω * δ))]
  · have hc : EqOn (fun t => expFactor ω (roundUp δ t)) (fun _ => Real.exp (-(ω * δ)) ^ (k + 1))
        (Ioc (k * δ) ((k + 1) * δ)) := by
      intro t ht
      have h1 : ⌈t / δ⌉ = (k + 1 : ℤ) := by
        rw [Int.ceil_eq_iff]
        push_cast
        exact ⟨by rw [add_sub_cancel_right, lt_div_iff₀ hδ]; exact ht.1,
          (div_le_iff₀ hδ).2 ht.2⟩
      simp only [roundUp, h1, expFactor, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, smul_eq_mul,
      expMeasure_real_step hΛ hδ]
    ring

/-- **The error of one discretised clock**: a factor between `e^(-ω δ)` and 1.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 ≤ ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is `e^(-ω δ) Λ/(Λ + ω) ≤ p g / (1 - (1 - p) g) ≤ Λ/(Λ + ω)`, with `p = 1 - e^(-Λ δ)` and
`g = e^(-ω δ)`. -/
theorem gridWeight_clock_mem (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) :
    Real.exp (-(ω * δ)) * (Λ / (Λ + ω))
        ≤ gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ))) ∧
      gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ))) ≤ Λ / (Λ + ω) := by
  rw [← laplace_roundUp_exp hΛ hω hδ, ← laplace_expMeasure hΛ hω]
  exact laplace_roundUp_mem hω hδ (isTimeLaw_expMeasure hΛ)

/-- if the event nearly surely happens in the first step, its weight is nearly the discount of one
step.

* `g`: the discount of one step

The result is that `gridWeight (1 - q) g` tends to `g` as `q` tends to 0. -/
theorem tendsto_gridWeight_one (g : ℝ) :
    Tendsto (fun q : ℝ => gridWeight (1 - q) g) (𝓝 0) (𝓝 g) := by
  have h1 : Continuous fun q : ℝ => (1 - q) * g :=
    (continuous_const.sub continuous_id).mul continuous_const
  have h2 : Continuous fun q : ℝ => 1 - (1 - (1 - q)) * g :=
    continuous_const.sub ((continuous_const.sub
      (continuous_const.sub continuous_id)).mul continuous_const)
  have h3 := (h1.tendsto 0).div (h2.tendsto 0) (by simp)
  have e : (1 - 0) * g / (1 - (1 - (1 - 0)) * g) = g := by simp
  rw [e] at h3
  exact h3

/-- **The factor `e^(-ω δ)` cannot be improved for all rates at once**: for a fast clock nearly the
whole step is added to the wait.

* `hω`, `hδ`: `0 ≤ ω`; `0 < δ`
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is that the ratio of the discretised to the exact discounted probability tends to
`e^(-ω δ)` as the rate `Λ` grows. -/
theorem tendsto_gridWeight_ratio (hω : 0 ≤ ω) (hδ : 0 < δ) :
    Tendsto (fun Λ => gridWeight (1 - Real.exp (-(Λ * δ))) (Real.exp (-(ω * δ))) / (Λ / (Λ + ω)))
      atTop (𝓝 (Real.exp (-(ω * δ)))) := by
  set g := Real.exp (-(ω * δ))
  have h1 : Tendsto (fun Λ => Real.exp (-(Λ * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)
  have h2 : Tendsto (fun Λ : ℝ => Λ / (Λ + ω)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun Λ : ℝ => 1 - ω / (Λ + ω)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_id))
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : x + ω ≠ 0 := by positivity
    field_simp
    ring
  have h4 : Tendsto (fun Λ => gridWeight (1 - Real.exp (-(Λ * δ))) g) atTop (𝓝 g) := by
    exact (tendsto_gridWeight_one g).comp h1
  have h6 := h4.div h2 one_ne_zero
  rw [div_one] at h6
  exact h6

/-! ### The Euler variant -/

/-- **The Euler variant**: the event happens in a step with the probability `Λ δ`, and a step has a
discount `g` between `1 - ω δ` and `1/(1 + ω δ)`; the exact discount `e^(-ω δ)` is one of these.

* `hΛ`, `hω`, `hδ`, `hg`: `0 < Λ`; `0 ≤ ω`; `0 < δ`; `0 < g`
* `hlo`, `hhi`: `1 - ω * δ ≤ g`; `g * (1 + ω * δ) ≤ 1`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `h1`: `Λ δ ≤ 1`, so that `Λ δ` is a probability
* `g`: the discount of a step (implicit), with `hg`: it is positive, `hlo`: `1 - ω δ ≤ g`, and
  `hhi`: `g (1 + ω δ) ≤ 1`

The result is `g Λ/(Λ + ω) ≤ gridWeight (Λ δ) g ≤ Λ/(Λ + ω)`. -/
theorem gridWeight_euler_mem (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) (h1 : Λ * δ ≤ 1) {g : ℝ}
    (hg : 0 < g) (hlo : 1 - ω * δ ≤ g) (hhi : g * (1 + ω * δ) ≤ 1) :
    g * (Λ / (Λ + ω)) ≤ gridWeight (Λ * δ) g ∧ gridWeight (Λ * δ) g ≤ Λ / (Λ + ω) := by
  have hp : 0 < Λ * δ := by positivity
  have hx : 0 ≤ ω * δ := by positivity
  have hg1 : g ≤ 1 := by nlinarith
  have hden : 0 < 1 - (1 - Λ * δ) * g := by nlinarith
  have hs : 0 < Λ + ω := by linarith
  unfold gridWeight
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hs hden]
    have : 1 - (1 - Λ * δ) * g ≤ δ * (Λ + ω) := by nlinarith [mul_nonneg hp.le hx]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hg hΛ).le]
  · rw [div_le_div_iff₀ hden hs]
    nlinarith [mul_le_mul_of_nonneg_left hhi hΛ.le]

/-- **No error at all**: with the probability `Λ δ` and the discount `1/(1 + ω δ)` per step the
discounted probability is that of the clock.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 ≤ ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive

The result is `gridWeight (Λ δ) (1/(1 + ω δ)) = Λ/(Λ + ω)`. -/
theorem gridWeight_euler_implicit (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) :
    gridWeight (Λ * δ) (1 / (1 + ω * δ)) = Λ / (Λ + ω) := by
  have h1 : 1 + ω * δ ≠ 0 := by positivity
  have h2 : Λ + ω ≠ 0 := by positivity
  have h3 : 1 - (1 - Λ * δ) * (1 / (1 + ω * δ)) = δ * (Λ + ω) / (1 + ω * δ) := by
    field_simp
    ring
  rw [gridWeight, h3]
  field_simp

/-- an inequality for the exponential function: `1 - x/2 ≤ e^(-x) (1 + x/2)` for `x ≥ 0`.

* `hx`: `0 ≤ x`
* `x`: the number (implicit), with `hx`: `0 ≤ x`

The result is the inequality. -/
theorem one_sub_half_le {x : ℝ} (hx : 0 ≤ x) : 1 - x / 2 ≤ Real.exp (-x) * (1 + x / 2) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-y) * (1 + y / 2) - (1 - y / 2))
      ((1 - Real.exp (-y) * (1 + y)) / 2) y := by
    intro y
    convert ((hasDerivAt_neg' y).exp.fun_mul (((hasDerivAt_id' y).div_const 2).const_add 1)).fun_sub
      (((hasDerivAt_id' y).div_const 2).const_sub 1) using 1
    ring
  have hm : MonotoneOn (fun y => Real.exp (-y) * (1 + y / 2) - (1 - y / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    have h1 : Real.exp (-y) * (1 + y) ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp at this
  linarith

/-- **The Euler variant with the exact discount**: half the error, to first order, of the bound for
all rates.

* `hΛ`, `hω`, `hδ`: `0 < Λ`; `0 ≤ ω`; `0 < δ`
* `Λ`: the rate (implicit), with `hΛ`: it is positive
* `ω`: the discount rate (implicit), with `hω`: `0 ≤ ω`
* `δ`: the step (implicit), with `hδ`: it is positive
* `h1`: `Λ δ ≤ 1`, so that `Λ δ` is a probability

The result is `(1 - ω δ/2) Λ/(Λ + ω) ≤ gridWeight (Λ δ) e^(-ω δ) ≤ Λ/(Λ + ω)`. -/
theorem gridWeight_euler_half (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hδ : 0 < δ) (h1 : Λ * δ ≤ 1) :
    (1 - ω * δ / 2) * (Λ / (Λ + ω)) ≤ gridWeight (Λ * δ) (Real.exp (-(ω * δ))) ∧
      gridWeight (Λ * δ) (Real.exp (-(ω * δ))) ≤ Λ / (Λ + ω) := by
  have hx : 0 ≤ ω * δ := by positivity
  have hp : 0 < Λ * δ := by positivity
  have hg := Real.exp_pos (-(ω * δ))
  have hlo : 1 - ω * δ ≤ Real.exp (-(ω * δ)) := Real.one_sub_le_exp_neg _
  have hhi : Real.exp (-(ω * δ)) * (1 + ω * δ) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ω * δ)) hg.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  refine ⟨?_, (gridWeight_euler_mem hΛ hω hδ h1 hg hlo hhi).2⟩
  have hhalf := one_sub_half_le hx
  set g := Real.exp (-(ω * δ))
  have hg1 : g ≤ 1 := by nlinarith
  have hden : 0 < 1 - (1 - Λ * δ) * g := by nlinarith
  have hs : 0 < Λ + ω := by linarith
  rw [gridWeight, ← mul_div_assoc, div_le_div_iff₀ hs hden]
  have key : (1 - ω * δ / 2) * (1 - (1 - Λ * δ) * g) ≤ g * (δ * (Λ + ω)) := by
    nlinarith [mul_nonneg (mul_nonneg hp.le hg.le) hx]
  nlinarith [mul_le_mul_of_nonneg_left key hΛ.le]

end SafeAgents.Discretise
