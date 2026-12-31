import Trial.Power.Axioms.TwoRatesContinuousCertificate

/-!
# Quadrature and conservation for the continuous-stock plan

The marginal integrand of the continuous-stock model was already evaluated.
This file integrates the capability count and stock-use rate themselves on the
initial-ban and active-tail branches, and derives the resulting stock
conservation identity.
-/

namespace SafeAgents.TwoRates.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- The active-tail decay rate is positive for positive parameters. -/
theorem tailRate_pos {ωr θ : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < tailRate ωr θ := by
  unfold tailRate
  positivity

/-- The normalised count is one at the end of the initial ban. -/
theorem count_at_ban (A ωr θ : ℝ) : count A ωr θ (ban A ωr θ) = 1 := by
  rw [count_eq_after le_rfl]
  simp

/-- The initial count, when the ban is nonnegative. -/
theorem count_zero {A ωr θ : ℝ} (hT : 0 ≤ ban A ωr θ) :
    count A ωr θ 0 = Real.exp (-A * ban A ωr θ) := by
  rw [count_eq_before hT]
  congr 1
  ring

/-- Before the ban, the count factors into a constant and `exp (A * s)`. -/
theorem count_eq_before_exp {A ωr θ s : ℝ} (hs : s ≤ ban A ωr θ) :
    count A ωr θ s = Real.exp (-A * ban A ωr θ) * Real.exp (A * s) := by
  rw [count_eq_before hs, ← Real.exp_add]
  congr 1
  ring

/-- After the ban, the count factors into a constant and `exp (-r * s)`. -/
theorem count_eq_after_exp {A ωr θ s : ℝ} (hs : ban A ωr θ ≤ s) :
    count A ωr θ s = Real.exp (tailRate ωr θ * ban A ωr θ) *
      Real.exp (-tailRate ωr θ * s) := by
  rw [count_eq_after hs, ← Real.exp_add]
  congr 1
  ring

/-- Stock use on the active tail is the count times `A + r`. -/
theorem use_eq_of_ban_le {A ωr θ s : ℝ} (hs : ban A ωr θ ≤ s) :
    use A ωr θ s = (A + tailRate ωr θ) * count A ωr θ s := by
  unfold use
  split_ifs with h
  · exact (not_lt_of_ge hs h).elim
  · rfl

/-- Exact quadrature of the count on a prefix of the initial ban. -/
theorem integral_count_before {A ωr θ u : ℝ} (hA : A ≠ 0)
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    (∫ s in (0 : ℝ)..u, count A ωr θ s) =
      Real.exp (-A * ban A ωr θ) * (Real.exp (A * u) - 1) / A := by
  have hcongr : EqOn (count A ωr θ)
      (fun s => Real.exp (-A * ban A ωr θ) * Real.exp (A * s)) (Ioo 0 u) := by
    intro s hs
    exact count_eq_before_exp (hs.2.le.trans hu)
  rw [intervalIntegral.integral_congr_Ioo_of_le hu0 hcongr]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul A 0 u hA]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Exact quadrature of the count on an active-tail interval. -/
theorem integral_count_after {A ωr θ u : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in ban A ωr θ..u, count A ωr θ s) =
      (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ := by
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  have hcongr : EqOn (count A ωr θ)
      (fun s => Real.exp (tailRate ωr θ * ban A ωr θ) *
        Real.exp (-tailRate ωr θ * s)) (Ioo (ban A ωr θ) u) := by
    intro s hs
    exact count_eq_after_exp hs.1.le
  rw [intervalIntegral.integral_congr_Ioo_of_le hu hcongr]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul (-tailRate ωr θ) (ban A ωr θ) u (neg_ne_zero.mpr hr)]
  have hET : Real.exp (tailRate ωr θ * ban A ωr θ) *
      Real.exp (-tailRate ωr θ * ban A ωr θ) = 1 := by
    have harg : tailRate ωr θ * ban A ωr θ +
        -tailRate ωr θ * ban A ωr θ = 0 := by ring
    rw [← Real.exp_add, harg, Real.exp_zero]
  have hEu : Real.exp (tailRate ωr θ * ban A ωr θ) *
      Real.exp (-tailRate ωr θ * u) =
      Real.exp (-tailRate ωr θ * (u - ban A ωr θ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp (tailRate ωr θ * ban A ωr θ) *
        (Real.exp (-tailRate ωr θ * ban A ωr θ) -
          Real.exp (-tailRate ωr θ * u)) / tailRate ωr θ := by ring
    _ = _ := by rw [mul_sub, hET, hEu]

/-- No stock is used on a prefix of the initial ban, including when the upper
endpoint is the ban itself (the value at that single endpoint is irrelevant). -/
theorem integral_use_before {A ωr θ u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) = 0 := by
  calc
    _ = ∫ _s in (0 : ℝ)..u, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hu0
      intro s hs
      exact use_eq_zero_of_lt_ban (hs.2.trans_le hu)
    _ = 0 := by simp

/-- Exact quadrature of stock use on an active-tail interval. -/
theorem integral_use_after {A ωr θ u : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in ban A ωr θ..u, use A ωr θ s) =
      (A + tailRate ωr θ) *
        ((1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ) := by
  have hcongr : EqOn (use A ωr θ)
      (fun s => (A + tailRate ωr θ) * count A ωr θ s)
      (Ioo (ban A ωr θ) u) := by
    intro s hs
    exact use_eq_of_ban_le hs.1.le
  rw [intervalIntegral.integral_congr_Ioo_of_le hu hcongr]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_count_after hωr hθ hu]

/-- **Active-tail stock conservation.**  Integrating
`use = A * count - count'` gives the exact finite-horizon identity below. -/
theorem integral_use_after_conservation {A ωr θ u : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    (∫ s in ban A ωr θ..u, use A ωr θ s) =
      A * (∫ s in ban A ωr θ..u, count A ωr θ s) +
        1 - count A ωr θ u := by
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  rw [integral_use_after hωr hθ hu, integral_count_after hωr hθ hu,
    count_eq_after hu]
  field_simp [hr]
  ring

/-- The count is interval integrable on a ban prefix. -/
theorem intervalIntegrable_count_before {A ωr θ u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    IntervalIntegrable (count A ωr θ) volume 0 u := by
  have hcongr : EqOn (count A ωr θ)
      (fun s => Real.exp (-A * ban A ωr θ) * Real.exp (A * s)) (uIoo 0 u) := by
    intro s hs
    rw [uIoo_of_le hu0] at hs
    exact count_eq_before_exp (hs.2.le.trans hu)
  apply (intervalIntegrable_congr_uIoo hcongr).mpr
  apply Continuous.intervalIntegrable
  fun_prop

/-- The count is interval integrable on an active-tail interval. -/
theorem intervalIntegrable_count_after {A ωr θ u : ℝ}
    (hu : ban A ωr θ ≤ u) :
    IntervalIntegrable (count A ωr θ) volume (ban A ωr θ) u := by
  have hcongr : EqOn (count A ωr θ)
      (fun s => Real.exp (tailRate ωr θ * ban A ωr θ) *
        Real.exp (-tailRate ωr θ * s)) (uIoo (ban A ωr θ) u) := by
    intro s hs
    rw [uIoo_of_le hu] at hs
    exact count_eq_after_exp hs.1.le
  apply (intervalIntegrable_congr_uIoo hcongr).mpr
  apply Continuous.intervalIntegrable
  fun_prop

/-- Stock use is interval integrable on a ban prefix, despite its endpoint value. -/
theorem intervalIntegrable_use_before {A ωr θ u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    IntervalIntegrable (use A ωr θ) volume 0 u := by
  have hcongr : EqOn (use A ωr θ) (fun _ => (0 : ℝ)) (uIoo 0 u) := by
    intro s hs
    rw [uIoo_of_le hu0] at hs
    exact use_eq_zero_of_lt_ban (hs.2.trans_le hu)
  apply (intervalIntegrable_congr_uIoo hcongr).mpr
  apply Continuous.intervalIntegrable
  fun_prop

/-- Stock use is interval integrable on an active-tail interval. -/
theorem intervalIntegrable_use_after {A ωr θ u : ℝ}
    (hu : ban A ωr θ ≤ u) :
    IntervalIntegrable (use A ωr θ) volume (ban A ωr θ) u := by
  have hcongr : EqOn (use A ωr θ)
      (fun s => (A + tailRate ωr θ) * count A ωr θ s)
      (uIoo (ban A ωr θ) u) := by
    intro s hs
    rw [uIoo_of_le hu] at hs
    exact use_eq_of_ban_le hs.1.le
  apply (intervalIntegrable_congr_uIoo hcongr).mpr
  exact (intervalIntegrable_count_after hu).const_mul _

/-- Total count quadrature from time zero through an active-tail date. -/
theorem integral_count_to_of_ban_le {A ωr θ u : ℝ} (hA : A ≠ 0)
    (hωr : 0 < ωr) (hθ : 0 < θ) (hT : 0 ≤ ban A ωr θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in (0 : ℝ)..u, count A ωr θ s) =
      (1 - Real.exp (-A * ban A ωr θ)) / A +
        (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_count_before (u := ban A ωr θ) hT le_rfl)
    (intervalIntegrable_count_after (u := u) hu)
  rw [← hsplit, integral_count_before hA hT le_rfl,
    integral_count_after hωr hθ hu]
  have hE : Real.exp (-A * ban A ωr θ) * Real.exp (A * ban A ωr θ) = 1 := by
    have harg : -A * ban A ωr θ + A * ban A ωr θ = 0 := by ring
    rw [← Real.exp_add, harg, Real.exp_zero]
  have hfirst : Real.exp (-A * ban A ωr θ) *
      (Real.exp (A * ban A ωr θ) - 1) = 1 - Real.exp (-A * ban A ωr θ) := by
    rw [mul_sub, hE]
    ring
  rw [hfirst]

/-- Total stock use from time zero through an active-tail date is exactly the
active-tail contribution; the initial-ban prefix contributes zero. -/
theorem integral_use_to_of_ban_le {A ωr θ u : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) (hT : 0 ≤ ban A ωr θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) =
      (A + tailRate ωr θ) *
        ((1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_use_before (u := ban A ωr θ) hT le_rfl)
    (intervalIntegrable_use_after (u := u) hu)
  rw [← hsplit, integral_use_before hT le_rfl,
    integral_use_after hωr hθ hu, zero_add]

/-- Stock conservation on a prefix of the initial ban. -/
theorem integral_use_to_conservation_before {A ωr θ u : ℝ} (hA : A ≠ 0)
    (hT : 0 ≤ ban A ωr θ) (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) =
      A * (∫ s in (0 : ℝ)..u, count A ωr θ s) +
        count A ωr θ 0 - count A ωr θ u := by
  rw [integral_use_before hu0 hu, integral_count_before hA hu0 hu,
    count_zero hT, count_eq_before hu]
  have hcount : Real.exp (A * (u - ban A ωr θ)) =
      Real.exp (-A * ban A ωr θ) * Real.exp (A * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hcount]
  field_simp [hA]
  ring

/-- Stock conservation from time zero through an active-tail date. -/
theorem integral_use_to_conservation_after {A ωr θ u : ℝ} (hA : A ≠ 0)
    (hωr : 0 < ωr) (hθ : 0 < θ) (hT : 0 ≤ ban A ωr θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) =
      A * (∫ s in (0 : ℝ)..u, count A ωr θ s) +
        count A ωr θ 0 - count A ωr θ u := by
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  rw [integral_use_to_of_ban_le hωr hθ hT hu,
    integral_count_to_of_ban_le hA hωr hθ hT hu,
    count_zero hT, count_eq_after hu]
  field_simp [hA, hr]
  ring

/-- **Global finite-horizon stock conservation for the explicit plan.**  At
every nonnegative date, cumulative stock use equals natural growth `A * count`
integrated over time, plus the initial count minus the current count. -/
theorem integral_use_to_conservation {A ωr θ u : ℝ} (hA : A ≠ 0)
    (hωr : 0 < ωr) (hθ : 0 < θ) (hT : 0 ≤ ban A ωr θ) (hu0 : 0 ≤ u) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) =
      A * (∫ s in (0 : ℝ)..u, count A ωr θ s) +
        count A ωr θ 0 - count A ωr θ u := by
  rcases le_total u (ban A ωr θ) with hu | hu
  · exact integral_use_to_conservation_before hA hT hu0 hu
  · exact integral_use_to_conservation_after hA hωr hθ hT hu

end SafeAgents.TwoRates.ContinuousStock
