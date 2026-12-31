import Trial.Power.Axioms.TwoRatesContinuousCertificate

/-!
# Comparative statics of the continuous-stock threshold

The explicit initial ban decreases strictly when the stock-growth parameter
`A` increases.  The marginal price is positive throughout the positive
parameter regime.
-/

namespace SafeAgents.TwoRates.ContinuousStock

/-- The constant marginal price is positive for positive parameters. -/
theorem price_pos {A ωr θ : ℝ} (hA : 0 < A) (_hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < price A ωr θ := by
  unfold price
  positivity

/-- The initial ban is strictly decreasing in the stock-growth parameter `A`. -/
theorem ban_strictAnti_in_A {A₁ A₂ ωr θ : ℝ} (hA₁ : 0 < A₁) (hA : A₁ < A₂)
    (hωr : 0 < ωr) (hθ : 0 < θ) :
    ban A₂ ωr θ < ban A₁ ωr θ := by
  have hA₂ : 0 < A₂ := hA₁.trans hA
  have hratio : ωr / A₂ < ωr / A₁ := by
    apply (div_lt_div_iff₀ hA₂ hA₁).2
    have := mul_lt_mul_of_pos_left hA hωr
    nlinarith
  have harg : 1 + θ + ωr / A₂ < 1 + θ + ωr / A₁ := by linarith
  have hlog : Real.log (1 + θ + ωr / A₂) < Real.log (1 + θ + ωr / A₁) :=
    Real.log_lt_log (by positivity) harg
  have hlogpos : 0 < Real.log (1 + θ + ωr / A₁) := by
    apply Real.log_pos
    have : 0 < ωr / A₁ := div_pos hωr hA₁
    linarith
  have hD₁ : 0 < rateSum A₁ ωr θ := rateSum_pos hA₁ hωr hθ
  have hD₂ : 0 < rateSum A₂ ωr θ := rateSum_pos hA₂ hωr hθ
  have hD : rateSum A₁ ωr θ < rateSum A₂ ωr θ := by
    unfold rateSum
    have := mul_lt_mul_of_pos_right hA hθ
    nlinarith
  unfold ban
  apply (div_lt_div_iff₀ hD₂ hD₁).2
  calc
    Real.log (1 + θ + ωr / A₂) * rateSum A₁ ωr θ <
        Real.log (1 + θ + ωr / A₁) * rateSum A₁ ωr θ :=
      mul_lt_mul_of_pos_right hlog hD₁
    _ < Real.log (1 + θ + ωr / A₁) * rateSum A₂ ωr θ :=
      mul_lt_mul_of_pos_left hD hlogpos

/-- The logarithm divided by `x - 1` is strictly decreasing for `x > 1`. -/
theorem log_div_sub_one_strictAnti {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    Real.log y / (y - 1) < Real.log x / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxsub : 0 < x - 1 := by linarith
  have hysub : 0 < y - 1 := by linarith
  have hd : 0 < y - x := by linarith
  have hratio : 1 < y / x := (one_lt_div₀ hx0).2 hxy
  have hlog_ratio : Real.log y - Real.log x < (y - x) / x := by
    calc
      Real.log y - Real.log x = Real.log (y / x) := by
        rw [Real.log_div hy0.ne' hx0.ne']
      _ < y / x - 1 :=
        Real.log_lt_sub_one_of_pos (by positivity) (ne_of_lt hratio).symm
      _ = (y - x) / x := by field_simp [hx0.ne']
  have hlog_lower : (x - 1) / x < Real.log x := by
    have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0)
      (ne_of_lt (inv_lt_one_of_one_lt₀ hx))
    rw [Real.log_inv] at h
    have hid : (x - 1) / x = 1 - x⁻¹ := by field_simp [hx0.ne']
    rw [hid]
    linarith
  rw [div_lt_div_iff₀ hysub hxsub]
  have hupper := mul_lt_mul_of_pos_right hlog_ratio hxsub
  have hlower := mul_lt_mul_of_pos_right hlog_lower hd
  have hmid : (y - x) / x * (x - 1) = (x - 1) / x * (y - x) := by ring
  have htarget : (Real.log y - Real.log x) * (x - 1) <
      Real.log x * (y - x) := by
    calc
      (Real.log y - Real.log x) * (x - 1) < (y - x) / x * (x - 1) := hupper
      _ = (x - 1) / x * (y - x) := hmid
      _ < Real.log x * (y - x) := hlower
  calc
    Real.log y * (x - 1) = (Real.log y - Real.log x) * (x - 1) +
        Real.log x * (x - 1) := by ring
    _ < Real.log x * (y - x) + Real.log x * (x - 1) := by
      linarith [htarget]
    _ = Real.log x * (y - 1) := by ring

/-- A normalised form of the initial ban, useful for comparisons in `ωr` and `θ`. -/
theorem ban_eq_log_div_sub_one {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    ban A ωr θ = (Real.log (1 + θ + ωr / A) / ((1 + θ + ωr / A) - 1)) / A := by
  have hsub : 0 < (1 + θ + ωr / A) - 1 := by
    have : 0 < ωr / A := div_pos hωr hA
    linarith
  have hrate : rateSum A ωr θ = A * ((1 + θ + ωr / A) - 1) := by
    unfold rateSum
    field_simp [hA.ne']
    ring
  rw [ban, hrate]
  field_simp [hA.ne', hsub.ne']

/-- The initial ban is strictly decreasing in the discount rate `ωr`. -/
theorem ban_strictAnti_in_ωr {A ωr₁ ωr₂ θ : ℝ} (hA : 0 < A) (hωr₁ : 0 < ωr₁)
    (hωr : ωr₁ < ωr₂) (hθ : 0 < θ) :
    ban A ωr₂ θ < ban A ωr₁ θ := by
  have hωr₂ : 0 < ωr₂ := hωr₁.trans hωr
  have hx : 1 < 1 + θ + ωr₁ / A := by
    have : 0 < ωr₁ / A := div_pos hωr₁ hA
    linarith
  have hxy : 1 + θ + ωr₁ / A < 1 + θ + ωr₂ / A := by
    have : ωr₁ / A < ωr₂ / A := div_lt_div_of_pos_right hωr hA
    linarith
  rw [ban_eq_log_div_sub_one hA hωr₂ hθ, ban_eq_log_div_sub_one hA hωr₁ hθ]
  exact div_lt_div_of_pos_right (log_div_sub_one_strictAnti hx hxy) hA

/-- The initial ban is strictly decreasing in the loss exponent `θ`. -/
theorem ban_strictAnti_in_θ {A ωr θ₁ θ₂ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    ban A ωr θ₂ < ban A ωr θ₁ := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ
  have hx : 1 < 1 + θ₁ + ωr / A := by
    have : 0 < ωr / A := div_pos hωr hA
    linarith
  have hxy : 1 + θ₁ + ωr / A < 1 + θ₂ + ωr / A := by linarith
  rw [ban_eq_log_div_sub_one hA hωr hθ₂, ban_eq_log_div_sub_one hA hωr hθ₁]
  exact div_lt_div_of_pos_right (log_div_sub_one_strictAnti hx hxy) hA

end SafeAgents.TwoRates.ContinuousStock
