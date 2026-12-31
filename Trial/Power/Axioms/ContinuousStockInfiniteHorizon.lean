import Trial.Power.Axioms.ContinuousStockQuadrature

/-!
# Infinite-horizon quadrature for the continuous-stock plan

The finite-horizon quadrature formulas are in `ContinuousStockQuadrature`.
Here we take their limits, compute the exact geometric residuals, and derive
infinite-horizon stock conservation for the explicit piecewise-exponential plan.
-/

namespace SafeAgents.TwoRates.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- The infinite-horizon integral of the normalised capability count. -/
noncomputable def totalCountIntegral (A ωr θ : ℝ) : ℝ :=
  (1 - Real.exp (-A * ban A ωr θ)) / A + 1 / tailRate ωr θ

/-- The infinite-horizon integral of stock use for the normalised plan. -/
noncomputable def totalUseIntegral (A ωr θ : ℝ) : ℝ :=
  (A + tailRate ωr θ) / tailRate ωr θ

/-- A negative affine argument with positive slope magnitude sends `atTop` to
`atBot`; this is the exponential tail shared by all the quadrature formulas. -/
theorem tendsto_exp_neg_mul_sub_atTop (r T : ℝ) (hr : 0 < r) :
    Tendsto (fun u : ℝ => Real.exp (-r * (u - T))) atTop (nhds 0) := by
  have harg : Tendsto (fun u : ℝ => -r * (u - T)) atTop atBot := by
    have h := tendsto_atBot_add_const_right atTop (r * T)
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    refine Tendsto.congr' (f₁ := fun u : ℝ => -r * u + r * T) ?_ h
    exact Eventually.of_forall (fun u => by ring)
  exact Real.tendsto_exp_atBot.comp harg

/-- The normalised count vanishes along the active tail. -/
theorem tendsto_count_atTop {A ωr θ : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (count A ωr θ) atTop (nhds 0) := by
  refine Tendsto.congr'
    (f₁ := fun u : ℝ => Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) ?_
    (tendsto_exp_neg_mul_sub_atTop (tailRate ωr θ) (ban A ωr θ) (tailRate_pos hωr hθ))
  filter_upwards [eventually_ge_atTop (ban A ωr θ)] with u hu
  exact (count_eq_after hu).symm

/-- The finite-horizon count integrals converge to the explicit infinite-horizon
integral. -/
theorem tendsto_integral_count_to_atTop {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (fun u : ℝ => ∫ s in (0 : ℝ)..u, count A ωr θ s) atTop
      (nhds (totalCountIntegral A ωr θ)) := by
  have hexp := tendsto_exp_neg_mul_sub_atTop
    (tailRate ωr θ) (ban A ωr θ) (tailRate_pos hωr hθ)
  have htail : Tendsto
      (fun u : ℝ => (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) /
        tailRate ωr θ) atTop (nhds (1 / tailRate ωr θ)) := by
    have hsub : Tendsto
        (fun u : ℝ => 1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ)))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hexp
    simpa using hsub.div_const (tailRate ωr θ)
  have hformula : Tendsto
      (fun u : ℝ => (1 - Real.exp (-A * ban A ωr θ)) / A +
        (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ)
      atTop (nhds (totalCountIntegral A ωr θ)) := by
    simpa [totalCountIntegral] using tendsto_const_nhds.add htail
  refine Tendsto.congr' (f₁ := fun u : ℝ =>
    (1 - Real.exp (-A * ban A ωr θ)) / A +
      (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ) ?_
    hformula
  filter_upwards [eventually_ge_atTop (ban A ωr θ)] with u hu
  exact (integral_count_to_of_ban_le hA.ne' hωr hθ (ban_pos hA hωr hθ).le hu).symm

/-- The finite-horizon stock-use integrals converge to the explicit infinite-horizon
integral. -/
theorem tendsto_integral_use_to_atTop {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (fun u : ℝ => ∫ s in (0 : ℝ)..u, use A ωr θ s) atTop
      (nhds (totalUseIntegral A ωr θ)) := by
  have hexp := tendsto_exp_neg_mul_sub_atTop
    (tailRate ωr θ) (ban A ωr θ) (tailRate_pos hωr hθ)
  have htail : Tendsto
      (fun u : ℝ => (1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) /
        tailRate ωr θ) atTop (nhds (1 / tailRate ωr θ)) := by
    have hsub : Tendsto
        (fun u : ℝ => 1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ)))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hexp
    simpa using hsub.div_const (tailRate ωr θ)
  have hformula : Tendsto
      (fun u : ℝ => (A + tailRate ωr θ) *
        ((1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ))
      atTop (nhds (totalUseIntegral A ωr θ)) := by
    simpa [totalUseIntegral, div_eq_mul_inv] using htail.const_mul (A + tailRate ωr θ)
  refine Tendsto.congr' (f₁ := fun u : ℝ => (A + tailRate ωr θ) *
    ((1 - Real.exp (-tailRate ωr θ * (u - ban A ωr θ))) / tailRate ωr θ)) ?_
    hformula
  filter_upwards [eventually_ge_atTop (ban A ωr θ)] with u hu
  exact (integral_use_to_of_ban_le hωr hθ (ban_pos hA hωr hθ).le hu).symm

/-- After the ban, the missing count integral is exactly the remaining
geometric tail. -/
theorem totalCountIntegral_sub_integral_count_to {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    totalCountIntegral A ωr θ - (∫ s in (0 : ℝ)..u, count A ωr θ s) =
      Real.exp (-tailRate ωr θ * (u - ban A ωr θ)) / tailRate ωr θ := by
  rw [totalCountIntegral,
    integral_count_to_of_ban_le hA.ne' hωr hθ (ban_pos hA hωr hθ).le hu]
  ring

/-- After the ban, the unused part of the infinite-horizon stock integral is exactly
the remaining geometric tail, including its constant factor. -/
theorem totalUseIntegral_sub_integral_use_to {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    totalUseIntegral A ωr θ - (∫ s in (0 : ℝ)..u, use A ωr θ s) =
      (A + tailRate ωr θ) *
        (Real.exp (-tailRate ωr θ * (u - ban A ωr θ)) / tailRate ωr θ) := by
  rw [totalUseIntegral,
    integral_use_to_of_ban_le hωr hθ (ban_pos hA hωr hθ).le hu]
  ring

/-- Every finite active-tail horizon uses strictly less than the infinite-horizon
stock integral. -/
theorem integral_use_to_lt_totalUseIntegral {A ωr θ u : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hu : ban A ωr θ ≤ u) :
    (∫ s in (0 : ℝ)..u, use A ωr θ s) < totalUseIntegral A ωr θ := by
  have hres := totalUseIntegral_sub_integral_use_to hA hωr hθ hu
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hAr : 0 < A + tailRate ωr θ := add_pos hA hr
  have hpos : 0 < totalUseIntegral A ωr θ -
      (∫ s in (0 : ℝ)..u, use A ωr θ s) := by
    rw [hres]
    positivity
  linarith

/-- In the original rates, the normalised infinite-horizon stock integral is
`1 + A * (1 + θ) / ωr`. -/
theorem totalUseIntegral_eq_one_add {A ωr θ : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ) :
    totalUseIntegral A ωr θ = 1 + A * (1 + θ) / ωr := by
  unfold totalUseIntegral tailRate
  have hθ1 : 1 + θ ≠ 0 := by linarith
  field_simp [hωr.ne', hθ1]
  ring

/-- Infinite-horizon stock conservation: total use equals natural growth integrated
against the infinite-horizon count plus the initial count. -/
theorem totalUseIntegral_conservation {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    totalUseIntegral A ωr θ =
      A * totalCountIntegral A ωr θ + count A ωr θ 0 := by
  rw [count_zero (ban_pos hA hωr hθ).le, totalUseIntegral, totalCountIntegral]
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  field_simp [hA.ne', hr]
  ring

end SafeAgents.TwoRates.ContinuousStock
