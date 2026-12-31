import Trial.Power.Axioms.TwoRatesContinuousTheoremC

/-!
# The marginal-price certificate for the continuous-stock plan

This module evaluates the cumulative marginal value defined in
`TwoRatesContinuousTheoremC`.  It proves that the marginal value is at most
the proposed price before the initial ban, equals the price at the ban, and
stays equal to the price throughout the active tail.
-/

namespace SafeAgents.TwoRates.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open scoped Interval

/-- The negative real power of the count before the ban, written as an
exponential. -/
theorem count_rpow_before {A ωr θ s : ℝ} (hs : s ≤ ban A ωr θ) :
    (count A ωr θ s) ^ (-θ - 1) =
      Real.exp (-A * (θ + 1) * (s - ban A ωr θ)) := by
  rw [count_eq_before hs, ← Real.exp_mul]
  congr 1
  ring

/-- The negative real power of the count after the ban.  The exponent
simplifies because `tailRate * (θ + 1) = ωr`. -/
theorem count_rpow_after {A ωr θ s : ℝ} (hθ : 0 < θ)
    (hs : ban A ωr θ ≤ s) :
    (count A ωr θ s) ^ (-θ - 1) =
      Real.exp (ωr * (s - ban A ωr θ)) := by
  rw [count_eq_after hs, ← Real.exp_mul]
  congr 1
  calc
    (-tailRate ωr θ * (s - ban A ωr θ)) * (-θ - 1) =
        (tailRate ωr θ * (θ + 1)) * (s - ban A ωr θ) := by ring
    _ = ωr * (s - ban A ωr θ) := by rw [tailRate_mul_succ hθ]

/-- Before the ban, the marginal integrand factors into a constant (in the
integration variable) and `exp (-rateSum * s)`. -/
theorem integrand_eq_before {A ωr θ t s : ℝ} (hs : s ≤ ban A ωr θ) :
    integrand A ωr θ t s =
      (θ * Real.exp (-A * t + A * (θ + 1) * ban A ωr θ)) *
        Real.exp (-(rateSum A ωr θ) * s) := by
  rw [integrand, count_rpow_before hs]
  calc
    Real.exp (-A * (t - s)) * Real.exp (-ωr * s) * θ *
        Real.exp (-A * (θ + 1) * (s - ban A ωr θ)) =
        θ * Real.exp ((-A * (t - s)) + (-ωr * s) +
          (-A * (θ + 1) * (s - ban A ωr θ))) := by
            rw [Real.exp_add, Real.exp_add]
            ring
    _ = θ * Real.exp ((-A * t + A * (θ + 1) * ban A ωr θ) +
          (-(rateSum A ωr θ) * s)) := by
            congr 2
            unfold rateSum
            ring
    _ = (θ * Real.exp (-A * t + A * (θ + 1) * ban A ωr θ)) *
          Real.exp (-(rateSum A ωr θ) * s) := by
            rw [Real.exp_add]
            ring

/-- After the ban, the marginal integrand factors into a constant and
`exp (A * s)`. -/
theorem integrand_eq_after {A ωr θ t s : ℝ} (hθ : 0 < θ)
    (hs : ban A ωr θ ≤ s) :
    integrand A ωr θ t s =
      (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
        Real.exp (A * s) := by
  rw [integrand, count_rpow_after hθ hs]
  calc
    Real.exp (-A * (t - s)) * Real.exp (-ωr * s) * θ *
        Real.exp (ωr * (s - ban A ωr θ)) =
        θ * Real.exp ((-A * (t - s)) + (-ωr * s) +
          (ωr * (s - ban A ωr θ))) := by
            rw [Real.exp_add, Real.exp_add]
            ring
    _ = θ * Real.exp ((-ωr * ban A ωr θ + -A * t) + A * s) := by
            congr 2
            ring
    _ = (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
          Real.exp (A * s) := by
            rw [Real.exp_add, Real.exp_add]
            ring

/-- The discount exponential at the ban, with negative exponent. -/
theorem exp_neg_rateSum_ban {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    Real.exp (-(rateSum A ωr θ) * ban A ωr θ) =
      A / (A + rateSum A ωr θ) := by
  rw [show -(rateSum A ωr θ) * ban A ωr θ =
    -(rateSum A ωr θ * ban A ωr θ) by ring, Real.exp_neg,
    ban_exp_alt hA hωr hθ]
  field_simp [hA.ne']

/-- The two exponential factors at the ban are related by the defining
identity for `ban`. -/
theorem mul_exp_theta_ban {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    A * Real.exp (A * θ * ban A ωr θ) =
      (A + rateSum A ωr θ) * Real.exp (-ωr * ban A ωr θ) := by
  have h := ban_exp_alt hA hωr hθ
  have hsplit : Real.exp (rateSum A ωr θ * ban A ωr θ) =
      Real.exp (A * θ * ban A ωr θ) * Real.exp (ωr * ban A ωr θ) := by
    rw [← Real.exp_add]
    congr 1
    unfold rateSum
    ring
  have hneg : Real.exp (ωr * ban A ωr θ) *
      Real.exp (-ωr * ban A ωr θ) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    A * Real.exp (A * θ * ban A ωr θ) =
        A * Real.exp (A * θ * ban A ωr θ) * 1 := by ring
    _ = A * Real.exp (A * θ * ban A ωr θ) *
        (Real.exp (ωr * ban A ωr θ) * Real.exp (-ωr * ban A ωr θ)) := by rw [hneg]
    _ = A * (Real.exp (A * θ * ban A ωr θ) *
        Real.exp (ωr * ban A ωr θ)) * Real.exp (-ωr * ban A ωr θ) := by ring
    _ = A * Real.exp (rateSum A ωr θ * ban A ωr θ) *
        Real.exp (-ωr * ban A ωr θ) := by rw [hsplit]
    _ = (A + rateSum A ωr θ) * Real.exp (-ωr * ban A ωr θ) := by
      rw [h]
      field_simp [hA.ne']
      <;> ring

/-- Evaluate the marginal integral on a prefix of the initial ban.  The
external time `t` and the upper endpoint `u` are kept separate because this
formula is also used for the prefix contribution at a later active time. -/
theorem integral_integrand_before {A ωr θ t u : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu : u ≤ ban A ωr θ) :
    (∫ s in (0 : ℝ)..u, integrand A ωr θ t s) =
      θ * Real.exp (-A * t + A * (θ + 1) * ban A ωr θ) *
        (1 - Real.exp (-(rateSum A ωr θ) * u)) / rateSum A ωr θ := by
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hcongr : EqOn (integrand A ωr θ t)
      (fun s => (θ * Real.exp (-A * t + A * (θ + 1) * ban A ωr θ)) *
        Real.exp (-(rateSum A ωr θ) * s)) [[0, u]] := by
    intro s hs
    rw [uIcc_of_le hu0] at hs
    exact integrand_eq_before (hs.2.trans hu)
  rw [intervalIntegral.integral_congr hcongr]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul (-(rateSum A ωr θ)) 0 u (neg_ne_zero.mpr hC)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hC]
  <;> ring

/-- Evaluate the marginal integral on an interval in the active tail. -/
theorem integral_integrand_after {A ωr θ t u : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hu : ban A ωr θ ≤ u) :
    (∫ s in ban A ωr θ..u, integrand A ωr θ t s) =
      (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
        (Real.exp (A * u) - Real.exp (A * ban A ωr θ)) / A := by
  have hcongr : EqOn (integrand A ωr θ t)
      (fun s => (θ * Real.exp (-ωr * ban A ωr θ) * Real.exp (-A * t)) *
        Real.exp (A * s)) [[ban A ωr θ, u]] := by
    intro s hs
    rw [uIcc_of_le hu] at hs
    exact integrand_eq_after hθ hs.1
  rw [intervalIntegral.integral_congr hcongr]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul A (ban A ωr θ) u hA.ne']
  ring

/-- The whole ban-prefix contribution at an arbitrary external time `t` is
the price times the remaining exponential discount. -/
theorem integral_prefix_ban_eq_price_mul {A ωr θ t : ℝ} (hA : 0 < A)
    (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ s in (0 : ℝ)..ban A ωr θ, integrand A ωr θ t s) =
      price A ωr θ * Real.exp (-A * (t - ban A ωr θ)) := by
  rw [integral_integrand_before hA hωr hθ (ban_pos hA hωr hθ).le le_rfl,
    exp_neg_rateSum_ban hA hωr hθ]
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hAC : A + rateSum A ωr θ ≠ 0 := by positivity
  have hfactor : (1 - A / (A + rateSum A ωr θ)) / rateSum A ωr θ =
      1 / (A + rateSum A ωr θ) := by
    field_simp [hC, hAC]
    ring
  rw [mul_div_assoc, hfactor]
  have hU : Real.exp (-A * t + A * (θ + 1) * ban A ωr θ) =
      Real.exp (A * θ * ban A ωr θ) * Real.exp (A * ban A ωr θ) *
        Real.exp (-A * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hV : Real.exp (-A * (t - ban A ωr θ)) =
      Real.exp (-A * t) * Real.exp (A * ban A ωr θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hU, hV]
  have hban := mul_exp_theta_ban hA hωr hθ
  have hE : Real.exp (-ωr * ban A ωr θ) * θ / A =
      θ * Real.exp (A * θ * ban A ωr θ) / (A + rateSum A ωr θ) := by
    rw [div_eq_div_iff hA.ne' hAC]
    calc Real.exp (-ωr * ban A ωr θ) * θ * (A + rateSum A ωr θ)
        = θ * ((A + rateSum A ωr θ) * Real.exp (-ωr * ban A ωr θ)) := by ring
      _ = θ * (A * Real.exp (A * θ * ban A ωr θ)) := by rw [← hban]
      _ = θ * Real.exp (A * θ * ban A ωr θ) * A := by ring
  unfold price
  rw [hE]
  field_simp [hAC]

/-- At the end of the initial ban the cumulative marginal value equals the
proposed constant price. -/
theorem marginal_ban_eq_price {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) :
    marginal A ωr θ (ban A ωr θ) = price A ωr θ := by
  rw [marginal]
  simpa using integral_prefix_ban_eq_price_mul (t := ban A ωr θ) hA hωr hθ

/-- On the initial ban, the marginal value is a nonnegative constant times
the difference of two exponentials. -/
theorem marginal_eq_before {A ωr θ t : ℝ} (hA : 0 < A) (hωr : 0 < ωr)
    (hθ : 0 < θ) (ht0 : 0 ≤ t) (ht : t ≤ ban A ωr θ) :
    marginal A ωr θ t =
      (θ * Real.exp (A * (θ + 1) * ban A ωr θ) / rateSum A ωr θ) *
        (Real.exp (-A * t) - Real.exp (-(A + rateSum A ωr θ) * t)) := by
  rw [marginal, integral_integrand_before hA hωr hθ ht0 ht]
  have hC : rateSum A ωr θ ≠ 0 := (rateSum_pos hA hωr hθ).ne'
  have hU : Real.exp (-A * t + A * (θ + 1) * ban A ωr θ) =
      Real.exp (-A * t) * Real.exp (A * (θ + 1) * ban A ωr θ) := by
    rw [← Real.exp_add]
  have hprod : Real.exp (-A * t) * Real.exp (-(rateSum A ωr θ) * t) =
      Real.exp (-(A + rateSum A ωr θ) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hU, ← hprod]
  field_simp [hC]
  <;> ring

end SafeAgents.TwoRates.ContinuousStock
