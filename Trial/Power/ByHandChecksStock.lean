import Trial.Power.Axioms.ContinuousStockQuadrature

/-!
# Continuous-stock closed forms in the paper's original rates

The continuous-stock development uses `A = ζ * ωH` and `θ = η / ζ`.
This file makes that substitution explicit for the tail rate, count, use,
integrand, and price, and specializes the evaluated marginal integrals to
those original rates.  The antiderivative and integrability arguments are
in the imported tracked modules; no additional axioms are introduced.
-/

namespace SafeAgents.ByHandChecksRemaining.ContinuousStock

open Set Filter MeasureTheory intervalIntegral
open SafeAgents.TwoRates.ContinuousStock
open scoped Interval

/-- The combined discount rate in the paper's original parameters. -/
theorem rateSum_original {ζ η ωH ωr : ℝ} (hζ : 0 < ζ) :
    rateSum (ζ * ωH) ωr (η / ζ) = ωr + η * ωH := by
  unfold rateSum
  field_simp [hζ.ne']

/-- The active-tail decay rate is `ζ * ωr / (ζ + η)`. -/
theorem tailRate_original {ζ η ωr : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    tailRate ωr (η / ζ) = ζ * ωr / (ζ + η) := by
  unfold tailRate
  have hsum : ζ + η ≠ 0 := (add_pos hζ hη).ne'
  field_simp [hζ.ne', hsum]

/-- The constant marginal price in the paper's original parameters. -/
theorem price_original {ζ η ωH ωr : ℝ} (hζ : 0 < ζ) (hωH : 0 < ωH) :
    price (ζ * ωH) ωr (η / ζ) =
      Real.exp (-ωr * ban (ζ * ωH) ωr (η / ζ)) * η / (ζ ^ 2 * ωH) := by
  unfold price
  field_simp [hζ.ne', hωH.ne']

/-- The original-rate marginal price is positive for positive rates. -/
theorem price_original_pos {ζ η ωH ωr : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH) (_hωr : 0 < ωr) :
    0 < price (ζ * ωH) ωr (η / ζ) := by
  rw [price_original hζ hωH]
  positivity

/-- Before the ban, the original-rate count grows at rate `ζ * ωH`. -/
theorem count_original_before {ζ η ωH ωr t : ℝ}
    (ht : t ≤ ban (ζ * ωH) ωr (η / ζ)) :
    count (ζ * ωH) ωr (η / ζ) t =
      Real.exp (ζ * ωH * (t - ban (ζ * ωH) ωr (η / ζ))) := by
  exact count_eq_before ht

/-- After the ban, the original-rate count decays at rate
`ζ * ωr / (ζ + η)`. -/
theorem count_original_after {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (ht : ban (ζ * ωH) ωr (η / ζ) ≤ t) :
    count (ζ * ωH) ωr (η / ζ) t =
      Real.exp (-(ζ * ωr / (ζ + η)) *
        (t - ban (ζ * ωH) ωr (η / ζ))) := by
  rw [count_eq_after ht, tailRate_original hζ hη]

/-- No stock is used strictly before the original-rate ban. -/
theorem use_original_before {ζ η ωH ωr t : ℝ}
    (ht : t < ban (ζ * ωH) ωr (η / ζ)) :
    use (ζ * ωH) ωr (η / ζ) t = 0 := by
  exact use_eq_zero_of_lt_ban ht

/-- The original-rate stock-use rate on the active tail. -/
theorem use_original_after {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (ht : ban (ζ * ωH) ωr (η / ζ) ≤ t) :
    use (ζ * ωH) ωr (η / ζ) t =
      (ζ * ωH + ζ * ωr / (ζ + η)) *
        Real.exp (-(ζ * ωr / (ζ + η)) *
          (t - ban (ζ * ωH) ωr (η / ζ))) := by
  rw [use_eq_of_ban_le ht, count_original_after hζ hη ht,
    tailRate_original hζ hη]

/-- On the active tail, `use` is the tail rate times the normalized stock
left, `(A + tailRate) * count / tailRate`.  The source definitions do not
name this remaining-stock expression separately. -/
theorem use_eq_tailRate_mul_normalizedRemaining {A ωr θ t : ℝ}
    (hωr : 0 < ωr) (hθ : 0 < θ) (ht : ban A ωr θ ≤ t) :
    use A ωr θ t = tailRate ωr θ *
      ((A + tailRate ωr θ) * count A ωr θ t / tailRate ωr θ) := by
  rw [use_eq_of_ban_le ht]
  have hr : tailRate ωr θ ≠ 0 := (tailRate_pos hωr hθ).ne'
  field_simp [hr]

/-- In original rates, the normalized stock left is the logarithmic factor
`1 + (ζ + η) * ωH / ωr` times the count. -/
theorem normalizedRemaining_original {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr) :
    (ζ * ωH + ζ * ωr / (ζ + η)) * count (ζ * ωH) ωr (η / ζ) t /
        (ζ * ωr / (ζ + η)) =
      (1 + (ζ + η) * ωH / ωr) * count (ζ * ωH) ωr (η / ζ) t := by
  have hsum : ζ + η ≠ 0 := (add_pos hζ hη).ne'
  have hb : ζ * ωr / (ζ + η) ≠ 0 := by positivity
  field_simp [hζ.ne', hωr.ne', hsum, hb] <;> ring

/-- The paper's active-tail use statement: the rate `ζ * ωr / (ζ + η)`
times the normalized stock left. -/
theorem use_original_eq_tailRate_mul_normalizedRemaining {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (ht : ban (ζ * ωH) ωr (η / ζ) ≤ t) :
    use (ζ * ωH) ωr (η / ζ) t = (ζ * ωr / (ζ + η)) *
      ((ζ * ωH + ζ * ωr / (ζ + η)) * count (ζ * ωH) ωr (η / ζ) t /
        (ζ * ωr / (ζ + η))) := by
  have h := use_eq_tailRate_mul_normalizedRemaining (A := ζ * ωH)
    (ωr := ωr) (θ := η / ζ) hωr (div_pos hη hζ) ht
  rwa [tailRate_original hζ hη] at h

/-- Equivalently, active-tail use is `ζ * ωr / (ζ + η)` times the
logarithmic stock factor times the count. -/
theorem use_original_eq_tailRate_mul_bitsFactor {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (ht : ban (ζ * ωH) ωr (η / ζ) ≤ t) :
    use (ζ * ωH) ωr (η / ζ) t = (ζ * ωr / (ζ + η)) *
      ((1 + (ζ + η) * ωH / ωr) * count (ζ * ωH) ωr (η / ζ) t) := by
  rw [use_original_eq_tailRate_mul_normalizedRemaining hζ hη hωr ht,
    normalizedRemaining_original hζ hη hωr]

/-- The factored marginal integrand before the ban, in original rates. -/
theorem integrand_original_before {ζ η ωH ωr t s : ℝ} (hζ : 0 < ζ)
    (hs : s ≤ ban (ζ * ωH) ωr (η / ζ)) :
    integrand (ζ * ωH) ωr (η / ζ) t s =
      ((η / ζ) * Real.exp (-(ζ * ωH) * t +
        (ζ * ωH) * (η / ζ + 1) * ban (ζ * ωH) ωr (η / ζ))) *
        Real.exp (-(ωr + η * ωH) * s) := by
  rw [integrand_eq_before hs, rateSum_original hζ]

/-- The factored marginal integrand after the ban, in original rates. -/
theorem integrand_original_after {ζ η ωH ωr t s : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hs : ban (ζ * ωH) ωr (η / ζ) ≤ s) :
    integrand (ζ * ωH) ωr (η / ζ) t s =
      ((η / ζ) * Real.exp (-ωr * ban (ζ * ωH) ωr (η / ζ)) *
        Real.exp (-(ζ * ωH) * t)) * Real.exp (ζ * ωH * s) := by
  exact integrand_eq_after (div_pos hη hζ) hs

/-- Exact antiderivative evaluation of the original-rate integrand on a
prefix of the initial ban. -/
theorem integral_integrand_original_before {ζ η ωH ωr t u : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH) (hωr : 0 < ωr)
    (hu0 : 0 ≤ u) (hu : u ≤ ban (ζ * ωH) ωr (η / ζ)) :
    (∫ s in (0 : ℝ)..u, integrand (ζ * ωH) ωr (η / ζ) t s) =
      (η / ζ) * Real.exp (-(ζ * ωH) * t +
        (ζ * ωH) * (η / ζ + 1) * ban (ζ * ωH) ωr (η / ζ)) *
        (1 - Real.exp (-(ωr + η * ωH) * u)) / (ωr + η * ωH) := by
  rw [integral_integrand_before (mul_pos hζ hωH) hωr (div_pos hη hζ) hu0 hu,
    rateSum_original hζ]

/-- Exact antiderivative evaluation of the original-rate integrand on an
active-tail interval. -/
theorem integral_integrand_original_after {ζ η ωH ωr t u : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hu : ban (ζ * ωH) ωr (η / ζ) ≤ u) :
    (∫ s in ban (ζ * ωH) ωr (η / ζ)..u,
      integrand (ζ * ωH) ωr (η / ζ) t s) =
      ((η / ζ) * Real.exp (-ωr * ban (ζ * ωH) ωr (η / ζ)) *
        Real.exp (-(ζ * ωH) * t)) *
        (Real.exp (ζ * ωH * u) -
          Real.exp (ζ * ωH * ban (ζ * ωH) ωr (η / ζ))) / (ζ * ωH) := by
  exact integral_integrand_after (mul_pos hζ hωH) (div_pos hη hζ) hu

/-- The discount exponential at the ban in original rates. -/
theorem exp_neg_rateSum_ban_original {ζ η ωH ωr : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH) (hωr : 0 < ωr) :
    Real.exp (-(ωr + η * ωH) * ban (ζ * ωH) ωr (η / ζ)) =
      (ζ * ωH) / (ζ * ωH + (ωr + η * ωH)) := by
  have h := exp_neg_rateSum_ban (A := ζ * ωH) (ωr := ωr) (θ := η / ζ)
    (mul_pos hζ hωH) hωr (div_pos hη hζ)
  rwa [rateSum_original hζ] at h

/-- The whole ban-prefix marginal integral is the original-rate price times
the remaining exponential discount. -/
theorem integral_prefix_ban_eq_price_mul_original {ζ η ωH ωr t : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH) (hωr : 0 < ωr) :
    (∫ s in (0 : ℝ)..ban (ζ * ωH) ωr (η / ζ),
      integrand (ζ * ωH) ωr (η / ζ) t s) =
      (Real.exp (-ωr * ban (ζ * ωH) ωr (η / ζ)) * η / (ζ ^ 2 * ωH)) *
        Real.exp (-(ζ * ωH) *
          (t - ban (ζ * ωH) ωr (η / ζ))) := by
  rw [integral_prefix_ban_eq_price_mul (mul_pos hζ hωH) hωr (div_pos hη hζ),
    price_original hζ hωH]

end SafeAgents.ByHandChecksRemaining.ContinuousStock
