import Trial.Power.Axioms.TwoRates

/-!
# The A–C range in discount factors

Section 7 of `notes/two-rates.md` writes the range left by Axiom A and
Axiom C(β) both as an interval for `ωH / ωr` and as
`γ_h^ζ < γ_r ≤ γ_h^((ζ+η)/(2^(ζβ)-1))`.  The latter needs a positive
denominator; this file makes that hypothesis explicit and proves the two
forms equivalent, then transfers the existing nonempty-range criterion.
-/

namespace SafeAgents.TwoRates

private theorem rate_lower_iff {ζ ωH ωr : ℝ} (hζ : 0 < ζ) (hωr : 0 < ωr) :
    ωr < ζ * ωH ↔ 1 / ζ < ωH / ωr := by
  rw [div_lt_div_iff₀ hζ hωr]
  constructor <;> intro h <;> nlinarith

private theorem rate_upper_iff {ζ η ωH ωr q : ℝ} (hζ : 0 < ζ) (hη : 0 < η)
    (hωr : 0 < ωr) (hq : 0 < q) :
    -ωr ≤ ((ζ + η) / q) * -ωH ↔ ωH / ωr ≤ q / (ζ + η) := by
  have hζη : 0 < ζ + η := add_pos hζ hη
  rw [show ((ζ + η) / q) * -ωH = -((ζ + η) * ωH) / q by ring,
    le_div_iff₀ hq, div_le_div_iff₀ hωr hζη]
  constructor <;> intro h <;> nlinarith

/-- The discount-factor and ratio forms of the upper Axiom-C inequality.
The positive denominator is essential: for a negative denominator the
inequality reverses when logarithms are cleared. -/
theorem gamma_upper_range_iff_ratio_upper {ζ η β ωH ωr : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (hq : 0 < (2 : ℝ) ^ (ζ * β) - 1) :
    gammaR ωr ≤ gammaH ωH ^ ((ζ + η) / ((2 : ℝ) ^ (ζ * β) - 1)) ↔
      ωH / ωr ≤ ((2 : ℝ) ^ (ζ * β) - 1) / (ζ + η) := by
  rw [gammaR, gammaH,
    Real.le_rpow_iff_log_le (Real.exp_pos _) (Real.exp_pos _)]
  simp only [Real.log_exp]
  exact rate_upper_iff hζ hη hωr hq

/-- **Section 7's two forms of the A–C range agree.**  Here
`q = 2^(ζβ) - 1 > 0`, so the upper discount inequality is equivalent to
`ωH / ωr ≤ q / (ζ + η)`; the lower one is Axiom A. -/
theorem gamma_range_iff_ratio_range {ζ η β ωH ωr : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr)
    (hq : 0 < (2 : ℝ) ^ (ζ * β) - 1) :
    (gammaH ωH ^ ζ < gammaR ωr ∧
      gammaR ωr ≤ gammaH ωH ^ ((ζ + η) / ((2 : ℝ) ^ (ζ * β) - 1))) ↔
    (1 / ζ < ωH / ωr ∧
      ωH / ωr ≤ ((2 : ℝ) ^ (ζ * β) - 1) / (ζ + η)) := by
  rw [gammaH_rpow_lt_gammaR_iff, rate_lower_iff hζ hωr,
    gamma_upper_range_iff_ratio_upper hζ hη hωr hq]

/-- Positive strength gives the positive denominator used in the discount
form of the range. -/
theorem zero_lt_two_rpow_zeta_mul_beta_sub_one {ζ β : ℝ}
    (hζ : 0 < ζ) (hβ : 0 < β) : 0 < (2 : ℝ) ^ (ζ * β) - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ (ζ * β) :=
    (Real.one_lt_rpow_iff_of_pos (by norm_num : (0 : ℝ) < 2)).2
      (Or.inl ⟨by norm_num, mul_pos hζ hβ⟩)
  linarith

/-- For positive `β`, the note's discount-factor range is exactly its
ratio interval. -/
theorem gamma_range_iff_ratio_range_of_pos {ζ η β ωH ωr : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωr : 0 < ωr) (hβ : 0 < β) :
    (gammaH ωH ^ ζ < gammaR ωr ∧
      gammaR ωr ≤ gammaH ωH ^ ((ζ + η) / ((2 : ℝ) ^ (ζ * β) - 1))) ↔
    (1 / ζ < ωH / ωr ∧
      ωH / ωr ≤ ((2 : ℝ) ^ (ζ * β) - 1) / (ζ + η)) :=
  gamma_range_iff_ratio_range hζ hη hωr
    (zero_lt_two_rpow_zeta_mul_beta_sub_one hζ hβ)

/-- **The discount-factor range is nonempty exactly above the Section 7
threshold**, in the positive-strength regime. -/
theorem gamma_range_nonempty_iff {ζ η β : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hβ : 0 < β) :
    (∃ ωH ωr : ℝ, 0 ≤ ωH ∧ 0 < ωr ∧
      gammaH ωH ^ ζ < gammaR ωr ∧
      gammaR ωr ≤ gammaH ωH ^ ((ζ + η) / ((2 : ℝ) ^ (ζ * β) - 1))) ↔
    (1 / ζ) * Real.logb 2 (2 + η / ζ) < β := by
  rw [← range_nonempty_iff hζ hη]
  constructor
  · rintro ⟨ωH, ωr, hωH, hωr, hA, hC⟩
    obtain ⟨hlo, hhi⟩ := (gamma_range_iff_ratio_range_of_pos
      hζ hη hωr hβ).1 ⟨hA, hC⟩
    exact ⟨ωH / ωr, hlo, hhi⟩
  · rintro ⟨x, hlo, hhi⟩
    have hx : 0 ≤ x := (by positivity : 0 ≤ 1 / ζ).trans hlo.le
    have h := (gamma_range_iff_ratio_range_of_pos
      (ωH := x) (ωr := 1) hζ hη (by norm_num) hβ).2
      ⟨by simpa using hlo, by simpa using hhi⟩
    exact ⟨x, 1, hx, by norm_num, h.1, h.2⟩

end SafeAgents.TwoRates
