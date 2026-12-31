import Trial.Power.Axioms.TwoRates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Independent bits under delay and growth

This file makes the independent-bit calculations in Section 4 of
`notes/two-rates.md` explicit. A count of `b` independent bits is `2 ^ b`.
After `K` stays of length `d`, the person's discount multiplies it by
`exp (-(ζ * ωH * d * K))`. Taking `logb 2` shows that every stay costs the
same number of bits, independently of `b`. The last theorem compares the
growth of `b` independent bits with that discount.
-/

namespace SafeAgents.TwoRates

/-- The present count of `b` independent bits after `K` stays of length `d`. -/
noncomputable def independentBitCount (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) : ℝ :=
  Real.exp (-(ζ * ωH * d * (K : ℝ))) * (2 : ℝ) ^ b

/-- The present number of independent bits, obtained by taking `logb 2` of
`independentBitCount`. -/
noncomputable def independentBits (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) : ℝ :=
  Real.logb 2 (independentBitCount ζ ωH d K b)

theorem independentBitCount_pos (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) :
    0 < independentBitCount ζ ωH d K b := by
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)

/-- **Delay costs a fixed number of bits per stay.** The present bit count is
the initial number minus `K` times `ζ * ωH * d / log 2`; in particular, the
cost does not depend on the initial number `b`. -/
theorem independentBits_eq (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) :
    independentBits ζ ωH d K b = b - (K : ℝ) * (ζ * ωH * d / Real.log 2) := by
  have hln : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hexp : Real.logb 2 (Real.exp (-(ζ * ωH * d * (K : ℝ)))) =
      -(ζ * ωH * d * (K : ℝ)) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [independentBits, independentBitCount,
    Real.logb_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow (by norm_num) (by norm_num), hexp]
  field_simp [hln]
  ring

@[simp] theorem independentBits_zero (ζ ωH d : ℝ) (b : ℝ) :
    independentBits ζ ωH d 0 b = b := by
  simp [independentBits_eq]

/-- If the initial number of bits grows by `r` bits per stay, the present
number is the initial number plus `K * (r - delayCost)`. -/
theorem independentBits_add_growth (ζ ωH d r : ℝ) (K : ℕ) (b : ℝ) :
    independentBits ζ ωH d K (b + (K : ℝ) * r) =
      b + (K : ℝ) * (r - ζ * ωH * d / Real.log 2) := by
  rw [independentBits_eq]
  ring

theorem independentBits_growth_sub_initial (ζ ωH d r : ℝ) (K : ℕ) (b : ℝ) :
    independentBits ζ ωH d K (b + (K : ℝ) * r) - b =
      (K : ℝ) * (r - ζ * ωH * d / Real.log 2) := by
  rw [independentBits_add_growth]
  ring

/-- Over a positive number of stays, growth raises the present number of bits
exactly when its per-stay rate exceeds the fixed delay cost. -/
theorem independentBits_growth_gt_initial_iff {ζ ωH d r : ℝ} {K : ℕ}
    (hK : 0 < K) (b : ℝ) :
    b < independentBits ζ ωH d K (b + (K : ℝ) * r) ↔
      ζ * ωH * d / Real.log 2 < r := by
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [← sub_pos, independentBits_growth_sub_initial,
    mul_pos_iff_of_pos_left hKreal, sub_pos]

/-- The discounted independent-bit count is one exactly at the accumulated
delay cost. -/
theorem independentBitCount_eq_one_iff (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) :
    independentBitCount ζ ωH d K b = 1 ↔
      b = (K : ℝ) * (ζ * ωH * d / Real.log 2) := by
  have hln : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [independentBitCount, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, Real.exp_eq_one_iff,
    show (K : ℝ) * (ζ * ωH * d / Real.log 2) =
      ((K : ℝ) * (ζ * ωH * d)) / Real.log 2 by ring,
    eq_div_iff hln]
  constructor <;> intro h <;> nlinarith

/-- The discounted independent-bit count is below one exactly below the
accumulated delay cost. -/
theorem independentBitCount_lt_one_iff (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) :
    independentBitCount ζ ωH d K b < 1 ↔
      b < (K : ℝ) * (ζ * ωH * d / Real.log 2) := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [independentBitCount, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, Real.exp_lt_one_iff,
    show (K : ℝ) * (ζ * ωH * d / Real.log 2) =
      ((K : ℝ) * (ζ * ωH * d)) / Real.log 2 by ring,
    lt_div_iff₀ hln]
  constructor <;> intro h <;> nlinarith

/-- The discounted independent-bit count is above one exactly above the
accumulated delay cost. -/
theorem one_lt_independentBitCount_iff (ζ ωH d : ℝ) (K : ℕ) (b : ℝ) :
    1 < independentBitCount ζ ωH d K b ↔
      (K : ℝ) * (ζ * ωH * d / Real.log 2) < b := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [independentBitCount, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, Real.one_lt_exp_iff,
    show (K : ℝ) * (ζ * ωH * d / Real.log 2) =
      ((K : ℝ) * (ζ * ωH * d)) / Real.log 2 by ring,
    div_lt_iff₀ hln]
  constructor <;> intro h <;> nlinarith

/-- The one-stay case is exactly the existing `delay_cost_bits` factor. -/
theorem independentBitCount_one_delayCost (ζ ωH d : ℝ) :
    independentBitCount ζ ωH d 1 (ζ * ωH * d / Real.log 2) = 1 := by
  simpa [independentBitCount] using
    (delay_cost_bits (ζ := ζ) (ωH := ωH) (d := d)).1

/-- The ratio by which one stay changes the present value of `b` growing
independent bits: `r_x * b * log 2` is their option-growth rate and
`ζ * ωH` is the person's discount rate. -/
noncomputable def independentBitGrowthRatio (ζ ωH r_x d b : ℝ) : ℝ :=
  Real.exp (-(ζ * ωH * d)) * Real.exp (r_x * b * Real.log 2 * d)

/-- **Growth beats delay above the explicit bit threshold.** For a positive
stay and positive amount-growth rate `r_x`, waiting raises the present value
exactly when `b > ζ * ωH / (r_x * log 2)`. -/
theorem one_lt_independentBitGrowthRatio_iff {ζ ωH r_x d b : ℝ}
    (hd : 0 < d) (hr : 0 < r_x) :
    1 < independentBitGrowthRatio ζ ωH r_x d b ↔
      ζ * ωH / (r_x * Real.log 2) < b := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [independentBitGrowthRatio, ← Real.exp_add, Real.one_lt_exp_iff,
    div_lt_iff₀ (mul_pos hr hln)]
  constructor
  · intro h
    have hmul : ζ * ωH * d < (b * (r_x * Real.log 2)) * d := by
      nlinarith [h]
    exact (mul_lt_mul_iff_left₀ hd).mp hmul
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd
    nlinarith [hmul]

/-- The note's example of 1000 bits delayed for 100 years with `ζ = 2` and
`ωH = 1 / 100`: the present value is strictly between 997 and 998 bits. -/
theorem independentBits_thousand_example :
    997 < independentBits 2 (1 / 100) 100 1 1000 ∧
      independentBits 2 (1 / 100) 100 1 1000 < 998 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlower : 2 < 2 / Real.log 2 := by
    rw [lt_div_iff₀ hln]
    nlinarith [Real.log_two_lt_d9]
  have hupper : 2 / Real.log 2 < 3 := by
    rw [div_lt_iff₀ hln]
    nlinarith [Real.log_two_gt_d9]
  norm_num [independentBits_eq]
  constructor <;> linarith

/-- With unit `ζ` and amountgrowth and discount rates both `1 / 50`, the
threshold of `one_lt_independentBitGrowthRatio_iff` is between 1.4 and 1.5
bits, verifying the note's approximate 1.4-bit example. -/
theorem independentBitGrowthRatio_threshold_two_percent :
    7 / 5 < (1 : ℝ) * (1 / 50) / ((1 / 50) * Real.log 2) ∧
      (1 : ℝ) * (1 / 50) / ((1 / 50) * Real.log 2) < 3 / 2 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlower : 7 / 5 < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hln]
    nlinarith [Real.log_two_lt_d9]
  have hupper : 1 / Real.log 2 < 3 / 2 := by
    rw [div_lt_iff₀ hln]
    nlinarith [Real.log_two_gt_d9]
  have h1 : (1 : ℝ) * (1 / 50) / ((1 / 50) * Real.log 2) = 1 / Real.log 2 := by
    field_simp
  rw [h1]
  exact ⟨hlower, hupper⟩

end SafeAgents.TwoRates
