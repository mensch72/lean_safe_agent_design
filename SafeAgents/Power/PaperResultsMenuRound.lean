import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SafeAgents.Power.PaperResultsMenu

/-!
# The optimal size of a menu: rounding the peak

Continues `SafeAgents/Power/PaperResultsMenu.lean` (plan task 3.7 (b)).  An optimal menu size is
the peak `t* = menuPeak b ζ` rounded down or up, but not always to the nearest integer (the
counterexample is in `Trial/Power/PaperResultsMenuNearest.lean`).  What holds instead:

* **Half is rounded up** (`menuSum_lt_add_one_of_half_le`): if `t* ≥ k + 1/2`, then `k + 1`
  options are strictly better than `k`, for every exponent `ζ > 1`.
* So an optimal size is never more than 1/2 below the peak
  (`MenuOptimal.peak_lt_add_half`): the nearest integer is optimal, or the integer above it is.

The proof compares `ζ ln((D + 1)/D)` with `ln((k + 1)/k)` for `D = b + k − 1` by the series
`ln((1 + x)/(1 − x)) = 2 ∑ x^(2i+1)/(2i + 1)` at `x = 1/(2D + 1)` and at `1/(2k + 1)`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the quotient `(t + 1)/t` as a value of `(1 + x)/(1 − x)`, in logarithms.

* `t`: a positive real number (implicit)
* `ht`: `0 < t`

The result is `ln(1 + x) − ln(1 − x) = ln((t + 1)/t)` for `x = 1/(2t + 1)`. -/
theorem log_sub_log_half {t : ℝ} (ht : 0 < t) :
    Real.log (1 + 1 / (2 * t + 1)) - Real.log (1 - 1 / (2 * t + 1)) = Real.log ((t + 1) / t) := by
  have h1 : (2 * t + 1 : ℝ) ≠ 0 := by positivity
  have h2 : 1 + 1 / (2 * t + 1) = 2 * (t + 1) / (2 * t + 1) := by
    field_simp
    ring
  have h3 : 1 - 1 / (2 * t + 1) = 2 * t / (2 * t + 1) := by
    field_simp
    ring
  rw [← Real.log_div (by rw [h2]; positivity) (by rw [h3]; positivity), h2, h3]
  congr 1
  field_simp

/-- **The comparison of logarithms behind the rounding**: if the centre `D + 1/2` is at least `ζ`
times the centre `t + 1/2`, then `ζ ln((D + 1)/D) < ln((t + 1)/t)`.  Term by term in the series of
`log_sub_log_half`: with `x = 1/(2D + 1) ≤ y/ζ` and `y = 1/(2t + 1)`, each term of the left side
is at most that of the right side, and the term of the third power is smaller.

* `ζ`, `D`, `t`: the exponent and the two real numbers (implicit)
* `hζ`: `1 < ζ`
* `hD`, `ht`: `D` and `t` are positive
* `h`: `ζ (2t + 1) ≤ 2D + 1`

The result is `ζ ln((D + 1)/D) < ln((t + 1)/t)`. -/
theorem mul_log_succ_div_lt {ζ D t : ℝ} (hζ : 1 < ζ) (hD : 0 < D) (ht : 0 < t)
    (h : ζ * (2 * t + 1) ≤ 2 * D + 1) :
    ζ * Real.log ((D + 1) / D) < Real.log ((t + 1) / t) := by
  have hζ0 : 0 < ζ := by linarith
  have hx0 : 0 < 1 / (2 * D + 1) := by positivity
  have hy0 : 0 < 1 / (2 * t + 1) := by positivity
  have hx1 : 1 / (2 * D + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hy1 : 1 / (2 * t + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hxy : ζ * (1 / (2 * D + 1)) ≤ 1 / (2 * t + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h
  have hx := (Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hx0])).mul_left ζ
  have hy := Real.hasSum_log_sub_log_of_abs_lt_one
    (x := 1 / (2 * t + 1)) (by rwa [abs_of_pos hy0])
  rw [log_sub_log_half hD] at hx
  rw [log_sub_log_half ht] at hy
  set x := 1 / (2 * D + 1) with hxdef
  set y := 1 / (2 * t + 1) with hydef
  -- each power on the left is at most that on the right
  have hpow : ∀ i : ℕ, ζ * x ^ (2 * i + 1) ≤ y ^ (2 * i + 1) := by
    intro i
    calc ζ * x ^ (2 * i + 1) ≤ ζ ^ (2 * i + 1) * x ^ (2 * i + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hζ.le (by omega)) (by positivity)
      _ = (ζ * x) ^ (2 * i + 1) := (mul_pow _ _ _).symm
      _ ≤ y ^ (2 * i + 1) := pow_le_pow_left₀ (by positivity) hxy _
  have hpow1 : ζ * x ^ (2 * 1 + 1) < y ^ (2 * 1 + 1) := by
    calc ζ * x ^ (2 * 1 + 1) < ζ ^ (2 * 1 + 1) * x ^ (2 * 1 + 1) :=
          mul_lt_mul_of_pos_right (lt_self_pow₀ hζ (by norm_num)) (by positivity)
      _ = (ζ * x) ^ (2 * 1 + 1) := (mul_pow _ _ _).symm
      _ ≤ y ^ (2 * 1 + 1) := pow_le_pow_left₀ (by positivity) hxy _
  refine hasSum_lt (i := 1) (fun i => ?_) ?_ hx hy
  · have h2 : (0 : ℝ) ≤ 2 * (1 / (2 * (i : ℝ) + 1)) := by positivity
    calc ζ * (2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1)) =
          2 * (1 / (2 * (i : ℝ) + 1)) * (ζ * x ^ (2 * i + 1)) := by ring
      _ ≤ 2 * (1 / (2 * (i : ℝ) + 1)) * y ^ (2 * i + 1) := mul_le_mul_of_nonneg_left (hpow i) h2
  · have h2 : (0 : ℝ) < 2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) := by positivity
    calc ζ * (2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * x ^ (2 * 1 + 1)) =
          2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * (ζ * x ^ (2 * 1 + 1)) := by ring
      _ < 2 * (1 / (2 * ((1 : ℕ) : ℝ) + 1)) * y ^ (2 * 1 + 1) := mul_lt_mul_of_pos_left hpow1 h2

/-- **Half is rounded up**: if the peak is at least `t + 1/2`, then `t + 1` options are strictly
better than `t`, whatever the exponent `ζ > 1`.

* `b`, `γ`, `ζ`, `t`: the weight, the discount factor, the exponent and the size (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `ht`: `0 < t`
* `h`: `t + 1/2 ≤ menuPeak b ζ`

The result is `menuSum b γ ζ t < menuSum b γ ζ (t + 1)`. -/
theorem menuSum_lt_add_one_of_half_le {b γ ζ t : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ)
    (ht : 0 < t) (h : t + 1 / 2 ≤ menuPeak b ζ) : menuSum b γ ζ t < menuSum b γ ζ (t + 1) := by
  have h1 : (ζ - 1) * (t + 1 / 2) ≤ b - 1 := (le_menuPeak_iff hζ).1 h
  have h2 : 0 < (ζ - 1) * (t + 1 / 2) := mul_pos (sub_pos.2 hζ) (by linarith)
  have hD : 0 < b + t - 1 := by linarith
  have hD' : 0 < b + (t + 1) - 1 := by linarith
  have h3 : ζ * Real.log ((b + t - 1 + 1) / (b + t - 1)) < Real.log ((t + 1) / t) :=
    mul_log_succ_div_lt hζ hD ht (by linarith)
  rw [menuSum_lt_iff' hb hγ hD hD']
  have h4 : (b + (t + 1) - 1) / (b + t - 1) = (b + t - 1 + 1) / (b + t - 1) := by
    congr 1
    ring
  have h5 : 0 < (b + t - 1 + 1) / (b + t - 1) := by positivity
  have h6 : ((b + t - 1 + 1) / (b + t - 1)) ^ ζ < (t + 1) / t := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos h5 ζ) (by positivity), Real.log_rpow h5]
    exact h3
  rw [h4]
  calc t * ((b + t - 1 + 1) / (b + t - 1)) ^ ζ < t * ((t + 1) / t) :=
        mul_lt_mul_of_pos_left h6 ht
    _ = t + 1 := by field_simp

/-- **An optimal menu size is less than 1/2 below the peak**, if one more option was possible.
With `MenuOptimal.abs_sub_peak_lt_one` an optimal size `k` lies in `(t* − 1/2, t* + 1)`: it is a
nearest integer to `t*`, or the integer above the nearest one.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `S`, `k`: the possible sizes and the optimal size (implicit)
* `h`: `k` is optimal among `S`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hk`: `1 ≤ k`
* `hk'`: `k + 1 ∈ S`

The result is `menuPeak b ζ < k + 1/2`. -/
theorem MenuOptimal.peak_lt_add_half {b γ ζ : ℝ} {S : Set ℕ} {k : ℕ}
    (h : MenuOptimal b γ ζ S k) (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ) (hk : 1 ≤ k)
    (hk' : k + 1 ∈ S) : menuPeak b ζ < k + 1 / 2 := by
  by_contra hcon
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 := h.2 (k + 1) hk'
  push_cast at h2
  exact absurd h2 (not_le.2 (menuSum_lt_add_one_of_half_le hb hγ hζ hk1 (not_lt.1 hcon)))

end SafeAgents
