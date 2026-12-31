import Trial.Power.Axioms.CrossThetaFixedStock

/-!
# Cross-exponent suffix-use comparisons on the worked three-round slice

The merged prefix comparisons say that proper-prefix use decreases as the
exponent increases.  This file proves the complementary laws for the dated use
after a prefix.  At fixed stock the suffix order is exactly reversed, with
explicit rational gaps.  It also gives sharp comparison thresholds when the
stock and exponent change together.
-/

namespace SafeAgents.TwoRates.CrossThetaSuffixUse

open Finset
open SafeAgents.TwoRates.CrossThetaCumulativeUse
open SafeAgents.TwoRates.CrossThetaFixedStock

/-- The dated stock use on the suffix `[n, K)` of a round plan. -/
noncomputable def suffixUse (a : ℝ) (V : ℕ → ℝ) (n K : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico n K, roundUse a V t

/-- Suffix use scales linearly with the stock bound. -/
theorem suffixUse_scale (K n : ℕ) (a g θ R c : ℝ) :
    suffixUse a (roundOptimalPlan K a g θ (c * R)) n K =
      c * suffixUse a (roundOptimalPlan K a g θ R) n K := by
  unfold suffixUse
  simp only [roundUse_roundOptimalPlan_scale, Finset.mul_sum]

/-- For a positive stock, suffix use is exactly the stock left after the
prefix. -/
theorem suffixUse_eq_stock_sub_prefix
    {K n : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hn : 1 ≤ n) (hnK : n ≤ K) :
    suffixUse a (roundOptimalPlan K a g θ R) n K =
      R - roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  unfold suffixUse
  exact (roundStock_sub_roundPrefixUse_eq_sum_Ico
    (K := n) (L := K) ha0 ha1 hg0 hg1 hθ hR hn hnK).symm

/-! ### Exact suffix values at unit stock -/

theorem suffixUse_theta_one_third_one :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 3 =
        129 / 137 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_one_third_one, use_theta_one_third_two]

theorem suffixUse_theta_one_third_two :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 2 3 =
        16 / 137 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_one_third_two]

theorem suffixUse_theta_one_one :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 3 =
        65 / 69 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_one_one, use_theta_one_two]

theorem suffixUse_theta_one_two :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 2 3 =
        16 / 69 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_one_two]

theorem suffixUse_theta_three_one :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 1 3 =
        33 / 35 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_three_one, use_theta_three_two]

theorem suffixUse_theta_three_two :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 2 3 =
        16 / 35 := by
  norm_num [suffixUse, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use_theta_three_two]

/-! ### Exact suffix values at an arbitrary stock -/

theorem suffixUse_theta_one_third_one_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1 3 =
        (129 / 137) * R := by
  have h := suffixUse_scale 3 1 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_one_third_one]
  ring

theorem suffixUse_theta_one_third_two_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2 3 =
        (16 / 137) * R := by
  have h := suffixUse_scale 3 2 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_one_third_two]
  ring

theorem suffixUse_theta_one_one_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 =
        (65 / 69) * R := by
  have h := suffixUse_scale 3 1 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_one_one]
  ring

theorem suffixUse_theta_one_two_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 =
        (16 / 69) * R := by
  have h := suffixUse_scale 3 2 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_one_two]
  ring

theorem suffixUse_theta_three_one_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 3 =
        (33 / 35) * R := by
  have h := suffixUse_scale 3 1 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_three_one]
  ring

theorem suffixUse_theta_three_two_mul (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 3 =
        (16 / 35) * R := by
  have h := suffixUse_scale 3 2 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 R
  simp only [mul_one] at h
  rw [h, suffixUse_theta_three_two]
  ring

/-! ### Fixed-stock gaps and the reversed suffix order -/

theorem crossTheta_suffix_prefix_one_gap_one_third (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 -
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1 3 =
        (4 / 9453) * R := by
  rw [suffixUse_theta_one_one_mul, suffixUse_theta_one_third_one_mul]
  ring

theorem crossTheta_suffix_prefix_one_gap_three_one (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 3 -
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 =
        (2 / 2415) * R := by
  rw [suffixUse_theta_three_one_mul, suffixUse_theta_one_one_mul]
  ring

theorem crossTheta_suffix_prefix_two_gap_one_third (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 -
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2 3 =
        (1088 / 9453) * R := by
  rw [suffixUse_theta_one_two_mul, suffixUse_theta_one_third_two_mul]
  ring

theorem crossTheta_suffix_prefix_two_gap_three_one (R : ℝ) :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 3 -
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 =
        (544 / 2415) * R := by
  rw [suffixUse_theta_three_two_mul, suffixUse_theta_one_two_mul]
  ring

/-- At every positive fixed stock, both proper suffixes strictly increase
from exponent `1/3` to `1` to `3`, opposite to the merged prefix order. -/
theorem crossTheta_suffix_chains_of_stock_pos (R : ℝ) (hR : 0 < R) :
    (suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 ∧
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 3) ∧
    (suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 ∧
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 3) := by
  have h13 := crossTheta_suffix_prefix_one_gap_one_third R
  have h31 := crossTheta_suffix_prefix_one_gap_three_one R
  have h23 := crossTheta_suffix_prefix_two_gap_one_third R
  have h32 := crossTheta_suffix_prefix_two_gap_three_one R
  constructor <;> constructor <;> nlinarith

/-! ### Sharp thresholds when stock and exponent change together -/

/-- After the first date, exponent one with stock `R` has smaller suffix use
than exponent `1/3` with stock `S` exactly when `8905 R < 8901 S`. -/
theorem crossThetaStock_suffix_prefix_one_one_third_iff (R S : ℝ) :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) S) 1 3 ↔
      8905 * R < 8901 * S := by
  rw [suffixUse_theta_one_one_mul, suffixUse_theta_one_third_one_mul]
  constructor <;> intro h <;> nlinarith

/-- After the first two dates, exponent `1/3` with stock `S` has smaller
suffix use than exponent one with stock `R` exactly when `69 S < 137 R`. -/
theorem crossThetaStock_suffix_prefix_two_third_one_iff (R S : ℝ) :
    suffixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) S) 2 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 3 ↔
      69 * S < 137 * R := by
  rw [suffixUse_theta_one_third_two_mul, suffixUse_theta_one_two_mul]
  constructor <;> intro h <;> nlinarith

/-- The first-suffix threshold is sharp: equality holds at its rational
boundary, and the strict order reverses between the two stock witnesses
`1/2` and `2`. -/
theorem crossThetaStock_suffix_prefix_one_boundary_and_reversal :
    suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 (8901 / 8905)) 1 3 =
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 3 ∧
    (suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 (1 / 2)) 1 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 3 ∧
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 3 <
      suffixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 2) 1 3) := by
  simp only [suffixUse_theta_one_one_mul, suffixUse_theta_one_third_one_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

end SafeAgents.TwoRates.CrossThetaSuffixUse
