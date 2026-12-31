import Trial.Power.Axioms.CrossThetaSuffixUse

/-!
# Cross-exponent comparisons on a fresh rational three-round slice

On the slice `a = 65/81`, `g = 1/16`, the exponents `1/3`, `1` and `3`
all have rational geometric and first-count ratios.  This file identifies the
three canonical plans, computes their dated, prefix and suffix use exactly,
and proves strict cross-exponent comparison laws.  Unlike the merged worked
slice, the middle dated use is not monotone along the exponent chain.
-/

namespace SafeAgents.TwoRates.CrossThetaFreshSlice

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaCumulativeUse
open SafeAgents.TwoRates.CrossThetaFixedStock
open SafeAgents.TwoRates.CrossThetaSuffixUse

/-- The gain coordinate of the fresh slice. -/
noncomputable abbrev freshA : ℝ := 65 / 81

/-- The discount coordinate of the fresh slice. -/
noncomputable abbrev freshG : ℝ := 1 / 16

/-- The canonical three-round plan on the fresh slice. -/
noncomputable def freshPlan (θ R : ℝ) : ℕ → ℝ :=
  roundOptimalPlan 3 freshA freshG θ R

/-- Dated use of the canonical plan on the fresh slice. -/
noncomputable def freshDatedUse (θ R : ℝ) (t : ℕ) : ℝ :=
  roundUse freshA (freshPlan θ R) t

/-- Prefix use of the canonical plan on the fresh slice. -/
noncomputable def freshPrefixUse (θ R : ℝ) (n : ℕ) : ℝ :=
  roundPrefixUse freshA (freshPlan θ R) n

/-- Suffix use on `[n, 3)` of the canonical plan on the fresh slice. -/
noncomputable def freshSuffixUse (θ R : ℝ) (n : ℕ) : ℝ :=
  suffixUse freshA (freshPlan θ R) n 3

private theorem fresh_base_fourth :
    (freshG / (1 - freshA)) ^ (1 / 4 : ℝ) = 3 / 4 := by
  convert (Real.pow_rpow_inv_natCast (x := (3 / 4 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num [freshA, freshG]

theorem freshC0_one_third : roundC0 freshA freshG (1 / 3) = 27 / 64 := by
  unfold roundC0
  rw [show 1 / ((1 / 3 : ℝ) + 1) = (1 / 4 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul (by norm_num [freshA, freshG] :
      (0 : ℝ) ≤ freshG / (1 - freshA)), fresh_base_fourth,
    Real.rpow_natCast]
  norm_num

theorem freshC0_one : roundC0 freshA freshG 1 = 9 / 16 := by
  unfold roundC0
  rw [show 1 / ((1 : ℝ) + 1) = (1 / 4 : ℝ) * (2 : ℕ) by norm_num,
    Real.rpow_mul (by norm_num [freshA, freshG] :
      (0 : ℝ) ≤ freshG / (1 - freshA)), fresh_base_fourth,
    Real.rpow_natCast]
  norm_num

theorem freshC0_three : roundC0 freshA freshG 3 = 3 / 4 := by
  unfold roundC0
  rw [show 1 / ((3 : ℝ) + 1) = (1 / 4 : ℝ) by norm_num, fresh_base_fourth]

theorem freshD_one_third : roundD 3 freshA freshG (1 / 3) = 35 / 32 := by
  unfold roundD
  rw [freshC0_one_third, k_theta_one_third]
  norm_num [freshA, geomSum, Finset.sum_range_succ]

theorem freshD_one : roundD 3 freshA freshG 1 = 41 / 36 := by
  unfold roundD
  rw [freshC0_one, k_theta_one]
  norm_num [freshA, geomSum, Finset.sum_range_succ]

theorem freshD_three : roundD 3 freshA freshG 3 = 11 / 9 := by
  unfold roundD
  rw [freshC0_three, k_theta_three]
  norm_num [freshA, geomSum, Finset.sum_range_succ]

theorem fresh_threshold_one_third :
    freshA + freshG * freshA ^ ((1 / 3 : ℝ) + 1) < 1 := by
  have h := Real.rpow_lt_one (x := freshA) (z := (1 / 3 : ℝ) + 1)
    (by norm_num [freshA]) (by norm_num [freshA]) (by norm_num)
  have hp := Real.rpow_pos_of_pos (x := freshA) (by norm_num [freshA])
    ((1 / 3 : ℝ) + 1)
  norm_num [freshA, freshG] at *
  nlinarith

theorem fresh_threshold_one : freshA + freshG * freshA ^ ((1 : ℝ) + 1) < 1 := by
  norm_num [freshA, freshG, Real.rpow_two]

theorem fresh_threshold_three : freshA + freshG * freshA ^ ((3 : ℝ) + 1) < 1 := by
  norm_num [freshA, freshG, Real.rpow_natCast]

theorem fresh_ban_one_third : roundOptimalBan 3 freshA freshG (1 / 3) = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt fresh_threshold_one_third

theorem fresh_ban_one : roundOptimalBan 3 freshA freshG 1 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt fresh_threshold_one

theorem fresh_ban_three : roundOptimalBan 3 freshA freshG 3 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt fresh_threshold_three

theorem fresh_plan_one_third :
    freshPlan (1 / 3) 1 = roundCandV 3 freshA freshG (1 / 3) 1 := by
  unfold freshPlan roundOptimalPlan
  rw [fresh_ban_one_third]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num [freshA])

theorem fresh_plan_one :
    freshPlan 1 1 = roundCandV 3 freshA freshG 1 1 := by
  unfold freshPlan roundOptimalPlan
  rw [fresh_ban_one]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num [freshA])

theorem fresh_plan_three :
    freshPlan 3 1 = roundCandV 3 freshA freshG 3 1 := by
  unfold freshPlan roundOptimalPlan
  rw [fresh_ban_three]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num [freshA])

theorem fresh_use_one_third_zero : freshDatedUse (1 / 3) 1 0 = 127 / 210 := by
  unfold freshDatedUse
  rw [fresh_plan_one_third]
  norm_num [roundUse, roundCandV, freshD_one_third, freshC0_one_third,
    k_theta_one_third]

theorem fresh_use_one_zero : freshDatedUse 1 1 0 = 79 / 164 := by
  unfold freshDatedUse
  rw [fresh_plan_one]
  norm_num [roundUse, roundCandV, freshD_one, freshC0_one, k_theta_one]

theorem fresh_use_three_zero : freshDatedUse 3 1 0 = 43 / 132 := by
  unfold freshDatedUse
  rw [fresh_plan_three]
  norm_num [roundUse, roundCandV, freshD_three, freshC0_three, k_theta_three]

theorem fresh_use_one_third_one : freshDatedUse (1 / 3) 1 1 = 583 / 1680 := by
  unfold freshDatedUse
  rw [fresh_plan_one_third]
  norm_num [roundUse, roundCandV, freshD_one_third, freshC0_one_third,
    k_theta_one_third]

theorem fresh_use_one_third_two : freshDatedUse (1 / 3) 1 2 = 27 / 560 := by
  unfold freshDatedUse
  rw [fresh_plan_one_third]
  norm_num [roundUse, roundCandV, freshD_one_third, freshC0_one_third,
    k_theta_one_third]

theorem fresh_use_one_one : freshDatedUse 1 1 1 = 259 / 656 := by
  unfold freshDatedUse
  rw [fresh_plan_one]
  norm_num [roundUse, roundCandV, freshD_one, freshC0_one, k_theta_one]

theorem fresh_use_one_two : freshDatedUse 1 1 2 = 81 / 656 := by
  unfold freshDatedUse
  rw [fresh_plan_one]
  norm_num [roundUse, roundCandV, freshD_one, freshC0_one, k_theta_one]

theorem fresh_use_three_one : freshDatedUse 3 1 1 = 97 / 264 := by
  unfold freshDatedUse
  rw [fresh_plan_three]
  norm_num [roundUse, roundCandV, freshD_three, freshC0_three, k_theta_three]

theorem fresh_use_three_two : freshDatedUse 3 1 2 = 27 / 88 := by
  unfold freshDatedUse
  rw [fresh_plan_three]
  norm_num [roundUse, roundCandV, freshD_three, freshC0_three, k_theta_three]

theorem freshPrefixUse_scale_unit (θ R : ℝ) (n : ℕ) :
    freshPrefixUse θ R n = R * freshPrefixUse θ 1 n := by
  simpa [freshPrefixUse, freshPlan] using
    (roundPrefixUse_roundOptimalPlan_scale 3 n freshA freshG θ 1 R)

theorem freshSuffixUse_scale_unit (θ R : ℝ) (n : ℕ) :
    freshSuffixUse θ R n = R * freshSuffixUse θ 1 n := by
  simpa [freshSuffixUse, freshPlan] using
    (suffixUse_scale 3 n freshA freshG θ 1 R)

theorem fresh_prefix_one_third_one : freshPrefixUse (1 / 3) 1 1 = 127 / 210 := by
  change (∑ t ∈ range 1, freshDatedUse (1 / 3) 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_third_zero]

theorem fresh_prefix_one_third_two : freshPrefixUse (1 / 3) 1 2 = 533 / 560 := by
  change (∑ t ∈ range 2, freshDatedUse (1 / 3) 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_third_zero,
    fresh_use_one_third_one]

theorem fresh_prefix_one_third_three : freshPrefixUse (1 / 3) 1 3 = 1 := by
  change (∑ t ∈ range 3, freshDatedUse (1 / 3) 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_third_zero,
    fresh_use_one_third_one, fresh_use_one_third_two]

theorem fresh_prefix_one_one : freshPrefixUse 1 1 1 = 79 / 164 := by
  change (∑ t ∈ range 1, freshDatedUse 1 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_zero]

theorem fresh_prefix_one_two : freshPrefixUse 1 1 2 = 575 / 656 := by
  change (∑ t ∈ range 2, freshDatedUse 1 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_zero, fresh_use_one_one]

theorem fresh_prefix_one_three : freshPrefixUse 1 1 3 = 1 := by
  change (∑ t ∈ range 3, freshDatedUse 1 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_one_zero, fresh_use_one_one,
    fresh_use_one_two]

theorem fresh_prefix_three_one : freshPrefixUse 3 1 1 = 43 / 132 := by
  change (∑ t ∈ range 1, freshDatedUse 3 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_three_zero]

theorem fresh_prefix_three_two : freshPrefixUse 3 1 2 = 61 / 88 := by
  change (∑ t ∈ range 2, freshDatedUse 3 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_three_zero, fresh_use_three_one]

theorem fresh_prefix_three_three : freshPrefixUse 3 1 3 = 1 := by
  change (∑ t ∈ range 3, freshDatedUse 3 1 t) = _
  norm_num [Finset.sum_range_succ, fresh_use_three_zero, fresh_use_three_one,
    fresh_use_three_two]

theorem fresh_suffix_one_third_one : freshSuffixUse (1 / 3) 1 1 = 83 / 210 := by
  change (∑ t ∈ Ico 1 3, freshDatedUse (1 / 3) 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    fresh_use_one_third_one, fresh_use_one_third_two]

theorem fresh_suffix_one_third_two : freshSuffixUse (1 / 3) 1 2 = 27 / 560 := by
  change (∑ t ∈ Ico 2 3, freshDatedUse (1 / 3) 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    fresh_use_one_third_two]

theorem fresh_suffix_one_one : freshSuffixUse 1 1 1 = 85 / 164 := by
  change (∑ t ∈ Ico 1 3, freshDatedUse 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    fresh_use_one_one, fresh_use_one_two]

theorem fresh_suffix_one_two : freshSuffixUse 1 1 2 = 81 / 656 := by
  change (∑ t ∈ Ico 2 3, freshDatedUse 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, fresh_use_one_two]

theorem fresh_suffix_three_one : freshSuffixUse 3 1 1 = 89 / 132 := by
  change (∑ t ∈ Ico 1 3, freshDatedUse 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    fresh_use_three_one, fresh_use_three_two]

theorem fresh_suffix_three_two : freshSuffixUse 3 1 2 = 27 / 88 := by
  change (∑ t ∈ Ico 2 3, freshDatedUse 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    fresh_use_three_two]

theorem freshPrefixUse_eq_mul_of_unit {θ c : ℝ} {n : ℕ} (R : ℝ)
    (h : freshPrefixUse θ 1 n = c) : freshPrefixUse θ R n = c * R := by
  rw [freshPrefixUse_scale_unit, h]
  ring

theorem freshSuffixUse_eq_mul_of_unit {θ c : ℝ} {n : ℕ} (R : ℝ)
    (h : freshSuffixUse θ 1 n = c) : freshSuffixUse θ R n = c * R := by
  rw [freshSuffixUse_scale_unit, h]
  ring

/-- Every proper prefix strictly decreases along the exponent chain, at every
positive fixed stock. -/
theorem fresh_crossTheta_prefix_chains (R : ℝ) (hR : 0 < R) :
    (freshPrefixUse 3 R 1 < freshPrefixUse 1 R 1 ∧
      freshPrefixUse 1 R 1 < freshPrefixUse (1 / 3) R 1) ∧
    (freshPrefixUse 3 R 2 < freshPrefixUse 1 R 2 ∧
      freshPrefixUse 1 R 2 < freshPrefixUse (1 / 3) R 2) := by
  rw [freshPrefixUse_eq_mul_of_unit R fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_third_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_three_two,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_two,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_third_two]
  constructor <;> constructor <;> nlinarith

/-- Every proper suffix strictly increases along the exponent chain, at every
positive fixed stock. -/
theorem fresh_crossTheta_suffix_chains (R : ℝ) (hR : 0 < R) :
    (freshSuffixUse (1 / 3) R 1 < freshSuffixUse 1 R 1 ∧
      freshSuffixUse 1 R 1 < freshSuffixUse 3 R 1) ∧
    (freshSuffixUse (1 / 3) R 2 < freshSuffixUse 1 R 2 ∧
      freshSuffixUse 1 R 2 < freshSuffixUse 3 R 2) := by
  rw [freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_third_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_three_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_third_two,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_two,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_three_two]
  constructor <;> constructor <;> nlinarith

/-- The four proper-prefix gaps are explicit linear functions of the stock. -/
theorem fresh_crossTheta_prefix_gaps (R : ℝ) :
    freshPrefixUse (1 / 3) R 1 - freshPrefixUse 1 R 1 = (2119 / 17220) * R ∧
    freshPrefixUse 1 R 1 - freshPrefixUse 3 R 1 = (211 / 1353) * R ∧
    freshPrefixUse (1 / 3) R 2 - freshPrefixUse 1 R 2 = (108 / 1435) * R ∧
    freshPrefixUse 1 R 2 - freshPrefixUse 3 R 2 = (1323 / 7216) * R := by
  rw [freshPrefixUse_eq_mul_of_unit R fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_third_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_three_two,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_two,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_third_two]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The four proper-suffix gaps are explicit linear functions of the stock. -/
theorem fresh_crossTheta_suffix_gaps (R : ℝ) :
    freshSuffixUse 1 R 1 - freshSuffixUse (1 / 3) R 1 = (2119 / 17220) * R ∧
    freshSuffixUse 3 R 1 - freshSuffixUse 1 R 1 = (211 / 1353) * R ∧
    freshSuffixUse 1 R 2 - freshSuffixUse (1 / 3) R 2 = (108 / 1435) * R ∧
    freshSuffixUse 3 R 2 - freshSuffixUse 1 R 2 = (1323 / 7216) * R := by
  rw [freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_third_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_three_one,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_third_two,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_two,
    freshSuffixUse_eq_mul_of_unit R fresh_suffix_three_two]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- All three canonical plans consume the whole arbitrary stock over the full
three-round horizon. -/
theorem fresh_crossTheta_prefix_full (R : ℝ) :
    freshPrefixUse (1 / 3) R 3 = R ∧
    freshPrefixUse 1 R 3 = R ∧ freshPrefixUse 3 R 3 = R := by
  rw [freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_third_three,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_three,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_three_three]
  exact ⟨by ring, by ring, by ring⟩

/-- The initial dated use decreases along the exponent chain. -/
theorem fresh_initial_datedUse_chain :
    freshDatedUse 3 1 0 < freshDatedUse 1 1 0 ∧
    freshDatedUse 1 1 0 < freshDatedUse (1 / 3) 1 0 := by
  rw [fresh_use_three_zero, fresh_use_one_zero, fresh_use_one_third_zero]
  constructor <;> norm_num

/-- The middle dated use rises from exponent `1/3` to `1` and then falls from
`1` to `3`; hence it has no monotone cross-exponent law on this fresh slice. -/
theorem fresh_middle_datedUse_rise_then_fall :
    freshDatedUse (1 / 3) 1 1 < freshDatedUse 1 1 1 ∧
    freshDatedUse 3 1 1 < freshDatedUse 1 1 1 := by
  rw [fresh_use_one_third_one, fresh_use_one_one, fresh_use_three_one]
  constructor <;> norm_num

/-- The terminal dated use strictly increases along the exponent chain. -/
theorem fresh_terminal_datedUse_chain :
    freshDatedUse (1 / 3) 1 2 < freshDatedUse 1 1 2 ∧
    freshDatedUse 1 1 2 < freshDatedUse 3 1 2 := by
  rw [fresh_use_one_third_two, fresh_use_one_two, fresh_use_three_two]
  constructor <;> norm_num

/-- At the first prefix, exponent `3` with stock `S` uses less than exponent
`1` with stock `R` exactly below the sharp rational stock threshold. -/
theorem fresh_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    freshPrefixUse 3 S 1 < freshPrefixUse 1 R 1 ↔ 1763 * S < 2607 * R := by
  rw [freshPrefixUse_eq_mul_of_unit S fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_one]
  constructor <;> intro h <;> nlinarith

/-- At the first prefix, exponent `1` with stock `R` uses less than exponent
`1/3` with stock `S` exactly below the sharp rational stock threshold. -/
theorem fresh_crossThetaStock_prefix_one_one_third_iff (R S : ℝ) :
    freshPrefixUse 1 R 1 < freshPrefixUse (1 / 3) S 1 ↔
      8295 * R < 10414 * S := by
  rw [freshPrefixUse_eq_mul_of_unit R fresh_prefix_one_one,
    freshPrefixUse_eq_mul_of_unit S fresh_prefix_one_third_one]
  constructor <;> intro h <;> nlinarith

/-- The first-suffix comparison between exponents `1` and `3` has an explicit
sharp threshold when their stocks vary independently. -/
theorem fresh_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    freshSuffixUse 1 R 1 < freshSuffixUse 3 S 1 ↔ 2805 * R < 3649 * S := by
  rw [freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_one,
    freshSuffixUse_eq_mul_of_unit S fresh_suffix_three_one]
  constructor <;> intro h <;> nlinarith

/-- The first-suffix comparison between exponents `1/3` and `1` has an explicit
sharp threshold when their stocks vary independently. -/
theorem fresh_crossThetaStock_suffix_one_third_one_iff (R S : ℝ) :
    freshSuffixUse (1 / 3) R 1 < freshSuffixUse 1 S 1 ↔
      6806 * R < 8925 * S := by
  rw [freshSuffixUse_eq_mul_of_unit R fresh_suffix_one_third_one,
    freshSuffixUse_eq_mul_of_unit S fresh_suffix_one_one]
  constructor <;> intro h <;> nlinarith

/-- The first-prefix stock threshold is sharp: equality holds on its rational
boundary, and the strict order reverses between stocks `1/2` and `2`. -/
theorem fresh_crossThetaStock_prefix_one_boundary_and_reversal :
    freshPrefixUse 3 (2607 / 1763) 1 = freshPrefixUse 1 1 1 ∧
    (freshPrefixUse 3 (1 / 2) 1 < freshPrefixUse 1 1 1 ∧
      freshPrefixUse 1 1 1 < freshPrefixUse 3 2 1) := by
  rw [freshPrefixUse_eq_mul_of_unit (2607 / 1763) fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit (1 / 2) fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit 2 fresh_prefix_three_one,
    freshPrefixUse_eq_mul_of_unit 1 fresh_prefix_one_one]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- Neither weak monotone order along `1/3 → 1 → 3` holds at the middle date. -/
theorem fresh_middle_datedUse_not_monotone :
    (¬ (freshDatedUse (1 / 3) 1 1 ≤ freshDatedUse 1 1 1 ∧
      freshDatedUse 1 1 1 ≤ freshDatedUse 3 1 1)) ∧
    (¬ (freshDatedUse 3 1 1 ≤ freshDatedUse 1 1 1 ∧
      freshDatedUse 1 1 1 ≤ freshDatedUse (1 / 3) 1 1)) := by
  rw [fresh_use_one_third_one, fresh_use_one_one, fresh_use_three_one]
  norm_num

end SafeAgents.TwoRates.CrossThetaFreshSlice
