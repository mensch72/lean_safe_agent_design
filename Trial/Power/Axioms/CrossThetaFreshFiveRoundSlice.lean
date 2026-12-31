import Trial.Power.Axioms.CrossThetaSuffixUse

/-!
# Cross-exponent comparisons on a fresh five-round rational slice

On the fresh slice `a = 255/256`, `g = 1/256`, horizon `K = 5`, and
exponents `θ ∈ {1, 3, 7}`, all three canonical plans have rational
interior ratios `1/16`, `1/4`, `1/2` and `roundC0 = 1`.  This file
identifies the three canonical plans, computes their dated, prefix and
suffix uses exactly, and proves strict cross-exponent comparison laws at
every proper prefix and suffix.  The initial dated uses strictly decrease
along the exponent chain, while the last three strictly increase.
-/

namespace SafeAgents.TwoRates.CrossThetaFreshFiveRoundSlice

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.CrossThetaFixedStock
open SafeAgents.TwoRates.CrossThetaSuffixUse

/-- The gain coordinate of the fresh five-round slice. -/
noncomputable abbrev freshA5 : ℝ := 255 / 256

/-- The discount coordinate of the fresh five-round slice. -/
noncomputable abbrev freshG5 : ℝ := 1 / 256

/-- The canonical five-round plan on the fresh slice. -/
noncomputable def freshPlan5 (θ R : ℝ) : ℕ → ℝ :=
  roundOptimalPlan 5 freshA5 freshG5 θ R

/-- Dated use of the canonical plan on the fresh slice. -/
noncomputable def freshUse5 (θ R : ℝ) (t : ℕ) : ℝ :=
  roundUse freshA5 (freshPlan5 θ R) t

/-- Prefix use of the canonical plan on the fresh slice. -/
noncomputable def freshPrefix5 (θ R : ℝ) (n : ℕ) : ℝ :=
  roundPrefixUse freshA5 (freshPlan5 θ R) n

/-- Suffix use on `[n, 5)` of the canonical plan on the fresh slice. -/
noncomputable def freshSuffix5 (θ R : ℝ) (n : ℕ) : ℝ :=
  suffixUse freshA5 (freshPlan5 θ R) n 5

/-! ### Rational exponents and normalisation on the fresh slice -/

theorem k5_one : roundK (1 / 256 : ℝ) 1 = 1 / 16 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 16 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem k5_three : roundK (1 / 256 : ℝ) 3 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem k5_seven : roundK (1 / 256 : ℝ) 7 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 8)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem c0_5_one : roundC0 freshA5 freshG5 1 = 1 := by
  unfold roundC0
  norm_num [freshA5, freshG5]

theorem c0_5_three : roundC0 freshA5 freshG5 3 = 1 := by
  unfold roundC0
  norm_num [freshA5, freshG5]

theorem c0_5_seven : roundC0 freshA5 freshG5 7 = 1 := by
  unfold roundC0
  norm_num [freshA5, freshG5]

theorem D5_one : roundD 5 freshA5 freshG5 1 = 1052945 / 1048576 := by
  unfold roundD
  rw [c0_5_one, k5_one]
  norm_num [geomSum, Finset.sum_range_succ]

theorem D5_three : roundD 5 freshA5 freshG5 3 = 16469 / 16384 := by
  unfold roundD
  rw [c0_5_three, k5_three]
  norm_num [geomSum, Finset.sum_range_succ]

theorem D5_seven : roundD 5 freshA5 freshG5 7 = 2063 / 2048 := by
  unfold roundD
  rw [c0_5_seven, k5_seven]
  norm_num [geomSum, Finset.sum_range_succ]

/-! ### The no-ban regime on the fresh slice -/

theorem threshold5_one : freshA5 + freshG5 * freshA5 ^ ((1 : ℝ) + 1) < 1 := by
  norm_num [freshA5, freshG5, Real.rpow_two]

theorem threshold5_three :
    freshA5 + freshG5 * freshA5 ^ ((3 : ℝ) + 1) < 1 := by
  norm_num [freshA5, freshG5, Real.rpow_natCast]

theorem threshold5_seven :
    freshA5 + freshG5 * freshA5 ^ ((7 : ℝ) + 1) < 1 := by
  norm_num [freshA5, freshG5, Real.rpow_natCast]

theorem ban5_one : roundOptimalBan 5 freshA5 freshG5 1 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold5_one

theorem ban5_three : roundOptimalBan 5 freshA5 freshG5 3 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold5_three

theorem ban5_seven : roundOptimalBan 5 freshA5 freshG5 7 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold5_seven

theorem plan5_one :
    freshPlan5 1 1 = roundCandV 5 freshA5 freshG5 1 1 := by
  unfold freshPlan5 roundOptimalPlan
  rw [ban5_one]
  exact roundBanCandV_zero 5 _ _ _ _ (by norm_num [freshA5])

theorem plan5_three :
    freshPlan5 3 1 = roundCandV 5 freshA5 freshG5 3 1 := by
  unfold freshPlan5 roundOptimalPlan
  rw [ban5_three]
  exact roundBanCandV_zero 5 _ _ _ _ (by norm_num [freshA5])

theorem plan5_seven :
    freshPlan5 7 1 = roundCandV 5 freshA5 freshG5 7 1 := by
  unfold freshPlan5 roundOptimalPlan
  rw [ban5_seven]
  exact roundBanCandV_zero 5 _ _ _ _ (by norm_num [freshA5])

/-! ### Dated use at unit stock -/

theorem use5_one_zero : freshUse5 1 1 0 = 4096 / 1052945 := by
  unfold freshUse5
  rw [plan5_one]
  norm_num [roundUse, roundCandV, D5_one, c0_5_one, k5_one, freshA5]

theorem use5_one_one : freshUse5 1 1 1 = 983296 / 1052945 := by
  unfold freshUse5
  rw [plan5_one]
  norm_num [roundUse, roundCandV, D5_one, c0_5_one, k5_one, freshA5]

theorem use5_one_two : freshUse5 1 1 2 = 61456 / 1052945 := by
  unfold freshUse5
  rw [plan5_one]
  norm_num [roundUse, roundCandV, D5_one, c0_5_one, k5_one, freshA5]

theorem use5_one_three : freshUse5 1 1 3 = 3841 / 1052945 := by
  unfold freshUse5
  rw [plan5_one]
  norm_num [roundUse, roundCandV, D5_one, c0_5_one, k5_one, freshA5]

theorem use5_one_four : freshUse5 1 1 4 = 256 / 1052945 := by
  unfold freshUse5
  rw [plan5_one]
  norm_num [roundUse, roundCandV, D5_one, c0_5_one, k5_one, freshA5]

theorem use5_three_zero : freshUse5 3 1 0 = 64 / 16469 := by
  unfold freshUse5
  rw [plan5_three]
  norm_num [roundUse, roundCandV, D5_three, c0_5_three, k5_three, freshA5]

theorem use5_three_one : freshUse5 3 1 1 = 12304 / 16469 := by
  unfold freshUse5
  rw [plan5_three]
  norm_num [roundUse, roundCandV, D5_three, c0_5_three, k5_three, freshA5]

theorem use5_three_two : freshUse5 3 1 2 = 3076 / 16469 := by
  unfold freshUse5
  rw [plan5_three]
  norm_num [roundUse, roundCandV, D5_three, c0_5_three, k5_three, freshA5]

theorem use5_three_three : freshUse5 3 1 3 = 769 / 16469 := by
  unfold freshUse5
  rw [plan5_three]
  norm_num [roundUse, roundCandV, D5_three, c0_5_three, k5_three, freshA5]

theorem use5_three_four : freshUse5 3 1 4 = 256 / 16469 := by
  unfold freshUse5
  rw [plan5_three]
  norm_num [roundUse, roundCandV, D5_three, c0_5_three, k5_three, freshA5]

theorem use5_seven_zero : freshUse5 7 1 0 = 8 / 2063 := by
  unfold freshUse5
  rw [plan5_seven]
  norm_num [roundUse, roundCandV, D5_seven, c0_5_seven, k5_seven, freshA5]

theorem use5_seven_one : freshUse5 7 1 1 = 1028 / 2063 := by
  unfold freshUse5
  rw [plan5_seven]
  norm_num [roundUse, roundCandV, D5_seven, c0_5_seven, k5_seven, freshA5]

theorem use5_seven_two : freshUse5 7 1 2 = 514 / 2063 := by
  unfold freshUse5
  rw [plan5_seven]
  norm_num [roundUse, roundCandV, D5_seven, c0_5_seven, k5_seven, freshA5]

theorem use5_seven_three : freshUse5 7 1 3 = 257 / 2063 := by
  unfold freshUse5
  rw [plan5_seven]
  norm_num [roundUse, roundCandV, D5_seven, c0_5_seven, k5_seven, freshA5]

theorem use5_seven_four : freshUse5 7 1 4 = 256 / 2063 := by
  unfold freshUse5
  rw [plan5_seven]
  norm_num [roundUse, roundCandV, D5_seven, c0_5_seven, k5_seven, freshA5]

/-! ### Prefix and suffix use at unit stock -/

theorem pref5_one_one : freshPrefix5 1 1 1 = 4096 / 1052945 := by
  change (∑ t ∈ range 1, freshUse5 1 1 t) = _
  norm_num [Finset.sum_range_succ, use5_one_zero]

theorem pref5_one_two : freshPrefix5 1 1 2 = 987392 / 1052945 := by
  change (∑ t ∈ range 2, freshUse5 1 1 t) = _
  norm_num [Finset.sum_range_succ, use5_one_zero, use5_one_one]

theorem pref5_one_three : freshPrefix5 1 1 3 = 1048848 / 1052945 := by
  change (∑ t ∈ range 3, freshUse5 1 1 t) = _
  norm_num [Finset.sum_range_succ, use5_one_zero, use5_one_one,
    use5_one_two]

theorem pref5_one_four : freshPrefix5 1 1 4 = 1052689 / 1052945 := by
  change (∑ t ∈ range 4, freshUse5 1 1 t) = _
  norm_num [Finset.sum_range_succ, use5_one_zero, use5_one_one,
    use5_one_two, use5_one_three]

theorem pref5_one_five : freshPrefix5 1 1 5 = 1 := by
  change (∑ t ∈ range 5, freshUse5 1 1 t) = _
  norm_num [Finset.sum_range_succ, use5_one_zero, use5_one_one,
    use5_one_two, use5_one_three, use5_one_four]

theorem pref5_three_one : freshPrefix5 3 1 1 = 64 / 16469 := by
  change (∑ t ∈ range 1, freshUse5 3 1 t) = _
  norm_num [Finset.sum_range_succ, use5_three_zero]

theorem pref5_three_two : freshPrefix5 3 1 2 = 12368 / 16469 := by
  change (∑ t ∈ range 2, freshUse5 3 1 t) = _
  norm_num [Finset.sum_range_succ, use5_three_zero, use5_three_one]

theorem pref5_three_three : freshPrefix5 3 1 3 = 15444 / 16469 := by
  change (∑ t ∈ range 3, freshUse5 3 1 t) = _
  norm_num [Finset.sum_range_succ, use5_three_zero, use5_three_one,
    use5_three_two]

theorem pref5_three_four : freshPrefix5 3 1 4 = 16213 / 16469 := by
  change (∑ t ∈ range 4, freshUse5 3 1 t) = _
  norm_num [Finset.sum_range_succ, use5_three_zero, use5_three_one,
    use5_three_two, use5_three_three]

theorem pref5_three_five : freshPrefix5 3 1 5 = 1 := by
  change (∑ t ∈ range 5, freshUse5 3 1 t) = _
  norm_num [Finset.sum_range_succ, use5_three_zero, use5_three_one,
    use5_three_two, use5_three_three, use5_three_four]

theorem pref5_seven_one : freshPrefix5 7 1 1 = 8 / 2063 := by
  change (∑ t ∈ range 1, freshUse5 7 1 t) = _
  norm_num [Finset.sum_range_succ, use5_seven_zero]

theorem pref5_seven_two : freshPrefix5 7 1 2 = 1036 / 2063 := by
  change (∑ t ∈ range 2, freshUse5 7 1 t) = _
  norm_num [Finset.sum_range_succ, use5_seven_zero, use5_seven_one]

theorem pref5_seven_three : freshPrefix5 7 1 3 = 1550 / 2063 := by
  change (∑ t ∈ range 3, freshUse5 7 1 t) = _
  norm_num [Finset.sum_range_succ, use5_seven_zero, use5_seven_one,
    use5_seven_two]

theorem pref5_seven_four : freshPrefix5 7 1 4 = 1807 / 2063 := by
  change (∑ t ∈ range 4, freshUse5 7 1 t) = _
  norm_num [Finset.sum_range_succ, use5_seven_zero, use5_seven_one,
    use5_seven_two, use5_seven_three]

theorem pref5_seven_five : freshPrefix5 7 1 5 = 1 := by
  change (∑ t ∈ range 5, freshUse5 7 1 t) = _
  norm_num [Finset.sum_range_succ, use5_seven_zero, use5_seven_one,
    use5_seven_two, use5_seven_three, use5_seven_four]

theorem suff5_one_one : freshSuffix5 1 1 1 = 1048849 / 1052945 := by
  change (∑ t ∈ Ico 1 5, freshUse5 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_one_one, use5_one_two, use5_one_three, use5_one_four]

theorem suff5_one_two : freshSuffix5 1 1 2 = 65553 / 1052945 := by
  change (∑ t ∈ Ico 2 5, freshUse5 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_one_two, use5_one_three, use5_one_four]

theorem suff5_one_three : freshSuffix5 1 1 3 = 4097 / 1052945 := by
  change (∑ t ∈ Ico 3 5, freshUse5 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_one_three, use5_one_four]

theorem suff5_one_four : freshSuffix5 1 1 4 = 256 / 1052945 := by
  change (∑ t ∈ Ico 4 5, freshUse5 1 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_one_four]

theorem suff5_three_one : freshSuffix5 3 1 1 = 16405 / 16469 := by
  change (∑ t ∈ Ico 1 5, freshUse5 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_three_one, use5_three_two, use5_three_three, use5_three_four]

theorem suff5_three_two : freshSuffix5 3 1 2 = 4101 / 16469 := by
  change (∑ t ∈ Ico 2 5, freshUse5 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_three_two, use5_three_three, use5_three_four]

theorem suff5_three_three : freshSuffix5 3 1 3 = 1025 / 16469 := by
  change (∑ t ∈ Ico 3 5, freshUse5 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_three_three, use5_three_four]

theorem suff5_three_four : freshSuffix5 3 1 4 = 256 / 16469 := by
  change (∑ t ∈ Ico 4 5, freshUse5 3 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_three_four]

theorem suff5_seven_one : freshSuffix5 7 1 1 = 2055 / 2063 := by
  change (∑ t ∈ Ico 1 5, freshUse5 7 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_seven_one, use5_seven_two, use5_seven_three, use5_seven_four]

theorem suff5_seven_two : freshSuffix5 7 1 2 = 1027 / 2063 := by
  change (∑ t ∈ Ico 2 5, freshUse5 7 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_seven_two, use5_seven_three, use5_seven_four]

theorem suff5_seven_three : freshSuffix5 7 1 3 = 513 / 2063 := by
  change (∑ t ∈ Ico 3 5, freshUse5 7 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_seven_three, use5_seven_four]

theorem suff5_seven_four : freshSuffix5 7 1 4 = 256 / 2063 := by
  change (∑ t ∈ Ico 4 5, freshUse5 7 1 t) = _
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    use5_seven_four]

/-! ### Scaling in the stock bound -/

theorem freshUse5_scale_unit (θ R : ℝ) (t : ℕ) :
    freshUse5 θ R t = R * freshUse5 θ 1 t := by
  simpa [freshUse5, freshPlan5] using
    (roundUse_roundOptimalPlan_scale 5 t freshA5 freshG5 θ 1 R)

theorem freshPrefix5_scale_unit (θ R : ℝ) (n : ℕ) :
    freshPrefix5 θ R n = R * freshPrefix5 θ 1 n := by
  simpa [freshPrefix5, freshPlan5] using
    (roundPrefixUse_roundOptimalPlan_scale 5 n freshA5 freshG5 θ 1 R)

theorem freshSuffix5_scale_unit (θ R : ℝ) (n : ℕ) :
    freshSuffix5 θ R n = R * freshSuffix5 θ 1 n := by
  simpa [freshSuffix5, freshPlan5] using
    (suffixUse_scale 5 n freshA5 freshG5 θ 1 R)

theorem freshUse5_eq_mul_of_unit {θ c : ℝ} {t : ℕ} (R : ℝ)
    (h : freshUse5 θ 1 t = c) : freshUse5 θ R t = c * R := by
  rw [freshUse5_scale_unit, h]
  ring

theorem freshPrefix5_eq_mul_of_unit {θ c : ℝ} {n : ℕ} (R : ℝ)
    (h : freshPrefix5 θ 1 n = c) : freshPrefix5 θ R n = c * R := by
  rw [freshPrefix5_scale_unit, h]
  ring

theorem freshSuffix5_eq_mul_of_unit {θ c : ℝ} {n : ℕ} (R : ℝ)
    (h : freshSuffix5 θ 1 n = c) : freshSuffix5 θ R n = c * R := by
  rw [freshSuffix5_scale_unit, h]
  ring

/-! ### Strict cross-exponent chains at every proper prefix and suffix -/

/-- Every proper prefix strictly decreases along `1 → 3 → 7` at every
positive fixed stock. -/
theorem fresh5_crossTheta_prefix_chains (R : ℝ) (hR : 0 < R) :
    (freshPrefix5 7 R 1 < freshPrefix5 3 R 1 ∧
      freshPrefix5 3 R 1 < freshPrefix5 1 R 1) ∧
    (freshPrefix5 7 R 2 < freshPrefix5 3 R 2 ∧
      freshPrefix5 3 R 2 < freshPrefix5 1 R 2) ∧
    (freshPrefix5 7 R 3 < freshPrefix5 3 R 3 ∧
      freshPrefix5 3 R 3 < freshPrefix5 1 R 3) ∧
    (freshPrefix5 7 R 4 < freshPrefix5 3 R 4 ∧
      freshPrefix5 3 R 4 < freshPrefix5 1 R 4) := by
  rw [freshPrefix5_eq_mul_of_unit R pref5_seven_one,
    freshPrefix5_eq_mul_of_unit R pref5_three_one,
    freshPrefix5_eq_mul_of_unit R pref5_one_one,
    freshPrefix5_eq_mul_of_unit R pref5_seven_two,
    freshPrefix5_eq_mul_of_unit R pref5_three_two,
    freshPrefix5_eq_mul_of_unit R pref5_one_two,
    freshPrefix5_eq_mul_of_unit R pref5_seven_three,
    freshPrefix5_eq_mul_of_unit R pref5_three_three,
    freshPrefix5_eq_mul_of_unit R pref5_one_three,
    freshPrefix5_eq_mul_of_unit R pref5_seven_four,
    freshPrefix5_eq_mul_of_unit R pref5_three_four,
    freshPrefix5_eq_mul_of_unit R pref5_one_four]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Every proper suffix strictly increases along `1 → 3 → 7` at every
positive fixed stock. -/
theorem fresh5_crossTheta_suffix_chains (R : ℝ) (hR : 0 < R) :
    (freshSuffix5 1 R 1 < freshSuffix5 3 R 1 ∧
      freshSuffix5 3 R 1 < freshSuffix5 7 R 1) ∧
    (freshSuffix5 1 R 2 < freshSuffix5 3 R 2 ∧
      freshSuffix5 3 R 2 < freshSuffix5 7 R 2) ∧
    (freshSuffix5 1 R 3 < freshSuffix5 3 R 3 ∧
      freshSuffix5 3 R 3 < freshSuffix5 7 R 3) ∧
    (freshSuffix5 1 R 4 < freshSuffix5 3 R 4 ∧
      freshSuffix5 3 R 4 < freshSuffix5 7 R 4) := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_one_one,
    freshSuffix5_eq_mul_of_unit R suff5_three_one,
    freshSuffix5_eq_mul_of_unit R suff5_seven_one,
    freshSuffix5_eq_mul_of_unit R suff5_one_two,
    freshSuffix5_eq_mul_of_unit R suff5_three_two,
    freshSuffix5_eq_mul_of_unit R suff5_seven_two,
    freshSuffix5_eq_mul_of_unit R suff5_one_three,
    freshSuffix5_eq_mul_of_unit R suff5_three_three,
    freshSuffix5_eq_mul_of_unit R suff5_seven_three,
    freshSuffix5_eq_mul_of_unit R suff5_one_four,
    freshSuffix5_eq_mul_of_unit R suff5_three_four,
    freshSuffix5_eq_mul_of_unit R suff5_seven_four]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- All three canonical plans use the whole arbitrary stock over the full
five-round horizon. -/
theorem fresh5_prefix_full (R : ℝ) :
    freshPrefix5 1 R 5 = R ∧ freshPrefix5 3 R 5 = R ∧
      freshPrefix5 7 R 5 = R := by
  rw [freshPrefix5_eq_mul_of_unit R pref5_one_five,
    freshPrefix5_eq_mul_of_unit R pref5_three_five,
    freshPrefix5_eq_mul_of_unit R pref5_seven_five]
  exact ⟨by ring, by ring, by ring⟩

/-! ### Dated-use shape along the exponent chain -/

/-- The initial dated use strictly decreases along `1 → 3 → 7`. -/
theorem fresh5_initial_datedUse_chain :
    freshUse5 7 1 0 < freshUse5 3 1 0 ∧
      freshUse5 3 1 0 < freshUse5 1 1 0 := by
  rw [use5_seven_zero, use5_three_zero, use5_one_zero]
  constructor <;> norm_num

/-- The second dated use also strictly decreases along `1 → 3 → 7`. -/
theorem fresh5_second_datedUse_chain :
    freshUse5 7 1 1 < freshUse5 3 1 1 ∧
      freshUse5 3 1 1 < freshUse5 1 1 1 := by
  rw [use5_seven_one, use5_three_one, use5_one_one]
  constructor <;> norm_num

/-- From the third date on, dated use strictly increases along `1 → 3 → 7`. -/
theorem fresh5_later_datedUse_chains :
    (freshUse5 1 1 2 < freshUse5 3 1 2 ∧
      freshUse5 3 1 2 < freshUse5 7 1 2) ∧
    (freshUse5 1 1 3 < freshUse5 3 1 3 ∧
      freshUse5 3 1 3 < freshUse5 7 1 3) ∧
    (freshUse5 1 1 4 < freshUse5 3 1 4 ∧
      freshUse5 3 1 4 < freshUse5 7 1 4) := by
  rw [use5_one_two, use5_three_two, use5_seven_two,
    use5_one_three, use5_three_three, use5_seven_three,
    use5_one_four, use5_three_four, use5_seven_four]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-! ### Explicit linear gaps for every proper prefix and suffix -/

/-- The eight proper-prefix gaps are explicit linear functions of the stock. -/
theorem fresh5_prefix_gaps (R : ℝ) :
    freshPrefix5 1 R 1 - freshPrefix5 3 R 1 = (68544 / 17340951205) * R ∧
    freshPrefix5 1 R 2 - freshPrefix5 3 R 2 = (3238535088 / 17340951205) * R ∧
    freshPrefix5 1 R 3 - freshPrefix5 3 R 3 = (1011795132 / 17340951205) * R ∧
    freshPrefix5 1 R 4 - freshPrefix5 3 R 4 = (265337856 / 17340951205) * R ∧
    freshPrefix5 3 R 1 - freshPrefix5 7 R 1 = (280 / 33975547) * R ∧
    freshPrefix5 3 R 2 - freshPrefix5 7 R 2 = (8453300 / 33975547) * R ∧
    freshPrefix5 3 R 3 - freshPrefix5 7 R 3 = (6334022 / 33975547) * R ∧
    freshPrefix5 3 R 4 - freshPrefix5 7 R 4 = (3687936 / 33975547) * R := by
  rw [freshPrefix5_eq_mul_of_unit R pref5_one_one,
    freshPrefix5_eq_mul_of_unit R pref5_three_one,
    freshPrefix5_eq_mul_of_unit R pref5_one_two,
    freshPrefix5_eq_mul_of_unit R pref5_three_two,
    freshPrefix5_eq_mul_of_unit R pref5_one_three,
    freshPrefix5_eq_mul_of_unit R pref5_three_three,
    freshPrefix5_eq_mul_of_unit R pref5_one_four,
    freshPrefix5_eq_mul_of_unit R pref5_three_four,
    freshPrefix5_eq_mul_of_unit R pref5_seven_one,
    freshPrefix5_eq_mul_of_unit R pref5_seven_two,
    freshPrefix5_eq_mul_of_unit R pref5_seven_three,
    freshPrefix5_eq_mul_of_unit R pref5_seven_four]
  refine ⟨by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring⟩

/-- The eight proper-suffix gaps are the same explicit linear functions of
the stock, reflecting complementary total consumption. -/
theorem fresh5_suffix_gaps (R : ℝ) :
    freshSuffix5 3 R 1 - freshSuffix5 1 R 1 = (68544 / 17340951205) * R ∧
    freshSuffix5 3 R 2 - freshSuffix5 1 R 2 = (3238535088 / 17340951205) * R ∧
    freshSuffix5 3 R 3 - freshSuffix5 1 R 3 = (1011795132 / 17340951205) * R ∧
    freshSuffix5 3 R 4 - freshSuffix5 1 R 4 = (265337856 / 17340951205) * R ∧
    freshSuffix5 7 R 1 - freshSuffix5 3 R 1 = (280 / 33975547) * R ∧
    freshSuffix5 7 R 2 - freshSuffix5 3 R 2 = (8453300 / 33975547) * R ∧
    freshSuffix5 7 R 3 - freshSuffix5 3 R 3 = (6334022 / 33975547) * R ∧
    freshSuffix5 7 R 4 - freshSuffix5 3 R 4 = (3687936 / 33975547) * R := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_three_one,
    freshSuffix5_eq_mul_of_unit R suff5_one_one,
    freshSuffix5_eq_mul_of_unit R suff5_three_two,
    freshSuffix5_eq_mul_of_unit R suff5_one_two,
    freshSuffix5_eq_mul_of_unit R suff5_three_three,
    freshSuffix5_eq_mul_of_unit R suff5_one_three,
    freshSuffix5_eq_mul_of_unit R suff5_three_four,
    freshSuffix5_eq_mul_of_unit R suff5_one_four,
    freshSuffix5_eq_mul_of_unit R suff5_seven_one,
    freshSuffix5_eq_mul_of_unit R suff5_seven_two,
    freshSuffix5_eq_mul_of_unit R suff5_seven_three,
    freshSuffix5_eq_mul_of_unit R suff5_seven_four]
  refine ⟨by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring⟩

/-! ### Sharp cross-theta-stock thresholds and boundary witnesses -/

theorem fresh5_crossThetaStock_prefix_one_three_one_iff (R S : ℝ) :
    freshPrefix5 3 S 1 < freshPrefix5 1 R 1 ↔
      1052945 * S < 1054016 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_three_one,
    freshPrefix5_eq_mul_of_unit R pref5_one_one]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_one_seven_three_iff (R S : ℝ) :
    freshPrefix5 7 S 1 < freshPrefix5 3 R 1 ↔
      16469 * S < 16504 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_seven_one,
    freshPrefix5_eq_mul_of_unit R pref5_three_one]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_two_three_one_iff (R S : ℝ) :
    freshPrefix5 3 S 2 < freshPrefix5 1 R 2 ↔
      813926485 * S < 1016334928 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_three_two,
    freshPrefix5_eq_mul_of_unit R pref5_one_two]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_two_seven_three_iff (R S : ℝ) :
    freshPrefix5 7 S 2 < freshPrefix5 3 R 2 ↔
      4265471 * S < 6378796 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_seven_two,
    freshPrefix5_eq_mul_of_unit R pref5_three_two]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_four_one_three_iff (R S : ℝ) :
    freshSuffix5 1 R 4 < freshSuffix5 3 S 4 ↔
      16469 * R < 1052945 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_one_four,
    freshSuffix5_eq_mul_of_unit S suff5_three_four]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_four_three_seven_iff (R S : ℝ) :
    freshSuffix5 3 R 4 < freshSuffix5 7 S 4 ↔
      2063 * R < 16469 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_three_four,
    freshSuffix5_eq_mul_of_unit S suff5_seven_four]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_two_three_seven_iff (R S : ℝ) :
    freshSuffix5 3 R 2 < freshSuffix5 7 S 2 ↔
      8460363 * R < 16913663 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_three_two,
    freshSuffix5_eq_mul_of_unit S suff5_seven_two]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_two_one_three_iff (R S : ℝ) :
    freshSuffix5 1 R 2 < freshSuffix5 3 S 2 ↔
      359864119 * R < 1439375815 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_one_two,
    freshSuffix5_eq_mul_of_unit S suff5_three_two]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_three_three_one_iff (R S : ℝ) :
    freshPrefix5 3 S 3 < freshPrefix5 1 R 3 ↔
      1355140215 * S < 1439456476 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_three_three,
    freshPrefix5_eq_mul_of_unit R pref5_one_three]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_three_seven_three_iff (R S : ℝ) :
    freshPrefix5 7 S 3 < freshPrefix5 3 R 3 ↔
      12763475 * S < 15930486 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_seven_three,
    freshPrefix5_eq_mul_of_unit R pref5_three_three]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_four_three_one_iff (R S : ℝ) :
    freshPrefix5 3 S 4 < freshPrefix5 1 R 4 ↔
      17071397285 * S < 17336735141 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_three_four,
    freshPrefix5_eq_mul_of_unit R pref5_one_four]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_prefix_four_seven_three_iff (R S : ℝ) :
    freshPrefix5 7 S 4 < freshPrefix5 3 R 4 ↔
      29759483 * S < 33447419 * R := by
  rw [freshPrefix5_eq_mul_of_unit S pref5_seven_four,
    freshPrefix5_eq_mul_of_unit R pref5_three_four]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_one_one_three_iff (R S : ℝ) :
    freshSuffix5 1 R 1 < freshSuffix5 3 S 1 ↔
      1016087893 * R < 1016091925 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_one_one,
    freshSuffix5_eq_mul_of_unit S suff5_three_one]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_one_three_seven_iff (R S : ℝ) :
    freshSuffix5 3 R 1 < freshSuffix5 7 S 1 ↔
      6768703 * R < 6768759 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_three_one,
    freshSuffix5_eq_mul_of_unit S suff5_seven_one]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_three_one_three_iff (R S : ℝ) :
    freshSuffix5 1 R 3 < freshSuffix5 3 S 3 ↔
      67473493 * R < 1079268625 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_one_three,
    freshSuffix5_eq_mul_of_unit S suff5_three_three]
  constructor <;> intro h <;> nlinarith

theorem fresh5_crossThetaStock_suffix_three_three_seven_iff (R S : ℝ) :
    freshSuffix5 3 R 3 < freshSuffix5 7 S 3 ↔
      2114575 * R < 8448597 * S := by
  rw [freshSuffix5_eq_mul_of_unit R suff5_three_three,
    freshSuffix5_eq_mul_of_unit S suff5_seven_three]
  constructor <;> intro h <;> nlinarith

/-- The first-prefix threshold is sharp: equality holds at the rational
boundary and the strict order reverses between stocks `1/2` and `2`. -/
theorem fresh5_crossThetaStock_prefix_one_boundary_and_reversal :
    freshPrefix5 3 (1054016 / 1052945) 1 = freshPrefix5 1 1 1 ∧
    (freshPrefix5 3 (1 / 2) 1 < freshPrefix5 1 1 1 ∧
      freshPrefix5 1 1 1 < freshPrefix5 3 2 1) := by
  rw [freshPrefix5_eq_mul_of_unit (1054016 / 1052945) pref5_three_one,
    freshPrefix5_eq_mul_of_unit (1 / 2) pref5_three_one,
    freshPrefix5_eq_mul_of_unit 2 pref5_three_one,
    freshPrefix5_eq_mul_of_unit 1 pref5_one_one]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- The terminal-suffix threshold is sharp: equality holds at its rational
boundary and the strict order reverses between stock fractions `1/100`
and `1`. -/
theorem fresh5_crossThetaStock_suffix_four_boundary_and_reversal :
    freshSuffix5 1 (1052945 : ℝ) 4 = freshSuffix5 3 16469 4 ∧
    (freshSuffix5 3 (1 / 100) 4 < freshSuffix5 1 1 4 ∧
      freshSuffix5 1 1 4 < freshSuffix5 3 1 4) := by
  rw [freshSuffix5_eq_mul_of_unit (1052945 : ℝ) suff5_one_four,
    freshSuffix5_eq_mul_of_unit (16469 : ℝ) suff5_three_four,
    freshSuffix5_eq_mul_of_unit (1 / 100 : ℝ) suff5_three_four,
    freshSuffix5_eq_mul_of_unit (1 : ℝ) suff5_one_four,
    freshSuffix5_eq_mul_of_unit (1 : ℝ) suff5_three_four]
  constructor
  · norm_num
  · constructor <;> norm_num

end SafeAgents.TwoRates.CrossThetaFreshFiveRoundSlice
