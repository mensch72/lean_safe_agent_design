import Trial.Power.Axioms.CrossTupleCumulativeUse
import Trial.Power.Axioms.PlanPrefixAccounting

/-!
# Fixed-stock cumulative-use comparisons across exponents

This file adds a closed form for every proper prefix of the no-ban candidate
plan, then uses it to compare canonical plans at fixed horizon and stock but
different exponents.  On the rational slice `a = 15/16`, `g = 1/16`, `K = 3`,
the fresh exponent `θ = 1/3` joins the merged exponents `1` and `3`.  Proper
prefix use decreases as the exponent increases, full-horizon use is unchanged,
and the terminal dated use moves in the opposite direction.
-/

namespace SafeAgents.TwoRates.CrossThetaFixedStock

open Finset
open SafeAgents.TwoRates.PlanPrefixAccounting
open SafeAgents.TwoRates.CrossThetaCumulativeUse

/-- The interior counts of a no-ban candidate over any prefix form a geometric
sum.  Unlike `roundCandV_sum_tail`, the candidate's full horizon `K` and the
prefix length `n` are independent. -/
theorem roundCandV_sum_Ico_prefix {K n : ℕ} (hnK : n ≤ K) (a g θ R : ℝ) :
    (∑ t ∈ Finset.Ico 1 n, roundCandV K a g θ R t) =
      roundC0 a g θ * (R / roundD K a g θ) *
        geomSum (roundK g θ) (n - 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ t ∈ Finset.range (n - 1),
      roundCandV K a g θ R (1 + t) =
        roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ t := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hlt : 1 + t < K := by omega
    rw [roundCandV_of_pos a g θ R hlt (by omega),
      show 1 + t - 1 = t by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomSum]

/-- Exact closed form for a positive-length proper prefix of the no-ban
candidate.  No sign or nonzero-denominator hypothesis is needed. -/
theorem roundPrefixUse_roundCandV_of_lt {K n : ℕ} (hn : 1 ≤ n) (hnK : n < K)
    (a g θ R : ℝ) :
    roundPrefixUse a (roundCandV K a g θ R) n =
      (R / roundD K a g θ) *
        (1 - a * roundC0 a g θ * roundK g θ ^ (n - 1) +
          (1 - a) * roundC0 a g θ * geomSum (roundK g θ) (n - 1)) := by
  rw [roundPrefixUse_eq_count_form hn a (roundCandV K a g θ R)]
  rw [roundCandV_zero_date a g θ R (by omega),
    roundCandV_of_pos a g θ R hnK (by omega),
    roundCandV_sum_Ico_prefix hnK.le a g θ R]
  ring

/-! ### A fresh rational exponent on the merged slice -/

theorem k_theta_one_third : roundK (1 / 16 : ℝ) (1 / 3) = 1 / 8 := by
  unfold roundK
  have hfourth : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2 := by
    convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
      (by norm_num) (by norm_num)) using 1; norm_num
  rw [show 1 / ((1 / 3 : ℝ) + 1) = (1 / 4 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16), hfourth,
    Real.rpow_natCast]
  norm_num

theorem c0_theta_one_third : roundC0 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) = 1 := by
  unfold roundC0
  norm_num

theorem D_theta_one_third :
    roundD 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) = 137 / 128 := by
  unfold roundD
  rw [c0_theta_one_third, k_theta_one_third]
  norm_num [geomSum, Finset.sum_range_succ]

theorem threshold_theta_one_third :
    (15 / 16 : ℝ) + (1 / 16 : ℝ) *
      (15 / 16 : ℝ) ^ ((1 / 3 : ℝ) + 1) < 1 := by
  have h := Real.rpow_lt_one (x := (15 / 16 : ℝ)) (z := (1 / 3 : ℝ) + 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hp := Real.rpow_pos_of_pos (x := (15 / 16 : ℝ)) (by norm_num)
    ((1 / 3 : ℝ) + 1)
  nlinarith

theorem ban_theta_one_third :
    roundOptimalBan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_theta_one_third

theorem plan_theta_one_third :
    roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 =
      roundCandV 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 := by
  unfold roundOptimalPlan
  rw [ban_theta_one_third]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num)

theorem prefix_theta_one_third_one :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 = 8 / 137 := by
  rw [plan_theta_one_third,
    roundPrefixUse_roundCandV_of_lt (by norm_num) (by norm_num)]
  norm_num [D_theta_one_third, c0_theta_one_third, k_theta_one_third,
    geomSum, Finset.sum_range_succ]

theorem prefix_theta_one_third_two :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 2 = 121 / 137 := by
  rw [plan_theta_one_third,
    roundPrefixUse_roundCandV_of_lt (by norm_num) (by norm_num)]
  norm_num [D_theta_one_third, c0_theta_one_third, k_theta_one_third,
    geomSum, Finset.sum_range_succ]

theorem prefix_theta_one_third_three :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 3 = 1 := by
  rw [plan_theta_one_third]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_one_third, c0_theta_one_third, k_theta_one_third]

theorem use_theta_one_third_zero :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 0 = 8 / 137 := by
  rw [plan_theta_one_third]
  norm_num [roundUse, roundCandV, D_theta_one_third,
    c0_theta_one_third, k_theta_one_third]

theorem use_theta_one_third_one :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1 = 113 / 137 := by
  rw [plan_theta_one_third]
  norm_num [roundUse, roundCandV, D_theta_one_third,
    c0_theta_one_third, k_theta_one_third]

theorem use_theta_one_third_two :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 2 = 16 / 137 := by
  rw [plan_theta_one_third]
  norm_num [roundUse, roundCandV, D_theta_one_third,
    c0_theta_one_third, k_theta_one_third]

/-! ### Dated uses at the two merged exponents -/

theorem use_theta_one_zero :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 0 = 4 / 69 := by
  rw [plan_theta_one]
  norm_num [roundUse, roundCandV, D_theta_one, c0_theta_one, k_theta_one]

theorem use_theta_one_one :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 = 49 / 69 := by
  rw [plan_theta_one]
  norm_num [roundUse, roundCandV, D_theta_one, c0_theta_one, k_theta_one]

theorem use_theta_one_two :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 2 = 16 / 69 := by
  rw [plan_theta_one]
  norm_num [roundUse, roundCandV, D_theta_one, c0_theta_one, k_theta_one]

theorem use_theta_three_zero :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 0 = 2 / 35 := by
  rw [plan_theta_three]
  norm_num [roundUse, roundCandV, D_theta_three, c0_theta_three, k_theta_three]

theorem use_theta_three_one :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 1 = 17 / 35 := by
  rw [plan_theta_three]
  norm_num [roundUse, roundCandV, D_theta_three, c0_theta_three, k_theta_three]

theorem use_theta_three_two :
    roundUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 2 = 16 / 35 := by
  rw [plan_theta_three]
  norm_num [roundUse, roundCandV, D_theta_three, c0_theta_three, k_theta_three]

/-! ### Fixed-stock prefix gaps and comparison chains -/

theorem prefix_theta_one_third_one_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1 =
        (8 / 137) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1
    (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_third_one]
  ring

theorem prefix_theta_one_third_two_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2 =
        (121 / 137) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2
    (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_third_two]
  ring

theorem prefix_theta_one_third_three_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 3 = R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 3
    (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_third_three]
  ring

theorem prefix_theta_one_three_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 3 = R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 3
    (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_three]
  ring

theorem prefix_theta_three_three_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 3 = R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 3
    (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_three_three]
  ring

/-- The first-prefix gap between the fresh and middle exponents. -/
theorem crossTheta_prefix_one_gap_third_one (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1 -
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 =
        (4 / 9453) * R := by
  rw [prefix_theta_one_third_one_mul, prefix_theta_one_one_mul]
  ring

/-- The first-prefix gap between the middle and high exponents. -/
theorem crossTheta_prefix_one_gap_one_three (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 -
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 =
        (2 / 2415) * R := by
  rw [prefix_theta_one_one_mul, prefix_theta_three_one_mul]
  ring

/-- The second-prefix gap between the fresh and middle exponents. -/
theorem crossTheta_prefix_two_gap_third_one (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2 -
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 =
        (1088 / 9453) * R := by
  rw [prefix_theta_one_third_two_mul, prefix_theta_one_two_mul]
  ring

/-- The second-prefix gap between the middle and high exponents. -/
theorem crossTheta_prefix_two_gap_one_three (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 -
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 =
        (544 / 2415) * R := by
  rw [prefix_theta_one_two_mul, prefix_theta_three_two_mul]
  ring

/-- At every positive fixed stock, both proper prefixes strictly decrease
from exponent `1/3` to `1` to `3`. -/
theorem crossTheta_prefix_chains_of_stock_pos (R : ℝ) (hR : 0 < R) :
    (roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 ∧
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 1) ∧
    (roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 ∧
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 2) := by
  have h10 := crossTheta_prefix_one_gap_one_three R
  have h31 := crossTheta_prefix_one_gap_third_one R
  have h20 := crossTheta_prefix_two_gap_one_three R
  have h32 := crossTheta_prefix_two_gap_third_one R
  constructor <;> constructor <;> nlinarith

/-- Over the whole three-round horizon all three canonical plans use exactly
the same fixed stock. -/
theorem crossTheta_prefix_full_eq (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) R) 3 = R ∧
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 3 = R ∧
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 3 = R := by
  rw [prefix_theta_one_third_three_mul, prefix_theta_one_three_mul,
    prefix_theta_three_three_mul]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The dated-use order reverses at the terminal date -/

/-- On the first two dates the dated use has the same strict order as the
cumulative prefixes; on the terminal date the order is exactly reversed. -/
theorem crossTheta_dated_use_chains :
    (roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 0 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 0 ∧
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 0 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 0) ∧
    (roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 1 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 ∧
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 1) ∧
    (roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) 2 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 2 ∧
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 2 <
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 2) := by
  norm_num [use_theta_one_third_zero, use_theta_one_third_one,
    use_theta_one_third_two, use_theta_one_zero, use_theta_one_one,
    use_theta_one_two, use_theta_three_zero, use_theta_three_one,
    use_theta_three_two]

/-- Neither datewise inequality between the fresh and middle exponents holds
throughout the horizon, despite the strict ordering of every proper prefix. -/
theorem crossTheta_dated_use_no_global_order :
    (¬ ∀ t : ℕ, t < 3 →
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) t ≤
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) t) ∧
    (¬ ∀ t : ℕ, t < 3 →
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) t ≤
      roundUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) (1 / 3) 1) t) := by
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    rw [use_theta_one_third_zero, use_theta_one_zero] at h0
    norm_num at h0
  · intro h
    have h2 := h 2 (by norm_num)
    rw [use_theta_one_two, use_theta_one_third_two] at h2
    norm_num at h2

end SafeAgents.TwoRates.CrossThetaFixedStock
