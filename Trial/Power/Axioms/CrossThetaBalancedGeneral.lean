import Trial.Power.Axioms.CrossThetaFreshFourRoundSlice

/-!
# General-exponent comparisons on balanced three-round slices

On a balanced slice `a + g = 1`, the first interior ratio is one and the
strict no-ban regime holds for every exponent above `-1`.  For three rounds
the normalisation is `1 + g * (1 + k)`, where `k = g ^ (1 / (θ + 1))`.
Since `k` strictly increases with `θ` when `0 < g < 1`, initial (and hence
first-prefix) use strictly decreases, while suffix use strictly increases.
-/

namespace SafeAgents.TwoRates.CrossThetaBalancedGeneral

open Finset
open SafeAgents.TwoRates.CrossThetaSuffixUse

/-- On a base between zero and one, the interior ratio strictly increases
with the exponent. -/
theorem balanced_roundK_strictMono {g θ θ' : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hθθ' : θ < θ') :
    roundK g θ < roundK g θ' := by
  unfold roundK
  apply Real.rpow_lt_rpow_of_exponent_gt hg0 hg1
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Balancing `a + g = 1` makes the first interior ratio identically one. -/
theorem balanced_roundC0_eq_one {a g θ : ℝ} (hg0 : 0 < g) (hsum : a + g = 1) :
    roundC0 a g θ = 1 := by
  unfold roundC0
  rw [show 1 - a = g by linarith, div_self hg0.ne', Real.one_rpow]

/-- Every balanced slice with `0 < a < 1` and `0 < g` is in the strict
no-ban regime for every exponent above `-1`. -/
theorem balanced_threshold {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : -1 < θ) :
    a + g * a ^ (θ + 1) < 1 := by
  have hpow : a ^ (θ + 1) < 1 :=
    Real.rpow_lt_one ha0.le ha1 (by linarith)
  have hmul := mul_lt_mul_of_pos_left hpow hg0
  nlinarith

/-- The canonical initial ban vanishes on every such balanced slice. -/
theorem balanced_ban_eq_zero {K : ℕ} {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : -1 < θ) :
    roundOptimalBan K a g θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt
    (balanced_threshold ha0 ha1 hg0 hsum hθ)

/-- Consequently the canonical plan is the no-ban candidate, at every stock. -/
theorem balanced_plan_eq_roundCandV {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : -1 < θ) :
    roundOptimalPlan K a g θ R = roundCandV K a g θ R := by
  unfold roundOptimalPlan
  rw [balanced_ban_eq_zero ha0 ha1 hg0 hsum hθ]
  exact roundBanCandV_zero K a g θ R ha1

/-- The three-round normalisation on a balanced slice. -/
theorem balanced_roundD_three {a g θ : ℝ} (hg0 : 0 < g) (hsum : a + g = 1) :
    roundD 3 a g θ = 1 + g * (1 + roundK g θ) := by
  unfold roundD
  rw [show 3 - 1 = 2 by norm_num, show 1 - a = g by linarith,
    balanced_roundC0_eq_one hg0 hsum]
  norm_num [geomSum, Finset.sum_range_succ]

/-- Initial dated use on a balanced slice, on any horizon with an interior
second date. -/
theorem balanced_use_zero {K : ℕ} {a g θ R : ℝ} (hK : 1 < K)
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : -1 < θ) :
    roundUse a (roundOptimalPlan K a g θ R) 0 =
      g * R / roundD K a g θ := by
  rw [balanced_plan_eq_roundCandV ha0 ha1 hg0 hsum hθ]
  unfold roundUse
  rw [roundCandV_zero_date a g θ R (by omega),
    roundCandV_of_pos a g θ R (by omega) (by norm_num),
    balanced_roundC0_eq_one hg0 hsum]
  simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
  rw [show g = 1 - a by linarith]
  ring

/-- A one-date prefix is exactly initial dated use. -/
theorem balanced_prefixOne_eq_use_zero (a : ℝ) (V : ℕ → ℝ) :
    roundPrefixUse a V 1 = roundUse a V 0 := by
  simp [roundPrefixUse]

/-- General-exponent strict comparative statics of initial use on every
balanced three-round slice. -/
theorem balanced_use_zero_strictAnti {a g θ θ' R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundUse a (roundOptimalPlan 3 a g θ' R) 0 <
      roundUse a (roundOptimalPlan 3 a g θ R) 0 := by
  have hg1 : g < 1 := by linarith
  have hk := balanced_roundK_strictMono hg0 hg1 hθ hθθ'
  have hD : 0 < roundD 3 a g θ := roundD_pos ha0 ha1 hg0
  have hD' : 0 < roundD 3 a g θ' := roundD_pos ha0 ha1 hg0
  rw [balanced_use_zero (K := 3) (a := a) (g := g) (θ := θ') (R := R)
      (by norm_num) ha0 ha1 hg0 hsum (by linarith),
    balanced_use_zero (K := 3) (a := a) (g := g) (θ := θ) (R := R)
      (by norm_num) ha0 ha1 hg0 hsum (by linarith)]
  rw [div_lt_div_iff₀ hD' hD]
  have hDlt : roundD 3 a g θ < roundD 3 a g θ' := by
    rw [balanced_roundD_three hg0 hsum, balanced_roundD_three hg0 hsum]
    nlinarith [mul_lt_mul_of_pos_left hk hg0]
  exact mul_lt_mul_of_pos_left hDlt (mul_pos hg0 hR)

/-- The first prefix strictly decreases between arbitrary positive exponents
on every balanced three-round slice and at every positive fixed stock. -/
theorem balanced_prefixOne_strictAnti {a g θ θ' R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    roundPrefixUse a (roundOptimalPlan 3 a g θ' R) 1 <
      roundPrefixUse a (roundOptimalPlan 3 a g θ R) 1 := by
  rw [balanced_prefixOne_eq_use_zero, balanced_prefixOne_eq_use_zero]
  exact balanced_use_zero_strictAnti ha0 ha1 hg0 hsum hθ hθθ' hR

/-- The complementary suffix strictly increases between the same arbitrary
positive exponents. -/
theorem balanced_suffixOne_strictMono {a g θ θ' R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hsum : a + g = 1)
    (hθ : 0 < θ) (hθθ' : θ < θ') (hR : 0 < R) :
    suffixUse a (roundOptimalPlan 3 a g θ R) 1 3 <
      suffixUse a (roundOptimalPlan 3 a g θ' R) 1 3 := by
  have hg1 : g < 1 := by linarith
  have hθ' : 0 < θ' := hθ.trans hθθ'
  rw [suffixUse_eq_stock_sub_prefix ha0 ha1 hg0 hg1 hθ hR
      (by norm_num) (by norm_num),
    suffixUse_eq_stock_sub_prefix ha0 ha1 hg0 hg1 hθ' hR
      (by norm_num) (by norm_num)]
  have hp := balanced_prefixOne_strictAnti ha0 ha1 hg0 hsum hθ hθθ' hR
  linarith

end SafeAgents.TwoRates.CrossThetaBalancedGeneral
