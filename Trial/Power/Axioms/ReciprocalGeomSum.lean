import Trial.Power.Axioms.TwoRates

/-!
# A quantitative surplus for reciprocal geometric say-sums

`TwoRates.geomSum_max_ge` gives the lower bound `K + 1` for the larger of
`geomSum r (K + 1)` and `geomSum r⁻¹ (K + 1)`.  This file sharpens it by the
nonnegative quantity `max r r⁻¹ - 1`.  The additional term comes from the
linear summand: every other summand is at least one on the side whose ratio is
at least one.
-/

namespace SafeAgents.TwoRates

/-- On the side with ratio at least one, the linear term supplies a surplus
over the merged `K + 1` bound. -/
theorem geomSum_ge_nat_add_of_one_le {r : ℝ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) + r ≤ geomSum r (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
      norm_num [geomSum, Finset.sum_range_succ]
  | succ K hK ih =>
      rw [geomSum_succ]
      have hpow : 1 ≤ r ^ (K + 1) := one_le_pow₀ hr
      push_cast at ih ⊢
      linarith

/-- Away from ratio one, the surplus is strict from the two-step horizon on. -/
theorem geomSum_gt_nat_add_of_one_lt {r : ℝ} (hr : 1 < r) {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) + r < geomSum r (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
      have hpow : 1 < r ^ 2 := one_lt_pow₀ hr (by norm_num)
      have h3 : geomSum r (2 + 1) = 1 + r + r ^ 2 := by
        norm_num [geomSum, Finset.sum_range_succ, add_assoc]
      rw [h3]
      push_cast
      nlinarith
  | succ K hK ih =>
      rw [geomSum_succ]
      have hpow : 1 < r ^ (K + 1) := one_lt_pow₀ hr (by omega)
      push_cast at ih ⊢
      linarith

/-- **Quantitative reciprocal say-sum bound.**  The larger reciprocal sum
exceeds the horizon count by at least `max r r⁻¹ - 1`, not merely by zero. -/
theorem geomSum_max_ge_nat_add_max {r : ℝ} (hr : 0 < r) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) + max r r⁻¹ ≤
      max (geomSum r (K + 1)) (geomSum r⁻¹ (K + 1)) := by
  rcases le_total 1 r with hr1 | hr1
  · have hinv : r⁻¹ ≤ r := ((inv_le_one₀ hr).2 hr1).trans hr1
    rw [max_eq_left hinv]
    exact (geomSum_ge_nat_add_of_one_le hr1 hK).trans (le_max_left _ _)
  · have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
    have hle : r ≤ r⁻¹ := hr1.trans hinv
    rw [max_eq_right hle]
    exact (geomSum_ge_nat_add_of_one_le hinv hK).trans (le_max_right _ _)

/-- The quantitative reciprocal say-sum bound is strict when `r ≠ 1` and the
horizon has at least two steps. -/
theorem geomSum_max_gt_nat_add_max_of_ne {r : ℝ} (hr : 0 < r) (hne : r ≠ 1)
    {K : ℕ} (hK : 2 ≤ K) :
    (K : ℝ) + max r r⁻¹ <
      max (geomSum r (K + 1)) (geomSum r⁻¹ (K + 1)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr).2 hlt
    have hle : r ≤ r⁻¹ := hlt.le.trans hrinv.le
    rw [max_eq_right hle]
    exact lt_of_lt_of_le (geomSum_gt_nat_add_of_one_lt hrinv hK) (le_max_right _ _)
  · have hinv : r⁻¹ ≤ r := ((inv_le_one₀ hr).2 hgt.le).trans hgt.le
    rw [max_eq_left hinv]
    exact lt_of_lt_of_le (geomSum_gt_nat_add_of_one_lt hgt hK) (le_max_left _ _)

/-- The quantitative bound in the original two-rate ratios `a / g` and `g / a`. -/
theorem geomSum_ratio_max_ge_nat_add_max {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) + max (a / g) (g / a) ≤
      max (geomSum (a / g) (K + 1)) (geomSum (g / a) (K + 1)) := by
  simpa only [inv_div] using
    (geomSum_max_ge_nat_add_max (r := a / g) (div_pos ha hg) hK)

end SafeAgents.TwoRates
