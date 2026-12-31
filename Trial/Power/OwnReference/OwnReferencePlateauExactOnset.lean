import Trial.Power.OwnReference.OwnReferencePlateauAudit

/-!
# The exact onset of the rational own-reference plateau

The merged plateau audit proves constancy on `[7/8, 1]`.  Its affine loss
formula actually determines the upper regime exactly: on the unit interval it
starts at `54/67`.  This file proves that sharp threshold, strict monotonicity
below it, and constancy on the whole resulting plateau.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.PlateauExactOnsetAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.PlateauAudit

/-- At `(γh, ζ, γr, η) = (2, 1, 1/16, 1)`, the upper reference regime on the
unit interval is exactly `x ≥ 54/67`, not merely `x ≥ 7/8`. -/
theorem stockOwnRef_plateau_example_upper_iff {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    stockHoldAfter 2 1 (1 / 16) 1 ≤ stockOwnRef 2 1 (1 / 16) 1 x ↔
      (54 / 67 : ℝ) ≤ x := by
  have hL : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 x := by
    rw [stockOwnLoss_plateau_example]
    rcases hx with ⟨hx0, hx1⟩
    norm_num
    linarith
  have hT : 0 < stockHoldTailLoss 2 1 (1 / 16 : ℝ) 1 := by
    rw [stockHoldTailLoss_plateau_example]
    norm_num
  rw [stockHoldAfter_le_stockOwnRef_iff hL hT,
    stockOwnLoss_plateau_example, stockHoldTailLoss_plateau_example]
  constructor <;> intro h
  · norm_num at h ⊢
    linarith
  · norm_num at h ⊢
    linarith

/-- Below the exact onset, every point of the unit interval is strictly in the
middle reference regime. -/
theorem stockOwnRef_plateau_example_middle_on_Ico :
    ∀ x ∈ Ico (0 : ℝ) (54 / 67),
      stockUseAfter (1 / 16 : ℝ) < stockOwnRef 2 1 (1 / 16) 1 x ∧
        stockOwnRef 2 1 (1 / 16) 1 x < stockHoldAfter 2 1 (1 / 16) 1 := by
  intro x hx
  have hx1 : x ≤ (1 : ℝ) := hx.2.le.trans (by norm_num)
  have hL : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 x := by
    rw [stockOwnLoss_plateau_example]
    norm_num
    linarith [hx.1, hx1]
  have hT : 0 < stockHoldTailLoss 2 1 (1 / 16 : ℝ) 1 := by
    rw [stockHoldTailLoss_plateau_example]
    norm_num
  have hU : 0 < stockUseTailLoss (1 / 16 : ℝ) := by
    rw [stockUseTailLoss_plateau_example]
    norm_num
  constructor
  · rw [stockUseAfter_lt_stockOwnRef_iff hL hU,
      stockOwnLoss_plateau_example, stockUseTailLoss_plateau_example]
    norm_num
    linarith [hx.1]
  · rw [stockOwnRef_lt_stockHoldAfter_iff hL hT,
      stockOwnLoss_plateau_example, stockHoldTailLoss_plateau_example]
    norm_num
    linarith [hx.2]

/-- Positive strength gives strict monotonicity on the whole strict-middle
interval preceding the plateau. -/
theorem stockOwnNext_plateau_example_strictMonoOn_before_onset :
    StrictMonoOn (stockOwnNext 2 1 (1 / 16) 1 1) (Ico (0 : ℝ) (54 / 67)) := by
  refine stockOwnNext_strictMonoOn_of_middle
    (γh := (2 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 16 : ℝ)) (η := (1 : ℝ))
    (β := (1 : ℝ)) (s := Ico (0 : ℝ) (54 / 67))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro z hz
    exact ⟨hz.1, hz.2.le.trans (by norm_num)⟩
  · exact stockOwnRef_plateau_example_middle_on_Ico

/-- The update is constant on the entire sharp upper plateau `[54/67, 1]`.
This strictly enlarges the interval `[7/8, 1]` used in the merged audits. -/
theorem stockOwnNext_plateau_example_eq_on_exact_upper_Icc :
    ∀ x ∈ Icc (54 / 67 : ℝ) 1, ∀ y ∈ Icc (54 / 67 : ℝ) 1,
      stockOwnNext 2 1 (1 / 16) 1 1 x = stockOwnNext 2 1 (1 / 16) 1 1 y := by
  intro x hx y hy
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 54 / 67).trans hx.1, hx.2⟩
  have hyunit : y ∈ Icc (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 54 / 67).trans hy.1, hy.2⟩
  have hℓ : stockUseAfter (1 / 16 : ℝ) ≤ stockHoldAfter 2 1 (1 / 16) 1 :=
    (stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)).le
  exact stockOwnNext_eq_of_hold_le_ref hℓ
    ((stockOwnRef_plateau_example_upper_iff hxunit).2 hx.1)
    ((stockOwnRef_plateau_example_upper_iff hyunit).2 hy.1)

/-- A rational witness in the newly covered part of the plateau: `17/21` is
below `7/8`, yet its update already equals the update at `1`. -/
theorem stockOwnNext_plateau_example_eq_seventeen_twentyfirsts_one :
    stockOwnNext 2 1 (1 / 16) 1 1 (17 / 21) =
        stockOwnNext 2 1 (1 / 16) 1 1 1 ∧
      (17 / 21 : ℝ) < 7 / 8 := by
  constructor
  · exact stockOwnNext_plateau_example_eq_on_exact_upper_Icc
      (17 / 21) (by norm_num) 1 (by norm_num)
  · norm_num

end SafeAgents.StockChain.OwnFixedPoint.PlateauExactOnsetAudit
