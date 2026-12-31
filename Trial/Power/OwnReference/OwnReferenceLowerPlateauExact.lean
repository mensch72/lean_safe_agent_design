import Trial.Power.OwnReference.OwnReferencePlateauAudit
import Trial.Power.OwnReference.StockOwnBoundarySelectionLimits
import Trial.Power.OwnReference.StockOwnRoot

/-!
# The exact lower plateau of the own-reference update

At `(γh, ζ, γr, η) = (1, 1, 3/2, 1)`, the merged root analysis gives a
nonconstructive reference root.  The affine loss formula identifies that root
exactly as `14/15`.  The update is constantly `1/2` on `[0, 14/15]`, is
strictly monotone on `(14/15, 1]` for positive strength, and strictly rises
from the root to `1`.  Thus global strict monotonicity fails, while the
strict-middle hypothesis gives the precise repaired law.  The explicit root
also specializes the general fixed-point separation theorem.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.LowerPlateauExactAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.PlateauAudit
open SafeAgents.StockChain.OwnFixedPoint.BoundarySelectionLimits

/-- The own loss at the lower-plateau tuple is affine with rational coefficients. -/
theorem stockOwnLoss_lowerPlateau_example (x : ℝ) :
    stockOwnLoss 1 1 (3 / 2) 1 x = 17 / 4 - (15 / 8) * x := by
  norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

/-- The hold-tail loss at the lower-plateau tuple. -/
theorem stockHoldTailLoss_lowerPlateau_example :
    stockHoldTailLoss 1 1 (3 / 2) 1 = 5 / 4 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The use-tail loss at the lower-plateau tuple. -/
theorem stockUseTailLoss_lowerPlateau_example :
    stockUseTailLoss (3 / 2 : ℝ) = 5 / 2 := by
  norm_num [stockUseTailLoss]

/-- The affine own loss is positive throughout the unit interval. -/
theorem stockOwnLoss_lowerPlateau_example_pos {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < stockOwnLoss 1 1 (3 / 2) 1 x := by
  rw [stockOwnLoss_lowerPlateau_example]
  norm_num
  linarith [hx.2]

/-- On the unit interval, the lower reference regime starts exactly at
`x = 14/15`: the reference is at most the use continuation precisely below
that point. -/
theorem stockOwnRef_lowerPlateau_example_le_use_iff {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    stockOwnRef 1 1 (3 / 2) 1 x ≤ stockUseAfter (3 / 2) ↔
      x ≤ (14 / 15 : ℝ) := by
  have hL : 0 < stockOwnLoss 1 1 (3 / 2 : ℝ) 1 x :=
    stockOwnLoss_lowerPlateau_example_pos hx
  have hU : 0 < stockUseTailLoss (3 / 2 : ℝ) := by
    rw [stockUseTailLoss_lowerPlateau_example]
    norm_num
  unfold stockOwnRef stockUseAfter
  rw [neg_le_neg_iff,
    Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hU hL,
    stockOwnLoss_lowerPlateau_example, stockUseTailLoss_lowerPlateau_example]
  constructor <;> intro h
  · norm_num at h ⊢
    linarith
  · norm_num at h ⊢
    linarith

/-- The nonconstructive root in `StockOwnRoot` is exactly `14/15` at this tuple. -/
theorem stockOwnRef_lowerPlateau_example_root :
    stockOwnRef 1 1 (3 / 2) 1 (14 / 15) = stockUseAfter (3 / 2) := by
  have h : stockOwnLoss 1 1 (3 / 2) 1 (14 / 15) =
      stockUseTailLoss (3 / 2) := by
    rw [stockOwnLoss_lowerPlateau_example, stockUseTailLoss_lowerPlateau_example]
    norm_num
  unfold stockOwnRef stockUseAfter
  rw [h]

/-- Above `14/15`, every point of the unit interval is strictly in the middle
reference regime.  In particular, there is no upper plateau at this tuple. -/
theorem stockOwnRef_lowerPlateau_example_middle_on_Ioc :
    ∀ x ∈ Ioc (14 / 15 : ℝ) 1,
      stockUseAfter (3 / 2) < stockOwnRef 1 1 (3 / 2) 1 x ∧
        stockOwnRef 1 1 (3 / 2) 1 x < stockHoldAfter 1 1 (3 / 2) 1 := by
  intro x hx
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 14 / 15).trans hx.1.le, hx.2⟩
  have hL : 0 < stockOwnLoss 1 1 (3 / 2 : ℝ) 1 x :=
    stockOwnLoss_lowerPlateau_example_pos hxunit
  have hU : 0 < stockUseTailLoss (3 / 2 : ℝ) := by
    rw [stockUseTailLoss_lowerPlateau_example]
    norm_num
  have hT : 0 < stockHoldTailLoss 1 1 (3 / 2 : ℝ) 1 := by
    rw [stockHoldTailLoss_lowerPlateau_example]
    norm_num
  constructor
  · rw [stockUseAfter_lt_stockOwnRef_iff hL hU,
      stockOwnLoss_lowerPlateau_example, stockUseTailLoss_lowerPlateau_example]
    norm_num
    linarith [hx.1]
  · rw [stockOwnRef_lt_stockHoldAfter_iff hL hT,
      stockOwnLoss_lowerPlateau_example, stockHoldTailLoss_lowerPlateau_example]
    norm_num
    linarith [hx.2]

/-- The update is exactly `1/2` on the whole sharp lower plateau, for every
real strength. -/
theorem stockOwnNext_lowerPlateau_example_eq_half_on_Icc :
    ∀ x ∈ Icc (0 : ℝ) (14 / 15), ∀ β : ℝ,
      stockOwnNext 1 1 (3 / 2) 1 β x = 1 / 2 := by
  intro x hx β
  rw [stockOwnNext_eq_stockLogistic_gap]
  have hℓ : stockUseAfter (3 / 2 : ℝ) ≤ stockHoldAfter 1 1 (3 / 2) 1 :=
    (stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)).le
  have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  exact stockOwnNext_eq_half_of_ref_le_use hℓ
    ((stockOwnRef_lowerPlateau_example_le_use_iff hxunit).2 hx.2) β

/-- Positive strength gives strict monotonicity on the whole strict-middle
interval above the lower plateau. -/
theorem stockOwnNext_lowerPlateau_example_strictMonoOn_after {β : ℝ}
    (hβ : 0 < β) :
    StrictMonoOn (stockOwnNext 1 1 (3 / 2) 1 β) (Ioc (14 / 15 : ℝ) 1) := by
  refine stockOwnNext_strictMonoOn_of_middle
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (3 / 2 : ℝ)) (η := (1 : ℝ))
    (β := β) (s := Ioc (14 / 15 : ℝ) 1)
    (by norm_num) (by norm_num) (by norm_num) hβ ?_ ?_
  · intro z hz
    exact ⟨(by norm_num : (0 : ℝ) ≤ 14 / 15).trans hz.1.le, hz.2⟩
  · exact stockOwnRef_lowerPlateau_example_middle_on_Ioc

/-- The flat lower plateau does not extend to the whole map: at positive
strength the update strictly rises from the exact root to `x = 1`. -/
theorem stockOwnNext_lowerPlateau_example_root_lt_one {β : ℝ}
    (hβ : 0 < β) :
    stockOwnNext 1 1 (3 / 2) 1 β (14 / 15) <
      stockOwnNext 1 1 (3 / 2) 1 β 1 := by
  have hmiddle := stockOwnRef_lowerPlateau_example_middle_on_Ioc 1 (by norm_num)
  have hℓ : stockUseAfter (3 / 2 : ℝ) ≤ stockHoldAfter 1 1 (3 / 2) 1 :=
    (stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)).le
  rw [stockOwnNext_eq_stockLogistic_gap, stockOwnNext_eq_stockLogistic_gap,
    stockRefGap_eq_zero_of_le hℓ stockOwnRef_lowerPlateau_example_root.le,
    stockRefGap_eq_middle hmiddle.1.le hmiddle.2.le, mul_zero, stockLogistic_zero]
  rw [← stockLogistic_zero]
  apply stockLogistic_strictMono
  exact mul_pos hβ (sub_pos.mpr hmiddle.1)

/-- Global strict monotonicity on the unit interval is false at every positive
strength, here witnessed at unit strength by the two endpoints of the sharp
lower plateau. -/
theorem not_strictMonoOn_stockOwnNext_lowerPlateau_example :
    ¬ StrictMonoOn (stockOwnNext 1 1 (3 / 2) 1 1) (Icc (0 : ℝ) 1) := by
  intro hstrict
  have hlt := hstrict (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (14 / 15 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num)
  have hzero := stockOwnNext_lowerPlateau_example_eq_half_on_Icc
    0 (by norm_num) 1
  have hroot := stockOwnNext_lowerPlateau_example_eq_half_on_Icc
    (14 / 15) (by norm_num) 1
  rw [hzero, hroot] at hlt
  norm_num at hlt

/-- At this tuple `1/2` is a fixed point for every real strength. -/
theorem stockOwnFixedPoint_lowerPlateau_example_half (β : ℝ) :
    stockOwnFixedPoint 1 1 (3 / 2) 1 β (1 / 2) := by
  have hℓ : stockUseAfter (3 / 2 : ℝ) < stockHoldAfter 1 1 (3 / 2) 1 :=
    stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)
  apply stockOwnFixedPoint_half hℓ.le
  apply (stockOwnRef_lowerPlateau_example_le_use_iff
    (x := (1 / 2 : ℝ)) (by norm_num)).2
  norm_num

/-- The explicit root specializes the general fixed-point separation law:
every fixed point is either `1/2` or lies strictly above `14/15`. -/
theorem stockOwnFixedPoint_lowerPlateau_example_eq_half_or_root_lt
    {β x : ℝ} (hx : stockOwnFixedPoint 1 1 (3 / 2) 1 β x) :
    x = 1 / 2 ∨ (14 / 15 : ℝ) < x := by
  exact RootAnalysis.stockOwnFixedPoint_eq_half_or_root_lt
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (3 / 2 : ℝ)) (η := (1 : ℝ))
    (β := β) (x := x) (x₀ := (14 / 15 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    stockOwnRef_lowerPlateau_example_root hx

/-- The exact root itself is not a fixed point, for any real strength. -/
theorem not_stockOwnFixedPoint_lowerPlateau_example_root (β : ℝ) :
    ¬ stockOwnFixedPoint 1 1 (3 / 2) 1 β (14 / 15) := by
  exact RootAnalysis.stockOwnFixedPoint_root_not_fixed_of_half_lt
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (3 / 2 : ℝ)) (η := (1 : ℝ))
    (x₀ := (14 / 15 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) stockOwnRef_lowerPlateau_example_root β

end SafeAgents.StockChain.OwnFixedPoint.LowerPlateauExactAudit
