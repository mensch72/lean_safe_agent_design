import Trial.Power.OwnReference.OwnReferencePlateauAudit

/-!
# Curvature counterexamples on the rational own-reference plateau

The plateau audit gives two upper-regime endpoints.  Here the loss formula
extends that regime to the whole interval `[7/8, 1]`, so the own-reference
update is constant on a nontrivial interval.  In particular, at the same
fully rational parameter tuple the update is neither strictly convex nor
strictly concave on the unit interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.PlateauCurvatureAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.PlateauAudit

/-- At `(γh, ζ, γr, η) = (2, 1, 1/16, 1)`, every point from `7/8` to `1`
lies in the upper reference regime, not just the two endpoints audited in
`OwnReferencePlateauAudit`. -/
theorem stockOwnRef_plateau_example_upper_on_Icc :
    ∀ x ∈ Icc (7 / 8 : ℝ) 1,
      stockHoldAfter 2 1 (1 / 16) 1 ≤ stockOwnRef 2 1 (1 / 16) 1 x := by
  intro x hx
  have hT : 0 < stockHoldTailLoss 2 1 (1 / 16 : ℝ) 1 := by
    rw [stockHoldTailLoss_plateau_example]
    norm_num
  have hL : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 x := by
    rw [stockOwnLoss_plateau_example]
    have hx1 : x ≤ (1 : ℝ) := hx.2
    norm_num
    linarith
  rw [stockHoldAfter_le_stockOwnRef_iff hL hT, stockOwnLoss_plateau_example,
    stockHoldTailLoss_plateau_example]
  have hx7 : (7 / 8 : ℝ) ≤ x := hx.1
  norm_num
  linarith

/-- The own-reference update is exactly constant on the whole upper plateau
`[7/8, 1]` at strength `β = 1`. -/
theorem stockOwnNext_plateau_example_eq_on_upper_Icc :
    ∀ x ∈ Icc (7 / 8 : ℝ) 1, ∀ y ∈ Icc (7 / 8 : ℝ) 1,
      stockOwnNext 2 1 (1 / 16) 1 1 x = stockOwnNext 2 1 (1 / 16) 1 1 y := by
  intro x hx y hy
  have hℓ : stockUseAfter (1 / 16 : ℝ) ≤ stockHoldAfter 2 1 (1 / 16) 1 :=
    (stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)).le
  exact stockOwnNext_eq_of_hold_le_ref hℓ
    (stockOwnRef_plateau_example_upper_on_Icc x hx)
    (stockOwnRef_plateau_example_upper_on_Icc y hy)

/-- The flat upper plateau rules out strict convexity of the own-reference
update on the unit interval, even at positive strength and positive robot
discounting. -/
theorem not_strictConvexOn_stockOwnNext_plateau_example :
    ¬ StrictConvexOn ℝ (Icc (0 : ℝ) 1) (stockOwnNext 2 1 (1 / 16) 1 1) := by
  intro hconv
  have h := hconv.2
    (show (7 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (by norm_num : (7 / 8 : ℝ) ≠ 1)
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have harg : (1 / 2 : ℝ) • (7 / 8 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 15 / 16 := by
    simp only [smul_eq_mul]
    norm_num
  have hmid : (15 / 16 : ℝ) ∈ Icc (7 / 8 : ℝ) 1 := by norm_num
  have hleft : stockOwnNext 2 1 (1 / 16) 1 1 (15 / 16) =
      stockOwnNext 2 1 (1 / 16) 1 1 (7 / 8) :=
    stockOwnNext_plateau_example_eq_on_upper_Icc (15 / 16) hmid (7 / 8) (by norm_num)
  rw [harg, hleft] at h
  rw [stockOwnNext_plateau_example_comparison.2] at h
  simp only [smul_eq_mul] at h
  linarith

/-- The same flat upper plateau also rules out strict concavity on the unit
interval.  Thus any global curvature law for this update must be non-strict
or must exclude plateau regimes. -/
theorem not_strictConcaveOn_stockOwnNext_plateau_example :
    ¬ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (stockOwnNext 2 1 (1 / 16) 1 1) := by
  intro hconc
  have h := hconc.2
    (show (7 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (by norm_num : (7 / 8 : ℝ) ≠ 1)
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have harg : (1 / 2 : ℝ) • (7 / 8 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 15 / 16 := by
    simp only [smul_eq_mul]
    norm_num
  have hmid : (15 / 16 : ℝ) ∈ Icc (7 / 8 : ℝ) 1 := by norm_num
  have hleft : stockOwnNext 2 1 (1 / 16) 1 1 (15 / 16) =
      stockOwnNext 2 1 (1 / 16) 1 1 (7 / 8) :=
    stockOwnNext_plateau_example_eq_on_upper_Icc (15 / 16) hmid (7 / 8) (by norm_num)
  rw [harg, hleft] at h
  rw [stockOwnNext_plateau_example_comparison.2] at h
  simp only [smul_eq_mul] at h
  linarith

end SafeAgents.StockChain.OwnFixedPoint.PlateauCurvatureAudit
