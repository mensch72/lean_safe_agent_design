import Trial.Power.OwnReference.StockOwnRegularity
import Trial.Power.OwnReference.StockOwnSoftComparison

/-!
# Strict middle-regime dynamics and an explicit rational plateau

The own-reference update is only nondecreasing in general: its clipped score
gap is flat outside the middle reference regime.  This file proves a strict
monotonicity law when every reference in a set lies strictly between the two
continuation powers, exact loss characterisations of the three regimes, and a
fully rational example in which the update strictly increases and then stays
constant on a nontrivial upper plateau.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.PlateauAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

variable {γh ζ γr η β x y : ℝ}

/-- The upper reference regime is characterized exactly by a rational loss
inequality (when the two losses are positive). -/
theorem stockHoldAfter_le_stockOwnRef_iff
    (hL : 0 < stockOwnLoss γh ζ γr η x)
    (hT : 0 < stockHoldTailLoss γh ζ γr η) :
    stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η x ↔
      stockOwnLoss γh ζ γr η x ≤ stockHoldTailLoss γh ζ γr η := by
  unfold stockHoldAfter stockOwnRef
  rw [neg_le_neg_iff, Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hL hT]

/-- Strictly below the upper regime is again characterized by the losses. -/
theorem stockOwnRef_lt_stockHoldAfter_iff
    (hL : 0 < stockOwnLoss γh ζ γr η x)
    (hT : 0 < stockHoldTailLoss γh ζ γr η) :
    stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η ↔
      stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x := by
  unfold stockOwnRef stockHoldAfter
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hT hL]

/-- The lower strict regime is characterized exactly by the own and use-tail
losses. -/
theorem stockUseAfter_lt_stockOwnRef_iff
    (hL : 0 < stockOwnLoss γh ζ γr η x)
    (hU : 0 < stockUseTailLoss γr) :
    stockUseAfter γr < stockOwnRef γh ζ γr η x ↔
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr := by
  unfold stockUseAfter stockOwnRef
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hL hU]

/-- Above the hold continuation power the update is the soft benchmark. -/
theorem stockOwnNext_eq_softBenchmark_of_hold_le_ref
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    (hx : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η x) :
    stockOwnNext γh ζ γr η β x =
      stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
  rw [stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_full_of_le hℓ hx]
  rfl

/-- Any two points in the upper reference regime have the same update. -/
theorem stockOwnNext_eq_of_hold_le_ref
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    (hx : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η x)
    (hy : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η y) :
    stockOwnNext γh ζ γr η β x = stockOwnNext γh ζ γr η β y :=
  (stockOwnNext_eq_softBenchmark_of_hold_le_ref hℓ hx).trans
    (stockOwnNext_eq_softBenchmark_of_hold_le_ref hℓ hy).symm

/-- Corrected strict monotonicity law: on a set whose references all lie
strictly between the use and hold continuation powers, positive strength makes
the own-reference update strictly monotone. -/
theorem stockOwnNext_strictMonoOn_of_middle
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 < β)
    {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1)
    (hmiddle : ∀ z ∈ s, stockUseAfter γr < stockOwnRef γh ζ γr η z ∧
      stockOwnRef γh ζ γr η z < stockHoldAfter γh ζ γr η) :
    StrictMonoOn (stockOwnNext γh ζ γr η β) s := by
  intro a ha b hb hab
  have href : stockOwnRef γh ζ γr η a < stockOwnRef γh ζ γr η b :=
    stockOwnRef_strictMonoOn_unit hγh hθ hγr (hs ha) (hs hb) hab
  simp only [stockOwnNext_eq_stockLogistic_gap]
  apply stockLogistic_strictMono
  apply mul_lt_mul_of_pos_left _ hβ
  rw [stockRefGap_eq_middle (hmiddle a ha).1.le (hmiddle a ha).2.le,
    stockRefGap_eq_middle (hmiddle b hb).1.le (hmiddle b hb).2.le]
  linarith

/-! ## The rational tuple `(γh, ζ, γr, η, β) = (2, 1, 1/16, 1, 1)` -/

/-- The own loss is affine with entirely rational coefficients. -/
theorem stockOwnLoss_plateau_example (x : ℝ) :
    stockOwnLoss 2 1 (1 / 16) 1 x = 307 / 768 - (67 / 1536) * x := by
  norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
    stockUseTailLoss, stockStartCount, Real.rpow_one, Real.rpow_neg_one]
  ring

/-- The hold-tail loss at the rational tuple. -/
theorem stockHoldTailLoss_plateau_example :
    stockHoldTailLoss 2 1 (1 / 16) 1 = 35 / 96 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one, Real.rpow_neg_one]

/-- The use-tail loss at the rational tuple. -/
theorem stockUseTailLoss_plateau_example :
    stockUseTailLoss (1 / 16 : ℝ) = 17 / 16 := by
  norm_num [stockUseTailLoss]

/-- At `x = 3/4` the reference is strictly in the middle regime. -/
theorem stockOwnRef_plateau_example_middle :
    stockUseAfter (1 / 16 : ℝ) < stockOwnRef 2 1 (1 / 16) 1 (3 / 4) ∧
      stockOwnRef 2 1 (1 / 16) 1 (3 / 4) < stockHoldAfter 2 1 (1 / 16) 1 := by
  have hL : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 (3 / 4) := by
    rw [stockOwnLoss_plateau_example]
    norm_num
  have hT : 0 < stockHoldTailLoss 2 1 (1 / 16 : ℝ) 1 := by
    rw [stockHoldTailLoss_plateau_example]
    norm_num
  have hU : 0 < stockUseTailLoss (1 / 16 : ℝ) := by
    rw [stockUseTailLoss_plateau_example]
    norm_num
  constructor
  · rw [stockUseAfter_lt_stockOwnRef_iff hL hU, stockOwnLoss_plateau_example,
      stockUseTailLoss_plateau_example]
    norm_num
  · rw [stockOwnRef_lt_stockHoldAfter_iff hL hT, stockOwnLoss_plateau_example,
      stockHoldTailLoss_plateau_example]
    norm_num

/-- At `x = 7/8` and `x = 1` the reference is in the upper plateau. -/
theorem stockOwnRef_plateau_example_upper :
    stockHoldAfter 2 1 (1 / 16) 1 ≤ stockOwnRef 2 1 (1 / 16) 1 (7 / 8) ∧
      stockHoldAfter 2 1 (1 / 16) 1 ≤ stockOwnRef 2 1 (1 / 16) 1 1 := by
  have hT : 0 < stockHoldTailLoss 2 1 (1 / 16 : ℝ) 1 := by
    rw [stockHoldTailLoss_plateau_example]
    norm_num
  have hL₇ : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 (7 / 8) := by
    rw [stockOwnLoss_plateau_example]
    norm_num
  have hL₁ : 0 < stockOwnLoss 2 1 (1 / 16 : ℝ) 1 1 := by
    rw [stockOwnLoss_plateau_example]
    norm_num
  constructor
  · rw [stockHoldAfter_le_stockOwnRef_iff hL₇ hT, stockOwnLoss_plateau_example,
      stockHoldTailLoss_plateau_example]
    norm_num
  · rw [stockHoldAfter_le_stockOwnRef_iff hL₁ hT, stockOwnLoss_plateau_example,
      stockHoldTailLoss_plateau_example]
    norm_num

/-- The rational update strictly increases from `3/4` to `7/8`, then is exactly
flat from `7/8` to `1`. -/
theorem stockOwnNext_plateau_example_comparison :
    stockOwnNext 2 1 (1 / 16) 1 1 (3 / 4) <
        stockOwnNext 2 1 (1 / 16) 1 1 (7 / 8) ∧
      stockOwnNext 2 1 (1 / 16) 1 1 (7 / 8) =
        stockOwnNext 2 1 (1 / 16) 1 1 1 := by
  have hℓ : stockUseAfter (1 / 16 : ℝ) < stockHoldAfter 2 1 (1 / 16) 1 :=
    stockHoldAfter_gt_stockUseAfter (by norm_num) (by norm_num) (by norm_num)
  have hmiddle := stockOwnRef_plateau_example_middle
  have hupper := stockOwnRef_plateau_example_upper
  constructor
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    rw [stockRefGap_eq_middle hmiddle.1.le hmiddle.2.le,
      stockRefGap_eq_full_of_le hℓ.le hupper.1]
    apply stockLogistic_strictMono
    simp only [one_mul]
    linarith [hmiddle.2]
  · exact stockOwnNext_eq_of_hold_le_ref hℓ.le hupper.1 hupper.2

/-- Hence strict monotonicity on the whole unit interval is false, even at
positive strength and positive robot discounting; the same example also shows
that the flat part is not the whole map. -/
theorem not_strictMonoOn_stockOwnNext_plateau_example :
    ¬ StrictMonoOn (stockOwnNext 2 1 (1 / 16) 1 1) (Icc (0 : ℝ) 1) := by
  intro hstrict
  have hlt := hstrict (show (7 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num)
  have heq := stockOwnNext_plateau_example_comparison.2
  linarith

end SafeAgents.StockChain.OwnFixedPoint.PlateauAudit
