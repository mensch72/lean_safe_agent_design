import Trial.Power.OwnReference.StockOwnFoldExistence

/-!
# Local normal form of the own-reference fold quadratic

The discriminant is a quadratic in the strength `β`.  Above its larger root,
completion of the square gives an exact vertex-plus-square-root normal form for
the two derivative roots.  This file makes that normal form explicit and derives
quantitative square-root bounds and one-sided limits at the threshold.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open scoped Topology

variable {γh ζ γr η β x y δ : ℝ}

/-- The smaller strength at which the fold discriminant vanishes. -/
noncomputable def stockOwnFoldLowerStrengthThreshold (γh ζ γr η : ℝ) : ℝ :=
  Real.log 2 * (Real.sqrt (stockUseLoss γh ζ γr η) -
    Real.sqrt (stockHoldLoss γh ζ γr η)) /
      (Real.sqrt (stockUseLoss γh ζ γr η) + Real.sqrt (stockHoldLoss γh ζ γr η))

/-- The distance between the two zero-discriminant strengths. -/
noncomputable def stockOwnFoldThresholdGap (γh ζ γr η : ℝ) : ℝ :=
  stockOwnFoldStrengthThreshold γh ζ γr η -
    stockOwnFoldLowerStrengthThreshold γh ζ γr η

/-- The displacement of either derivative root from the moving quadratic vertex. -/
noncomputable def stockOwnFoldRootOffset (γh ζ γr η β : ℝ) : ℝ :=
  Real.sqrt (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
    Real.sqrt (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) / (2 * β)

/-- The lower zero-discriminant strength is positive in the nondegenerate regime. -/
lemma stockOwnFoldLowerStrengthThreshold_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  unfold stockOwnFoldLowerStrengthThreshold
  exact div_pos (mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr hst)) (add_pos ht hs)

/-- The lower zero-discriminant strength lies below `log 2`. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_log_two
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η < Real.log 2 := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldLowerStrengthThreshold
  apply (div_lt_iff₀ (add_pos ht hs)).2
  nlinarith [mul_pos hlog hs]

/-- The upper zero-discriminant strength lies above `log 2`. -/
lemma log_two_lt_stockOwnFoldStrengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    Real.log 2 < stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldStrengthThreshold
  apply (lt_div_iff₀ (sub_pos.mpr hst)).2
  nlinarith [mul_pos hlog hs]

/-- The two zero-discriminant strengths are strictly ordered. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_upper
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η <
      stockOwnFoldStrengthThreshold γh ζ γr η :=
  (stockOwnFoldLowerStrengthThreshold_lt_log_two hγh hθ hγr).trans
    (log_two_lt_stockOwnFoldStrengthThreshold hγh hθ hγr)

/-- The threshold gap is positive. -/
lemma stockOwnFoldThresholdGap_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockOwnFoldThresholdGap γh ζ γr η :=
  sub_pos.mpr (stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr)

/-- The threshold gap is at most the upper threshold. -/
lemma stockOwnFoldThresholdGap_le_upper
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldThresholdGap γh ζ γr η ≤
      stockOwnFoldStrengthThreshold γh ζ γr η := by
  have h := stockOwnFoldLowerStrengthThreshold_pos hγh hθ hγr
  unfold stockOwnFoldThresholdGap
  linarith

/-- Above the lower threshold, the discriminant factors into the two linear
strength factors, with the squared loss gap as leading coefficient. -/
lemma stockOwnFoldDiscriminant_eq_threshold_factors
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (β : ℝ) :
    stockOwnFoldDiscriminant γh ζ γr η β =
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 *
        ((β - stockOwnFoldStrengthThreshold γh ζ γr η) *
          (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η)) := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hs_sq : Real.sqrt (stockHoldLoss γh ζ γr η) ^ 2 =
      stockHoldLoss γh ζ γr η := Real.sq_sqrt hH.le
  have ht_sq : Real.sqrt (stockUseLoss γh ζ γr η) ^ 2 =
      stockUseLoss γh ζ γr η := Real.sq_sqrt hU.le
  have hfac := stockOwnFold_threshold_factorization
    (L := Real.log 2) (β := β) hs_sq ht_sq
    (add_pos ht hs).ne' (sub_pos.mpr hst).ne'
  rw [stockOwnFoldDiscriminant_eq_factor, hfac]
  simp only [stockOwnFoldStrengthThreshold, stockOwnFoldLowerStrengthThreshold]
  ring

/-- Above the upper threshold, the square root of the discriminant splits into
the two linear strength factors. -/
lemma sqrt_stockOwnFoldDiscriminant_of_upper_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) =
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
        Real.sqrt (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
        Real.sqrt (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  have ha : 0 ≤ β - stockOwnFoldStrengthThreshold γh ζ γr η := sub_nonneg.mpr hβ
  have hb : 0 ≤ β - stockOwnFoldLowerStrengthThreshold γh ζ γr η :=
    sub_nonneg.mpr ((stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr).le.trans hβ)
  rw [stockOwnFoldDiscriminant_eq_threshold_factors hγh hθ hγr,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le, Real.sqrt_mul ha]
  ring

/-- The root offset is the square root of the discriminant divided by twice the
leading coefficient. -/
lemma stockOwnFoldRootOffset_eq_sqrt_discriminant
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldRootOffset γh ζ γr η β =
      Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) /
        (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))) := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  rw [sqrt_stockOwnFoldDiscriminant_of_upper_le hγh hθ hγr hβ]
  unfold stockOwnFoldRootOffset
  field_simp [hβ0.ne', hD.ne']
  <;> ring

/-- Exact square-root normal form of the larger derivative root. -/
lemma stockOwnFoldUpperRoot_eq_vertex_add_offset
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldUpperRoot γh ζ γr η β =
      (β + Real.log 2) / (2 * β) + stockOwnFoldRootOffset γh ζ γr η β := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  rw [stockOwnFoldRootOffset_eq_sqrt_discriminant hγh hθ hγr hβ0 hβ]
  unfold stockOwnFoldUpperRoot
  field_simp [hβ0.ne', hD.ne']
  <;> ring

/-- Exact square-root normal form of the smaller derivative root. -/
lemma stockOwnFoldLowerRoot_eq_vertex_sub_offset
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldLowerRoot γh ζ γr η β =
      (β + Real.log 2) / (2 * β) - stockOwnFoldRootOffset γh ζ γr η β := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  rw [stockOwnFoldRootOffset_eq_sqrt_discriminant hγh hθ hγr hβ0 hβ]
  unfold stockOwnFoldLowerRoot
  field_simp [hβ0.ne', hD.ne']
  <;> ring

/-- Completion of the square around the moving vertex, before using the
threshold factorization. -/
lemma stockOwnFoldQuad_vertex_add (hβ : β ≠ 0)
    (hD : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≠ 0) (y : ℝ) :
    stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β) + y) =
      β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * y ^ 2 -
        stockOwnFoldDiscriminant γh ζ γr η β /
          (4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))) := by
  unfold stockOwnFoldQuad stockOwnFoldDiscriminant
  field_simp [hβ, hD]
  <;> ring

/-- The square of the root offset is the normalized discriminant. -/
lemma stockOwnFoldRootOffset_sq
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldRootOffset γh ζ γr η β ^ 2 =
      stockOwnFoldDiscriminant γh ζ γr η β /
        (4 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)) ^ 2) := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have ha : 0 ≤ β - stockOwnFoldStrengthThreshold γh ζ γr η := sub_nonneg.mpr hβ
  have hb : 0 ≤ β - stockOwnFoldLowerStrengthThreshold γh ζ γr η :=
    sub_nonneg.mpr ((stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr).le.trans hβ)
  have hdisc : 0 ≤ stockOwnFoldDiscriminant γh ζ γr η β := by
    rw [stockOwnFoldDiscriminant_eq_threshold_factors hγh hθ hγr]
    positivity
  rw [stockOwnFoldRootOffset_eq_sqrt_discriminant hγh hθ hγr hβ0 hβ,
    div_pow, Real.sq_sqrt hdisc]
  ring

/-- Exact local normal form of the fold quadratic around its moving vertex. -/
lemma stockOwnFoldQuad_vertex_add_eq_mul_sub_offset_sq
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) (y : ℝ) :
    stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β) + y) =
      β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
        (y ^ 2 - stockOwnFoldRootOffset γh ζ γr η β ^ 2) := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  rw [stockOwnFoldQuad_vertex_add hβ0.ne' hD.ne',
    stockOwnFoldRootOffset_sq hγh hθ hγr hβ0 hβ]
  field_simp [hβ0.ne', hD.ne']
  <;> ring

/-- The root offset is nonnegative for positive strength. -/
lemma stockOwnFoldRootOffset_nonneg (hβ0 : 0 < β) :
    0 ≤ stockOwnFoldRootOffset γh ζ γr η β := by
  unfold stockOwnFoldRootOffset
  positivity

/-- Above the upper threshold the two derivative roots have positive separation. -/
lemma stockOwnFoldRootOffset_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η < β) :
    0 < stockOwnFoldRootOffset γh ζ γr η β := by
  have hβ0 : 0 < β := (stockOwnFoldStrengthThreshold_pos hγh hθ hγr).trans hβ
  have hl : stockOwnFoldLowerStrengthThreshold γh ζ γr η < β :=
    (stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr).trans hβ
  unfold stockOwnFoldRootOffset
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hβ)) (Real.sqrt_pos.mpr (sub_pos.mpr hl)))
    (by positivity)

/-- The explicit derivative roots are ordered. -/
lemma stockOwnFoldLowerRoot_le_upperRoot
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldLowerRoot γh ζ γr η β ≤ stockOwnFoldUpperRoot γh ζ γr η β := by
  rw [stockOwnFoldLowerRoot_eq_vertex_sub_offset hγh hθ hγr hβ0 hβ,
    stockOwnFoldUpperRoot_eq_vertex_add_offset hγh hθ hγr hβ0 hβ]
  have h := stockOwnFoldRootOffset_nonneg (γh := γh) (ζ := ζ) (γr := γr) (η := η) hβ0
  linarith

/-- Above threshold the explicit derivative roots are strictly ordered. -/
lemma stockOwnFoldLowerRoot_lt_upperRoot
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η < β) :
    stockOwnFoldLowerRoot γh ζ γr η β < stockOwnFoldUpperRoot γh ζ γr η β := by
  have hβ0 : 0 < β := (stockOwnFoldStrengthThreshold_pos hγh hθ hγr).trans hβ
  rw [stockOwnFoldLowerRoot_eq_vertex_sub_offset hγh hθ hγr hβ0 hβ.le,
    stockOwnFoldUpperRoot_eq_vertex_add_offset hγh hθ hγr hβ0 hβ.le]
  have h := stockOwnFoldRootOffset_pos hγh hθ hγr hβ
  linarith

/-- The root separation is twice the explicit offset. -/
lemma stockOwnFoldUpperRoot_sub_lowerRoot
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 < β) (hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤ β) :
    stockOwnFoldUpperRoot γh ζ γr η β - stockOwnFoldLowerRoot γh ζ γr η β =
      2 * stockOwnFoldRootOffset γh ζ γr η β := by
  rw [stockOwnFoldUpperRoot_eq_vertex_add_offset hγh hθ hγr hβ0 hβ,
    stockOwnFoldLowerRoot_eq_vertex_sub_offset hγh hθ hγr hβ0 hβ]
  ring

/-- At the upper threshold the offset vanishes. -/
lemma stockOwnFoldRootOffset_eq_zero_at_upper :
    stockOwnFoldRootOffset γh ζ γr η (stockOwnFoldStrengthThreshold γh ζ γr η) = 0 := by
  simp [stockOwnFoldRootOffset]

/-- At the upper threshold the quadratic has the exact double-root normal form. -/
lemma stockOwnFoldQuad_at_upper_vertex_add
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (y : ℝ) :
    stockOwnFoldQuad γh ζ γr η (stockOwnFoldStrengthThreshold γh ζ γr η)
        ((stockOwnFoldStrengthThreshold γh ζ γr η + Real.log 2) /
          (2 * stockOwnFoldStrengthThreshold γh ζ γr η) + y) =
      stockOwnFoldStrengthThreshold γh ζ γr η *
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * y ^ 2 := by
  have hβ0 : 0 < stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldStrengthThreshold_pos hγh hθ hγr
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  rw [stockOwnFoldQuad_vertex_add_eq_mul_sub_offset_sq hγh hθ hγr hβ0 (le_refl _) y,
    stockOwnFoldRootOffset_eq_zero_at_upper]
  ring

/-- Above threshold, the fold quadratic is negative exactly between its two
roots, expressed as displacements from the moving vertex. -/
lemma stockOwnFoldQuad_vertex_add_neg_iff
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : stockOwnFoldStrengthThreshold γh ζ γr η < β) (y : ℝ) :
    stockOwnFoldQuad γh ζ γr η β ((β + Real.log 2) / (2 * β) + y) < 0 ↔
      -stockOwnFoldRootOffset γh ζ γr η β < y ∧
        y < stockOwnFoldRootOffset γh ζ γr η β := by
  have hβ0 : 0 < β := (stockOwnFoldStrengthThreshold_pos hγh hθ hγr).trans hβ
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hD : 0 < stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := sub_pos.mpr hHU
  have hcoef : 0 < β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) :=
    mul_pos hβ0 hD
  have ho : 0 < stockOwnFoldRootOffset γh ζ γr η β :=
    stockOwnFoldRootOffset_pos hγh hθ hγr hβ
  rw [stockOwnFoldQuad_vertex_add_eq_mul_sub_offset_sq hγh hθ hγr hβ0 hβ.le y]
  constructor
  · intro h
    have hy2 : y ^ 2 < stockOwnFoldRootOffset γh ζ γr η β ^ 2 := by
      by_contra! hn
      have hn' : 0 ≤ y ^ 2 - stockOwnFoldRootOffset γh ζ γr η β ^ 2 :=
        sub_nonneg.mpr hn
      have hnon := mul_nonneg hcoef.le hn'
      linarith
    have habs : |y| < |stockOwnFoldRootOffset γh ζ γr η β| := sq_lt_sq.mp hy2
    rw [abs_of_pos ho] at habs
    exact abs_lt.mp habs
  · rintro ⟨hlo, hhi⟩
    have habs : |y| < stockOwnFoldRootOffset γh ζ γr η β := abs_lt.mpr ⟨hlo, hhi⟩
    have hy2 : y ^ 2 < stockOwnFoldRootOffset γh ζ γr η β ^ 2 := by
      apply sq_lt_sq.mpr
      rwa [abs_of_pos ho]
    exact mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hy2)

/-- Write the offset at `β = upper + δ` using the threshold gap. -/
lemma stockOwnFoldRootOffset_upper_add (δ : ℝ) :
    stockOwnFoldRootOffset γh ζ γr η
        (stockOwnFoldStrengthThreshold γh ζ γr η + δ) =
      Real.sqrt δ * Real.sqrt (stockOwnFoldThresholdGap γh ζ γr η + δ) /
        (2 * (stockOwnFoldStrengthThreshold γh ζ γr η + δ)) := by
  have h₁ : stockOwnFoldStrengthThreshold γh ζ γr η + δ -
      stockOwnFoldStrengthThreshold γh ζ γr η = δ := by ring
  have h₂ : stockOwnFoldStrengthThreshold γh ζ γr η + δ -
      stockOwnFoldLowerStrengthThreshold γh ζ γr η =
      stockOwnFoldThresholdGap γh ζ γr η + δ := by
    unfold stockOwnFoldThresholdGap
    ring
  unfold stockOwnFoldRootOffset
  rw [h₁, h₂]

/-- Explicit two-sided square-root bounds for the root offset on one threshold
gap above the fold threshold. -/
lemma stockOwnFoldRootOffset_bounds
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ stockOwnFoldThresholdGap γh ζ γr η) :
    Real.sqrt δ * Real.sqrt (stockOwnFoldThresholdGap γh ζ γr η) /
        (2 * (stockOwnFoldStrengthThreshold γh ζ γr η +
          stockOwnFoldThresholdGap γh ζ γr η)) ≤
      stockOwnFoldRootOffset γh ζ γr η
        (stockOwnFoldStrengthThreshold γh ζ γr η + δ) ∧
    stockOwnFoldRootOffset γh ζ γr η
        (stockOwnFoldStrengthThreshold γh ζ γr η + δ) ≤
      Real.sqrt δ * Real.sqrt (2 * stockOwnFoldThresholdGap γh ζ γr η) /
        (2 * stockOwnFoldStrengthThreshold γh ζ γr η) := by
  have hA : 0 < stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldStrengthThreshold_pos hγh hθ hγr
  have hG : 0 < stockOwnFoldThresholdGap γh ζ γr η :=
    stockOwnFoldThresholdGap_pos hγh hθ hγr
  rw [stockOwnFoldRootOffset_upper_add]
  constructor
  · apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    · positivity
    · linarith
  · apply div_le_div₀ (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (by linarith)
    · positivity
    · linarith

/-- The same explicit bounds for the separation of the two derivative roots. -/
lemma stockOwnFoldUpperRoot_sub_lowerRoot_bounds
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ stockOwnFoldThresholdGap γh ζ γr η) :
    Real.sqrt δ * Real.sqrt (stockOwnFoldThresholdGap γh ζ γr η) /
        (stockOwnFoldStrengthThreshold γh ζ γr η +
          stockOwnFoldThresholdGap γh ζ γr η) ≤
      stockOwnFoldUpperRoot γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) -
        stockOwnFoldLowerRoot γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) ∧
    stockOwnFoldUpperRoot γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) -
        stockOwnFoldLowerRoot γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) ≤
      Real.sqrt δ * Real.sqrt (2 * stockOwnFoldThresholdGap γh ζ γr η) /
        stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hA : 0 < stockOwnFoldStrengthThreshold γh ζ γr η :=
    stockOwnFoldStrengthThreshold_pos hγh hθ hγr
  have hG : 0 < stockOwnFoldThresholdGap γh ζ γr η :=
    stockOwnFoldThresholdGap_pos hγh hθ hγr
  have hβ0 : 0 < stockOwnFoldStrengthThreshold γh ζ γr η + δ := by positivity
  have hβ : stockOwnFoldStrengthThreshold γh ζ γr η ≤
      stockOwnFoldStrengthThreshold γh ζ γr η + δ := by linarith
  rw [stockOwnFoldUpperRoot_sub_lowerRoot hγh hθ hγr hβ0 hβ]
  have h := stockOwnFoldRootOffset_bounds hγh hθ hγr hδ0 hδ
  constructor
  · calc
      Real.sqrt δ * Real.sqrt (stockOwnFoldThresholdGap γh ζ γr η) /
          (stockOwnFoldStrengthThreshold γh ζ γr η +
            stockOwnFoldThresholdGap γh ζ γr η) =
          2 * (Real.sqrt δ * Real.sqrt (stockOwnFoldThresholdGap γh ζ γr η) /
            (2 * (stockOwnFoldStrengthThreshold γh ζ γr η +
              stockOwnFoldThresholdGap γh ζ γr η))) := by
        have hden : stockOwnFoldStrengthThreshold γh ζ γr η +
            stockOwnFoldThresholdGap γh ζ γr η ≠ 0 := by positivity
        field_simp [hden]
      _ ≤ 2 * stockOwnFoldRootOffset γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) :=
        mul_le_mul_of_nonneg_left h.1 (by norm_num)
  · calc
      2 * stockOwnFoldRootOffset γh ζ γr η
          (stockOwnFoldStrengthThreshold γh ζ γr η + δ) ≤
          2 * (Real.sqrt δ * Real.sqrt (2 * stockOwnFoldThresholdGap γh ζ γr η) /
            (2 * stockOwnFoldStrengthThreshold γh ζ γr η)) :=
        mul_le_mul_of_nonneg_left h.2 (by norm_num)
      _ = Real.sqrt δ * Real.sqrt (2 * stockOwnFoldThresholdGap γh ζ γr η) /
          stockOwnFoldStrengthThreshold γh ζ γr η := by ring

end SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
