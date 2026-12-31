import Trial.Power.OwnReference.StockOwnScaling
import Trial.Power.OwnReference.StockOwnFoldExistence
import Trial.Power.OwnReference.StockOwnFoldThresholdRates

/-!
# Composition and fold invariance of the own-reference parameter rescaling

The merged scaling file proves invariance of the losses and the update map under
`(γh, ζ, η) ↦ (γh ^ c, ζ / c, η / c)`.  This file packages that substitution as
an invertible composition action, identifies its nontrivial fixed locus, and
transports the exact fold quadratic and fold-threshold formulas across it.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ScaleComposition

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Scaling
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

/-- The one-parameter rescaling of the three own-reference coordinates. -/
noncomputable def stockOwnParameterScale (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 ^ c, p.2.1 / c, p.2.2 / c)

@[simp] theorem stockOwnParameterScale_one (p : ℝ × ℝ × ℝ) :
    stockOwnParameterScale 1 p = p := by
  ext <;> simp [stockOwnParameterScale]

/-- Rescalings compose by multiplication of their exponents. -/
theorem stockOwnParameterScale_comp {c d : ℝ} (p : ℝ × ℝ × ℝ)
    (hp : 0 ≤ p.1) (hc : c ≠ 0) (hd : d ≠ 0) :
    stockOwnParameterScale d (stockOwnParameterScale c p) =
      stockOwnParameterScale (c * d) p := by
  apply Prod.ext
  · change (p.1 ^ c) ^ d = p.1 ^ (c * d)
    rw [Real.rpow_mul hp]
  · apply Prod.ext
    · change (p.2.1 / c) / d = p.2.1 / (c * d)
      field_simp [hc, hd]
    · change (p.2.2 / c) / d = p.2.2 / (c * d)
      field_simp [hc, hd]

/-- The inverse rescaling undoes the original one on the left. -/
theorem stockOwnParameterScale_inv_left {c : ℝ} (p : ℝ × ℝ × ℝ)
    (hp : 0 ≤ p.1) (hc : c ≠ 0) :
    stockOwnParameterScale c⁻¹ (stockOwnParameterScale c p) = p := by
  apply Prod.ext
  · change (p.1 ^ c) ^ c⁻¹ = p.1
    exact Real.rpow_rpow_inv hp hc
  · apply Prod.ext
    · change (p.2.1 / c) / c⁻¹ = p.2.1
      field_simp [hc]
    · change (p.2.2 / c) / c⁻¹ = p.2.2
      field_simp [hc]

/-- The inverse rescaling undoes the original one on the right. -/
theorem stockOwnParameterScale_inv_right {c : ℝ} (p : ℝ × ℝ × ℝ)
    (hp : 0 ≤ p.1) (hc : c ≠ 0) :
    stockOwnParameterScale c (stockOwnParameterScale c⁻¹ p) = p := by
  apply Prod.ext
  · change (p.1 ^ c⁻¹) ^ c = p.1
    exact Real.rpow_inv_rpow hp hc
  · apply Prod.ext
    · change (p.2.1 / c⁻¹) / c = p.2.1
      field_simp [hc]
    · change (p.2.2 / c⁻¹) / c = p.2.2
      field_simp [hc]

/-- The unit parameter triple is fixed by every rescaling, including zero. -/
@[simp] theorem stockOwnParameterScale_unit (c : ℝ) :
    stockOwnParameterScale c (1, 0, 0) = (1, 0, 0) := by
  ext <;> simp [stockOwnParameterScale]

/-- The zero parameter triple is fixed by every nonzero rescaling. -/
@[simp] theorem stockOwnParameterScale_zero {c : ℝ} (hc : c ≠ 0) :
    stockOwnParameterScale c (0, 0, 0) = (0, 0, 0) := by
  ext <;> simp [stockOwnParameterScale, hc]

/-- For positive `γh` and a nontrivial nonzero scale, the fixed locus is
exactly `γh = 1`, `ζ = 0`, `η = 0`. -/
theorem stockOwnParameterScale_eq_self_iff {c : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : 0 < p.1) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    stockOwnParameterScale c p = p ↔ p = (1, 0, 0) := by
  constructor
  · intro h
    have h₁ : p.1 ^ c = p.1 := congrArg Prod.fst h
    have h₂ : p.2.1 / c = p.2.1 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    have h₃ : p.2.2 / c = p.2.2 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    have hp1 : p.1 = 1 := by
      by_contra hp1
      apply hc1
      apply (Real.rpow_right_inj (y := c) (z := 1) hp hp1).mp
      simpa only [Real.rpow_one] using h₁
    have hz : p.2.1 = 0 := by
      have h₂' := (div_eq_iff hc).mp h₂
      have hf : p.2.1 * (1 - c) = 0 := by linear_combination h₂'
      exact (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr (Ne.symm hc1))
    have he : p.2.2 = 0 := by
      have h₃' := (div_eq_iff hc).mp h₃
      have hf : p.2.2 * (1 - c) = 0 := by linear_combination h₃'
      exact (mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr (Ne.symm hc1))
    apply Prod.ext
    · exact hp1
    · apply Prod.ext
      · exact hz
      · exact he
  · rintro rfl
    exact stockOwnParameterScale_unit c

variable {γh ζ γr η β x c : ℝ}

/-- The pure hold-to-use loss ratio is invariant under rescaling. -/
theorem stockOwnLossRatio_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnLossRatio (γh ^ c) (ζ / c) γr (η / c) =
      stockOwnLossRatio γh ζ γr η := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_scale hγh hc, stockUseLoss_scale hγh hc]

/-- The fold quadratic itself is invariant under rescaling. -/
theorem stockOwnFoldQuad_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldQuad (γh ^ c) (ζ / c) γr (η / c) β x =
      stockOwnFoldQuad γh ζ γr η β x := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc]

/-- The positive denominator relating the fold quadratic to the derivative is
invariant under rescaling. -/
theorem stockOwnFoldQuadDen_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldQuadDen (γh ^ c) (ζ / c) γr (η / c) x =
      stockOwnFoldQuadDen γh ζ γr η x := by
  unfold stockOwnFoldQuadDen
  rw [stockOwnLoss_scale hγh hc]

/-- The fold discriminant is invariant under rescaling. -/
theorem stockOwnFoldDiscriminant_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldDiscriminant (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnFoldDiscriminant γh ζ γr η β := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc]

/-- The explicit middle-regime derivative is invariant under rescaling. -/
theorem stockOwnMiddlePhiDeriv_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnMiddlePhiDeriv (γh ^ c) (ζ / c) γr (η / c) β x =
      stockOwnMiddlePhiDeriv γh ζ γr η β x := by
  unfold stockOwnMiddlePhiDeriv
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc,
    stockOwnLoss_scale hγh hc]

/-- The lower explicit root of the fold quadratic is invariant. -/
theorem stockOwnFoldLowerRoot_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldLowerRoot (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnFoldLowerRoot γh ζ γr η β := by
  unfold stockOwnFoldLowerRoot
  rw [stockOwnFoldDiscriminant_scale hγh hc, stockUseLoss_scale hγh hc,
    stockHoldLoss_scale hγh hc]

/-- The upper explicit root of the fold quadratic is invariant. -/
theorem stockOwnFoldUpperRoot_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldUpperRoot (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnFoldUpperRoot γh ζ γr η β := by
  unfold stockOwnFoldUpperRoot
  rw [stockOwnFoldDiscriminant_scale hγh hc, stockUseLoss_scale hγh hc,
    stockHoldLoss_scale hγh hc]

/-- The upper zero-discriminant strength threshold is invariant. -/
theorem stockOwnFoldStrengthThreshold_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldStrengthThreshold (γh ^ c) (ζ / c) γr (η / c) =
      stockOwnFoldStrengthThreshold γh ζ γr η := by
  unfold stockOwnFoldStrengthThreshold
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc]

/-- The lower zero-discriminant strength threshold is invariant. -/
theorem stockOwnFoldLowerStrengthThreshold_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldLowerStrengthThreshold (γh ^ c) (ζ / c) γr (η / c) =
      stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc]

/-- The separation between the two fold thresholds is invariant. -/
theorem stockOwnFoldThresholdGap_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldThresholdGap (γh ^ c) (ζ / c) γr (η / c) =
      stockOwnFoldThresholdGap γh ζ γr η := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_scale hγh hc,
    stockOwnFoldLowerStrengthThreshold_scale hγh hc]

/-- The displacement of either derivative root from the quadratic vertex is
invariant. -/
theorem stockOwnFoldRootOffset_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFoldRootOffset (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnFoldRootOffset γh ζ γr η β := by
  unfold stockOwnFoldRootOffset
  rw [stockOwnFoldStrengthThreshold_scale hγh hc,
    stockOwnFoldLowerStrengthThreshold_scale hγh hc]

/-- The strict middle-fixed-point predicate is invariant under rescaling. -/
theorem stockOwnMiddleFixedPoint_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnMiddleFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x ↔
      stockOwnMiddleFixedPoint γh ζ γr η β x := by
  simp only [stockOwnMiddleFixedPoint, stockOwnFixedPoint_scale hγh hc,
    stockOwnRef_scale hγh hc, stockHoldAfter_scale hγh hc]

/-- The explicit middle-fold predicate is invariant under rescaling. -/
theorem stockOwnMiddleFold_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnMiddleFold (γh ^ c) (ζ / c) γr (η / c) β x ↔
      stockOwnMiddleFold γh ζ γr η β x := by
  simp only [stockOwnMiddleFold, stockOwnMiddleFixedPoint_scale hγh hc,
    stockOwnMiddlePhiDeriv_scale hγh hc]

/-- The derivative-based fold predicate is invariant under rescaling. -/
theorem stockOwnFold_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFold (γh ^ c) (ζ / c) γr (η / c) β x ↔
      stockOwnFold γh ζ γr η β x := by
  have hfun : (fun y => stockOwnPhi (γh ^ c) (ζ / c) γr (η / c) β y) =
      (fun y => stockOwnPhi γh ζ γr η β y) := by
    funext y
    exact stockOwnPhi_scale hγh hc
  simp only [stockOwnFold, stockOwnFixedPoint_scale hγh hc, hfun]

end SafeAgents.StockChain.OwnFixedPoint.ScaleComposition
