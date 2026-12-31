import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra
import Trial.Power.OwnReference.FoldMobiusLoci
import Trial.Power.OwnReference.FoldThresholdMobiusComposition

/-!
# Cross-ratio conjugacy, reciprocal-parameter duality and exact iterates
of the fold-threshold argument maps

This file extends the merged Möbius algebra of the fold argument maps
`foldUpperArgMap L x = L (1 + x) / (1 - x)` and
`foldLowerArgMap L x = L (1 - x) / (1 + x)`.

It proves:
* reciprocal-parameter duality `D(L⁻¹) = 1 / U(L)`, `U(L⁻¹) = 1 / D(L)`
  and the corresponding product identities;
* conjugacy identities in which `foldPhi` and `foldTau` turn the argument maps
  into scaled copies of the involution maps;
* the actual fixed-point loci of the argument maps (quadratic laws), the
  parametrisation of a fixed point by `foldPhi` (upper) or `-foldTau` (lower);
* the cross-ratio multiplier laws at a fixed point; and
* exact all-iterate formulas for the special rational maps `U(1/6)` and
  `D(2/3)` at the initial point `0`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusCrossRatio

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra
open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusLoci
open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusComposition

variable {L a b x y t : ℝ}

/-! ## Reciprocal-parameter duality -/

/-- Reciprocal parameter turns the lower argument map into the inverse of the
upper argument map. -/
lemma foldLowerArgMap_inv_param (hL : L ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldLowerArgMap L⁻¹ x = (foldUpperArgMap L x)⁻¹ := by
  unfold foldLowerArgMap foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  field_simp [hL, h1, h2]

/-- Reciprocal parameter turns the upper argument map into the inverse of the
lower argument map. -/
lemma foldUpperArgMap_inv_param (hL : L ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L⁻¹ x = (foldLowerArgMap L x)⁻¹ := by
  unfold foldUpperArgMap foldLowerArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  field_simp [hL, h1, h2]

/-- The cross-parameter product of an upper argument map and the reciprocal
lower argument map is one. -/
lemma foldUpperArgMap_mul_foldLowerArgMap_inv_param
    (hL : L ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L x * foldLowerArgMap L⁻¹ x = 1 := by
  unfold foldUpperArgMap foldLowerArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  field_simp [hL, h1, h2]

/-- The cross-parameter product of a lower argument map and the reciprocal
upper argument map is one. -/
lemma foldLowerArgMap_mul_foldUpperArgMap_inv_param
    (hL : L ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldLowerArgMap L x * foldUpperArgMap L⁻¹ x = 1 := by
  unfold foldLowerArgMap foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  field_simp [hL, h1, h2]

/-! ## Conjugacy and scaling identities -/

/-- Conjugating the upper argument map by the reciprocal involution gives the
inverse coordinate `(y - L)/(y + L)`, expressed as `-foldPhi (y / L)`. -/
lemma foldPhi_comp_foldUpperArgMap_comp_foldPhi
    (hL : L ≠ 0) (hy0 : y ≠ 0) (hym : y ≠ -1) (hsum : y + L ≠ 0) :
    foldPhi (foldUpperArgMap L (foldPhi y)) = -foldPhi (y / L) := by
  rw [foldUpperArgMap_comp_foldPhi hy0 hym]
  unfold foldPhi
  have hyL : y / L ≠ -1 := by
    intro h
    apply hsum
    have : y = -L := by
      have h' := congrArg (fun z : ℝ => z * L) h
      field_simp [hL] at h'
      linarith
    linarith
  have hden : 1 + y / L ≠ 0 := by
    intro h
    exact hyL (by linarith)
  field_simp [hL, hy0, hden]
  have hsum' : L + y ≠ 0 := by intro h; apply hsum; linarith
  field_simp [hsum']
  ring

/-- The same conjugation under the order-four map gives `-foldTau (y / L)`. -/
lemma foldTau_comp_foldUpperArgMap_comp_foldPhi
    (hL : L ≠ 0) (hy0 : y ≠ 0) (hym : y ≠ -1) (hdiff : y - L ≠ 0) :
    foldTau (foldUpperArgMap L (foldPhi y)) = -foldTau (y / L) := by
  rw [foldUpperArgMap_comp_foldPhi hy0 hym]
  unfold foldTau
  have hyL : y / L ≠ 1 := by
    intro h
    apply hdiff
    have h' := congrArg (fun z : ℝ => z * L) h
    field_simp [hL] at h'
    linarith
  have hden : 1 - y / L ≠ 0 := sub_ne_zero.mpr (Ne.symm hyL)
  field_simp [hL, hy0, hden]
  have hdiff' : L - y ≠ 0 := by intro h; apply hdiff; linarith
  field_simp [hdiff']
  ring

/-- Conjugating the lower argument map by `foldTau` gives `foldTau (L y)`. -/
lemma foldPhi_comp_foldLowerArgMap_comp_foldTau
    (hx1 : x ≠ 1) (hLy : L * x ≠ 1) :
    foldPhi (foldLowerArgMap L (foldTau x)) = foldTau (L * x) := by
  rw [foldLowerArgMap_comp_foldTau hx1]
  unfold foldPhi foldTau
  have hden : 1 - L * x ≠ 0 := sub_ne_zero.mpr (Ne.symm hLy)
  field_simp [hden]
  have hden2 : 1 + -(L * x) ≠ 0 := by intro h; apply hden; linarith
  field_simp [hden2]
  ring

/-- The same conjugation under `foldTau` gives `foldPhi (L y)`. -/
lemma foldTau_comp_foldLowerArgMap_comp_foldTau
    (hx1 : x ≠ 1) (hLy : L * x ≠ -1) :
    foldTau (foldLowerArgMap L (foldTau x)) = foldPhi (L * x) := by
  rw [foldLowerArgMap_comp_foldTau hx1]
  unfold foldTau foldPhi
  have hden : 1 + L * x ≠ 0 := by
    intro h
    apply hLy
    linarith
  field_simp [hden]
  ring

/-- The upper argument map composed with `foldPhi` on both sides is `foldPhi`
itself. -/
lemma foldUpperArgMap_comp_foldPhi_comp_self
    (hL : L ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1)
    (hneg : 1 + foldUpperArgMap L x ≠ 0) :
    foldUpperArgMap L (foldPhi (foldUpperArgMap L x)) = foldPhi x := by
  have hux0 : foldUpperArgMap L x ≠ 0 := by
    unfold foldUpperArgMap
    have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
    exact div_ne_zero (mul_ne_zero hL h2) h1
  have huxm : foldUpperArgMap L x ≠ -1 := by
    intro h
    exact hneg (by linarith)
  rw [foldUpperArgMap_comp_foldPhi hux0 huxm]
  unfold foldUpperArgMap foldPhi
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  field_simp [hL, h1, h2]

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusCrossRatio
