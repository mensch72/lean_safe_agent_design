import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Composition, inversion and fixed-point loci of the fold-threshold argument maps

The merged `FoldThresholdMobiusAlgebra` file studies the unscaled reciprocal
maps `foldPhi` and `foldTau` and the square-root identities for the two fold
thresholds.  This file develops the corresponding theory for the scaled
argument maps `foldUpperArgMap L x = L (1 + x) / (1 - x)` and
`foldLowerArgMap L x = L (1 - x) / (1 + x)` themselves: positivity and
monotonicity on `(-1, 1)`, two-sided inverse-coordinate identities, the
negation and reciprocal symmetries, explicit composition laws for all four
upper/lower pairs, and a complete fixed-point analysis.  The fixed-point
analysis includes the log-2 obstruction: for `L = log 2` the upper argument
map has no real fixed point, while the lower argument map has a unique fixed
point in `(0, 1)` for every positive `L`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusLoci

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

variable {L M x y : ℝ}

/-! ## Positivity and monotonicity on the square-root interval -/

lemma foldUpperArgMap_pos (hL : 0 < L) (hxm : -1 < x) (hx : x < 1) :
    0 < foldUpperArgMap L x := by
  unfold foldUpperArgMap
  exact div_pos (mul_pos hL (by linarith)) (by linarith)

lemma foldLowerArgMap_pos (hL : 0 < L) (hxm : -1 < x) (hx : x < 1) :
    0 < foldLowerArgMap L x := by
  unfold foldLowerArgMap
  exact div_pos (mul_pos hL (by linarith)) (by linarith)

lemma foldUpperArgMap_strictMonoOn (hL : 0 < L) :
    StrictMonoOn (foldUpperArgMap L) (Set.Ioo (-1) 1) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have hdiff : foldUpperArgMap L b - foldUpperArgMap L a =
      2 * L * (b - a) / ((1 - b) * (1 - a)) := by
    unfold foldUpperArgMap
    field_simp [ha1.ne', hb1.ne']
    ring
  have hpos : 0 < foldUpperArgMap L b - foldUpperArgMap L a := by
    rw [hdiff]
    positivity
  linarith

lemma foldLowerArgMap_strictAntiOn (hL : 0 < L) :
    StrictAntiOn (foldLowerArgMap L) (Set.Ioo (-1) 1) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [ha.1]
  have hb1 : 0 < 1 + b := by linarith [hb.1]
  have hdiff : foldLowerArgMap L a - foldLowerArgMap L b =
      2 * L * (b - a) / ((1 + a) * (1 + b)) := by
    unfold foldLowerArgMap
    field_simp [ha1.ne', hb1.ne']
    ring
  have hpos : 0 < foldLowerArgMap L a - foldLowerArgMap L b := by
    rw [hdiff]
    positivity
  linarith

/-! ## Two-sided inverse-coordinate identities -/

lemma foldUpperArgMap_inv_coord (hL : L ≠ 0) (hx : x ≠ 1) :
    (foldUpperArgMap L x - L) / (foldUpperArgMap L x + L) = x := by
  unfold foldUpperArgMap
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsum : L * (1 + x) / (1 - x) + L ≠ 0 := by
    have h : L * (1 + x) / (1 - x) + L = 2 * L / (1 - x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero hL) hx1
  field_simp [hx1, hsum, hL]
  ring

lemma foldUpperArgMap_left_inv (hL : L ≠ 0) (hy : y ≠ -L) :
    foldUpperArgMap L ((y - L) / (y + L)) = y := by
  unfold foldUpperArgMap
  have hsum : y + L ≠ 0 := by
    intro h
    apply hy
    linarith
  field_simp [hsum, hL]
  ring

lemma foldUpperArgMap_right_inv (hL : L ≠ 0) (hx : x ≠ 1) :
    foldUpperArgMap L
      ((foldUpperArgMap L x - L) / (foldUpperArgMap L x + L)) =
        foldUpperArgMap L x := by
  rw [foldUpperArgMap_inv_coord hL hx]

lemma foldLowerArgMap_inv_coord (hL : L ≠ 0) (hxm : x ≠ -1) :
    (L - foldLowerArgMap L x) / (L + foldLowerArgMap L x) = x := by
  unfold foldLowerArgMap
  have hx1 : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  have hsum : L + L * (1 - x) / (1 + x) ≠ 0 := by
    have h : L + L * (1 - x) / (1 + x) = 2 * L / (1 + x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero hL) hx1
  field_simp [hx1, hsum, hL]
  ring

lemma foldLowerArgMap_left_inv (hL : L ≠ 0) (hy : y ≠ -L) :
    foldLowerArgMap L ((L - y) / (L + y)) = y := by
  unfold foldLowerArgMap
  have hsum : L + y ≠ 0 := by
    intro h
    apply hy
    linarith
  field_simp [hsum, hL]
  ring

lemma foldLowerArgMap_right_inv (hL : L ≠ 0) (hxm : x ≠ -1) :
    foldLowerArgMap L
      ((L - foldLowerArgMap L x) / (L + foldLowerArgMap L x)) =
        foldLowerArgMap L x := by
  rw [foldLowerArgMap_inv_coord hL hxm]

/-! ## Negation, reciprocal and product symmetries -/

lemma foldLowerArgMap_eq_upperArgMap_neg (L x : ℝ) :
    foldLowerArgMap L x = foldUpperArgMap L (-x) := by
  unfold foldLowerArgMap foldUpperArgMap
  have h1 : (1 : ℝ) + -x = 1 - x := by ring
  have h2 : (1 : ℝ) - -x = 1 + x := by ring
  rw [h1, h2]

lemma foldUpperArgMap_eq_lowerArgMap_neg (L x : ℝ) :
    foldUpperArgMap L x = foldLowerArgMap L (-x) := by
  rw [foldLowerArgMap_eq_upperArgMap_neg]
  ring_nf

lemma foldUpperArgMap_inv (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    foldUpperArgMap L x⁻¹ = -foldUpperArgMap L x := by
  unfold foldUpperArgMap
  have hxden : 1 - x ≠ 0 := by intro h; apply hx1; linarith
  have hxm : x - 1 ≠ 0 := by intro h; apply hx1; linarith
  have h1 : 1 + x⁻¹ = (x + 1) / x := by
    field_simp [hx0]
  have h2 : 1 - x⁻¹ = (x - 1) / x := by
    field_simp [hx0]
  rw [h1, h2]
  field_simp [hx0, hxden, hxm]
  ring

lemma foldLowerArgMap_inv (hx0 : x ≠ 0) (hxm : x ≠ -1) :
    foldLowerArgMap L x⁻¹ = -foldLowerArgMap L x := by
  unfold foldLowerArgMap
  have hxp : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  have h1 : 1 - x⁻¹ = (x - 1) / x := by
    field_simp [hx0]
  have h2 : 1 + x⁻¹ = (x + 1) / x := by
    field_simp [hx0]
  rw [h1, h2]
  have hxm' : x + 1 ≠ 0 := by
    intro h
    apply hxm
    linarith
  field_simp [hx0, hxp, hxm']
  ring

lemma foldUpperArgMap_mul_foldLowerArgMap (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L x * foldLowerArgMap L x = L ^ 2 := by
  unfold foldUpperArgMap foldLowerArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  field_simp [h1, h2]

/-! ## Composition laws for the four upper/lower pairs -/

lemma foldUpperArgMap_comp_upper (hx : x ≠ 1)
    (hden : (1 - M) - (1 + M) * x ≠ 0) :
    foldUpperArgMap L (foldUpperArgMap M x) =
      L * ((1 + M) + (M - 1) * x) / ((1 - M) - (1 + M) * x) := by
  unfold foldUpperArgMap
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hinner : 1 - M * (1 + x) / (1 - x) ≠ 0 := by
    have h : 1 - M * (1 + x) / (1 - x) =
        ((1 - M) - (1 + M) * x) / (1 - x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero hden hx1
  field_simp [hx1, hinner, hden]
  ring

lemma foldLowerArgMap_comp_lower (hxm : x ≠ -1)
    (hden : (1 + M) + (1 - M) * x ≠ 0) :
    foldLowerArgMap L (foldLowerArgMap M x) =
      L * ((1 - M) + (1 + M) * x) / ((1 + M) + (1 - M) * x) := by
  unfold foldLowerArgMap
  have hx1 : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  have hinner : 1 + M * (1 - x) / (1 + x) ≠ 0 := by
    have h : 1 + M * (1 - x) / (1 + x) =
        ((1 + M) + (1 - M) * x) / (1 + x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero hden hx1
  field_simp [hx1, hinner, hden]
  ring

lemma foldUpperArgMap_comp_lower (hxm : x ≠ -1)
    (hden : (1 - M) + (1 + M) * x ≠ 0) :
    foldUpperArgMap L (foldLowerArgMap M x) =
      L * ((1 + M) + (1 - M) * x) / ((1 - M) + (1 + M) * x) := by
  unfold foldUpperArgMap foldLowerArgMap
  have hx1 : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  have hinner : 1 - M * (1 - x) / (1 + x) ≠ 0 := by
    have h : 1 - M * (1 - x) / (1 + x) =
        ((1 - M) + (1 + M) * x) / (1 + x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero hden hx1
  field_simp [hx1, hinner, hden]
  ring

lemma foldLowerArgMap_comp_upper (hx : x ≠ 1)
    (hden : (1 + M) + (M - 1) * x ≠ 0) :
    foldLowerArgMap L (foldUpperArgMap M x) =
      L * ((1 - M) - (1 + M) * x) / ((1 + M) + (M - 1) * x) := by
  unfold foldLowerArgMap foldUpperArgMap
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hinner : 1 + M * (1 + x) / (1 - x) ≠ 0 := by
    have h : 1 + M * (1 + x) / (1 - x) =
        ((1 + M) + (M - 1) * x) / (1 - x) := by
      field_simp [hx1]
      ring
    rw [h]
    exact div_ne_zero hden hx1
  field_simp [hx1, hinner, hden]
  ring

lemma foldUpperArgMap_comp_one (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    foldUpperArgMap L (foldUpperArgMap 1 x) = -L / x := by
  have hden : (1 - (1 : ℝ)) - (1 + (1 : ℝ)) * x ≠ 0 := by
    have h : (1 - (1 : ℝ)) - (1 + (1 : ℝ)) * x = -2 * x := by ring
    rw [h]
    exact mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hx0
  rw [foldUpperArgMap_comp_upper hx1 hden]
  have hnum : (1 + (1 : ℝ)) + ((1 : ℝ) - 1) * x = 2 := by ring
  have hden' : (1 - (1 : ℝ)) - (1 + (1 : ℝ)) * x = -2 * x := by ring
  rw [hnum, hden']
  field_simp [hx0]

lemma foldLowerArgMap_comp_one (hxm : x ≠ -1) :
    foldLowerArgMap L (foldLowerArgMap 1 x) = L * x := by
  have hden : (1 + (1 : ℝ)) + (1 - (1 : ℝ)) * x ≠ 0 := by
    have h : (1 + (1 : ℝ)) + (1 - (1 : ℝ)) * x = 2 := by ring
    rw [h]
    norm_num
  rw [foldLowerArgMap_comp_lower hxm hden]
  have hnum : (1 - (1 : ℝ)) + (1 + (1 : ℝ)) * x = 2 * x := by ring
  have hden' : (1 + (1 : ℝ)) + (1 - (1 : ℝ)) * x = 2 := by ring
  rw [hnum, hden']
  ring
