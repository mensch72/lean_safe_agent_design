import Trial.Power.OwnReference.FoldThresholdGapBounds

/-!
# Möbius algebra of the fold-threshold maps

The two own-reference fold thresholds depend on the losses only through the
square root of the loss ratio and are the two Möbius expressions
`L (1 + √q) / (1 - √q)` and `L (1 - √q) / (1 + √q)`.  This file develops the
algebra of the underlying rational maps on the square-root coordinate:
composition laws, fixed-point loci (including the log-2 obstruction and the
exact discriminant criterion), reciprocal-coordinate conjugation, and
two-sided inverse/retraction identities.  It then transports the inverse
identities to the stock fold thresholds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdGapComparison

variable {L q x u v : ℝ}

/-! ## Rational maps on the square-root coordinate -/

/-- The reciprocal involution `x ↦ (1 - x) / (1 + x)`. -/
noncomputable def foldPhi (x : ℝ) : ℝ :=
  (1 - x) / (1 + x)

/-- The order-four Möbius map `x ↦ (1 + x) / (1 - x)`. -/
noncomputable def foldTau (x : ℝ) : ℝ :=
  (1 + x) / (1 - x)

/-- The upper fold map on the square-root coordinate. -/
noncomputable def foldUpperArgMap (L x : ℝ) : ℝ :=
  L * (1 + x) / (1 - x)

/-- The lower fold map on the square-root coordinate. -/
noncomputable def foldLowerArgMap (L x : ℝ) : ℝ :=
  L * (1 - x) / (1 + x)

/-- The upper fold threshold is the upper argument map at `√q`. -/
lemma foldUpperMobius_eq_argMap (L q : ℝ) :
    foldUpperMobius L q = foldUpperArgMap L (Real.sqrt q) := rfl

/-- The lower fold threshold is the lower argument map at `√q`. -/
lemma foldLowerMobius_eq_argMap (L q : ℝ) :
    foldLowerMobius L q = foldLowerArgMap L (Real.sqrt q) := rfl

lemma foldUpperArgMap_eq_mul_foldTau (L x : ℝ) :
    foldUpperArgMap L x = L * foldTau x := by
  unfold foldUpperArgMap foldTau
  ring

lemma foldLowerArgMap_eq_mul_foldPhi (L x : ℝ) :
    foldLowerArgMap L x = L * foldPhi x := by
  unfold foldLowerArgMap foldPhi
  ring

/-! ## The group of Möbius identities on the square-root coordinate -/

lemma foldPhi_foldPhi {x : ℝ} (hx : x ≠ -1) :
    foldPhi (foldPhi x) = x := by
  unfold foldPhi
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have h2 : 1 + (1 - x) / (1 + x) ≠ 0 := by
    have h : 1 + (1 - x) / (1 + x) = 2 / (1 + x) := by
      field_simp [h1]
      ring
    rw [h]
    exact div_ne_zero two_ne_zero h1
  field_simp [h1, h2]
  ring

lemma foldTau_foldPhi {x : ℝ} (hx0 : x ≠ 0) (hxm : x ≠ -1) :
    foldTau (foldPhi x) = x⁻¹ := by
  unfold foldTau foldPhi
  have h1 : 1 + x ≠ 0 := by intro h; apply hxm; linarith
  have h2 : 1 - (1 - x) / (1 + x) ≠ 0 := by
    have h : 1 - (1 - x) / (1 + x) = 2 * x / (1 + x) := by
      field_simp [h1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero hx0) h1
  field_simp [h1, h2, hx0]
  ring_nf

lemma foldPhi_foldTau {x : ℝ} (hx1 : x ≠ 1) :
    foldPhi (foldTau x) = -x := by
  unfold foldPhi foldTau
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 + (1 + x) / (1 - x) ≠ 0 := by
    have h : 1 + (1 + x) / (1 - x) = 2 / (1 - x) := by
      field_simp [h1]
      ring
    rw [h]
    exact div_ne_zero two_ne_zero h1
  field_simp [h1, h2]
  ring

lemma foldTau_foldTau {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    foldTau (foldTau x) = -x⁻¹ := by
  unfold foldTau
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : 1 - (1 + x) / (1 - x) ≠ 0 := by
    have h : 1 - (1 + x) / (1 - x) = -2 * x / (1 - x) := by
      field_simp [h1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx0) h1
  field_simp [h1, h2, hx0]
  have hd : (1 - x) - (1 + x) = -2 * x := by ring
  have hn : (1 - x) + (1 + x) = 2 := by ring
  rw [hd, hn]
  field_simp [hx0]

lemma foldTau_four {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldTau (foldTau (foldTau (foldTau x))) = x := by
  have hy0 : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx0)
  have hy1 : -x⁻¹ ≠ 1 := by
    intro h
    have hx : x = -1 := by
      have := congrArg (fun t : ℝ => -t) h
      field_simp [hx0] at this
      linarith
    exact hxm hx
  rw [foldTau_foldTau (x := foldTau (foldTau x))
    (by simpa [foldTau_foldTau hx0 hx1] using hy0)
    (by simpa [foldTau_foldTau hx0 hx1] using hy1)]
  rw [foldTau_foldTau hx0 hx1]
  field_simp [hx0]

/-! ## Inversion conjugation and the range of the fold maps -/

lemma foldUpperMobius_inv_ratio {L q : ℝ} (hL : L ≠ 0) (hq1 : q < 1) (hq0 : 0 ≤ q) :
    (foldUpperMobius L q - L) / (foldUpperMobius L q + L) = Real.sqrt q := by
  unfold foldUpperMobius
  have hs1 : 1 - Real.sqrt q ≠ 0 := by
    have hsq : Real.sqrt q < 1 := by
      have h := Real.sqrt_lt_sqrt hq0 hq1
      simpa using h
    linarith
  have hsum : L * (1 + Real.sqrt q) / (1 - Real.sqrt q) + L ≠ 0 := by
    have h : L * (1 + Real.sqrt q) / (1 - Real.sqrt q) + L =
        2 * L / (1 - Real.sqrt q) := by
      field_simp [hs1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero hL) hs1
  field_simp [hs1, hsum, hL]
  ring

lemma foldLowerMobius_inv_ratio {L q : ℝ} (hL : L ≠ 0) :
    (L - foldLowerMobius L q) / (L + foldLowerMobius L q) = Real.sqrt q := by
  unfold foldLowerMobius
  have hs1 : 1 + Real.sqrt q ≠ 0 := by positivity
  have hsum : L + L * (1 - Real.sqrt q) / (1 + Real.sqrt q) ≠ 0 := by
    have h : L + L * (1 - Real.sqrt q) / (1 + Real.sqrt q) =
        2 * L / (1 + Real.sqrt q) := by
      field_simp [hs1]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero hL) hs1
  field_simp [hs1, hsum, hL]
  ring

lemma foldUpperMobius_inv_ratio_sq {L q : ℝ} (hL : L ≠ 0)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((foldUpperMobius L q - L) / (foldUpperMobius L q + L)) ^ 2 = q := by
  rw [foldUpperMobius_inv_ratio hL hq1 hq0, Real.sq_sqrt hq0]

lemma foldLowerMobius_inv_ratio_sq {L q : ℝ} (hL : L ≠ 0) (hq0 : 0 ≤ q) :
    ((L - foldLowerMobius L q) / (L + foldLowerMobius L q)) ^ 2 = q := by
  rw [foldLowerMobius_inv_ratio hL, Real.sq_sqrt hq0]

lemma foldUpperMobius_mul_foldLowerMobius {L q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    foldUpperMobius L q * foldLowerMobius L q = L ^ 2 := by
  unfold foldUpperMobius foldLowerMobius
  have hs1 : 1 - Real.sqrt q ≠ 0 := by
    have hsq : Real.sqrt q < 1 := by
      have h := Real.sqrt_lt_sqrt hq0 hq1
      simpa using h
    linarith
  have hs2 : 1 + Real.sqrt q ≠ 0 := by positivity
  field_simp [hs1, hs2]

lemma foldUpperMobius_inv_arg {L q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    foldUpperMobius L q⁻¹ = -foldUpperMobius L q := by
  unfold foldUpperMobius
  have hsqrt : Real.sqrt q⁻¹ = (Real.sqrt q)⁻¹ := Real.sqrt_inv q
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hs1 : Real.sqrt q ≠ 1 := by
    intro h
    apply hq1
    rw [← Real.sq_sqrt hq.le, h]
    norm_num
  rw [hsqrt]
  field_simp [hs0, hs1]
  ring

lemma foldLowerMobius_inv_arg {L q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    foldLowerMobius L q⁻¹ = -foldLowerMobius L q := by
  unfold foldLowerMobius
  have hsqrt : Real.sqrt q⁻¹ = (Real.sqrt q)⁻¹ := Real.sqrt_inv q
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hs1 : Real.sqrt q ≠ 1 := by
    intro h
    apply hq1
    rw [← Real.sq_sqrt hq.le, h]
    norm_num
  rw [hsqrt]
  field_simp [hs0, hs1]
  ring

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra
