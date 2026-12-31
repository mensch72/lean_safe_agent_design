import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Additional composition and fixed-locus laws for the fold Möbius maps

These laws are stated directly in the rational square-root coordinate, rather
than only at `Real.sqrt q`.  They make the denominator hypotheses explicit and
identify the common fixed locus of the upper and lower argument maps.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusComposition

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

variable {L x : ℝ}

/-- The product of the upper and lower argument maps is constant in the
coordinate, away from the two poles. -/
lemma foldUpperArgMap_mul_foldLowerArgMap {L x : ℝ}
    (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L x * foldLowerArgMap L x = L ^ 2 := by
  have h₁ : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h₂ : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  unfold foldUpperArgMap foldLowerArgMap
  field_simp [h₁, h₂]

/-- Applying the upper argument map after the reciprocal involution gives the
scalar divided by the original coordinate. -/
lemma foldUpperArgMap_comp_foldPhi {L x : ℝ} (hx0 : x ≠ 0) (hxm : x ≠ -1) :
    foldUpperArgMap L (foldPhi x) = L / x := by
  rw [foldUpperArgMap_eq_mul_foldTau, foldTau_foldPhi hx0 hxm]
  simp [div_eq_mul_inv]

/-- Applying the lower argument map after the order-four map negates the
scalar-coordinate product. -/
lemma foldLowerArgMap_comp_foldTau {L x : ℝ} (hx1 : x ≠ 1) :
    foldLowerArgMap L (foldTau x) = -L * x := by
  rw [foldLowerArgMap_eq_mul_foldPhi, foldPhi_foldTau hx1]
  ring

/-- The fixed locus of the upper argument map is exactly `L * x = 0`. -/
lemma foldUpperArgMap_eq_self_iff {L x : ℝ} (hx1 : x ≠ 1) :
    foldUpperArgMap L x = L ↔ L * x = 0 := by
  have hden : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  unfold foldUpperArgMap
  rw [div_eq_iff hden]
  constructor
  · intro h
    have h' : 2 * (L * x) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  · intro h
    linear_combination 2 * h

/-- The fixed locus of the lower argument map is exactly `L * x = 0`. -/
lemma foldLowerArgMap_eq_self_iff {L x : ℝ} (hxm : x ≠ -1) :
    foldLowerArgMap L x = L ↔ L * x = 0 := by
  have hden : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  unfold foldLowerArgMap
  rw [div_eq_iff hden]
  constructor
  · intro h
    have h' : 2 * (L * x) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  · intro h
    linear_combination -2 * h

/-- The upper and lower argument maps agree precisely on the same coordinate
locus `L * x = 0`, away from their poles. -/
lemma foldUpperArgMap_eq_foldLowerArgMap_iff {L x : ℝ}
    (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L x = foldLowerArgMap L x ↔ L * x = 0 := by
  have h₁ : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h₂ : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  unfold foldUpperArgMap foldLowerArgMap
  rw [div_eq_div_iff h₁ h₂]
  constructor
  · intro h
    have h' : 4 * (L * x) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  · intro h
    linear_combination 4 * h

/-- The third iterate of `foldTau` is the negated reciprocal involution. -/
lemma foldTau_foldTau_foldTau {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxm : x ≠ -1) :
    foldTau (foldTau (foldTau x)) = -foldPhi x := by
  have htwo : foldTau (foldTau x) = -x⁻¹ := foldTau_foldTau hx0 hx1
  rw [htwo]
  unfold foldTau foldPhi
  have hden : 1 - -x⁻¹ ≠ 0 := by
    intro h
    have hxi : x⁻¹ = -1 := by linarith
    have hx : x = -1 := by
      have h := congrArg (fun y : ℝ => y⁻¹) hxi
      simpa [hx0] using h
    exact hxm hx
  have hden' : 1 + x ≠ 0 := by
    intro h
    apply hxm
    linarith
  field_simp [hden, hden', hx0]
  ring

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusComposition
