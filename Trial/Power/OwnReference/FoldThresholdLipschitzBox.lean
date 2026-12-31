import Trial.Power.OwnReference.FoldThresholdUniformParameterBoxRates

/-!
# Lipschitz fold-threshold maps on an explicit compact parameter box

The merged first-order estimates use the packaged parameter error
`|S - S₀| / r + (r / (1 + r)) * |c - c₀|`. On the rational box
`S ∈ [0, 1/2]`, `c ∈ [1/2, 3/5]`, `r = 1`, that error is at most `3/2`
times the product-metric distance. This file packages the resulting bounds
as genuine Lipschitz and uniform-continuity statements for the loss ratio and
both Möbius fold-threshold maps.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdLipschitzBox

open Set
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

/-- The explicit compact box of negative powers used for the rational estimates. -/
noncomputable def rationalFoldParameterBox : Set (ℝ × ℝ) :=
  Icc 0 (1 / 2) ×ˢ Icc (1 / 2) (3 / 5)

lemma isCompact_rationalFoldParameterBox : IsCompact rationalFoldParameterBox := by
  exact isCompact_Icc.prod isCompact_Icc

/-- At `r = 1`, the packaged parameter error is bounded by `3/2` times the
product-metric distance, whose coordinate distances are combined by `max`. -/
lemma foldParameterError_one_le_three_halves_mul_dist (p q : ℝ × ℝ) :
    foldParameterError p.1 q.1 p.2 q.2 1 ≤ (3 / 2 : ℝ) * dist p q := by
  have hS : |p.1 - q.1| ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hc : |p.2 - q.2| ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  norm_num [foldParameterError]
  linarith

/-- The pure-loss ratio is Lipschitz on the rational parameter box with
constant `3/2` in the product metric. -/
theorem lipschitzOnWith_foldLossRatio_rational_box :
    LipschitzOnWith (Real.toNNReal (3 / 2 : ℝ))
      (fun p : ℝ × ℝ => foldLossRatio p.1 p.2 1) rationalFoldParameterBox := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨S, c⟩ hp ⟨S₀, c₀⟩ hq
  simp only [rationalFoldParameterBox, Set.mem_prod] at hp hq
  rw [Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.dist_eq]
  have h := abs_foldLossRatio_sub_le_foldParameterError
    (S := S) (S₀ := S₀) (c := c) (c₀ := c₀) (r := 1)
    hp.1.1 hq.1.1 ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hp.2.1)
    (hp.2.2.trans_lt (by norm_num)) (by norm_num)
  calc
    |foldLossRatio S c 1 - foldLossRatio S₀ c₀ 1| ≤
        foldParameterError S S₀ c c₀ 1 := h
    _ ≤ (3 / 2 : ℝ) * dist (S, c) (S₀, c₀) :=
      foldParameterError_one_le_three_halves_mul_dist (S, c) (S₀, c₀)

/-- The lower Möbius fold map is Lipschitz on the rational parameter box with
constant `3 * |L|`. -/
theorem lipschitzOnWith_foldLowerMobius_rational_box (L : ℝ) :
    LipschitzOnWith (Real.toNNReal (3 * |L|))
      (fun p : ℝ × ℝ => foldLowerMobius L (foldLossRatio p.1 p.2 1))
      rationalFoldParameterBox := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨S, c⟩ hp ⟨S₀, c₀⟩ hq
  simp only [rationalFoldParameterBox, Set.mem_prod] at hp hq
  rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 3 * |L|), Real.dist_eq]
  have h := abs_foldLowerMobius_foldLossRatio_sub_le_uniform_rational_box
    (L := L) (S := S) (S₀ := S₀) (c := c) (c₀ := c₀)
    hp.1 hp.2 hq.1 hq.2
  calc
    |foldLowerMobius L (foldLossRatio S c 1) -
        foldLowerMobius L (foldLossRatio S₀ c₀ 1)| ≤
        2 * |L| * foldParameterError S S₀ c c₀ 1 := h
    _ ≤ 2 * |L| * ((3 / 2 : ℝ) * dist (S, c) (S₀, c₀)) :=
      mul_le_mul_of_nonneg_left
        (foldParameterError_one_le_three_halves_mul_dist (S, c) (S₀, c₀)) (by positivity)
    _ = 3 * |L| * dist (S, c) (S₀, c₀) := by ring

/-- The upper Möbius fold map is Lipschitz on the same rational parameter box
with constant `75 * |L|`. -/
theorem lipschitzOnWith_foldUpperMobius_rational_box (L : ℝ) :
    LipschitzOnWith (Real.toNNReal (75 * |L|))
      (fun p : ℝ × ℝ => foldUpperMobius L (foldLossRatio p.1 p.2 1))
      rationalFoldParameterBox := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨S, c⟩ hp ⟨S₀, c₀⟩ hq
  simp only [rationalFoldParameterBox, Set.mem_prod] at hp hq
  rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 75 * |L|), Real.dist_eq]
  have h := abs_foldUpperMobius_foldLossRatio_sub_le_uniform_rational_box
    (L := L) (S := S) (S₀ := S₀) (c := c) (c₀ := c₀)
    hp.1 hp.2 hq.1 hq.2
  calc
    |foldUpperMobius L (foldLossRatio S c 1) -
        foldUpperMobius L (foldLossRatio S₀ c₀ 1)| ≤
        50 * |L| * foldParameterError S S₀ c c₀ 1 := h
    _ ≤ 50 * |L| * ((3 / 2 : ℝ) * dist (S, c) (S₀, c₀)) :=
      mul_le_mul_of_nonneg_left
        (foldParameterError_one_le_three_halves_mul_dist (S, c) (S₀, c₀)) (by positivity)
    _ = 75 * |L| * dist (S, c) (S₀, c₀) := by ring

/-- Uniform continuity of the pure-loss ratio on the compact rational box. -/
theorem uniformContinuousOn_foldLossRatio_rational_box :
    UniformContinuousOn (fun p : ℝ × ℝ => foldLossRatio p.1 p.2 1)
      rationalFoldParameterBox :=
  lipschitzOnWith_foldLossRatio_rational_box.uniformContinuousOn

/-- Uniform continuity of the lower Möbius fold map on the compact box. -/
theorem uniformContinuousOn_foldLowerMobius_rational_box (L : ℝ) :
    UniformContinuousOn
      (fun p : ℝ × ℝ => foldLowerMobius L (foldLossRatio p.1 p.2 1))
      rationalFoldParameterBox :=
  (lipschitzOnWith_foldLowerMobius_rational_box L).uniformContinuousOn

/-- Uniform continuity of the upper Möbius fold map on the compact box. -/
theorem uniformContinuousOn_foldUpperMobius_rational_box (L : ℝ) :
    UniformContinuousOn
      (fun p : ℝ × ℝ => foldUpperMobius L (foldLossRatio p.1 p.2 1))
      rationalFoldParameterBox :=
  (lipschitzOnWith_foldUpperMobius_rational_box L).uniformContinuousOn

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdLipschitzBox
