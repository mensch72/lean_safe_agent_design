import Trial.Power.OwnReference.StockOwnMiddleCubicRootGapStatics

/-!
# Ordered-root statics in the linear coefficient

For `P_B(t) = t³ + A t² + B t + C`, the perturbation between two linear
coefficients is `(B₂ - B₁) * t`. Its sign is therefore fixed on a positive
(or negative) root regime. On positive roots, increasing `B` moves the two
outer roots inward and the middle root outward; on negative roots all three
movements reverse. The adjacent-gap and gap-ratio comparisons follow.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLinearCoefficientStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootSecondOrder

private theorem eval_nonneg_of_least_le_of_lt_middle
    {A B C u v w t : ℝ} (h : IsOrderedRootTriple A B C u v w)
    (hut : u ≤ t) (htv : t < v) : 0 ≤ monicCubicEval A B C t := by
  have hfac : monicCubicEval A B C t = (t - u) * (t - v) * (t - w) := by
    simpa [monicCubicEval] using
      (monicCubic_eq_root_factor_of_three_ordered_roots
        (by simpa [monicCubicEval] using h.1)
        (by simpa [monicCubicEval] using h.2.1)
        (by simpa [monicCubicEval] using h.2.2.1)
        h.2.2.2.1 h.2.2.2.2 (t := t))
  rw [hfac]
  have h₁ : 0 ≤ t - u := sub_nonneg.mpr hut
  have h₂ : t - v ≤ 0 := (sub_neg.mpr htv).le
  have h₃ : t - w ≤ 0 := by
    have : t < w := htv.trans h.2.2.2.2
    exact (sub_neg.mpr this).le
  rw [mul_assoc]
  exact mul_nonneg h₁ (mul_nonneg_of_nonpos_of_nonpos h₂ h₃)

private theorem eval_nonpos_of_middle_le_of_lt_greatest
    {A B C u v w t : ℝ} (h : IsOrderedRootTriple A B C u v w)
    (hvt : v ≤ t) (htw : t < w) : monicCubicEval A B C t ≤ 0 := by
  have hfac : monicCubicEval A B C t = (t - u) * (t - v) * (t - w) := by
    simpa [monicCubicEval] using
      (monicCubic_eq_root_factor_of_three_ordered_roots
        (by simpa [monicCubicEval] using h.1)
        (by simpa [monicCubicEval] using h.2.1)
        (by simpa [monicCubicEval] using h.2.2.1)
        h.2.2.2.1 h.2.2.2.2 (t := t))
  rw [hfac]
  have h₁ : 0 ≤ t - u := by
    have : u < t := h.2.2.2.1.trans_le hvt
    exact (sub_pos.mpr this).le
  have h₂ : 0 ≤ t - v := sub_nonneg.mpr hvt
  have h₃ : t - w ≤ 0 := (sub_neg.mpr htw).le
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₁ h₂) h₃

private theorem root_sum_eq_neg_of_isOrderedRootTriple
    {A B C u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
    u + v + w = -A := by
  have huw : u < w := h.2.2.2.1.trans h.2.2.2.2
  exact (monicCubic_vieta_of_three_distinct_roots
    (by simpa [monicCubicEval] using h.1)
    (by simpa [monicCubicEval] using h.2.1)
    (by simpa [monicCubicEval] using h.2.2.1)
    h.2.2.2.1.ne huw.ne h.2.2.2.2.ne).1

private theorem least_lt_of_eval_pos
    {A B C u v w t : ℝ} (h : IsOrderedRootTriple A B C u v w)
    (ht : 0 < monicCubicEval A B C t) : u < t := by
  by_contra! htu
  have hfac : monicCubicEval A B C t = (t - u) * (t - v) * (t - w) := by
    simpa [monicCubicEval] using
      (monicCubic_eq_root_factor_of_three_ordered_roots
        (by simpa [monicCubicEval] using h.1)
        (by simpa [monicCubicEval] using h.2.1)
        (by simpa [monicCubicEval] using h.2.2.1)
        h.2.2.2.1 h.2.2.2.2 (t := t))
  rw [hfac] at ht
  have h₁ : t - u ≤ 0 := sub_nonpos.mpr htu
  have h₂ : t - v ≤ 0 := by
    have : t < v := htu.trans_lt h.2.2.2.1
    exact (sub_neg.mpr this).le
  have h₃ : t - w ≤ 0 := by
    have : t < w := (htu.trans_lt h.2.2.2.1).trans h.2.2.2.2
    exact (sub_neg.mpr this).le
  have hnonpos : (t - u) * (t - v) * (t - w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos h₁ h₂) h₃
  linarith

/-- On a positive ordered-root regime, increasing only the linear coefficient
moves the smallest and largest roots strictly downward and the middle root
strictly upward. -/
theorem monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_pos
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    u₂ < u₁ ∧ v₁ < v₂ ∧ w₂ < w₁ := by
  have hv₁ : 0 < v₁ := hu₁.trans h₁.2.2.2.1
  have hw₁ : 0 < w₁ := hv₁.trans h₁.2.2.2.2
  have hv₂ : 0 < v₂ := hu₂.trans h₂.2.2.2.1
  have hδ : 0 < B₂ - B₁ := sub_pos.mpr hB
  have hvalue₂_of₁ (t : ℝ) (ht : monicCubicEval A B₁ C t = 0) :
      monicCubicEval A B₂ C t = (B₂ - B₁) * t := by
    unfold monicCubicEval at ht ⊢
    linear_combination ht
  have hvalue₁_of₂ (t : ℝ) (ht : monicCubicEval A B₂ C t = 0) :
      monicCubicEval A B₁ C t = -(B₂ - B₁) * t := by
    unfold monicCubicEval at ht ⊢
    linear_combination ht
  have hP₂v₁ : 0 < monicCubicEval A B₂ C v₁ := by
    rw [hvalue₂_of₁ v₁ h₁.2.1]
    exact mul_pos hδ hv₁
  have hP₁u₂ : monicCubicEval A B₁ C u₂ < 0 := by
    rw [hvalue₁_of₂ u₂ h₂.1]
    nlinarith [mul_pos hδ hu₂]
  have hP₂w₁ : 0 < monicCubicEval A B₂ C w₁ := by
    rw [hvalue₂_of₁ w₁ h₁.2.2.1]
    exact mul_pos hδ hw₁
  have hP₁v₂ : monicCubicEval A B₁ C v₂ < 0 := by
    rw [hvalue₁_of₂ v₂ h₂.2.1]
    nlinarith [mul_pos hδ hv₂]
  have hu₂v₁ : u₂ < v₁ := least_lt_of_eval_pos h₂ hP₂v₁
  have hu : u₂ < u₁ := by
    by_contra! hle
    have hnonneg := eval_nonneg_of_least_le_of_lt_middle h₁ hle hu₂v₁
    linarith
  have hw : w₂ < w₁ := by
    by_contra! hle
    have hne : w₁ ≠ w₂ := by
      intro heq
      subst w₂
      rw [h₂.2.2.1] at hP₂w₁
      linarith
    have hlt : w₁ < w₂ := lt_of_le_of_ne hle hne
    have hw₁v₂ : w₁ < v₂ := by
      by_contra! hle'
      have hnonpos := eval_nonpos_of_middle_le_of_lt_greatest h₂ hle' hlt
      linarith
    have hv₁v₂ : v₁ < v₂ := h₁.2.2.2.2.trans hw₁v₂
    have hcontra : v₂ < w₁ := by
      apply greatestRoot_gt_of_eval_neg
        (by simpa [monicCubicEval] using h₁.1)
        (by simpa [monicCubicEval] using h₁.2.1)
        (by simpa [monicCubicEval] using h₁.2.2.1)
        h₁.2.2.2.1 h₁.2.2.2.2 hv₁v₂
      exact hP₁v₂
    linarith
  have hv : v₁ < v₂ := by
    by_contra! hle
    have hsum₁ := root_sum_eq_neg_of_isOrderedRootTriple h₁
    have hsum₂ := root_sum_eq_neg_of_isOrderedRootTriple h₂
    linarith
  exact ⟨hu, hv, hw⟩

/-- On a positive ordered-root regime, increasing the linear coefficient
strictly increases the lower adjacent gap and strictly decreases the upper
adjacent gap. -/
theorem monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_pos
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    v₁ - u₁ < v₂ - u₂ ∧ w₂ - v₂ < w₁ - v₁ := by
  have h := monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_pos hB h₁ h₂ hu₁ hu₂
  constructor <;> linarith [h.1, h.2.1, h.2.2]

/-- On a positive ordered-root regime, increasing the linear coefficient
strictly increases the ratio of the lower adjacent gap to the upper one. -/
theorem monicCubic_ordered_rootGapRatio_lt_of_linearCoefficient_lt_of_pos
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    (v₁ - u₁) / (w₁ - v₁) < (v₂ - u₂) / (w₂ - v₂) := by
  have h := monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_pos hB h₁ h₂ hu₁ hu₂
  have hden₁ : 0 < w₁ - v₁ := sub_pos.mpr h₁.2.2.2.2
  have hden₂ : 0 < w₂ - v₂ := sub_pos.mpr h₂.2.2.2.2
  have hnum₂ : 0 < v₂ - u₂ := sub_pos.mpr h₂.2.2.2.1
  rw [div_lt_div_iff₀ hden₁ hden₂]
  exact (mul_lt_mul_of_pos_right h.1 hden₂).trans
    (mul_lt_mul_of_pos_left h.2 hnum₂)

/-- Reflecting `t ↦ -t` turns the positive-root theorem into the negative-root
regime. Increasing the linear coefficient now moves the outer roots upward
and the middle root downward. -/
theorem monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_neg
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hw₁ : w₁ < 0) (hw₂ : w₂ < 0) :
    u₁ < u₂ ∧ v₂ < v₁ ∧ w₁ < w₂ := by
  have hreflect (B : ℝ) {u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
      IsOrderedRootTriple (-A) B (-C) (-w) (-v) (-u) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have ht := h.2.2.1
      unfold monicCubicEval at ht ⊢
      linear_combination -ht
    · have ht := h.2.1
      unfold monicCubicEval at ht ⊢
      linear_combination -ht
    · have ht := h.1
      unfold monicCubicEval at ht ⊢
      linear_combination -ht
    · linarith [h.2.2.2.2]
    · linarith [h.2.2.2.1]
  have h := monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_pos
    (A := -A) (C := -C) (u₁ := -w₁) (v₁ := -v₁) (w₁ := -u₁)
    (u₂ := -w₂) (v₂ := -v₂) (w₂ := -u₂) hB
    (hreflect B₁ h₁) (hreflect B₂ h₂) (by linarith) (by linarith)
  exact ⟨by linarith [h.2.2], by linarith [h.2.1], by linarith [h.1]⟩

/-- On a negative ordered-root regime, increasing the linear coefficient
strictly decreases the lower adjacent gap and strictly increases the upper
adjacent gap. -/
theorem monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_neg
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hw₁ : w₁ < 0) (hw₂ : w₂ < 0) :
    v₂ - u₂ < v₁ - u₁ ∧ w₁ - v₁ < w₂ - v₂ := by
  have h := monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_neg hB h₁ h₂ hw₁ hw₂
  constructor <;> linarith [h.1, h.2.1, h.2.2]

/-- On a negative ordered-root regime, increasing the linear coefficient
strictly decreases the ratio of the lower adjacent gap to the upper one. -/
theorem monicCubic_ordered_rootGapRatio_lt_of_linearCoefficient_lt_of_neg
    {A B₁ B₂ C u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hB : B₁ < B₂)
    (h₁ : IsOrderedRootTriple A B₁ C u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B₂ C u₂ v₂ w₂)
    (hw₁ : w₁ < 0) (hw₂ : w₂ < 0) :
    (v₂ - u₂) / (w₂ - v₂) < (v₁ - u₁) / (w₁ - v₁) := by
  have h := monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_neg hB h₁ h₂ hw₁ hw₂
  have hden₁ : 0 < w₁ - v₁ := sub_pos.mpr h₁.2.2.2.2
  have hden₂ : 0 < w₂ - v₂ := sub_pos.mpr h₂.2.2.2.2
  have hnum₁ : 0 < v₁ - u₁ := sub_pos.mpr h₁.2.2.2.1
  rw [div_lt_div_iff₀ hden₂ hden₁]
  exact (mul_lt_mul_of_pos_right h.1 hden₁).trans
    (mul_lt_mul_of_pos_left h.2 hnum₁)

/-- A rational positive-root witness: the sum and product of the roots, hence
the quadratic and constant coefficients, stay fixed while the linear
coefficient increases from `14` to `282491 / 19600`. -/
theorem explicit_positive_linearCoefficient_statics :
    ((25 / 28 : ℝ) < 1 ∧ (2 : ℝ) < 49 / 20 ∧ (128 / 35 : ℝ) < 4) ∧
      ((2 - 1 : ℝ) < 49 / 20 - 25 / 28 ∧
        (128 / 35 : ℝ) - 49 / 20 < (4 - 2 : ℝ)) := by
  have h₁ : IsOrderedRootTriple (-7) 14 (-8) 1 2 4 := by
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
  have h₂ : IsOrderedRootTriple (-7) (282491 / 19600) (-8)
      (25 / 28) (49 / 20) (128 / 35) := by
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
  have hroots := monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_pos
    (by norm_num : (14 : ℝ) < 282491 / 19600) h₁ h₂ (by norm_num) (by norm_num)
  have hgaps := monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_pos
    (by norm_num : (14 : ℝ) < 282491 / 19600) h₁ h₂ (by norm_num) (by norm_num)
  exact ⟨hroots, hgaps⟩

/-- The reflected rational witness for the negative-root regime. -/
theorem explicit_negative_linearCoefficient_statics :
    ((-4 : ℝ) < -128 / 35 ∧ (-49 / 20 : ℝ) < -2 ∧ (-1 : ℝ) < -25 / 28) ∧
      ((-49 / 20 : ℝ) - (-128 / 35) < (-2 : ℝ) - (-4) ∧
        (-1 : ℝ) - (-2) < (-25 / 28 : ℝ) - (-49 / 20)) := by
  have h₁ : IsOrderedRootTriple 7 14 8 (-4) (-2) (-1) := by
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
  have h₂ : IsOrderedRootTriple 7 (282491 / 19600) 8
      (-128 / 35) (-49 / 20) (-25 / 28) := by
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
    · norm_num [monicCubicEval]
  have hroots := monicCubic_ordered_roots_lt_of_linearCoefficient_lt_of_neg
    (by norm_num : (14 : ℝ) < 282491 / 19600) h₁ h₂ (by norm_num) (by norm_num)
  have hgaps := monicCubic_ordered_root_gaps_lt_of_linearCoefficient_lt_of_neg
    (by norm_num : (14 : ℝ) < 282491 / 19600) h₁ h₂ (by norm_num) (by norm_num)
  exact ⟨hroots, hgaps⟩

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLinearCoefficientStatics
