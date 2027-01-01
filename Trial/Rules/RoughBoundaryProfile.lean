import Trial.Rules.RoughRootArithmetic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global maximum of the one-variable boundary profile
-/

namespace SafeAgents.Rough.BoundaryProfile

open Set
open scoped Real
open SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.RootArithmetic

lemma hasDerivAt_exp_neg (y : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
  simpa [id_eq] using (hasDerivAt_id y).neg.exp

lemma hasDerivAt_boundaryU (y : ℝ) :
    HasDerivAt boundaryU
      (Real.exp (-y) ^ 2 * (-rootEq y) / (1 + Real.exp (-y)) ^ 3) y := by
  have he := hasDerivAt_exp_neg y
  have hnum : HasDerivAt (fun z : ℝ => 1 + Real.exp (-z) * (1 + z))
      (-Real.exp (-y) * y) y := by
    convert (he.mul ((hasDerivAt_id y).const_add 1)).const_add 1 using 1
    · simp [id_eq]
    · simp [id_eq]
      ring
  have hden : HasDerivAt (fun z : ℝ => (1 + Real.exp (-z)) ^ 2)
      (2 * (1 + Real.exp (-y)) * (-Real.exp (-y))) y := by
    convert (he.const_add 1).pow 2 using 1 ; simp
  have h := hnum.div hden (show (1 + Real.exp (-y)) ^ 2 ≠ 0 by positivity)
  unfold boundaryU
  convert h using 1
  dsimp [rootEq]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

lemma continuous_boundaryU : Continuous boundaryU := by
  unfold boundaryU
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro y
    positivity

lemma rootEq_neg_of_nonneg_of_lt_yStar {y : ℝ} (hy : 0 ≤ y) (hyStar : y < yStar) :
    rootEq y < 0 := by
  by_cases htwo : 2 ≤ y
  · exact rootEq_neg_of_lt_yStar htwo hyStar
  · have hytwo : y < 2 := lt_of_not_ge htwo
    have hmul : Real.exp y * (y - 2) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos y) (sub_neg.mpr hytwo)
    unfold rootEq
    linarith

lemma deriv_boundaryU_pos {y : ℝ} (hy : 0 ≤ y) (hyStar : y < yStar) :
    0 < deriv boundaryU y := by
  rw [(hasDerivAt_boundaryU y).deriv]
  have hroot := rootEq_neg_of_nonneg_of_lt_yStar hy hyStar
  exact div_pos (mul_pos (by positivity) (neg_pos.mpr hroot)) (by positivity)

lemma deriv_boundaryU_neg {y : ℝ} (hyStar : yStar < y) :
    deriv boundaryU y < 0 := by
  rw [(hasDerivAt_boundaryU y).deriv]
  have hroot := rootEq_pos_of_yStar_lt hyStar
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hroot)) (by positivity)

lemma strictMonoOn_boundaryU_left : StrictMonoOn boundaryU (Icc 0 yStar) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 yStar) continuous_boundaryU.continuousOn
  intro y hy
  rw [interior_Icc] at hy
  exact deriv_boundaryU_pos hy.1.le hy.2

lemma strictAntiOn_boundaryU_right : StrictAntiOn boundaryU (Ici yStar) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici yStar) continuous_boundaryU.continuousOn
  intro y hy
  rw [interior_Ici] at hy
  exact deriv_boundaryU_neg hy

lemma boundaryU_lt_boundaryU_yStar {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ yStar) :
    boundaryU y < boundaryU yStar := by
  have hyStar0 : 0 ≤ yStar := by linarith [two_lt_yStar]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_boundaryU_left ⟨hy, hlt.le⟩ ⟨hyStar0, le_rfl⟩ hlt
  · exact strictAntiOn_boundaryU_right (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

lemma boundaryU_le_boundaryU_yStar {y : ℝ} (hy : 0 ≤ y) :
    boundaryU y ≤ boundaryU yStar := by
  by_cases h : y = yStar
  · subst y
    exact le_rfl
  · exact (boundaryU_lt_boundaryU_yStar hy h).le

lemma boundaryU_le_max {y : ℝ} (hy : 0 ≤ y) :
    boundaryU y ≤ (yStar + 2) / 4 := by
  rw [← boundaryU_yStar]
  exact boundaryU_le_boundaryU_yStar hy

lemma boundaryU_lt_max {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ yStar) :
    boundaryU y < (yStar + 2) / 4 := by
  rw [← boundaryU_yStar]
  exact boundaryU_lt_boundaryU_yStar hy hne

lemma eq_yStar_of_boundaryU_eq {y : ℝ} (hy : 0 ≤ y)
    (h : boundaryU y = boundaryU yStar) : y = yStar := by
  by_contra hne
  exact (boundaryU_lt_boundaryU_yStar hy hne).ne h

lemma boundaryValue_le_yStar_half {y : ℝ} (hy : 0 ≤ y) :
    boundaryValue y ≤ yStar / 2 := by
  rw [boundaryValue_eq_two_boundaryU_sub_one]
  linarith [boundaryU_le_max hy]

lemma boundaryValue_lt_yStar_half {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ yStar) :
    boundaryValue y < yStar / 2 := by
  rw [boundaryValue_eq_two_boundaryU_sub_one]
  linarith [boundaryU_lt_max hy hne]

end SafeAgents.Rough.BoundaryProfile
