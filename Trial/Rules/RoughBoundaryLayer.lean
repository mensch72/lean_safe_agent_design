import Trial.Rules.RoughExactSupremum

/-!
# Boundary and piecewise lemmas for the two-action scalar value

These lemmas isolate the elementary part of the exact-cap argument.  On the
admissible domain `pairU` is positive, so `pairValue` is `1` below `pairU = 1`
and is `2 * pairU - 1` above it.  In particular, an exact cap on `pairValue`
is equivalent to the corresponding one-sided cap on `pairU`.
-/

namespace SafeAgents.Rough.BoundaryLayer

open scoped Real
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum

lemma pairU_pos {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    0 < pairU t w := by
  have h := pairU_lower ht hw hw1
  linarith

lemma pairValue_eq_one_of_pairU_bounds {t w : ℝ} (h0 : 0 ≤ pairU t w)
    (h1 : pairU t w ≤ 1) : pairValue t w = 1 := by
  unfold pairValue
  rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
  ring

lemma pairValue_eq_one_of_pairU_le_one {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) (h : pairU t w ≤ 1) : pairValue t w = 1 := by
  exact pairValue_eq_one_of_pairU_bounds (pairU_pos ht hw hw1).le h

lemma pairValue_eq_two_mul_pairU_sub_one_of_one_le {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) (h : 1 ≤ pairU t w) :
    pairValue t w = 2 * pairU t w - 1 := by
  unfold pairValue
  rw [abs_of_nonneg (pairU_pos ht hw hw1).le,
    abs_of_nonpos (by linarith : 1 - pairU t w ≤ 0)]
  ring

lemma pairValue_le_iff_pairU_le {t w C : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) (hC : 1 ≤ C) :
    pairValue t w ≤ C ↔ pairU t w ≤ (C + 1) / 2 := by
  by_cases h : 1 ≤ pairU t w
  · rw [pairValue_eq_two_mul_pairU_sub_one_of_one_le ht hw hw1 h]
    constructor <;> intro h' <;> linarith
  · have hu : pairU t w ≤ 1 := le_of_not_ge h
    rw [pairValue_eq_one_of_pairU_le_one ht hw hw1 hu]
    constructor
    · intro _
      linarith
    · intro _
      exact hC

lemma pairValue_lt_iff_pairU_lt {t w C : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) (hC : 1 < C) :
    pairValue t w < C ↔ pairU t w < (C + 1) / 2 := by
  by_cases h : 1 ≤ pairU t w
  · rw [pairValue_eq_two_mul_pairU_sub_one_of_one_le ht hw hw1 h]
    constructor <;> intro h' <;> linarith
  · have hu : pairU t w ≤ 1 := le_of_not_ge h
    rw [pairValue_eq_one_of_pairU_le_one ht hw hw1 hu]
    constructor
    · intro _
      linarith
    · intro _
      exact hC

/-- The exact scalar cap is equivalent to the boundary value of `pairU`. -/
lemma pairValue_le_yStar_half_iff {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) :
    pairValue t w ≤ yStar / 2 ↔ pairU t w ≤ (yStar + 2) / 4 := by
  have hC : (1 : ℝ) ≤ yStar / 2 := by linarith [two_lt_yStar]
  rw [pairValue_le_iff_pairU_le ht hw hw1 hC]
  constructor <;> intro h <;> linarith

/-- Strict non-attainment of the exact cap is equivalent to a strict `pairU`
bound, with the same boundary constant as `boundaryU_yStar`. -/
lemma pairValue_lt_yStar_half_iff {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) :
    pairValue t w < yStar / 2 ↔ pairU t w < (yStar + 2) / 4 := by
  have hC : (1 : ℝ) < yStar / 2 := by linarith [two_lt_yStar]
  rw [pairValue_lt_iff_pairU_lt ht hw hw1 hC]
  constructor <;> intro h <;> linarith

lemma pairValue_le_yStar_half_iff_boundaryU {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) :
    pairValue t w ≤ yStar / 2 ↔ pairU t w ≤ boundaryU yStar := by
  rw [pairValue_le_yStar_half_iff ht hw hw1, boundaryU_yStar]

lemma pairValue_lt_yStar_half_iff_boundaryU {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) :
    pairValue t w < yStar / 2 ↔ pairU t w < boundaryU yStar := by
  rw [pairValue_lt_yStar_half_iff ht hw hw1, boundaryU_yStar]

/-- At the excluded endpoint `t = 0`, the first coefficient has a simple
rational form. -/
lemma pairU_zero_eq (w : ℝ) : pairU 0 w = 1 / (1 + w) := by
  norm_num [pairU, Real.rpow_one]

lemma pairU_zero_bounds {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    1 / 2 ≤ pairU 0 w ∧ pairU 0 w ≤ 1 := by
  rw [pairU_zero_eq]
  have hden : (0 : ℝ) < 1 + w := by linarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    nlinarith
  · exact (div_le_one hden).2 (by linarith)

/-- The scalar value on the whole excluded endpoint `t = 0` is one. -/
lemma pairValue_zero_eq_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 0 w = 1 := by
  obtain ⟨h0, h1⟩ := pairU_zero_bounds hw hw1
  exact pairValue_eq_one_of_pairU_bounds (by linarith) h1

/-- The boundary value in the `pairU` coordinates. -/
lemma pairValue_boundary (t : ℝ) : pairValue t 1 = 1 :=
  pairValue_one t

lemma pairValue_boundary_lt_yStar_half {t : ℝ} (_ht : 0 < t) :
    pairValue t 1 < yStar / 2 := by
  rw [pairValue_boundary]
  linarith [two_lt_yStar]

/-- Equal positive counts lie on the value-one boundary in the `twoCoeff`
coordinates, including the endpoint `s = 1`. -/
lemma twoCoeffValue_diag {s x : ℝ} (hs : 1 ≤ s) (hx : 0 < x) :
    twoCoeffValue s x x = 1 := by
  by_cases h : s = 1
  · subst s
    exact twoCoeff_one_value hx hx
  · have hs' : 1 < s := lt_of_le_of_ne hs (Ne.symm h)
    have hfirst := (twoCoeff_pairU_ordered hs' hx hx le_rfl).1
    rw [div_self hx.ne', pairU_one_eq_half] at hfirst
    unfold twoCoeffValue
    simp only [hfirst]
    norm_num

end SafeAgents.Rough.BoundaryLayer
