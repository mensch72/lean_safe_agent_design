import Trial.Rules.LedgerTwoPersonLargeOffsetExact
import Trial.Rules.LedgerTwoPersonReducedNormalForm

/-!
# Extremal reduced offers in the large-offset regime

For unit gain and `h ≥ 2`, both horizon-two continuation arguments lie in
their linear regime.  The horizon-three objective consequently collapses to
a one-dimensional expression in the first reduced shift coordinate.  This
gives an exact description of all attaining reduced vectors.
-/

namespace SafeAgents.Rough.TwoPersonExtremalLargeOffset

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonLargeOffsetExact
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector

/-- In the large-offset regime the reduced horizon-three objective is linear
in each continuation branch. -/
theorem radialThreeFormula_largeOffset {h : ℝ} (hh : 2 ≤ h)
    {x : ReducedVector} (hx : Valid 1 x) :
    radialThreeFormula h x =
      h + min ((1 - x 0) * x 1) (-(x 0 * x 1)) := by
  have hp0 : 0 ≤ x 0 := hx.1
  have hp1 : x 0 ≤ 1 := hx.2.1
  have ha0 : -1 ≤ x 1 := by simpa using hx.2.2.1
  have ha1 : x 1 ≤ 1 := by simpa using hx.2.2.2.1
  have hb0 : -1 ≤ x 2 := by simpa using hx.2.2.2.2.1
  have hb1 : x 2 ≤ 1 := by simpa using hx.2.2.2.2.2
  have hq0 : 0 ≤ 1 - x 0 := by linarith
  have hq1 : 1 - x 0 ≤ 1 := by linarith
  have hfalse_prod : 0 ≤ (1 - x 0) * (x 1 - x 2 + 2) :=
    mul_nonneg hq0 (by linarith)
  have hfalse_q : (1 - x 0) * 2 ≤ 2 := by
    simpa using mul_le_mul_of_nonneg_right hq1 (by norm_num : (0 : ℝ) ≤ 2)
  have hfalse : 1 ≤ h + (1 - x 0) * (x 1 - x 2) / 2 := by
    nlinarith
  have htrue_prod : 0 ≤ x 0 * (2 - (x 1 - x 2)) :=
    mul_nonneg hp0 (by linarith)
  have htrue_p : x 0 * 2 ≤ 2 := by
    simpa using mul_le_mul_of_nonneg_right hp1 (by norm_num : (0 : ℝ) ≤ 2)
  have htrue : 1 ≤ h - x 0 * (x 1 - x 2) / 2 := by
    nlinarith
  unfold radialThreeFormula
  rw [radialTwoFormula_one_eq_of_one_le hfalse,
    radialTwoFormula_one_eq_of_one_le htrue]
  have hleft :
      (1 - x 0) * (x 1 + x 2) / 2 +
          (h + (1 - x 0) * (x 1 - x 2) / 2) =
        h + (1 - x 0) * x 1 := by ring
  have hright :
      -(x 0 * (x 1 + x 2) / 2) + (h - x 0 * (x 1 - x 2) / 2) =
        h + -(x 0 * x 1) := by ring
  rw [hleft, hright]
  exact min_add_add_left h ((1 - x 0) * x 1) (-(x 0 * x 1))

/-- No reduced offer exceeds the current larger shortfall when `h ≥ 2`. -/
theorem radialThreeFormula_le_largeOffset {h : ℝ} (hh : 2 ≤ h)
    {x : ReducedVector} (hx : Valid 1 x) : radialThreeFormula h x ≤ h := by
  rw [radialThreeFormula_largeOffset hh hx]
  have hp0 : 0 ≤ x 0 := hx.1
  have hq0 : 0 ≤ 1 - x 0 := by linarith [hx.2.1]
  rcases le_total 0 (x 1) with ha | ha
  · have hnonpos : -(x 0 * x 1) ≤ 0 := by
      exact neg_nonpos.mpr (mul_nonneg hp0 ha)
    have hmin : min ((1 - x 0) * x 1) (-(x 0 * x 1)) ≤ 0 :=
      (min_le_right _ _).trans hnonpos
    linarith
  · have hnonpos : (1 - x 0) * x 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq0 ha
    have hmin : min ((1 - x 0) * x 1) (-(x 0 * x 1)) ≤ 0 :=
      (min_le_left _ _).trans hnonpos
    linarith

/-- At an interior lot probability, a large-offset reduced offer attains the
value exactly on the codimension-one face `x 1 = 0`. -/
theorem radialThreeFormula_eq_largeOffset_interior_iff {h : ℝ} (hh : 2 ≤ h)
    {x : ReducedVector} (hx : Valid 1 x)
    (hp0 : 0 < x 0) (hp1 : x 0 < 1) :
    radialThreeFormula h x = h ↔ x 1 = 0 := by
  constructor
  · intro heq
    rcases lt_trichotomy (x 1) 0 with ha | ha | ha
    · have hq : 0 < 1 - x 0 := by linarith
      have hneg : (1 - x 0) * x 1 < 0 := mul_neg_of_pos_of_neg hq ha
      rw [radialThreeFormula_largeOffset hh hx] at heq
      have hmin : min ((1 - x 0) * x 1) (-(x 0 * x 1)) < 0 :=
        (min_le_left _ _).trans_lt hneg
      linarith
    · exact ha
    · have hpos : 0 < x 0 * x 1 := mul_pos hp0 ha
      rw [radialThreeFormula_largeOffset hh hx] at heq
      have hmin : min ((1 - x 0) * x 1) (-(x 0 * x 1)) < 0 := by
        apply (min_le_right _ _).trans_lt
        linarith
      linarith
  · intro ha
    rw [radialThreeFormula_largeOffset hh hx, ha]
    simp

/-- All large-offset maximizers: either the first shift vanishes, or the lot
is degenerate and the first shift points in the non-improving direction. -/
theorem radialThreeFormula_eq_largeOffset_iff {h : ℝ} (hh : 2 ≤ h)
    {x : ReducedVector} (hx : Valid 1 x) :
    radialThreeFormula h x = h ↔
      x 1 = 0 ∨ (x 0 = 0 ∧ 0 ≤ x 1) ∨ (x 0 = 1 ∧ x 1 ≤ 0) := by
  constructor
  · intro heq
    by_cases ha : x 1 = 0
    · exact Or.inl ha
    by_cases hp0 : x 0 = 0
    · refine Or.inr (Or.inl ⟨hp0, ?_⟩)
      by_contra! haNeg
      rw [radialThreeFormula_largeOffset hh hx] at heq
      simp only [hp0, sub_zero, one_mul, zero_mul, neg_zero] at heq
      rw [min_eq_left haNeg.le] at heq
      linarith
    by_cases hp1 : x 0 = 1
    · refine Or.inr (Or.inr ⟨hp1, ?_⟩)
      by_contra! haPos
      rw [radialThreeFormula_largeOffset hh hx] at heq
      simp only [hp1, sub_self, zero_mul, one_mul] at heq
      rw [min_eq_right (by linarith : -(x 1) ≤ 0)] at heq
      linarith
    · have hp0' : 0 < x 0 := lt_of_le_of_ne hx.1 (Ne.symm hp0)
      have hp1' : x 0 < 1 := lt_of_le_of_ne hx.2.1 hp1
      exact Or.inl ((radialThreeFormula_eq_largeOffset_interior_iff hh hx hp0' hp1').mp heq)
  · rintro (ha | ⟨hp0, ha⟩ | ⟨hp1, ha⟩)
    · rw [radialThreeFormula_largeOffset hh hx, ha]
      simp
    · rw [radialThreeFormula_largeOffset hh hx]
      simp only [hp0, sub_zero, one_mul, zero_mul, neg_zero]
      rw [min_eq_right ha]
      ring
    · rw [radialThreeFormula_largeOffset hh hx]
      simp only [hp1, sub_self, zero_mul, one_mul]
      rw [min_eq_left (by linarith : (0 : ℝ) ≤ -(x 1))]
      ring

/-- The same classification for reduced vectors attaining the exact
large-offset radial value. -/
theorem attaining_reducedThree_largeOffset_iff {h : ℝ} (hh : 2 ≤ h)
    {x : ReducedVector} (hx : Valid 1 x) :
    radialValue 1 3 h = radialThreeFormula h x ↔
      x 1 = 0 ∨ (x 0 = 0 ∧ 0 ≤ x 1) ∨ (x 0 = 1 ∧ x 1 ≤ 0) := by
  rw [radialValue_three_eq_of_three_half_le (by linarith : 3 / 2 ≤ h)]
  exact eq_comm.trans (radialThreeFormula_eq_largeOffset_iff hh hx)

end SafeAgents.Rough.TwoPersonExtremalLargeOffset
