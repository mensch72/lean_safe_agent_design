import Trial.Rules.LedgerTwoPersonLargeOffsetExact
import Trial.Rules.LedgerTwoPersonReducedNormalForm

/-!
# The sharp horizon-three saturation threshold

An explicit reduced offer proves that the horizon-three radial value is
strictly larger than the terminal value below `3 / 2`.  Together with the
existing large-offset upper certificate, this gives the exact saturation
threshold.
-/

namespace SafeAgents.Rough.TwoPersonSaturationThree

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonStructure
open SafeAgents.Ledger.TwoPersonNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonLargeOffset
open SafeAgents.Ledger.TwoPersonLargeOffsetExact

noncomputable section

/-- The reduced offer used below the saturation threshold.  If
`p = 1 - 2h/3`, its two continuation values both strictly exceed `h`. -/
noncomputable def saturationVector (p : ℝ) : ReducedVector := ![p, -p ^ 2, 1]

lemma saturationVector_valid {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Valid 1 (saturationVector p) := by
  have hpsq0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hpsq1 : p ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  simp only [Valid, saturationVector, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hp0, hp1, by linarith, by linarith, by norm_num, by norm_num⟩

/-- Every valid reduced horizon-three objective is a lower bound for the
radial value. -/
lemma radialThreeFormula_le_radialValue_three (h : ℝ) (x : ReducedVector)
    (hx : Valid 1 x) : radialThreeFormula h x ≤ radialValue 1 3 h := by
  rw [← vectorValue_two_eq_radialThreeFormula h x]
  change vectorValue (value 1 2) (h, -h) x ≤
    sSup (nextValues 1 (value 1 2) (h, -h))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 (h, -h))
  rw [nextValues_eq_shiftValues 1 (by norm_num)]
  rw [ReducedVector.shiftValues_eq_image_vectorValue]
  exact ⟨x, hx, rfl⟩

/-- The two branches of the explicit reduced offer strictly exceed the
current terminal value when `0 < p ≤ 1` and `h = 3(1-p)/2`. -/
lemma saturationVector_strict {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    3 * (1 - p) / 2 <
      radialThreeFormula (3 * (1 - p) / 2) (saturationVector p) := by
  let h := 3 * (1 - p) / 2
  let q := 1 - p
  let a := -p ^ 2
  let x := h + q * (a - 1) / 2
  let y := h - p * (a - 1) / 2
  let A := q * (a + 1) / 2 + radialTwoFormula 1 x
  let B := -(p * (a + 1) / 2) + radialTwoFormula 1 y
  have hp0 : 0 ≤ p := hp.le
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hh0 : 0 ≤ h := by dsimp [h]; linarith
  have hpsq0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hpsq1 : p ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have hx_eq : x = q * (2 - p ^ 2) / 2 := by
    dsimp [x, h, q, a]
    ring
  have hx0 : 0 ≤ x := by
    rw [hx_eq]
    exact div_nonneg (mul_nonneg hq0 (by linarith)) (by norm_num)
  have hx1 : x ≤ 1 := by
    rw [hx_eq]
    have hp2 : 0 ≤ 2 - p := by linarith
    have hfactor : 0 ≤ p * (2 - p) * (1 + p) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hp0 hp2) (by linarith)) (by norm_num)
    dsimp [q]
    nlinarith
  have hy0 : 0 ≤ y := by
    have hprod : 0 ≤ p * (1 - a) := by
      apply mul_nonneg hp0
      dsimp [a]
      linarith
    dsimp [y]
    nlinarith
  have harg : 3 - 2 * x = (1 + p) ^ 2 - p ^ 3 := by
    rw [hx_eq]
    dsimp [q]
    ring
  have hA_eq : A = h + 2 * (1 + p - Real.sqrt ((1 + p) ^ 2 - p ^ 3)) := by
    dsimp [A]
    rw [radialTwoFormula, abs_of_nonneg hx0]
    simp only [hx1, if_true]
    norm_num only [div_one, mul_one]
    rw [harg, hx_eq]
    dsimp [h, q, a]
    ring
  have hsqrt : Real.sqrt ((1 + p) ^ 2 - p ^ 3) < 1 + p := by
    rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < 1 + p)]
    nlinarith [pow_pos hp 3]
  have hA : h < A := by
    rw [hA_eq]
    linarith
  have hr : y ≤ radialTwoFormula 1 y := by
    have h := abs_le_radialTwoFormula_one y
    rwa [abs_of_nonneg hy0] at h
  have hB_eq : B = h + p ^ 3 + (radialTwoFormula 1 y - y) := by
    dsimp [B, y, a]
    ring
  have hB : h < B := by
    rw [hB_eq]
    nlinarith [pow_pos hp 3]
  simp only [radialThreeFormula, saturationVector, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change h < min A B
  exact lt_min hA hB

/-- The explicit family gives a strict radial deficit throughout the
parametrized interval. -/
lemma strict_radialValue_three_family {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    3 * (1 - p) / 2 < radialValue 1 3 (3 * (1 - p) / 2) :=
  (saturationVector_strict hp hp1).trans_le
    (radialThreeFormula_le_radialValue_three _ _ (saturationVector_valid hp.le hp1))

/-- Below `3/2`, every nonnegative centred state has a strict horizon-three
deficit. -/
theorem lt_radialValue_three_of_nonneg_of_lt_three_half {h : ℝ}
    (hh0 : 0 ≤ h) (hh : h < 3 / 2) : h < radialValue 1 3 h := by
  let p := 1 - 2 * h / 3
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hh_eq : 3 * (1 - p) / 2 = h := by dsimp [p]; ring
  rw [← hh_eq]
  exact strict_radialValue_three_family hp hp1

/-- The strict deficit extends to both signs by evenness. -/
theorem abs_lt_radialValue_three_of_lt_three_half {h : ℝ}
    (hh : |h| < 3 / 2) : |h| < radialValue 1 3 h := by
  by_cases hh0 : 0 ≤ h
  · rw [abs_of_nonneg hh0]
    apply lt_radialValue_three_of_nonneg_of_lt_three_half hh0
    simpa only [abs_of_nonneg hh0] using hh
  · have hneg : h < 0 := lt_of_not_ge hh0
    rw [abs_of_neg hneg]
    have heven : radialValue 1 3 (-h) = radialValue 1 3 h :=
      centerValue_even 1 3 h
    rw [← heven]
    apply lt_radialValue_three_of_nonneg_of_lt_three_half (by linarith)
    rwa [abs_of_neg hneg] at hh

/-- **Exact horizon-three saturation threshold.**  The radial value equals
the terminal absolute value precisely on the large-offset ray. -/
theorem radialValue_three_eq_abs_iff {h : ℝ} :
    radialValue 1 3 h = |h| ↔ 3 / 2 ≤ |h| := by
  constructor
  · intro heq
    by_contra! hlt
    have hstrict := abs_lt_radialValue_three_of_lt_three_half hlt
    linarith
  · exact radialValue_three_eq_of_three_half_le_abs

/-- Positive homogeneity gives the same sharp threshold at every positive
gain bound. -/
theorem radialValue_three_eq_abs_iff_of_pos {G h : ℝ} (hG : 0 < G) :
    radialValue G 3 h = |h| ↔ 3 * G / 2 ≤ |h| := by
  have hscale : radialValue G 3 h = G * radialValue 1 3 (h / G) := by
    simpa only [mul_one, mul_div_cancel₀ h hG.ne'] using
      (radialValue_scale (G := 1) (c := G) (by norm_num) hG 3 (h / G))
  have habs : G * |h / G| = |h| := by
    rw [abs_div, abs_of_pos hG]
    field_simp [hG.ne']
  constructor
  · intro heq
    rw [hscale, ← habs] at heq
    have hu : radialValue 1 3 (h / G) = |h / G| :=
      mul_left_cancel₀ hG.ne' heq
    have hh := (radialValue_three_eq_abs_iff (h := h / G)).1 hu
    rw [abs_div, abs_of_pos hG] at hh
    have hscaled := (le_div_iff₀ hG).1 hh
    convert hscaled using 1
    ring
  · intro hh
    have huThreshold : 3 / 2 ≤ |h / G| := by
      rw [abs_div, abs_of_pos hG]
      apply (le_div_iff₀ hG).2
      convert hh using 1
      ring
    have hu := (radialValue_three_eq_abs_iff (h := h / G)).2 huThreshold
    rw [hscale, hu, habs]

end
end SafeAgents.Rough.TwoPersonSaturationThree
