import Trial.Rules.LedgerTwoPersonCenteredThreeBranch
import Trial.Rules.LedgerTwoPersonCenteredThreeCases


/-!
# The exact horizon-three radial value at `h = 1/2`

Proves the sharp upper bound `radialValue 1 3 (1 / 2) ≤ (7 - sqrt 31) / 2`
and, together with the lower bound `centeredThreeConstant_le_value_three_half_unit`
from `LedgerTwoPersonCenteredThree`, the equality
`radialValue 1 3 (1 / 2) = (7 - sqrt 31) / 2`.

The proof uses `obj_oriented_bound` from `LedgerTwoPersonCenteredThreeUpper`
to reduce the objective to the two scalar values `negC1` and `negC3` in the
oriented `(p, Δ)` coordinates, splits on the sign of the first radial argument
and uses the branch certificates from `LedgerTwoPersonCenteredThreeBranch`
and `LedgerTwoPersonCenteredThreeCases`.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredThreeExact

open SafeAgents.Ledger.TwoPersonCenteredThreeUpper
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector
open SafeAgents.Ledger.TwoPersonCenteredThree

noncomputable section

local notation "R" => Real.sqrt 31
local notation "C" => (7 - Real.sqrt 31) / 2

lemma sqrt31_sq : R ^ 2 = 31 := Real.sq_sqrt (by norm_num)

lemma sqrt31_le_39_div_seven : R ≤ 39 / 7 := by
  have h := Real.sqrt_le_sqrt (show (31 : ℝ) ≤ (39 / 7) ^ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 7)] at h

lemma five_sevenths_le_constant : (5 / 7 : ℝ) ≤ C := by
  linarith [sqrt31_le_39_div_seven]

noncomputable def rq (X : ℝ) : ℝ := (X ^ 2 - 4 * X + 5) / 2

noncomputable def negCross (X : ℝ) : ℝ :=
  (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
    60 * X ^ 2 + 88 * X - 52) /
    (2 * (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20))

noncomputable def y0 (X : ℝ) : ℝ := 1 + X - X ^ 2 / 2

noncomputable def negC3 (X Y : ℝ) : ℝ :=
  let M := 6 - X ^ 2 - Y ^ 2
  ((2 - Y ^ 2) * (X ^ 2 - 4 * X + 5) + (4 - X ^ 2) * (Y ^ 2 - 4 * Y + 5)) / (2 * M)

noncomputable def negC1 (X Y : ℝ) : ℝ :=
  let M := 6 - X ^ 2 - Y ^ 2
  ((X ^ 2 - 4 * X + 5) * M + (4 - X ^ 2) * (2 - M)) / (2 * M)

lemma negCross_eq_negActive (X : ℝ)
    (hDen : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negCross X = SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negActive X := by
  rw [SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negActive_eq X hDen]
  rfl

lemma r_eq_rq_of_nonneg {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    r h = rq (Real.sqrt (3 - 2 * h)) := by
  rw [r_eq_of_nonneg_of_le h0 h1]
  unfold rq
  have hs : (Real.sqrt (3 - 2 * h)) ^ 2 = 3 - 2 * h := Real.sq_sqrt (by linarith)
  nlinarith

lemma negC3_y0_eq (X : ℝ)
    (hDen : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negC3 X (y0 X) = negCross X := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hD : D ≠ 0 := by simpa [D] using hDen
  have hM : 6 - X ^ 2 - (y0 X) ^ 2 = -D / 4 := by
    dsimp [D, y0]
    ring
  have hmain : negC3 X (y0 X) =
      (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) / (2 * D) := by
    unfold negC3
    dsimp only
    rw [hM]
    dsimp only [y0]
    field_simp [hD]
    ring
  rw [hmain]
  unfold negCross
  rfl

lemma negC1_y0_eq (X : ℝ)
    (hDen : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negC1 X (y0 X) = negCross X := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hD : D ≠ 0 := by simpa [D] using hDen
  have hM : 6 - X ^ 2 - (y0 X) ^ 2 = -D / 4 := by
    dsimp [D, y0]
    ring
  have hmain : negC1 X (y0 X) =
      (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) / (2 * D) := by
    unfold negC1
    dsimp only
    rw [hM]
    field_simp [hD]
    ring
  rw [hmain]
  unfold negCross
  rfl

lemma Qmax_nonpos (X : ℝ) (hlo : (7 / 5 : ℝ) ≤ X) (hhi : X ≤ 7 / 4) :
    X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X - 106 / 7 ≤ 0 := by
  have h1 : 0 ≤ X - 7 / 5 := by linarith
  have h2 : 0 ≤ 7 / 4 - X := by linarith
  have hid : -(X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X - 106 / 7) =
      (2684928 * (7 / 4 - X) ^ 4 +
        8444160 * (X - 7 / 5) * (7 / 4 - X) ^ 3 +
        9502800 * (X - 7 / 5) ^ 2 * (7 / 4 - X) ^ 2 +
        4336000 * (X - 7 / 5) ^ 3 * (7 / 4 - X) +
        575625 * (X - 7 / 5) ^ 4) / 16807 := by
    ring
  have hpos : 0 ≤ (2684928 * (7 / 4 - X) ^ 4 +
        8444160 * (X - 7 / 5) * (7 / 4 - X) ^ 3 +
        9502800 * (X - 7 / 5) ^ 2 * (7 / 4 - X) ^ 2 +
        4336000 * (X - 7 / 5) ^ 3 * (7 / 4 - X) +
        575625 * (X - 7 / 5) ^ 4) / 16807 := by
    positivity
  linarith

lemma negQ_nonpos {X Y : ℝ} (hXlo : (7 / 5 : ℝ) ≤ X) (hXhi : X ≤ 7 / 4)
    (hYhi : Y ≤ 10 / 7) :
    X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X + 2 * Y - 18 ≤ 0 := by
  have hQ := Qmax_nonpos X hXlo hXhi
  linarith

lemma negC3_diff_eq (X Y : ℝ)
    (hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0)
    (hM0ne : 6 - X ^ 2 - (y0 X) ^ 2 ≠ 0)
    (hDne : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negC3 X Y - negC3 X (y0 X) =
      (-2 * (X - 2) * (X + 2) * (X ^ 2 - 2 * X + 2 * Y - 2) *
        (X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X + 2 * Y - 18)) /
      (2 * (X ^ 2 + Y ^ 2 - 6) * (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20)) := by
  have hM0ne' : (6 - X ^ 2 - y0 X ^ 2) = 6 - X ^ 2 - (y0 X) ^ 2 := rfl
  have hMne2 : (2 : ℝ) * (6 - X ^ 2 - Y ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hMne
  have hM0ne2 : (2 : ℝ) * (6 - X ^ 2 - (y0 X) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hM0ne
  have hRne : (2 : ℝ) * (X ^ 2 + Y ^ 2 - 6) *
      (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      intro h
      apply hMne
      linarith
    · exact hDne
  unfold negC3
  dsimp only
  rw [div_sub_div _ _ hMne2 hM0ne2]
  rw [div_eq_div_iff (mul_ne_zero hMne2 hM0ne2) hRne]
  dsimp only [y0]
  ring

lemma negC1_diff_eq (X Y : ℝ)
    (hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0)
    (hM0ne : 6 - X ^ 2 - (y0 X) ^ 2 ≠ 0)
    (hDne : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negC1 X Y - negC1 X (y0 X) =
      (2 * (X - 2) * (X + 2) * (X ^ 2 - 2 * X - 2 * Y - 2) *
        (X ^ 2 - 2 * X + 2 * Y - 2)) /
      (2 * (X ^ 2 + Y ^ 2 - 6) * (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20)) := by
  have hMne2 : (2 : ℝ) * (6 - X ^ 2 - Y ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hMne
  have hM0ne2 : (2 : ℝ) * (6 - X ^ 2 - (y0 X) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hM0ne
  have hRne : (2 : ℝ) * (X ^ 2 + Y ^ 2 - 6) *
      (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      intro h
      apply hMne
      linarith
    · exact hDne
  unfold negC1
  dsimp only
  rw [div_sub_div _ _ hMne2 hM0ne2]
  rw [div_eq_div_iff (mul_ne_zero hMne2 hM0ne2) hRne]
  dsimp only [y0]
  ring

lemma negC3_le_of_y0_le {X Y : ℝ}
    (hXlo : (7 / 5 : ℝ) ≤ X) (hXhi : X ≤ 7 / 4)
    (hYlo : 1 ≤ Y) (hYhi : Y ≤ 10 / 7) (hy : y0 X ≤ Y) :
    negC3 X Y ≤ negC3 X (y0 X) := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hDneg : D < 0 := by
    have h := SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negative_denominator_pos X hXlo hXhi
    dsimp [D]
    linarith
  have hDne : D ≠ 0 := ne_of_lt hDneg
  have hMpos : 0 < 6 - X ^ 2 - Y ^ 2 := by
    have hX2 : X ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hXlo, hXhi]
    have hY2 : Y ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by nlinarith [hYlo, hYhi]
    nlinarith
  have hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0 := ne_of_gt hMpos
  have hM0eq : 6 - X ^ 2 - (y0 X) ^ 2 = -D / 4 := by
    dsimp [D, y0]; ring
  have hM0pos : 0 < 6 - X ^ 2 - (y0 X) ^ 2 := by rw [hM0eq]; linarith
  have hM0ne : 6 - X ^ 2 - (y0 X) ^ 2 ≠ 0 := ne_of_gt hM0pos
  have hdiff := negC3_diff_eq X Y hMne hM0ne (by simpa [D] using hDne)
  have hQ := negQ_nonpos (Y := Y) hXlo hXhi hYhi
  have hA : 0 ≤ -2 * (X - 2) * (X + 2) := by nlinarith [hXlo, hXhi]
  have hB : 0 ≤ X ^ 2 - 2 * X + 2 * Y - 2 := by
    have : y0 X = 1 + X - X ^ 2 / 2 := rfl
    linarith
  have hnum : (-2 * (X - 2) * (X + 2)) * (X ^ 2 - 2 * X + 2 * Y - 2) *
      (X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X + 2 * Y - 18) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA hB) hQ
  have hdenpos : 0 < 2 * (X ^ 2 + Y ^ 2 - 6) * D := by
    have hX2 : X ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hXlo, hXhi]
    have hY2 : Y ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by nlinarith [hYlo, hYhi]
    have h1 : X ^ 2 + Y ^ 2 - 6 < 0 := by nlinarith
    have : 2 * (X ^ 2 + Y ^ 2 - 6) * D > 0 := by
      have := mul_pos_of_neg_of_neg h1 hDneg
      nlinarith
    exact this
  have hdiv : (-2 * (X - 2) * (X + 2) * (X ^ 2 - 2 * X + 2 * Y - 2) *
        (X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 10 * X + 2 * Y - 18)) /
        (2 * (X ^ 2 + Y ^ 2 - 6) * D) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hdenpos.le
    simpa [mul_assoc] using hnum
  linarith [hdiff]

lemma negC1_le_of_y0_le {X Y : ℝ}
    (hXlo : (7 / 5 : ℝ) ≤ X) (hXhi : X ≤ 7 / 4)
    (hYlo : 1 ≤ Y) (hYhi : Y ≤ 10 / 7) (hy : Y ≤ y0 X) :
    negC1 X Y ≤ negC1 X (y0 X) := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hDneg : D < 0 := by
    have h := SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negative_denominator_pos X hXlo hXhi
    dsimp [D]
    linarith
  have hDne : D ≠ 0 := ne_of_lt hDneg
  have hMpos : 0 < 6 - X ^ 2 - Y ^ 2 := by
    have hX2 : X ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hXlo, hXhi]
    have hY2 : Y ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by nlinarith [hYlo, hYhi]
    nlinarith
  have hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0 := ne_of_gt hMpos
  have hM0eq : 6 - X ^ 2 - (y0 X) ^ 2 = -D / 4 := by
    dsimp [D, y0]; ring
  have hM0pos : 0 < 6 - X ^ 2 - (y0 X) ^ 2 := by rw [hM0eq]; linarith
  have hM0ne : 6 - X ^ 2 - (y0 X) ^ 2 ≠ 0 := ne_of_gt hM0pos
  have hdiff := negC1_diff_eq X Y hMne hM0ne (by simpa [D] using hDne)
  have hA : 2 * (X - 2) * (X + 2) ≤ 0 := by nlinarith [hXlo, hXhi]
  have hB : X ^ 2 - 2 * X - 2 * Y - 2 ≤ 0 := by nlinarith [hXlo, hXhi, hYlo]
  have hC : X ^ 2 - 2 * X + 2 * Y - 2 ≤ 0 := by
    have : y0 X = 1 + X - X ^ 2 / 2 := rfl
    linarith
  have hnum : (2 * (X - 2) * (X + 2)) * (X ^ 2 - 2 * X - 2 * Y - 2) *
      (X ^ 2 - 2 * X + 2 * Y - 2) ≤ 0 := by
    have hAB : 0 ≤ (2 * (X - 2) * (X + 2)) * (X ^ 2 - 2 * X - 2 * Y - 2) :=
      mul_nonneg_of_nonpos_of_nonpos hA hB
    exact mul_nonpos_of_nonneg_of_nonpos hAB hC
  have hdenpos : 0 < 2 * (X ^ 2 + Y ^ 2 - 6) * D := by
    have hX2 : X ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hXlo, hXhi]
    have hY2 : Y ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by nlinarith [hYlo, hYhi]
    have h1 : X ^ 2 + Y ^ 2 - 6 < 0 := by nlinarith
    have := mul_pos_of_neg_of_neg h1 hDneg
    nlinarith
  have hdiv : (2 * (X - 2) * (X + 2) * (X ^ 2 - 2 * X - 2 * Y - 2) *
        (X ^ 2 - 2 * X + 2 * Y - 2)) /
        (2 * (X ^ 2 + Y ^ 2 - 6) * D) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hdenpos.le
    simpa [mul_assoc] using hnum
  linarith [hdiff]

lemma r_eq_poly_of_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    r t = ((Real.sqrt (3 - 2 * t)) ^ 2 - 4 * Real.sqrt (3 - 2 * t) + 5) / 2 := by
  rw [r_eq_rq_of_nonneg h0 h1]
  rfl

lemma r_eq_poly_of_nonpos {h : ℝ} (hlo : -1 / 2 ≤ h) (hhi : h ≤ 0) :
    r h = ((Real.sqrt (3 + 2 * h)) ^ 2 - 4 * Real.sqrt (3 + 2 * h) + 5) / 2 := by
  have ht0 : 0 ≤ -h := by linarith
  have ht1 : -h ≤ 1 := by linarith
  have hrneg : r h = r (-h) := by simpa using r_neg (-h)
  rw [hrneg, r_eq_poly_of_nonneg ht0 ht1]
  have hs : 3 - 2 * (-h) = 3 + 2 * h := by ring
  rw [hs]

lemma neg_region_sqrt_bounds_left {h : ℝ} (hlo : -1 / 2 ≤ h) (hhi : h ≤ 0) :
    (7 / 5 : ℝ) ≤ Real.sqrt (3 + 2 * h) ∧ Real.sqrt (3 + 2 * h) ≤ 7 / 4 := by
  have harg0 : 0 ≤ 3 + 2 * h := by linarith
  constructor
  · apply (Real.le_sqrt (by norm_num) harg0).2
    nlinarith
  · have h := Real.sqrt_le_sqrt (show 3 + 2 * h ≤ (7 / 4 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)] at h

lemma neg_region_sqrt_bounds_right {h : ℝ} (hlo : 1 / 2 ≤ h) (hhi : h ≤ 1) :
    1 ≤ Real.sqrt (3 - 2 * h) ∧ Real.sqrt (3 - 2 * h) ≤ 10 / 7 := by
  have harg0 : 0 ≤ 3 - 2 * h := by linarith
  constructor
  · apply (Real.le_sqrt (by norm_num) harg0).2
    nlinarith
  · have h := Real.sqrt_le_sqrt (show 3 - 2 * h ≤ (10 / 7 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 7)] at h

lemma negC3_eq_of_params {p h1 h2 X Y : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hXsq : X ^ 2 = 3 + 2 * h1)
    (hYsq : Y ^ 2 = 3 - 2 * h2)
    (hmean : p * h1 + (1 - p) * h2 = 1 / 2)
    (hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0)
    (hr1 : r h1 = (X ^ 2 - 4 * X + 5) / 2)
    (hr2 : r h2 = (Y ^ 2 - 4 * Y + 5) / 2) :
    p * r h1 + (1 - p) * r h2 = negC3 X Y := by
  have h6 : 6 - X ^ 2 - Y ^ 2 = 2 * (h2 - h1) := by
    rw [hXsq, hYsq]
    ring
  have hpM : p * (6 - X ^ 2 - Y ^ 2) = 2 - Y ^ 2 := by
    rw [h6]
    nlinarith [hmean, hYsq]
  have hqM : (1 - p) * (6 - X ^ 2 - Y ^ 2) = 4 - X ^ 2 := by
    rw [h6]
    nlinarith [hmean, hXsq]
  unfold negC3
  dsimp only
  rw [hr1, hr2]
  have hMne2 : (2 : ℝ) * (6 - X ^ 2 - Y ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hMne
  rw [eq_div_iff hMne2]
  linear_combination (2 : ℝ) * ((X ^ 2 - 4 * X + 5) / 2 * hpM +
    (Y ^ 2 - 4 * Y + 5) / 2 * hqM)


lemma negC1_eq_of_params {p h1 h2 X Y : ℝ}
    (hXsq : X ^ 2 = 3 + 2 * h1)
    (hYsq : Y ^ 2 = 3 - 2 * h2)
    (hmean : p * h1 + (1 - p) * h2 = 1 / 2)
    (hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0)
    (hr1 : r h1 = (X ^ 2 - 4 * X + 5) / 2) :
    r h1 + (1 - p) * (1 + h1 - h2) = negC1 X Y := by
  have h6 : 6 - X ^ 2 - Y ^ 2 = 2 * (h2 - h1) := by
    rw [hXsq, hYsq]
    ring
  have hqM : (1 - p) * (6 - X ^ 2 - Y ^ 2) = 4 - X ^ 2 := by
    rw [h6]
    nlinarith [hmean, hXsq]
  have hdelta : 1 + h1 - h2 = 1 - (6 - X ^ 2 - Y ^ 2) / 2 := by
    rw [h6]
    ring
  have hMne2 : (2 : ℝ) * (6 - X ^ 2 - Y ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hMne
  unfold negC1
  dsimp only
  rw [hr1, hdelta]
  rw [eq_div_iff hMne2]
  linear_combination (2 - (6 - X ^ 2 - Y ^ 2)) * hqM

lemma negative_case_min_le {p h1 h2 : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1lo : -1 / 2 ≤ h1) (h1neg : h1 < 0)
    (h2half : 1 / 2 ≤ h2) (h2one : h2 ≤ 1)
    (hmean : p * h1 + (1 - p) * h2 = 1 / 2) :
    min (r h1 + (1 - p) * (1 + h1 - h2)) (p * r h1 + (1 - p) * r h2) ≤ C := by
  let X : ℝ := Real.sqrt (3 + 2 * h1)
  let Y : ℝ := Real.sqrt (3 - 2 * h2)
  have hXsq : X ^ 2 = 3 + 2 * h1 := by
    dsimp [X]
    exact Real.sq_sqrt (by linarith)
  have hYsq : Y ^ 2 = 3 - 2 * h2 := by
    dsimp [Y]
    exact Real.sq_sqrt (by linarith)
  have hXb := neg_region_sqrt_bounds_left h1lo (le_of_lt h1neg)
  have hYb := neg_region_sqrt_bounds_right h2half h2one
  have hDneg : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 < 0 := by
    have h := SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negative_denominator_pos X hXb.1 hXb.2
    linarith
  have hDne : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0 := ne_of_lt hDneg
  have hMpos : 0 < 6 - X ^ 2 - Y ^ 2 := by
    have hX2 : X ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith [hXb.1, hXb.2]
    have hY2 : Y ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by nlinarith [hYb.1, hYb.2]
    nlinarith
  have hMne : 6 - X ^ 2 - Y ^ 2 ≠ 0 := ne_of_gt hMpos
  have hr1 : r h1 = (X ^ 2 - 4 * X + 5) / 2 := by
    have h := r_eq_poly_of_nonpos h1lo (le_of_lt h1neg)
    simpa [X] using h
  have hr2 : r h2 = (Y ^ 2 - 4 * Y + 5) / 2 := by
    have h := r_eq_poly_of_nonneg (show 0 ≤ h2 by linarith) h2one
    simpa [Y] using h
  have hC1eq : r h1 + (1 - p) * (1 + h1 - h2) = negC1 X Y :=
    negC1_eq_of_params hXsq hYsq hmean hMne hr1
  have hC3eq : p * r h1 + (1 - p) * r h2 = negC3 X Y :=
    negC3_eq_of_params hp0 hp1 hXsq hYsq hmean hMne hr1 hr2
  have hbound := SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negActive_le_constant X hXb.1 hXb.2
  by_cases hy : y0 X ≤ Y
  · have h3 := negC3_le_of_y0_le hXb.1 hXb.2 hYb.1 hYb.2 hy
    have hle : negC3 X Y ≤ C := by
      calc negC3 X Y ≤ negC3 X (y0 X) := h3
        _ = negCross X := negC3_y0_eq X hDne
        _ = SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negActive X := negCross_eq_negActive X hDne
        _ ≤ C := hbound
    exact (min_le_right _ _).trans (by rw [hC3eq]; exact hle)
  · have hy' : Y ≤ y0 X := le_of_not_ge hy
    have h1le := negC1_le_of_y0_le hXb.1 hXb.2 hYb.1 hYb.2 hy'
    have hle : negC1 X Y ≤ C := by
      calc negC1 X Y ≤ negC1 X (y0 X) := h1le
        _ = negCross X := negC1_y0_eq X hDne
        _ = SafeAgents.Ledger.TwoPersonCenteredThreeBranch.negActive X := negCross_eq_negActive X hDne
        _ ≤ C := hbound
    exact (min_le_left _ _).trans (by rw [hC1eq]; exact hle)

lemma oriented_eq_min {p A B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : p * A + (1 - p) * B = 1 / 2) :
    ψ A + (1 - p) * min (ψ B - ψ A) 1 - 1 / 2 =
      min (r A + (1 - p) * (1 + A - B)) (p * r A + (1 - p) * r B) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  by_cases hE : ψ B - ψ A ≤ 1
  · have hexpr : ψ A + (1 - p) * min (ψ B - ψ A) 1 - 1 / 2 =
        p * r A + (1 - p) * r B := by
      rw [min_eq_left hE]
      unfold ψ
      linarith [hmean]
    have hle : p * r A + (1 - p) * r B ≤ r A + (1 - p) * (1 + A - B) := by
      have hdiff : r A + (1 - p) * (1 + A - B) - (p * r A + (1 - p) * r B) =
          (1 - p) * (1 + A - B - (r B - r A)) := by ring
      have hnonneg : 0 ≤ 1 + A - B - (r B - r A) := by
        have := hE
        unfold ψ at this
        linarith
      have := mul_nonneg hq0 hnonneg
      linarith [hdiff]
    rw [hexpr, min_eq_right hle]
  · have hE' : 1 ≤ ψ B - ψ A := le_of_not_ge hE
    have hexpr : ψ A + (1 - p) * min (ψ B - ψ A) 1 - 1 / 2 =
        r A + (1 - p) * (1 + A - B) := by
      rw [min_eq_right hE']
      unfold ψ
      linarith [hmean]
    have hle : r A + (1 - p) * (1 + A - B) ≤ p * r A + (1 - p) * r B := by
      have hdiff : p * r A + (1 - p) * r B - (r A + (1 - p) * (1 + A - B)) =
          (1 - p) * (r B - r A - (1 + A - B)) := by ring
      have hnonneg : 0 ≤ r B - r A - (1 + A - B) := by
        have := hE'
        unfold ψ at this
        linarith
      have := mul_nonneg hq0 hnonneg
      linarith [hdiff]
    rw [hexpr, min_eq_left hle]

lemma oriented_two_var_bound {p s Δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hs : |s| ≤ 1 - Δ) :
    obj p (s - Δ) (s + Δ) ≤ C := by
  let A : ℝ := 1 / 2 - (1 - p) * Δ
  let B : ℝ := 1 / 2 + p * Δ
  have hmean : p * A + (1 - p) * B = 1 / 2 := by
    dsimp [A, B]
    ring
  have hobj : obj p (s - Δ) (s + Δ) ≤
      ψ A + (1 - p) * min (ψ B - ψ A) 1 - 1 / 2 := by
    have h := obj_oriented_bound hp0 hp1 hΔ0 hΔ1 hs
    have hA : 1 / 2 - (1 - p) * Δ = A := rfl
    have hB : 1 / 2 + p * Δ = B := rfl
    simpa [A, B] using h
  have hmin : min (r A + (1 - p) * (1 + A - B)) (p * r A + (1 - p) * r B) ≤ C := by
    have hAhalf : A ≤ 1 / 2 := by dsimp [A]; nlinarith [hp0, hp1, hΔ0]
    have hAlo : -1 / 2 ≤ A := by dsimp [A]; nlinarith [hp0, hp1, hΔ1]
    have hBhalf : 1 / 2 ≤ B := by dsimp [B]; nlinarith [hp0, hΔ0]
    have hBhi : B ≤ 3 / 2 := by dsimp [B]; nlinarith [hp1, hΔ1]
    by_cases hA0 : 0 ≤ A
    · by_cases hB1 : B ≤ 1
      · by_cases hcross : r B - r A ≤ 1 + A - B
        · have h3 := SafeAgents.Ledger.TwoPersonCenteredThreeCases.positive_cross_case
            hp0 hp1 hA0 hAhalf hBhalf hB1 hmean hcross
          exact (min_le_right _ _).trans h3
        · have hboundary : 1 + A - B ≤ r B - r A := le_of_not_ge hcross
          have h1 := SafeAgents.Ledger.TwoPersonCenteredThreeCases.positive_boundary_case
            hp0 hp1 hA0 hAhalf hBhalf hB1 hmean hboundary
          exact (min_le_left _ _).trans h1
      · have hBge : 1 ≤ B := le_of_lt (lt_of_not_ge hB1)
        by_cases hcross : r B - r A ≤ 1 + A - B
        · have h3 := SafeAgents.Ledger.TwoPersonCenteredThreeCases.saturated_cross_case
            hp0 hp1 hA0 hAhalf hBge hmean hcross
          exact (min_le_right _ _).trans h3
        · have hboundary : 1 + A - B ≤ r B - r A := le_of_not_ge hcross
          have h1 := SafeAgents.Ledger.TwoPersonCenteredThreeCases.saturated_boundary_case
            hp0 hp1 hA0 hAhalf hBge hmean hboundary
          exact (min_le_left _ _).trans h1
    · have hAneg : A < 0 := lt_of_not_ge hA0
      have hp_lt : p < 1 / 2 := by
        have h1 : (1 - p) * Δ > 1 / 2 := by dsimp [A] at hAneg; linarith
        have hle : (1 - p) * Δ ≤ 1 - p := by nlinarith [hp1, hΔ1]
        linarith
      have hBle : B ≤ 1 := by
        have hpΔ : p * Δ ≤ p := by nlinarith [hp0, hΔ1]
        dsimp [B]
        linarith
      exact negative_case_min_le hp0 hp1 hAlo hAneg hBhalf hBle hmean
  refine hobj.trans ?_
  rw [oriented_eq_min hp0 hp1 hmean]
  exact hmin

theorem radialValue_three_half_le_centeredThreeConstant :
    radialValue 1 3 (1 / 2) ≤ (7 - Real.sqrt 31) / 2 := by
  obtain ⟨x, hx, hrad, _hmax⟩ :=
    SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector.exists_maximal_radialThreeFormula (1 / 2)
  have hp0 : 0 ≤ x 0 := hx.1
  have hp1 : x 0 ≤ 1 := hx.2.1
  have ha0 : -1 ≤ x 1 := hx.2.2.1
  have ha1 : x 1 ≤ 1 := hx.2.2.2.1
  have hb0 : -1 ≤ x 2 := hx.2.2.2.2.1
  have hb1 : x 2 ≤ 1 := hx.2.2.2.2.2
  have hdiamond := diamond_of_valid hp0 hp1 ha0 ha1 hb0 hb1
  have hobj : radialThreeFormula (1 / 2) x = obj (x 0) (x 1) (x 2) :=
    (obj_eq_radialThreeFormula x).symm
  rw [hrad, hobj]
  by_cases hd : 0 ≤ (x 2 - x 1) / 2
  · have habs : |(x 1 - x 2) / 2| = (x 2 - x 1) / 2 := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hdle : (x 2 - x 1) / 2 ≤ 1 := by
      have := hdiamond
      rw [habs] at this
      linarith
    have hs : |(x 1 + x 2) / 2| ≤ 1 - (x 2 - x 1) / 2 := by
      have := hdiamond
      rw [habs] at this
      linarith
    have h := oriented_two_var_bound (p := x 0) (s := (x 1 + x 2) / 2)
      (Δ := (x 2 - x 1) / 2) hp0 hp1 hd hdle hs
    convert h using 2 <;> ring
  · have hdneg : (x 2 - x 1) / 2 < 0 := lt_of_not_ge hd
    have hd'0 : 0 ≤ (x 1 - x 2) / 2 := by linarith
    have habs : |(x 1 - x 2) / 2| = (x 1 - x 2) / 2 := abs_of_nonneg hd'0
    have hdle : (x 1 - x 2) / 2 ≤ 1 := by
      have := hdiamond
      rw [habs] at this
      linarith
    have hs : |(-(x 1 + x 2) / 2)| ≤ 1 - (x 1 - x 2) / 2 := by
      have hadd : -(x 1 + x 2) / 2 = -((x 1 + x 2) / 2) := by ring
      rw [hadd, abs_neg]
      have := hdiamond
      rw [habs] at this
      linarith
    have hp'0 : 0 ≤ 1 - x 0 := by linarith
    have hp'1 : 1 - x 0 ≤ 1 := by linarith
    have h := oriented_two_var_bound (p := 1 - x 0) (s := -(x 1 + x 2) / 2)
      (Δ := (x 1 - x 2) / 2) hp'0 hp'1 hd'0 hdle hs
    have hsym : obj (x 0) (x 1) (x 2) = obj (1 - x 0) (-x 1) (-x 2) :=
      (obj_symm (x 0) (x 1) (x 2)).symm
    rw [hsym]
    convert h using 2 <;> ring

set_option maxHeartbeats 600000 in
theorem radialValue_three_half_eq_centeredThreeConstant :
    radialValue 1 3 (1 / 2) = (7 - Real.sqrt 31) / 2 := by
  apply le_antisymm radialValue_three_half_le_centeredThreeConstant
  have h := SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant_le_value_three_half_unit
  have h2 : SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant ≤
      radialValue 1 3 (1 / 2) := by
    unfold radialValue
    convert h using 2 <;> ring
  rw [show SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant =
      (7 - Real.sqrt 31) / 2 from rfl] at h2
  exact h2

end
end SafeAgents.Ledger.TwoPersonCenteredThreeExact
