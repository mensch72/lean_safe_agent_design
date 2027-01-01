import Trial.Rules.LedgerTwoPersonCenteredThreeUpper

/-!
# Two-variable certificates for the sharp horizon-three bound at `h = 1/2`

Proves the `A >= 0` cases of the oriented two-variable inequality from
`LedgerTwoPersonCenteredThreeUpper.obj_oriented_bound`: `positive_cross_case`,
`positive_boundary_case` for `B <= 1`, and `saturated_cross_case`,
`saturated_boundary_case` for `B >= 1`, with the explicit scalar certificates
`positive_cross_certificate`, `positive_boundary_certificate` and the rational
function `saturatedF`.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredThreeCases

open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector
open SafeAgents.Ledger.TwoPersonCenteredThree
open SafeAgents.Ledger.TwoPersonCenteredThreeUpper

noncomputable section

local notation "R" => Real.sqrt 31
local notation "C" => (7 - Real.sqrt 31) / 2

lemma sqrt31_sq : R ^ 2 = 31 := Real.sq_sqrt (by norm_num)

lemma five_le_sqrt31 : (5 : ℝ) ≤ R := by
  have h := Real.sqrt_le_sqrt (show (25 : ℝ) ≤ 31 by norm_num)
  rwa [show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at h

lemma sqrt31_le_39_div_seven : R ≤ 39 / 7 := by
  have h := Real.sqrt_le_sqrt (show (31 : ℝ) ≤ (39 / 7) ^ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 7)] at h

lemma five_sevenths_le_constant : (5 / 7 : ℝ) ≤ C := by
  linarith [sqrt31_le_39_div_seven]

lemma seven_tenths_le_constant : (7 / 10 : ℝ) ≤ C := by
  linarith [five_sevenths_le_constant]

/-! ## The positive, nonsaturated regime -

In this regime the crossing inequality is a weighted variance identity.
-/

lemma positive_cross_certificate (p q A B : ℝ)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p + q = 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD0 : 0 ≤ A - B) (hD1 : A - B ≤ 1 / 2)
    (hmoment : 2 * (p * A + q * B) + (p * A ^ 2 + q * B ^ 2) = 1) :
    1 / 2 + (p * A ^ 2 + q * B ^ 2) ≤ C := by
  have hq : q = 1 - p := by linarith
  subst q
  let S := p * A + (1 - p) * B
  let Q := p * A ^ 2 + (1 - p) * B ^ 2
  let D := A - B
  have hmoment' : 2 * S + Q = 1 := by exact hmoment
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hvar : Q = S ^ 2 + p * (1 - p) * D ^ 2 := by
    dsimp [Q, S, D]
    ring
  have hsquare : (1 + S) ^ 2 = 2 - p * (1 - p) * D ^ 2 := by
    nlinarith [hmoment', hvar]
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - (1 - p))]
  have hDsq : D ^ 2 ≤ 1 / 4 := by
    dsimp [D]
    nlinarith
  have hprod : p * (1 - p) * D ^ 2 ≤ 1 / 16 := by
    have h₁ : p * (1 - p) * D ^ 2 ≤ (1 / 4) * D ^ 2 :=
      mul_le_mul_of_nonneg_right hpq_le (sq_nonneg D)
    have h₂ : (1 / 4 : ℝ) * D ^ 2 ≤ (1 / 4) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hDsq (by norm_num)
    nlinarith
  have hsquare_lower : 31 / 16 ≤ (1 + S) ^ 2 := by
    nlinarith [hsquare, hprod]
  have hR_le : R / 4 ≤ 1 + S := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ R / 4) (by linarith : 0 ≤ 1 + S)).1
    nlinarith [hsquare_lower, sqrt31_sq]
  have hS_lower : R / 4 - 1 ≤ S := by linarith
  change 1 / 2 + Q ≤ C
  nlinarith [hmoment', hS_lower]

lemma positive_boundary_certificate (p q A B : ℝ)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p + q = 1)
    (hA : 0 ≤ A) (hAupper : A ≤ 3 / 4) (hB : 0 ≤ B)
    (hD : 1 / 2 ≤ A - B)
    (hmoment : 2 * (p * A + q * B) + (p * A ^ 2 + q * B ^ 2) = 1) :
    5 / 2 - 2 * A - p ≤ C := by
  have hq : q = 1 - p := by linarith
  subst q
  let S := p * A + (1 - p) * B
  let Q := p * A ^ 2 + (1 - p) * B ^ 2
  let D := A - B
  let t := D - 1 / 2
  let T := 1 + S + (1 - p) * t
  have hmoment' : 2 * S + Q = 1 := by exact hmoment
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hvar : Q = S ^ 2 + p * (1 - p) * D ^ 2 := by
    dsimp [Q, S, D]
    ring
  have hsquare : (1 + S) ^ 2 = 2 - p * (1 - p) * D ^ 2 := by
    nlinarith [hmoment', hvar]
  have ht0 : 0 ≤ t := by
    dsimp [t, D]
    linarith
  have htupper : t ≤ 1 / 4 := by
    dsimp [t, D]
    linarith
  have hT0 : 0 ≤ T := by
    dsimp [T]
    have : 0 ≤ (1 - p) * t := mul_nonneg (by linarith) ht0
    linarith
  have hcert : (1 + S) ^ 2 - (R / 4 - (1 - p) * t) ^ 2 =
      (2 * p - 1) ^ 2 / 16 +
        (1 - p) * t * ((R - 2 * p) / 2 - t) := by
    dsimp [D] at hsquare
    dsimp [t] at *
    linear_combination hsquare - sqrt31_sq / 16
  have hbracket : 0 ≤ (R - 2 * p) / 2 - t := by
    nlinarith [five_le_sqrt31, htupper]
  have hcert0 : 0 ≤ (2 * p - 1) ^ 2 / 16 +
      (1 - p) * t * ((R - 2 * p) / 2 - t) := by
    have h₁ : 0 ≤ (1 - p) * t := mul_nonneg (by linarith) ht0
    have h₂ : 0 ≤ (1 - p) * t * ((R - 2 * p) / 2 - t) :=
      mul_nonneg h₁ hbracket
    positivity
  have hsquare_compare : (R / 4 - (1 - p) * t) ^ 2 ≤ (1 + S) ^ 2 := by
    nlinarith [hcert, hcert0]
  have hT : R / 4 ≤ T := by
    by_cases hright : 0 ≤ R / 4 - (1 - p) * t
    · have hle : R / 4 - (1 - p) * t ≤ 1 + S :=
        (sq_le_sq₀ hright (by linarith : 0 ≤ 1 + S)).1 hsquare_compare
      dsimp [T]
      linarith
    · have hright' : R / 4 - (1 - p) * t ≤ 0 := le_of_not_ge hright
      have hqt : 0 ≤ (1 - p) * t := mul_nonneg (by linarith) ht0
      dsimp [T]
      linarith
  have hTexpr : T = (1 + 2 * A + p) / 2 := by
    dsimp [T, S, D, t]
    ring
  rw [hTexpr] at hT
  nlinarith

/-! ## The saturated-right regime -

Both subcases are dominated by the same rational function.  Its bound by
`5 / 7` is a square certificate, and `5 / 7` is below the sharp constant.
-/

noncomputable def saturatedF (A : ℝ) : ℝ :=
  1 / 2 + 2 * A ^ 2 * (1 - A) / (1 + A ^ 2)

lemma saturatedF_eq_boundary (A : ℝ) :
    saturatedF A = 5 / 2 - 2 * A - 2 * (1 - A) / (1 + A ^ 2) := by
  unfold saturatedF
  have hden : 1 + A ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma saturatedF_le_five_sevenths (A : ℝ) (hA : 0 ≤ A) :
    saturatedF A ≤ 5 / 7 := by
  have hden : 0 < 1 + A ^ 2 := by positivity
  have hP : 0 ≤ 28 * A ^ 3 - 25 * A ^ 2 + 3 := by
    rw [show 28 * A ^ 3 - 25 * A ^ 2 + 3 =
      251 / 5292 + (42 * A - 25) ^ 2 * (84 * A + 25) / 5292 by ring]
    positivity
  have hid : 5 / 7 - saturatedF A =
      (28 * A ^ 3 - 25 * A ^ 2 + 3) / (14 * (1 + A ^ 2)) := by
    unfold saturatedF
    field_simp [ne_of_gt hden]
    ring
  have hfrac : 0 ≤ (28 * A ^ 3 - 25 * A ^ 2 + 3) / (14 * (1 + A ^ 2)) :=
    div_nonneg hP (by positivity)
  linarith

lemma saturated_cross_le_F (p A : ℝ) (hA : 0 ≤ A)
    (hbound : p * (1 + A ^ 2) ≤ 2 * (1 - A)) :
    1 / 2 + p * A ^ 2 ≤ saturatedF A := by
  have hden : 0 < 1 + A ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg A)
  have h : p * A ^ 2 ≤ 2 * A ^ 2 * (1 - A) / (1 + A ^ 2) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hmul]
  unfold saturatedF
  linarith

lemma saturated_boundary_le_F (p A : ℝ)
    (hbound : 2 * (1 - A) ≤ p * (1 + A ^ 2)) :
    5 / 2 - 2 * A - p ≤ saturatedF A := by
  rw [saturatedF_eq_boundary]
  have hden : 0 < 1 + A ^ 2 := by positivity
  have hplower : 2 * (1 - A) / (1 + A ^ 2) ≤ p := by
    apply (div_le_iff₀ hden).2
    nlinarith [hbound]
  linarith

/-! ## Square-root parametrisation of the horizon-two formula -/

noncomputable def sqrtParam (h : ℝ) : ℝ := Real.sqrt (3 - 2 * h) - 1

lemma param_formulas_of_nonneg_of_le_one {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h = 1 - sqrtParam h - (sqrtParam h) ^ 2 / 2 ∧
      r h = 1 - sqrtParam h + (sqrtParam h) ^ 2 / 2 ∧
      0 ≤ sqrtParam h := by
  have harg : 0 ≤ 3 - 2 * h := by linarith
  have hsq : (Real.sqrt (3 - 2 * h)) ^ 2 = 3 - 2 * h := Real.sq_sqrt harg
  have hsqrt1 : 1 ≤ Real.sqrt (3 - 2 * h) := by
    apply (Real.le_sqrt (by norm_num) harg).2
    nlinarith
  have hparam0 : 0 ≤ sqrtParam h := by
    dsimp [sqrtParam]
    linarith
  have hformula : h = 1 - sqrtParam h - (sqrtParam h) ^ 2 / 2 := by
    dsimp [sqrtParam]
    nlinarith [hsq]
  refine ⟨hformula, ?_, hparam0⟩
  have hu : Real.sqrt (3 - 2 * h) = sqrtParam h + 1 := by
    dsimp [sqrtParam]
    ring
  rw [r_eq_of_nonneg_of_le h0 h1, hu]
  nlinarith [hformula]

lemma param_left_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    2 / 5 ≤ sqrtParam h ∧ sqrtParam h ≤ 3 / 4 := by
  have harg : 0 ≤ 3 - 2 * h := by linarith
  have hlow : (7 / 5 : ℝ) ≤ Real.sqrt (3 - 2 * h) := by
    apply (Real.le_sqrt (by norm_num) harg).2
    nlinarith
  have hhigh : Real.sqrt (3 - 2 * h) ≤ 7 / 4 := by
    have hh := Real.sqrt_le_sqrt
      (show 3 - 2 * h ≤ (7 / 4 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)] at hh
  dsimp [sqrtParam]
  constructor <;> linarith

lemma param_right_bounds {h : ℝ} (h0 : 1 / 2 ≤ h) (h1 : h ≤ 1) :
    0 ≤ sqrtParam h ∧ sqrtParam h ≤ 1 / 2 := by
  have hformula := param_formulas_of_nonneg_of_le_one
    (show 0 ≤ h by linarith) h1
  have harg : 0 ≤ 3 - 2 * h := by linarith
  have hhigh : Real.sqrt (3 - 2 * h) ≤ 3 / 2 := by
    have hh := Real.sqrt_le_sqrt
      (show 3 - 2 * h ≤ (3 / 2 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hh
  refine ⟨hformula.2.2, ?_⟩
  dsimp [sqrtParam]
  linarith

lemma param_formulas_of_nonpos_of_ge_half {h : ℝ}
    (h0 : h ≤ 0) (h1 : -1 / 2 ≤ h) :
    h = -1 + sqrtParam (-h) + (sqrtParam (-h)) ^ 2 / 2 ∧
      r h = 1 - sqrtParam (-h) + (sqrtParam (-h)) ^ 2 / 2 ∧
      2 / 5 ≤ sqrtParam (-h) ∧ sqrtParam (-h) ≤ 3 / 4 := by
  obtain ⟨ht, hr, _hanon⟩ :=
    param_formulas_of_nonneg_of_le_one (h := -h) (by linarith) (by linarith)
  obtain ⟨halo, hahi⟩ := param_left_bounds (h := -h) (by linarith) (by linarith)
  have hrneg : r h = r (-h) := by simpa using r_neg (-h)
  refine ⟨?_, ?_, halo, hahi⟩
  · nlinarith [ht]
  · calc
      r h = r (-h) := hrneg
      _ = 1 - sqrtParam (-h) + (sqrtParam (-h)) ^ 2 / 2 := hr

lemma boundary_value_eq {p h₁ h₂ : ℝ}
    (hmean : p * h₁ + (1 - p) * h₂ = 1 / 2) :
    r h₁ + (1 - p) * (1 + h₁ - h₂) = r h₁ + h₁ + 1 / 2 - p := by
  have hmean' : (1 - p) * h₂ = 1 / 2 - p * h₁ := by linarith
  calc
    r h₁ + (1 - p) * (1 + h₁ - h₂) =
        r h₁ + (1 - p) + (1 - p) * h₁ - (1 - p) * h₂ := by ring
    _ = r h₁ + h₁ + 1 / 2 - p := by rw [hmean']; ring

lemma positive_cross_case {p h₁ h₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h10 : 0 ≤ h₁) (h1half : h₁ ≤ 1 / 2)
    (h2half : 1 / 2 ≤ h₂) (h2one : h₂ ≤ 1)
    (hmean : p * h₁ + (1 - p) * h₂ = 1 / 2)
    (hcross : r h₂ - r h₁ ≤ 1 + h₁ - h₂) :
    p * r h₁ + (1 - p) * r h₂ ≤ C := by
  let A := sqrtParam h₁
  let B := sqrtParam h₂
  obtain ⟨hh1, hr1, ha0⟩ :=
    param_formulas_of_nonneg_of_le_one h10 (by linarith)
  obtain ⟨hh2, hr2, hb0⟩ :=
    param_formulas_of_nonneg_of_le_one (show 0 ≤ h₂ by linarith) h2one
  obtain ⟨haLo, haHi⟩ := param_left_bounds h10 h1half
  obtain ⟨hbLo, hbHi⟩ := param_right_bounds h2half h2one
  change h₁ = 1 - A - A ^ 2 / 2 at hh1
  change r h₁ = 1 - A + A ^ 2 / 2 at hr1
  change 0 ≤ A at ha0
  change h₂ = 1 - B - B ^ 2 / 2 at hh2
  change r h₂ = 1 - B + B ^ 2 / 2 at hr2
  change 0 ≤ B at hb0
  change 2 / 5 ≤ A at haLo
  change A ≤ 3 / 4 at haHi
  change 0 ≤ B at hbLo
  change B ≤ 1 / 2 at hbHi
  have hsqrt : Real.sqrt (3 - 2 * h₂) ≤ Real.sqrt (3 - 2 * h₁) :=
    Real.sqrt_le_sqrt (by linarith)
  have hAB : 0 ≤ A - B := by
    dsimp [A, B, sqrtParam]
    linarith
  have hid : (1 + h₁ - h₂) - (r h₂ - r h₁) = 1 - 2 * (A - B) := by
    rw [hr1, hr2, hh1, hh2]
    ring
  have hD : A - B ≤ 1 / 2 := by nlinarith [hcross, hid]
  have hmoment : 2 * (p * A + (1 - p) * B) +
      (p * A ^ 2 + (1 - p) * B ^ 2) = 1 := by
    rw [hh1, hh2] at hmean
    nlinarith [hmean]
  have hC : p * r h₁ + (1 - p) * r h₂ =
      1 / 2 + (p * A ^ 2 + (1 - p) * B ^ 2) := by
    rw [hr1, hr2]
    nlinarith [hmoment]
  rw [hC]
  exact positive_cross_certificate p (1 - p) A B hp0 (by linarith) (by ring)
    ha0 hb0 hAB hD hmoment

lemma positive_boundary_case {p h₁ h₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h10 : 0 ≤ h₁) (h1half : h₁ ≤ 1 / 2)
    (h2half : 1 / 2 ≤ h₂) (h2one : h₂ ≤ 1)
    (hmean : p * h₁ + (1 - p) * h₂ = 1 / 2)
    (hboundary : 1 + h₁ - h₂ ≤ r h₂ - r h₁) :
    r h₁ + (1 - p) * (1 + h₁ - h₂) ≤ C := by
  let A := sqrtParam h₁
  let B := sqrtParam h₂
  obtain ⟨hh1, hr1, ha0⟩ :=
    param_formulas_of_nonneg_of_le_one h10 (by linarith)
  obtain ⟨hh2, hr2, hb0⟩ :=
    param_formulas_of_nonneg_of_le_one (show 0 ≤ h₂ by linarith) h2one
  obtain ⟨haLo, haHi⟩ := param_left_bounds h10 h1half
  obtain ⟨hbLo, hbHi⟩ := param_right_bounds h2half h2one
  change h₁ = 1 - A - A ^ 2 / 2 at hh1
  change r h₁ = 1 - A + A ^ 2 / 2 at hr1
  change 0 ≤ A at ha0
  change h₂ = 1 - B - B ^ 2 / 2 at hh2
  change r h₂ = 1 - B + B ^ 2 / 2 at hr2
  change 0 ≤ B at hb0
  change A ≤ 3 / 4 at haHi
  change B ≤ 1 / 2 at hbHi
  have hid : (1 + h₁ - h₂) - (r h₂ - r h₁) = 1 - 2 * (A - B) := by
    rw [hr1, hr2, hh1, hh2]
    ring
  have hD : 1 / 2 ≤ A - B := by nlinarith [hboundary, hid]
  have hmoment : 2 * (p * A + (1 - p) * B) +
      (p * A ^ 2 + (1 - p) * B ^ 2) = 1 := by
    rw [hh1, hh2] at hmean
    nlinarith [hmean]
  rw [boundary_value_eq hmean, hr1, hh1]
  convert positive_boundary_certificate p (1 - p) A B hp0 (by linarith) (by ring)
    ha0 haHi hb0 hD hmoment using 1 <;> ring

lemma saturated_r_eq {h : ℝ} (hh : 1 ≤ h) : r h = h := by
  have habs : |h| = h := abs_of_nonneg (by linarith)
  have hr := r_eq_of_one_le_abs (h := h) (by rwa [habs])
  rwa [habs] at hr

lemma saturated_cross_case {p h₁ h₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h10 : 0 ≤ h₁) (h1half : h₁ ≤ 1 / 2) (h2one : 1 ≤ h₂)
    (hmean : p * h₁ + (1 - p) * h₂ = 1 / 2)
    (hcross : r h₂ - r h₁ ≤ 1 + h₁ - h₂) :
    p * r h₁ + (1 - p) * r h₂ ≤ C := by
  let A := sqrtParam h₁
  obtain ⟨hh1, hr1, ha0⟩ :=
    param_formulas_of_nonneg_of_le_one h10 (by linarith)
  obtain ⟨haLo, haHi⟩ := param_left_bounds h10 h1half
  change h₁ = 1 - A - A ^ 2 / 2 at hh1
  change r h₁ = 1 - A + A ^ 2 / 2 at hr1
  change 0 ≤ A at ha0
  have hr2 : r h₂ = h₂ := saturated_r_eq h2one
  have hid : (1 + h₁ - h₂) - (r h₂ - r h₁) = 3 - 2 * A - 2 * h₂ := by
    rw [hr1, hr2, hh1]
    ring
  have hD : 0 ≤ 3 - 2 * A - 2 * h₂ := by nlinarith [hcross, hid]
  have hqD : (1 - p) * (3 - 2 * A - 2 * h₂) =
      2 * (1 - A) - p * (1 + A ^ 2) := by
    rw [hh1] at hmean
    nlinarith [hmean]
  have hbound : p * (1 + A ^ 2) ≤ 2 * (1 - A) := by
    have hq : 0 ≤ (1 - p) * (3 - 2 * A - 2 * h₂) :=
      mul_nonneg (by linarith) hD
    linarith [hqD, hq]
  have hC : p * r h₁ + (1 - p) * r h₂ = 1 / 2 + p * A ^ 2 := by
    rw [hr1, hr2, hh1] at *
    nlinarith [hmean]
  rw [hC]
  exact (saturated_cross_le_F p A ha0 hbound).trans
    ((saturatedF_le_five_sevenths A ha0).trans five_sevenths_le_constant)

lemma saturated_boundary_case {p h₁ h₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h10 : 0 ≤ h₁) (h1half : h₁ ≤ 1 / 2) (h2one : 1 ≤ h₂)
    (hmean : p * h₁ + (1 - p) * h₂ = 1 / 2)
    (hboundary : 1 + h₁ - h₂ ≤ r h₂ - r h₁) :
    r h₁ + (1 - p) * (1 + h₁ - h₂) ≤ C := by
  let A := sqrtParam h₁
  obtain ⟨hh1, hr1, ha0⟩ :=
    param_formulas_of_nonneg_of_le_one h10 (by linarith)
  change h₁ = 1 - A - A ^ 2 / 2 at hh1
  change r h₁ = 1 - A + A ^ 2 / 2 at hr1
  change 0 ≤ A at ha0
  have hr2 : r h₂ = h₂ := saturated_r_eq h2one
  have hid : (1 + h₁ - h₂) - (r h₂ - r h₁) = 3 - 2 * A - 2 * h₂ := by
    rw [hr1, hr2, hh1]
    ring
  have hD : 3 - 2 * A - 2 * h₂ ≤ 0 := by nlinarith [hboundary, hid]
  have hqD : (1 - p) * (3 - 2 * A - 2 * h₂) =
      2 * (1 - A) - p * (1 + A ^ 2) := by
    rw [hh1] at hmean
    nlinarith [hmean]
  have hbound : 2 * (1 - A) ≤ p * (1 + A ^ 2) := by
    have hq : (1 - p) * (3 - 2 * A - 2 * h₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hD
    linarith [hqD, hq]
  rw [boundary_value_eq hmean, hr1, hh1]
  convert (saturated_boundary_le_F p A hbound).trans
    ((saturatedF_le_five_sevenths A ha0).trans five_sevenths_le_constant) using 1 <;> ring

end

end SafeAgents.Ledger.TwoPersonCenteredThreeCases
