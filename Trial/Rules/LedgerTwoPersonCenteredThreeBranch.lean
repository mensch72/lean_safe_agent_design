import Trial.Rules.LedgerTwoPersonCenteredThreeUpper
import Trial.Rules.LedgerTwoPersonReducedNormalForm
import Trial.Rules.LedgerTwoPersonCenteredThree

/-!
# Branch certificates for the sharp horizon-three bound at `h = 1/2`

Parameterises the horizon-two formula `r h = radialTwoFormula 1 h` by a
square-root coordinate `X = sqrt (3 - 2 h)` and proves the polynomial
certificates used for the sharp upper bound: the two central certificates
`positive_central_certificate` and `positive_above_certificate` for the
`A >= 0, B <= 1` regime, and the active-branch bounds `negActive_le_constant`
and `highActive_le_constant` for the negative-`A` and saturated-`B` regimes.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredThreeBranch

open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector

local notation "R" => Real.sqrt 31
local notation "C" => (7 - Real.sqrt 31) / 2

lemma sqrt31_sq : R ^ 2 = 31 := Real.sq_sqrt (by norm_num)

lemma sqrt31_le_39_div_seven : R ≤ 39 / 7 := by
  have h := Real.sqrt_le_sqrt (show (31 : ℝ) ≤ (39 / 7) ^ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 7)] at h

lemma sqrt2_ge_39_div_28 : 39 / 28 ≤ Real.sqrt 2 := by
  have h := Real.sqrt_le_sqrt (show ((39 / 28 : ℝ)) ^ 2 ≤ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 28)] at h

lemma five_sevenths_le_constant : (5 / 7 : ℝ) ≤ C := by
  linarith [sqrt31_le_39_div_seven]

lemma seven_tenths_le_constant : (7 / 10 : ℝ) ≤ C := by
  linarith [five_sevenths_le_constant]

lemma radialTwoFormula_half :
    radialTwoFormula 1 (1 / 2) = 7 / 2 - 2 * Real.sqrt 2 := by
  unfold radialTwoFormula
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), if_pos (by norm_num)]
  norm_num

lemma radialTwoFormula_half_le_five_sevenths :
    radialTwoFormula 1 (1 / 2) ≤ 5 / 7 := by
  rw [radialTwoFormula_half]
  linarith [sqrt2_ge_39_div_28]

lemma negative_active_cert_one (X : ℝ) (ha : (7/5 : ℝ) ≤ X) (hb : X ≤ (63/40 : ℝ)) :
    0 ≤ 14*X^6 - 84*X^5 + 165*X^4 + 12*X^3 - 460*X^2 + 536*X - 164 := by
  have ha0 : 0 ≤ X - (7/5 : ℝ) := by linarith
  have hb0 : 0 ≤ (63/40 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((81771/15625 : ℝ) * (63/40 - X) ^ 6) := by positivity
  have h1 : 0 ≤ ((402853/15625 : ℝ) * (X - (7/5)) ^ 1 * (63/40 - X) ^ 5) := by positivity
  have h2 : 0 ≤ ((1285261/25000 : ℝ) * (X - (7/5)) ^ 2 * (63/40 - X) ^ 4) := by positivity
  have h3 : 0 ≤ ((10558627/200000 : ℝ) * (X - (7/5)) ^ 3 * (63/40 - X) ^ 3) := by positivity
  have h4 : 0 ≤ ((374167463/12800000 : ℝ) * (X - (7/5)) ^ 4 * (63/40 - X) ^ 2) := by positivity
  have h5 : 0 ≤ ((525992953/64000000 : ℝ) * (X - (7/5)) ^ 5 * (63/40 - X) ^ 1) := by positivity
  have h6 : 0 ≤ ((1882423223/2048000000 : ℝ) * (X - (7/5)) ^ 6) := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6]

lemma negative_active_cert_two (X : ℝ) (ha : (63/40 : ℝ) ≤ X) (hb : X ≤ (133/80 : ℝ)) :
    0 ≤ 14*X^6 - 84*X^5 + 165*X^4 + 12*X^3 - 460*X^2 + 536*X - 164 := by
  have ha0 : 0 ≤ X - (63/40 : ℝ) := by linarith
  have hb0 : 0 ≤ (133/80 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((1882423223/2048000000 : ℝ) * (133/80 - X) ^ 6) := by positivity
  have h1 : 0 ≤ ((8525921759/2048000000 : ℝ) * (X - (63/40)) ^ 1 * (133/80 - X) ^ 5) := by positivity
  have h2 : 0 ≤ ((12303462349/1638400000 : ℝ) * (X - (63/40)) ^ 2 * (133/80 - X) ^ 4) := by positivity
  have h3 : 0 ≤ ((5596501213/819200000 : ℝ) * (X - (63/40)) ^ 3 * (133/80 - X) ^ 3) := by positivity
  have h4 : 0 ≤ ((21515499829/6553600000 : ℝ) * (X - (63/40)) ^ 4 * (133/80 - X) ^ 2) := by positivity
  have h5 : 0 ≤ ((26498847119/32768000000 : ℝ) * (X - (63/40)) ^ 5 * (133/80 - X) ^ 1) := by positivity
  have h6 : 0 ≤ ((12033327903/131072000000 : ℝ) * (X - (63/40)) ^ 6) := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6]

lemma negative_active_cert_three (X : ℝ) (ha : (133/80 : ℝ) ≤ X) (hb : X ≤ (7/4 : ℝ)) :
    0 ≤ 14*X^6 - 84*X^5 + 165*X^4 + 12*X^3 - 460*X^2 + 536*X - 164 := by
  have ha0 : 0 ≤ X - (133/80 : ℝ) := by linarith
  have hb0 : 0 ≤ (7/4 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((12033327903/131072000000 : ℝ) * (7/4 - X) ^ 6) := by positivity
  have h1 : 0 ≤ ((960113659/3276800000 : ℝ) * (X - (133/80)) ^ 1 * (7/4 - X) ^ 5) := by positivity
  have h2 : 0 ≤ ((46177893/65536000 : ℝ) * (X - (133/80)) ^ 2 * (7/4 - X) ^ 4) := by positivity
  have h3 : 0 ≤ ((7267397/4096000 : ℝ) * (X - (133/80)) ^ 3 * (7/4 - X) ^ 3) := by positivity
  have h4 : 0 ≤ ((2171521/819200 : ℝ) * (X - (133/80)) ^ 4 * (7/4 - X) ^ 2) := by positivity
  have h5 : 0 ≤ ((38571/20480 : ℝ) * (X - (133/80)) ^ 5 * (7/4 - X) ^ 1) := by positivity
  have h6 : 0 ≤ ((1031/2048 : ℝ) * (X - (133/80)) ^ 6) := by positivity
  nlinarith [h0, h1, h2, h3, h4, h5, h6]

lemma high_active_cert_one (X : ℝ) (ha : (7/5 : ℝ) ≤ X) (hb : X ≤ (63/40 : ℝ)) :
    0 ≤ 28*X^3 - 109*X^2 + 134*X - 50 := by
  have ha0 : 0 ≤ X - (7/5 : ℝ) := by linarith
  have hb0 : 0 ≤ (63/40 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((99/125 : ℝ) * (63/40 - X) ^ 3) := by positivity
  have h1 : 0 ≤ ((307/250 : ℝ) * (X - (7/5)) ^ 1 * (63/40 - X) ^ 2) := by positivity
  have h2 : 0 ≤ ((2747/8000 : ℝ) * (X - (7/5)) ^ 2 * (63/40 - X) ^ 1) := by positivity
  have h3 : 0 ≤ ((919/16000 : ℝ) * (X - (7/5)) ^ 3) := by positivity
  nlinarith [h0, h1, h2, h3]

lemma high_active_cert_two (X : ℝ) (ha : (63/40 : ℝ) ≤ X) (hb : X ≤ (7/4 : ℝ)) :
    0 ≤ 28*X^3 - 109*X^2 + 134*X - 50 := by
  have ha0 : 0 ≤ X - (63/40 : ℝ) := by linarith
  have hb0 : 0 ≤ (7/4 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((919/16000 : ℝ) * (7/4 - X) ^ 3) := by positivity
  have h1 : 0 ≤ ((1/800 : ℝ) * (X - (63/40)) ^ 1 * (7/4 - X) ^ 2) := by positivity
  have h2 : 0 ≤ ((87/160 : ℝ) * (X - (63/40)) ^ 2 * (7/4 - X) ^ 1) := by positivity
  have h3 : 0 ≤ ((3/4 : ℝ) * (X - (63/40)) ^ 3) := by positivity
  nlinarith [h0, h1, h2, h3]

lemma negative_denominator_cert (X : ℝ) (ha : (7/5 : ℝ) ≤ X) (hb : X ≤ (7/4 : ℝ)) :
    0 ≤ -X^4 + 4*X^3 - 4*X^2 - 8*X + 19 := by
  have ha0 : 0 ≤ X - (7/5 : ℝ) := by linarith
  have hb0 : 0 ≤ (7/4 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((4434/625 : ℝ) * (7/4 - X) ^ 4) := by positivity
  have h1 : 0 ≤ ((3256/125 : ℝ) * (X - (7/5)) ^ 1 * (7/4 - X) ^ 3) := by positivity
  have h2 : 0 ≤ ((7141/200 : ℝ) * (X - (7/5)) ^ 2 * (7/4 - X) ^ 2) := by positivity
  have h3 : 0 ≤ ((863/40 : ℝ) * (X - (7/5)) ^ 3 * (7/4 - X) ^ 1) := by positivity
  have h4 : 0 ≤ ((1231/256 : ℝ) * (X - (7/5)) ^ 4) := by positivity
  nlinarith [h0, h1, h2, h3, h4]

lemma negative_central_sign_cert (X : ℝ) (ha : (7/5 : ℝ) ≤ X) (hb : X ≤ (7/4 : ℝ)) :
    0 ≤ -X^4 + 4*X^3 - 3*X^2 - 10*X + 3745/256 := by
  have ha0 : 0 ≤ X - (7/5 : ℝ) := by linarith
  have hb0 : 0 ≤ (7/4 : ℝ) - X := by linarith
  have h0 : 0 ≤ ((301329/160000 : ℝ) * (7/4 - X) ^ 4) := by positivity
  have h1 : 0 ≤ ((43869/8000 : ℝ) * (X - (7/5)) ^ 1 * (7/4 - X) ^ 3) := by positivity
  have h2 : 0 ≤ ((17283/3200 : ℝ) * (X - (7/5)) ^ 2 * (7/4 - X) ^ 2) := by positivity
  have h3 : 0 ≤ ((581/320 : ℝ) * (X - (7/5)) ^ 3 * (7/4 - X) ^ 1) := by positivity
  have h4 : 0 ≤ ((0 : ℝ) * (X - (7/5)) ^ 4) := by positivity
  nlinarith [h0, h1, h2, h3, h4]

lemma negative_active_numerator_nonneg (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    0 ≤ 14*X^6 - 84*X^5 + 165*X^4 + 12*X^3 - 460*X^2 + 536*X - 164 := by
  by_cases h₁ : X ≤ 63 / 40
  · exact negative_active_cert_one X ha h₁
  · by_cases h₂ : X ≤ 133 / 80
    · apply negative_active_cert_two X <;> linarith
    · apply negative_active_cert_three X <;> linarith

lemma high_active_numerator_nonneg (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    0 ≤ 28*X^3 - 109*X^2 + 134*X - 50 := by
  by_cases h₁ : X ≤ 63 / 40
  · exact high_active_cert_one X ha h₁
  · apply high_active_cert_two X <;> linarith

lemma negative_denominator_pos (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    0 < -(X^4 - 4*X^3 + 4*X^2 + 8*X - 20) := by
  have h := negative_denominator_cert X ha hb
  linarith

lemma negative_central_polynomial_neg (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    X^4 - 4*X^3 + 3*X^2 + 10*X - 15 < 0 := by
  have h := negative_central_sign_cert X ha hb
  linarith

/-- The common quadratic numerator after parameterizing a square root. -/
noncomputable def quadValue (X : ℝ) : ℝ := (X ^ 2 - 4 * X + 5) / 2

/-- One of the two values whose minimum bounds the reduced objective. -/
noncomputable def branchValue (A K L Z : ℝ) : ℝ := A + (K / L) * Z

noncomputable def posL (X Y : ℝ) : ℝ := (X ^ 2 - Y ^ 2) / 2
noncomputable def posK (X : ℝ) : ℝ := (X ^ 2 - 2) / 2
noncomputable def diffQuad (X Y : ℝ) : ℝ := (X - Y) * (4 - X - Y) / 2
noncomputable def sharpX : ℝ := (1 + R) / 4

lemma positive_central_certificate (X Y : ℝ)
    (hL : 0 < posL X Y) (hX : 0 < 4 * X - 1) (hXY : 0 < X + Y)
    (hX2 : 0 ≤ X ^ 2 - 2) (hZ : 0 ≤ Y - X + 1 / 2) :
    branchValue (quadValue X) (posK X) (posL X Y) (diffQuad X Y) ≤ C := by
  have hcert : C - branchValue (quadValue X) (posK X) (posL X Y) (diffQuad X Y) =
      4 * (X - sharpX) ^ 2 / (4 * X - 1) +
        4 * (Y - X + 1 / 2) * (X ^ 2 - 2) / ((4 * X - 1) * (X + Y)) := by
    have hL0 : X ^ 2 - Y ^ 2 ≠ 0 := by
      dsimp [posL] at hL
      nlinarith
    have hX0 : -1 + X * 4 ≠ 0 := by nlinarith [hX]
    have hX1 : X * 4 - 1 ≠ 0 := by nlinarith [hX]
    dsimp [branchValue, quadValue, posK, posL, diffQuad, sharpX]
    field_simp [hL0, ne_of_gt hX, hX0, hX1, ne_of_gt hXY]
    ring_nf
    simp only [sqrt31_sq]
    ring
  have h₁ : 0 ≤ 4 * (X - sharpX) ^ 2 / (4 * X - 1) := by positivity
  have h₂ : 0 ≤ 4 * (Y - X + 1 / 2) * (X ^ 2 - 2) /
      ((4 * X - 1) * (X + Y)) := by positivity
  linarith

lemma positive_above_certificate (X Y : ℝ)
    (hL : 0 < posL X Y) (hX : 0 < 4 * X - 1) (hXY : 0 < X + Y)
    (hXYdiff : 0 < X - Y) (hX2 : 0 ≤ X ^ 2 - 2)
    (hZ : 0 ≤ X - 1 / 2 - Y) (hsum : 0 < X + Y - 1 / 2) :
    branchValue (quadValue X) (posK X) (posL X Y) (1 - posL X Y) ≤ C := by
  have hcert : C - branchValue (quadValue X) (posK X) (posL X Y) (1 - posL X Y) =
      4 * (X - sharpX) ^ 2 / (4 * X - 1) +
        4 * (X - 1 / 2 - Y) * (X ^ 2 - 2) * (X + Y - 1 / 2) /
          ((4 * X - 1) * (X - Y) * (X + Y)) := by
    have hL0 : X ^ 2 - Y ^ 2 ≠ 0 := by
      dsimp [posL] at hL
      nlinarith
    have hX0 : -1 + X * 4 ≠ 0 := by nlinarith [hX]
    have hX1 : X * 4 - 1 ≠ 0 := by nlinarith [hX]
    dsimp [branchValue, quadValue, posK, posL, sharpX]
    field_simp [hL0, ne_of_gt hX, hX0, hX1, ne_of_gt hXY, ne_of_gt hXYdiff]
    ring_nf
    simp only [sqrt31_sq]
    ring
  have h₁ : 0 ≤ 4 * (X - sharpX) ^ 2 / (4 * X - 1) := by positivity
  have h₂ : 0 ≤ 4 * (X - 1 / 2 - Y) * (X ^ 2 - 2) * (X + Y - 1 / 2) /
      ((4 * X - 1) * (X - Y) * (X + Y)) := by positivity
  linarith


/-- The active square-root coordinate in the negative-`A` regime. -/
noncomputable def negY0 (X : ℝ) : ℝ := 1 + X - X ^ 2 / 2

/-- Twice the oriented gap is `6 - X² - Y²`; this is the gap itself. -/
noncomputable def negL (X Y : ℝ) : ℝ := (6 - X ^ 2 - Y ^ 2) / 2

/-- The numerator of `q = 1 - p` in the negative-`A` regime. -/
noncomputable def negK (X : ℝ) : ℝ := (4 - X ^ 2) / 2

/-- The common value of the two branches on the negative active curve. -/
noncomputable def negActive (X : ℝ) : ℝ :=
  branchValue (quadValue X) (negK X) (negL X (negY0 X))
    (1 - negL X (negY0 X))

/-- The active endpoint in the regime `B ≥ 1`. -/
noncomputable def highB0 (X : ℝ) : ℝ := 5 / 2 - X

/-- The oriented gap in the regime `B ≥ 1`. -/
noncomputable def highL (X B : ℝ) : ℝ := B - (3 - X ^ 2) / 2

/-- The numerator of `q = 1 - p` in the regime `B ≥ 1`. -/
noncomputable def highK (X : ℝ) : ℝ := (X ^ 2 - 2) / 2

/-- The common value of the two branches on the high active curve. -/
noncomputable def highActive (X : ℝ) : ℝ :=
  branchValue (quadValue X) (highK X) (highL X (highB0 X))
    (1 - highL X (highB0 X))

lemma negL_active_eq (X : ℝ) :
    negL X (negY0 X) =
      -(X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20) / 8 := by
  dsimp [negL, negY0]
  ring

lemma negActive_eq (X : ℝ)
    (hDen : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 ≠ 0) :
    negActive X =
      (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) /
        (2 * (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20)) := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hD : D ≠ 0 := by simpa [D] using hDen
  have hneg : negActive X =
      (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) / (2 * D) := by
    have hLval : negL X (negY0 X) = -D / 8 := by
      dsimp [D]
      exact negL_active_eq X
    have hLne : negL X (negY0 X) ≠ 0 := by
      rw [hLval]
      exact div_ne_zero (neg_ne_zero.mpr hD) (by norm_num)
    unfold negActive branchValue quadValue negK
    rw [hLval]
    rw [eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD)]
    field_simp [hD, hLne]
    ring
  have hD' : X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20 = D := by
    dsimp [D]
  rw [hneg]

lemma negActive_le_five_sevenths (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    negActive X ≤ 5 / 7 := by
  let D : ℝ := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 + 8 * X - 20
  have hDneg : D < 0 := by
    have := negative_denominator_pos X ha hb
    dsimp [D]
    linarith
  have hD : D ≠ 0 := ne_of_lt hDneg
  have hneg : negActive X =
      (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) / (2 * D) := by
    have := negActive_eq X hD
    simpa [D] using this
  have hP := negative_active_numerator_nonneg X ha hb
  have hP' : 0 ≤ 14 * X ^ 6 - 84 * X ^ 5 + 165 * X ^ 4 + 12 * X ^ 3 -
      460 * X ^ 2 + 536 * X - 164 := by
    have h0 := hP
    -- hP already in this form
    exact h0
  have hid :
      5 / 7 - (2 * X ^ 6 - 12 * X ^ 5 + 25 * X ^ 4 - 4 * X ^ 3 -
        60 * X ^ 2 + 88 * X - 52) / (2 * D) =
      -(14 * X ^ 6 - 84 * X ^ 5 + 165 * X ^ 4 + 12 * X ^ 3 -
        460 * X ^ 2 + 536 * X - 164) / (14 * D) := by
    field_simp [hD]
    ring
  have hnonneg :
      0 ≤ -(14 * X ^ 6 - 84 * X ^ 5 + 165 * X ^ 4 + 12 * X ^ 3 -
        460 * X ^ 2 + 536 * X - 164) / (14 * D) := by
    rw [div_nonneg_iff]
    right
    constructor <;> nlinarith
  rw [hneg]
  linarith

lemma negActive_le_constant (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    negActive X ≤ C :=
  (negActive_le_five_sevenths X ha hb).trans five_sevenths_le_constant

lemma highL_active_eq (X : ℝ) :
    highL X (highB0 X) = (X ^ 2 - 2 * X + 2) / 2 := by
  dsimp [highL, highB0]
  ring

lemma high_denominator_pos (X : ℝ) : 0 < X ^ 2 - 2 * X + 2 := by
  nlinarith [sq_nonneg (X - 1)]

lemma highActive_eq (X : ℝ) :
    highActive X =
      -(4 * X ^ 3 - 17 * X ^ 2 + 22 * X - 10) /
        (2 * (X ^ 2 - 2 * X + 2)) := by
  let E : ℝ := X ^ 2 - 2 * X + 2
  have hE : 0 < E := by
    have := high_denominator_pos X
    dsimp [E]
    exact this
  have hEne : E ≠ 0 := ne_of_gt hE
  have hHigh : highActive X = -(4 * X ^ 3 - 17 * X ^ 2 + 22 * X - 10) / (2 * E) := by
    have hLeq : highL X (highB0 X) = E / 2 := by
      rw [highL_active_eq]
    unfold highActive branchValue quadValue highK
    rw [hLeq]
    rw [eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hEne)]
    field_simp [hEne]
    ring
  have hE' : X ^ 2 - 2 * X + 2 = E := rfl
  rw [hHigh, hE']

lemma highActive_le_five_sevenths (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    highActive X ≤ 5 / 7 := by
  let E : ℝ := X ^ 2 - 2 * X + 2
  have hE : 0 < E := by
    have := high_denominator_pos X
    dsimp [E]
    exact this
  have hEne : E ≠ 0 := ne_of_gt hE
  have hQ := high_active_numerator_nonneg X ha hb
  have hhigh : highActive X = -(4 * X ^ 3 - 17 * X ^ 2 + 22 * X - 10) / (2 * E) := by
    have := highActive_eq X
    simpa [E] using this
  have hid :
      5 / 7 - (-(4 * X ^ 3 - 17 * X ^ 2 + 22 * X - 10) / (2 * E)) =
      (28 * X ^ 3 - 109 * X ^ 2 + 134 * X - 50) / (14 * E) := by
    field_simp [hEne]
    ring
  have hnonneg : 0 ≤ (28 * X ^ 3 - 109 * X ^ 2 + 134 * X - 50) / (14 * E) := by
    exact div_nonneg hQ (by positivity)
  rw [hhigh]
  linarith

lemma highActive_le_constant (X : ℝ)
    (ha : (7 / 5 : ℝ) ≤ X) (hb : X ≤ 7 / 4) :
    highActive X ≤ C :=
  (highActive_le_five_sevenths X ha hb).trans five_sevenths_le_constant

end SafeAgents.Ledger.TwoPersonCenteredThreeBranch
