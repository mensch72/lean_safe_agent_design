import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument map at `L = 5/66`

This file records a fresh rational slice of the upper fold argument map of
`FoldThresholdMobiusAlgebra`.

* The upper map at `L = 5/66` has the rational fixed points `1/11` and `5/6`,
  with fixed-point discriminant the rational square `(49/66)^2`.  The
  attracting fixed point is `1/11`, with multiplier `11/60`, and the repelling
  fixed point `5/6` has multiplier `60/11`.  We compute the exact orbits from
  zero and from the fresh starting points `1/2` and `1/4`.

Each orbit gets a positive-denominator certificate, exact displacements from
both fixed points, range and monotonicity certificates, geometric displacement
bounds and exact rational early values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFiveSixtySixths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 5/66` -/

/-- The fixed-point discriminant at `L = 5/66` is the rational square
`(49/66)^2`. -/
lemma foldUpperArgMap_fiveSixtySixths_discriminant_sq :
    (5 / 66 : ℝ) ^ 2 - 6 * (5 / 66) + 1 = (49 / 66 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `5/66` fixes `1/11`. -/
theorem foldUpperArgMap_fiveSixtySixths_oneEleventh :
    foldUpperArgMap (5 / 66 : ℝ) (1 / 11) = 1 / 11 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `5/66` fixes `5/6`. -/
theorem foldUpperArgMap_fiveSixtySixths_fiveSixths :
    foldUpperArgMap (5 / 66 : ℝ) (5 / 6) = 5 / 6 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `1/11` and
`5/6`. -/
lemma foldUpperArgMap_fiveSixtySixths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 66 : ℝ) x - x =
      (x - 1 / 11) * (x - 5 / 6) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `5/66` from the attracting fixed
point `1/11`, showing the multiplier `11/60` through the pole factor. -/
lemma foldUpperArgMap_fiveSixtySixths_sub_oneEleventh {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 66 : ℝ) x - 1 / 11 =
      (1 / 6) * (x - 1 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `5/66` from the repelling fixed
point `5/6`, showing the multiplier `60/11` through the pole factor. -/
lemma foldUpperArgMap_fiveSixtySixths_sub_fiveSixths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 66 : ℝ) x - 5 / 6 =
      (10 / 11) * (x - 5 / 6) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The multiplier at the attracting fixed point `1/11` is `11/60`: the pole
coefficient `1/6` is `(11/60) * (1 - 1/11)`. -/
lemma foldUpperArgMap_fiveSixtySixths_multiplier_oneEleventh :
    (1 / 6 : ℝ) / (1 - 1 / 11) = 11 / 60 := by
  norm_num

/-- The multiplier at the repelling fixed point `5/6` is `60/11`: the pole
coefficient `10/11` is `(60/11) * (1 - 5/6)`. -/
lemma foldUpperArgMap_fiveSixtySixths_multiplier_fiveSixths :
    (10 / 11 : ℝ) / (1 - 5 / 6) = 60 / 11 := by
  norm_num

/-! ### The zero-start orbit of the upper map at `L = 5/66` -/

/-- The denominator of the zero-start closed form is positive. -/
lemma fiveSixtySixthsUpperZeroDenominator_pos (n : ℕ) :
    0 < 55 * (60 : ℝ) ^ n - 6 * 11 ^ n := by
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/66`, iterated from zero, has the exact
power formula `5 (60^n - 11^n) / (55 * 60^n - 6 * 11^n)`. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 =
      5 * ((60 : ℝ) ^ n - 11 ^ n) / (55 * 60 ^ n - 6 * 11 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let B : ℝ := 11 ^ n
      let D : ℝ := 55 * A - 6 * B
      let N : ℝ := 5 * (A - B)
      let E : ℝ := 55 * (A * 60) - 6 * (B * 11)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fiveSixtySixthsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveSixtySixthsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 60 * A - 11 * B ≠ 0 := by
        have hpos : 0 < 60 * A - 11 * B := by nlinarith
        exact hpos.ne'
      have hM : 50 * A - B ≠ 0 := by
        have hpos : 0 < 50 * A - B := by nlinarith
        exact hpos.ne'
      have hP' : A * 60 - B * 11 ≠ 0 := by
        have hpos : 0 < A * 60 - B * 11 := by nlinarith
        exact hpos.ne'
      have hM' : A * 50 - B ≠ 0 := by
        have hpos : 0 < A * 50 - B := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (60 * A - 11 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (50 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 66 : ℝ) * (1 + N / D) / (1 - N / D) =
        5 * (A * 60 - B * 11) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the zero-start orbit from the attracting fixed
point `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_sub_oneEleventh (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 - 1 / 11 =
      -(49 * (11 : ℝ) ^ n) / (11 * (55 * 60 ^ n - 6 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
  have hD : 55 * (60 : ℝ) ^ n - 6 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed
point `5/6`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_sub_fiveSixths (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 - 5 / 6 =
      -(245 * (60 : ℝ) ^ n) / (6 * (55 * 60 ^ n - 6 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
  have hD : 55 * (60 : ℝ) ^ n - 6 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (6 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (6 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hD)]
  ring

/-- Every zero-start iterate is nonnegative and strictly below the attracting
fixed point `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_nonneg_and_lt_oneEleventh
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 < 1 / 11 := by
  have hden := fiveSixtySixthsUpperZeroDenominator_pos n
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_zero_sub_oneEleventh n
  have h11 : (0 : ℝ) < 11 ^ n := pow_pos (by norm_num) n
  constructor
  · rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
    apply div_nonneg
    · nlinarith
    · exact hden.le
  · have hneg : -(49 * (11 : ℝ) ^ n) /
        (11 * (55 * 60 ^ n - 6 * 11 ^ n)) < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith
      · exact mul_pos (by norm_num) hden
    linarith

/-- The zero-start orbit at `L = 5/66` is strictly increasing. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 <
      (foldUpperArgMap (5 / 66 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_fiveSixtySixths_iterate_zero_nonneg_and_lt_oneEleventh n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveSixtySixths_sub_self
    (x := (foldUpperArgMap (5 / 66 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (5 / 66 : ℝ))^[n] 0 - 1 / 11) *
          ((foldUpperArgMap (5 / 66 : ℝ))^[n] 0 - 5 / 6) /
        (1 - (foldUpperArgMap (5 / 66 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2])
        (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit at `L = 5/66` is strictly monotone as a sequence. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (5 / 66 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_fiveSixtySixths_iterate_zero_lt_succ n

/-- Geometric decay of the zero-start shortfall from `1/11`, with rate
`11/60`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_zero_oneEleventh_sub_le (n : ℕ) :
    1 / 11 - (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 ≤
      (1 / 11) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_zero_sub_oneEleventh n
  have hden := fiveSixtySixthsUpperZeroDenominator_pos n
  have hshort : 1 / 11 - (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 =
      49 * (11 : ℝ) ^ n / (11 * (55 * 60 ^ n - 6 * 11 ^ n)) := by
    rw [show 1 / 11 - (foldUpperArgMap (5 / 66 : ℝ))^[n] 0 =
      -((foldUpperArgMap (5 / 66 : ℝ))^[n] 0 - 1 / 11) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 11 * (55 * 60 ^ n - 6 * 11 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 49 * (60 : ℝ) ^ n ≤ 55 * 60 ^ n - 6 * 11 ^ n := by
    have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_zero_one :
    (foldUpperArgMap (5 / 66 : ℝ))^[1] 0 = 5 / 66 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
  norm_num

/-- Second exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_zero_two :
    (foldUpperArgMap (5 / 66 : ℝ))^[2] 0 = 355 / 4026 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
  norm_num

/-- Third exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_zero_three :
    (foldUpperArgMap (5 / 66 : ℝ))^[3] 0 = 21905 / 242286 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_zero]
  norm_num

/-! ### The fresh starting point `1/2` at the upper parameter `5/66` -/

/-- The denominator of the start-`1/2` closed form is positive. -/
lemma fiveSixtySixthsUpperHalfDenominator_pos (n : ℕ) :
    0 < 44 * (60 : ℝ) ^ n + 54 * 11 ^ n := by
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  have h11 : (0 : ℝ) < 11 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/66`, started at `1/2`, has the exact
power formula `(4 * 60^n + 45 * 11^n) / (44 * 60^n + 54 * 11^n)`. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_half (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) =
      (4 * (60 : ℝ) ^ n + 45 * 11 ^ n) /
        (44 * 60 ^ n + 54 * 11 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let B : ℝ := 11 ^ n
      let D : ℝ := 44 * A + 54 * B
      let N : ℝ := 4 * A + 45 * B
      let E : ℝ := 44 * (A * 60) + 54 * (B * 11)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fiveSixtySixthsUpperHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveSixtySixthsUpperHalfDenominator_pos (n + 1)).ne'
      have hP : 48 * A + 99 * B ≠ 0 := by
        have hpos : 0 < 48 * A + 99 * B := by nlinarith
        exact hpos.ne'
      have hM : 40 * A + 9 * B ≠ 0 := by
        have hpos : 0 < 40 * A + 9 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 48 + B * 99 ≠ 0 := by
        have hpos : 0 < A * 48 + B * 99 := by nlinarith
        exact hpos.ne'
      have hM' : A * 40 + B * 9 ≠ 0 := by
        have hpos : 0 < A * 40 + B * 9 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (48 * A + 99 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (40 * A + 9 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 66 : ℝ) * (1 + N / D) / (1 - N / D) =
        (4 * (A * 60) + 45 * (B * 11)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/2` orbit from the attracting fixed
point `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_sub_oneEleventh (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) - 1 / 11 =
      441 * (11 : ℝ) ^ n / (11 * (44 * 60 ^ n + 54 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  have hD : 44 * (60 : ℝ) ^ n + 54 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the start-`1/2` orbit from the repelling fixed
point `5/6`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_sub_fiveSixths (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) - 5 / 6 =
      -(98 * (60 : ℝ) ^ n) / (3 * (44 * 60 ^ n + 54 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  have hD : 44 * (60 : ℝ) ^ n + 54 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (6 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (6 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`1/2` iterate lies strictly above `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_gt_oneEleventh (n : ℕ) :
    1 / 11 < (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_half_sub_oneEleventh n
  have hD := fiveSixtySixthsUpperHalfDenominator_pos n
  have hpos : 0 < 441 * (11 : ℝ) ^ n /
      (11 * (44 * 60 ^ n + 54 * 11 ^ n)) := by
    apply div_pos
    · positivity
    · exact mul_pos (by norm_num) hD
  linarith

/-- Every start-`1/2` iterate is at most `1/2`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_le_half (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := fiveSixtySixthsUpperHalfDenominator_pos n
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The start-`1/2` orbit at `L = 5/66` is strictly decreasing. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) := by
  have hgt :=
    foldUpperArgMap_fiveSixtySixths_iterate_half_gt_oneEleventh n
  have hle :=
    foldUpperArgMap_fiveSixtySixths_iterate_half_le_half n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveSixtySixths_sub_self
    (x := (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2)) (by linarith)
  have hneg : ((foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) - 1 / 11) *
        ((foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) - 5 / 6) /
        (1 - (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`1/2` orbit at `L = 5/66` is strictly antitone as a sequence. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_fiveSixtySixths_iterate_half_succ_lt n

/-- Geometric decay of the start-`1/2` excess over `1/11`, with rate
`11/60`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_half_sub_oneEleventh_le (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 2) - 1 / 11 ≤
      (441 / 484 : ℝ) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_half_sub_oneEleventh n
  have hden := fiveSixtySixthsUpperHalfDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 11 * (44 * 60 ^ n + 54 * 11 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 44 * (60 : ℝ) ^ n ≤ 44 * 60 ^ n + 54 * 11 ^ n := by
    have h11 : (0 : ℝ) ≤ 11 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`1/2` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_half_one :
    (foldUpperArgMap (5 / 66 : ℝ))^[1] (1 / 2) = 5 / 22 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  norm_num

/-- Second exact value of the start-`1/2` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_half_two :
    (foldUpperArgMap (5 / 66 : ℝ))^[2] (1 / 2) = 45 / 374 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  norm_num

/-- Third exact value of the start-`1/2` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_half_three :
    (foldUpperArgMap (5 / 66 : ℝ))^[3] (1 / 2) = 2095 / 21714 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_half]
  norm_num

/-! ### The fresh starting point `1/4` at the upper parameter `5/66` -/

/-- The denominator of the start-`1/4` closed form is positive. -/
lemma fiveSixtySixthsUpperQuarterDenominator_pos (n : ℕ) :
    0 < 22 * (60 : ℝ) ^ n + 6 * 11 ^ n := by
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  have h11 : (0 : ℝ) < 11 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/66`, started at `1/4`, has the exact
power formula `(2 * 60^n + 5 * 11^n) / (22 * 60^n + 6 * 11^n)`. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_quarter (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) =
      (2 * (60 : ℝ) ^ n + 5 * 11 ^ n) /
        (22 * 60 ^ n + 6 * 11 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let B : ℝ := 11 ^ n
      let D : ℝ := 22 * A + 6 * B
      let N : ℝ := 2 * A + 5 * B
      let E : ℝ := 22 * (A * 60) + 6 * (B * 11)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fiveSixtySixthsUpperQuarterDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveSixtySixthsUpperQuarterDenominator_pos (n + 1)).ne'
      have hP : 24 * A + 11 * B ≠ 0 := by
        have hpos : 0 < 24 * A + 11 * B := by nlinarith
        exact hpos.ne'
      have hM : 20 * A + B ≠ 0 := by
        have hpos : 0 < 20 * A + B := by nlinarith
        exact hpos.ne'
      have hP' : A * 24 + B * 11 ≠ 0 := by
        have hpos : 0 < A * 24 + B * 11 := by nlinarith
        exact hpos.ne'
      have hM' : A * 20 + B ≠ 0 := by
        have hpos : 0 < A * 20 + B := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (24 * A + 11 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (20 * A + B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 66 : ℝ) * (1 + N / D) / (1 - N / D) =
        (2 * (A * 60) + 5 * (B * 11)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/4` orbit from the attracting fixed
point `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_sub_oneEleventh (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) - 1 / 11 =
      49 * (11 : ℝ) ^ n / (11 * (22 * 60 ^ n + 6 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  have hD : 22 * (60 : ℝ) ^ n + 6 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperQuarterDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the start-`1/4` orbit from the repelling fixed
point `5/6`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_sub_fiveSixths (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) - 5 / 6 =
      -(49 * (60 : ℝ) ^ n) / (3 * (22 * 60 ^ n + 6 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  have hD : 22 * (60 : ℝ) ^ n + 6 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperQuarterDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (6 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (6 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`1/4` iterate lies strictly above `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_gt_oneEleventh (n : ℕ) :
    1 / 11 < (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_quarter_sub_oneEleventh n
  have hD := fiveSixtySixthsUpperQuarterDenominator_pos n
  have hpos : 0 < 49 * (11 : ℝ) ^ n /
      (11 * (22 * 60 ^ n + 6 * 11 ^ n)) := by
    apply div_pos
    · exact mul_pos (by norm_num) (pow_pos (by norm_num) n)
    · exact mul_pos (by norm_num) hD
  linarith

/-- Every start-`1/4` iterate is at most `1/4`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_le_quarter (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) ≤ 1 / 4 := by
  have hden := fiveSixtySixthsUpperQuarterDenominator_pos n
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The start-`1/4` orbit at `L = 5/66` is strictly decreasing. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_succ_lt (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n + 1] (1 / 4) <
      (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) := by
  have hgt :=
    foldUpperArgMap_fiveSixtySixths_iterate_quarter_gt_oneEleventh n
  have hle :=
    foldUpperArgMap_fiveSixtySixths_iterate_quarter_le_quarter n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveSixtySixths_sub_self
    (x := (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4)) (by linarith)
  have hneg : ((foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) - 1 / 11) *
        ((foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) - 5 / 6) /
        (1 - (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`1/4` orbit at `L = 5/66` is strictly antitone as a sequence. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_fiveSixtySixths_iterate_quarter_succ_lt n

/-- Geometric decay of the start-`1/4` excess over `1/11`, with rate
`11/60`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_quarter_sub_oneEleventh_le
    (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (1 / 4) - 1 / 11 ≤
      (49 / 242 : ℝ) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_quarter_sub_oneEleventh n
  have hden := fiveSixtySixthsUpperQuarterDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 11 * (22 * 60 ^ n + 6 * 11 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 22 * (60 : ℝ) ^ n ≤ 22 * 60 ^ n + 6 * 11 ^ n := by
    have h11 : (0 : ℝ) ≤ 11 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`1/4` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_quarter_one :
    (foldUpperArgMap (5 / 66 : ℝ))^[1] (1 / 4) = 25 / 198 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  norm_num

/-- Second exact value of the start-`1/4` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_quarter_two :
    (foldUpperArgMap (5 / 66 : ℝ))^[2] (1 / 4) = 1115 / 11418 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  norm_num

/-- Third exact value of the start-`1/4` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_quarter_three :
    (foldUpperArgMap (5 / 66 : ℝ))^[3] (1 / 4) = 62665 / 679998 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_quarter]
  norm_num

/-! ### The fresh starting point `8/11` at the upper parameter `5/66` -/

/-- The denominator of the start-`8/11` closed form is positive. -/
lemma fiveSixtySixthsUpperEightEleventhsDenominator_pos (n : ℕ) :
    0 < 11 * (60 : ℝ) ^ n + 66 * 11 ^ n := by
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  have h11 : (0 : ℝ) < 11 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/66`, started at `8/11`, has the exact
power formula `(60^n + 55 * 11^n) / (11 * 60^n + 66 * 11^n)`. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) =
      ((60 : ℝ) ^ n + 55 * 11 ^ n) /
        (11 * 60 ^ n + 66 * 11 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let B : ℝ := 11 ^ n
      let D : ℝ := 11 * A + 66 * B
      let N : ℝ := A + 55 * B
      let E : ℝ := 11 * (A * 60) + 66 * (B * 11)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using
          (fiveSixtySixthsUpperEightEleventhsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveSixtySixthsUpperEightEleventhsDenominator_pos (n + 1)).ne'
      have hP : 12 * A + 121 * B ≠ 0 := by
        have hpos : 0 < 12 * A + 121 * B := by nlinarith
        exact hpos.ne'
      have hM : 10 * A + 11 * B ≠ 0 := by
        have hpos : 0 < 10 * A + 11 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 12 + B * 121 ≠ 0 := by
        have hpos : 0 < A * 12 + B * 121 := by nlinarith
        exact hpos.ne'
      have hM' : A * 10 + B * 11 ≠ 0 := by
        have hpos : 0 < A * 10 + B * 11 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (12 * A + 121 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (10 * A + 11 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 66 : ℝ) * (1 + N / D) / (1 - N / D) =
        (A * 60 + 55 * (B * 11)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`8/11` orbit from the attracting fixed
point `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_sub_oneEleventh
    (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) - 1 / 11 =
      49 * (11 : ℝ) ^ n / (11 * 60 ^ n + 66 * 11 ^ n) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  have hD : 11 * (60 : ℝ) ^ n + 66 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperEightEleventhsDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the start-`8/11` orbit from the repelling fixed
point `5/6`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_sub_fiveSixths
    (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) - 5 / 6 =
      -(49 * (60 : ℝ) ^ n) / (6 * (11 * 60 ^ n + 66 * 11 ^ n)) := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  have hD : 11 * (60 : ℝ) ^ n + 66 * 11 ^ n ≠ 0 :=
    (fiveSixtySixthsUpperEightEleventhsDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Every start-`8/11` iterate lies strictly above `1/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_gt_oneEleventh
    (n : ℕ) :
    1 / 11 < (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_sub_oneEleventh n
  have hD := fiveSixtySixthsUpperEightEleventhsDenominator_pos n
  have hpos : 0 < 49 * (11 : ℝ) ^ n /
      (11 * 60 ^ n + 66 * 11 ^ n) := by
    apply div_pos
    · exact mul_pos (by norm_num) (pow_pos (by norm_num) n)
    · exact hD
  linarith

/-- Every start-`8/11` iterate is at most `8/11`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_le_eightElevenths
    (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) ≤ 8 / 11 := by
  have hden := fiveSixtySixthsUpperEightEleventhsDenominator_pos n
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The start-`8/11` orbit at `L = 5/66` is strictly decreasing. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_succ_lt (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n + 1] (8 / 11) <
      (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) := by
  have hgt :=
    foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_gt_oneEleventh n
  have hle :=
    foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_le_eightElevenths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveSixtySixths_sub_self
    (x := (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11)) (by linarith)
  have hneg : ((foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) - 1 / 11) *
        ((foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) - 5 / 6) /
        (1 - (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`8/11` orbit at `L = 5/66` is strictly antitone as a sequence. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_succ_lt n

/-- Geometric decay of the start-`8/11` excess over `1/11`, with rate
`11/60`. -/
lemma foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_sub_oneEleventh_le
    (n : ℕ) :
    (foldUpperArgMap (5 / 66 : ℝ))^[n] (8 / 11) - 1 / 11 ≤
      (49 / 11 : ℝ) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_sub_oneEleventh n
  have hden := fiveSixtySixthsUpperEightEleventhsDenominator_pos n
  rw [hsub]
  apply (div_le_iff₀ hden).2
  have hDlower : 11 * (60 : ℝ) ^ n ≤ 11 * 60 ^ n + 66 * 11 ^ n := by
    have h11 : (0 : ℝ) ≤ 11 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`8/11` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_one :
    (foldUpperArgMap (5 / 66 : ℝ))^[1] (8 / 11) = 95 / 198 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  norm_num

/-- Second exact value of the start-`8/11` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_two :
    (foldUpperArgMap (5 / 66 : ℝ))^[2] (8 / 11) = 1465 / 6798 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  norm_num

/-- Third exact value of the start-`8/11` orbit. -/
theorem foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths_three :
    (foldUpperArgMap (5 / 66 : ℝ))^[3] (8 / 11) = 41315 / 351978 := by
  rw [foldUpperArgMap_fiveSixtySixths_iterate_eightElevenths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFiveSixtySixths
