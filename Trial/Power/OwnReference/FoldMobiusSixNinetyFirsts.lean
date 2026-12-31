import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact fold-Möbius iterates at `L = 6/91`

This file develops a fresh rational slice using only
`FoldThresholdMobiusAlgebra`.  The upper map at `6/91` has fixed points
`1/13` and `6/7`, discriminant `(71/91)^2`, and multipliers `13/84`
and `84/13`.

We compute the closed-form orbit from zero and from the fresh rational start
`5/8`.  Every orbit has a positive-denominator certificate, exact
displacements from both fixed points, range and strict monotonicity laws, a
geometric displacement bound, and its first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixNinetyFirsts

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 6/91` -/

/-- The upper fixed-point discriminant at `6/91` is `(71/91)^2`. -/
lemma foldUpperArgMap_sixNinetyFirsts_discriminant_sq :
    (6 / 91 : ℝ) ^ 2 - 6 * (6 / 91) + 1 = (71 / 91 : ℝ) ^ 2 := by
  norm_num

/-- The upper map at `6/91` fixes `1/13`. -/
theorem foldUpperArgMap_sixNinetyFirsts_oneThirteenth :
    foldUpperArgMap (6 / 91 : ℝ) (1 / 13) = 1 / 13 := by
  norm_num [foldUpperArgMap]

/-- The upper map at `6/91` fixes `6/7`. -/
theorem foldUpperArgMap_sixNinetyFirsts_sixSevenths :
    foldUpperArgMap (6 / 91 : ℝ) (6 / 7) = 6 / 7 := by
  norm_num [foldUpperArgMap]

/-- The multiplier at the attracting fixed point `1/13` is `13/84`. -/
theorem foldUpperArgMap_sixNinetyFirsts_hasDerivAt_oneThirteenth :
    HasDerivAt (foldUpperArgMap (6 / 91 : ℝ)) (13 / 84) (1 / 13) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (1 / 13 : ℝ)).const_add 1).const_mul (6 / 91 : ℝ)).div
    ((hasDerivAt_const (1 / 13 : ℝ) 1).sub (hasDerivAt_id (1 / 13 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `6/7` is `84/13`. -/
theorem foldUpperArgMap_sixNinetyFirsts_hasDerivAt_sixSevenths :
    HasDerivAt (foldUpperArgMap (6 / 91 : ℝ)) (84 / 13) (6 / 7) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (6 / 7 : ℝ)).const_add 1).const_mul (6 / 91 : ℝ)).div
    ((hasDerivAt_const (6 / 7 : ℝ) 1).sub (hasDerivAt_id (6 / 7 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldUpperArgMap_sixNinetyFirsts_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (6 / 91 : ℝ) x - x =
      (x - 1 / 13) * (x - 6 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `1/13`, with pole factor `1/7`. -/
lemma foldUpperArgMap_sixNinetyFirsts_sub_oneThirteenth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (6 / 91 : ℝ) x - 1 / 13 =
      (1 / 7) * (x - 1 / 13) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `6/7`, with pole factor `12/13`. -/
lemma foldUpperArgMap_sixNinetyFirsts_sub_sixSevenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (6 / 91 : ℝ) x - 6 / 7 =
      (12 / 13) * (x - 6 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `6/91` -/

/-- The denominator of the upper zero-start closed form is positive. -/
lemma sixNinetyFirstsUpperZeroDenominator_pos (n : ℕ) :
    0 < 78 * (84 : ℝ) ^ n - 7 * 13 ^ n := by
  have hpow : (13 : ℝ) ^ n ≤ 84 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h84 : (0 : ℝ) < 84 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper zero-start orbit has the exact closed form
`6 * (84^n - 13^n) / (78 * 84^n - 7 * 13^n)`. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_zero (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 =
      6 * ((84 : ℝ) ^ n - 13 ^ n) / (78 * 84 ^ n - 7 * 13 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 84 ^ n
      let B : ℝ := 13 ^ n
      let D : ℝ := 78 * A - 7 * B
      let N : ℝ := 6 * (A - B)
      let E : ℝ := 78 * (A * 84) - 7 * (B * 13)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (sixNinetyFirstsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sixNinetyFirstsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 84 * A - 13 * B ≠ 0 := by
        have hpos : 0 < 84 * A - 13 * B := by nlinarith
        exact hpos.ne'
      have hM : 72 * A - B ≠ 0 := by
        have hpos : 0 < 72 * A - B := by nlinarith
        exact hpos.ne'
      have hP' : A * 84 - B * 13 ≠ 0 := by
        have hpos : 0 < A * 84 - B * 13 := by nlinarith
        exact hpos.ne'
      have hM' : A * 72 - B ≠ 0 := by
        have hpos : 0 < A * 72 - B := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (84 * A - 13 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (72 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (6 / 91 : ℝ) * (1 + N / D) / (1 - N / D) =
        6 * (A * 84 - B * 13) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper zero-start orbit from `1/13`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_sub_oneThirteenth (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 - 1 / 13 =
      -(71 * (13 : ℝ) ^ n) / (13 * (78 * 84 ^ n - 7 * 13 ^ n)) := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  have hD : 78 * (84 : ℝ) ^ n - 7 * 13 ^ n ≠ 0 :=
    (sixNinetyFirstsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (13 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (13 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (13 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper zero-start orbit from `6/7`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_sub_sixSevenths (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 - 6 / 7 =
      -(426 * (84 : ℝ) ^ n) / (7 * (78 * 84 ^ n - 7 * 13 ^ n)) := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  have hD : 78 * (84 : ℝ) ^ n - 7 * 13 ^ n ≠ 0 :=
    (sixNinetyFirstsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper zero-start iterate is nonnegative and below `1/13`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_nonneg_and_lt_oneThirteenth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 < 1 / 13 := by
  have hden := sixNinetyFirstsUpperZeroDenominator_pos n
  have hpow : (13 : ℝ) ^ n ≤ 84 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h13 : (0 : ℝ) < 13 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The upper zero-start orbit strictly increases at each step. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 <
      (foldUpperArgMap (6 / 91 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_sixNinetyFirsts_iterate_zero_nonneg_and_lt_oneThirteenth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sixNinetyFirsts_sub_self
    (x := (foldUpperArgMap (6 / 91 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (6 / 91 : ℝ))^[n] 0 - 1 / 13) *
          ((foldUpperArgMap (6 / 91 : ℝ))^[n] 0 - 6 / 7) /
        (1 - (foldUpperArgMap (6 / 91 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The upper zero-start orbit is strictly monotone. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (6 / 91 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_sixNinetyFirsts_iterate_zero_lt_succ n

/-- Geometric decay of the upper zero-start shortfall, with rate `13/84`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_zero_oneThirteenth_sub_le (n : ℕ) :
    1 / 13 - (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 ≤
      (1 / 13) * ((13 : ℝ) / 84) ^ n := by
  have hsub := foldUpperArgMap_sixNinetyFirsts_iterate_zero_sub_oneThirteenth n
  have hden := sixNinetyFirstsUpperZeroDenominator_pos n
  have hpow : (13 : ℝ) ^ n ≤ 84 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 13 - (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 =
      71 * (13 : ℝ) ^ n / (13 * (78 * 84 ^ n - 7 * 13 ^ n)) := by
    rw [show 1 / 13 - (foldUpperArgMap (6 / 91 : ℝ))^[n] 0 =
      -((foldUpperArgMap (6 / 91 : ℝ))^[n] 0 - 1 / 13) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 13 * (78 * 84 ^ n - 7 * 13 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 71 * (84 : ℝ) ^ n ≤ 78 * 84 ^ n - 7 * 13 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((13 : ℝ) / 84) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (84 : ℝ) ^ n * ((13 : ℝ) / 84) ^ n = 13 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_zero_one :
    (foldUpperArgMap (6 / 91 : ℝ))^[1] 0 = 6 / 91 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  norm_num

/-- Second exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_zero_two :
    (foldUpperArgMap (6 / 91 : ℝ))^[2] 0 = 582 / 7735 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  norm_num

/-- Third exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_zero_three :
    (foldUpperArgMap (6 / 91 : ℝ))^[3] 0 = 49902 / 650923 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_zero]
  norm_num

/-! ### The fresh start `5/8` for the upper map at `6/91` -/

/-- The denominator of the upper start-`5/8` closed form is positive. -/
lemma sixNinetyFirstsUpperFiveEighthsDenominator_pos (n : ℕ) :
    0 < 169 * (84 : ℝ) ^ n + 399 * 13 ^ n := by
  have h84 : (0 : ℝ) < 84 ^ n := pow_pos (by norm_num) n
  have h13 : (0 : ℝ) < 13 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper orbit from `5/8` has the exact closed form
`(13 * 84^n + 342 * 13^n) / (169 * 84^n + 399 * 13^n)`. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) =
      (13 * (84 : ℝ) ^ n + 342 * 13 ^ n) /
        (169 * 84 ^ n + 399 * 13 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 84 ^ n
      let B : ℝ := 13 ^ n
      let D : ℝ := 169 * A + 399 * B
      let N : ℝ := 13 * A + 342 * B
      let E : ℝ := 169 * (A * 84) + 399 * (B * 13)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (sixNinetyFirstsUpperFiveEighthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sixNinetyFirstsUpperFiveEighthsDenominator_pos (n + 1)).ne'
      have hP : 182 * A + 741 * B ≠ 0 := by
        have hpos : 0 < 182 * A + 741 * B := by nlinarith
        exact hpos.ne'
      have hM : 156 * A + 57 * B ≠ 0 := by
        have hpos : 0 < 156 * A + 57 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 182 + B * 741 ≠ 0 := by
        have hpos : 0 < A * 182 + B * 741 := by nlinarith
        exact hpos.ne'
      have hM' : A * 156 + B * 57 ≠ 0 := by
        have hpos : 0 < A * 156 + B * 57 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (182 * A + 741 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (156 * A + 57 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (6 / 91 : ℝ) * (1 + N / D) / (1 - N / D) =
        (13 * (A * 84) + 342 * (B * 13)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper start-`5/8` orbit from `1/13`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_sub_oneThirteenth
    (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) - 1 / 13 =
      4047 * (13 : ℝ) ^ n / (13 * (169 * 84 ^ n + 399 * 13 ^ n)) := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  have hD : 169 * (84 : ℝ) ^ n + 399 * 13 ^ n ≠ 0 :=
    (sixNinetyFirstsUpperFiveEighthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (13 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (13 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (13 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper start-`5/8` orbit from `6/7`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_sub_sixSevenths
    (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) - 6 / 7 =
      -(923 * (84 : ℝ) ^ n) / (7 * (169 * 84 ^ n + 399 * 13 ^ n)) := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  have hD : 169 * (84 : ℝ) ^ n + 399 * 13 ^ n ≠ 0 :=
    (sixNinetyFirstsUpperFiveEighthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper start-`5/8` iterate lies strictly above `1/13`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_gt_oneThirteenth
    (n : ℕ) :
    1 / 13 < (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) := by
  have hsub :=
    foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_sub_oneThirteenth n
  have hD := sixNinetyFirstsUpperFiveEighthsDenominator_pos n
  have h13 : (0 : ℝ) < 13 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 4047 * (13 : ℝ) ^ n /
      (13 * (169 * 84 ^ n + 399 * 13 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every upper start-`5/8` iterate is at most `5/8`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_le_fiveEighths (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) ≤ 5 / 8 := by
  have hden := sixNinetyFirstsUpperFiveEighthsDenominator_pos n
  have hpow : (13 : ℝ) ^ n ≤ 84 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The upper start-`5/8` orbit strictly decreases at each step. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_succ_lt (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n + 1] (5 / 8) <
      (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) := by
  have hgt :=
    foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_gt_oneThirteenth n
  have hle := foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_le_fiveEighths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sixNinetyFirsts_sub_self
    (x := (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8)) (by linarith)
  have hneg : ((foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) - 1 / 13) *
        ((foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) - 6 / 7) /
        (1 - (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The upper start-`5/8` orbit is strictly antitone. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_succ_lt n

/-- Geometric decay of the upper start-`5/8` excess, with rate `13/84`. -/
lemma foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_sub_oneThirteenth_le
    (n : ℕ) :
    (foldUpperArgMap (6 / 91 : ℝ))^[n] (5 / 8) - 1 / 13 ≤
      (4047 / 2197 : ℝ) * ((13 : ℝ) / 84) ^ n := by
  have hsub :=
    foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_sub_oneThirteenth n
  have hden := sixNinetyFirstsUpperFiveEighthsDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 13 * (169 * 84 ^ n + 399 * 13 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 169 * (84 : ℝ) ^ n ≤ 169 * 84 ^ n + 399 * 13 ^ n := by
    have h13 : (0 : ℝ) ≤ 13 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((13 : ℝ) / 84) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (84 : ℝ) ^ n * ((13 : ℝ) / 84) ^ n = 13 ^ n := by
    rw [← mul_pow]
    norm_num
  have h169 : 169 * (84 : ℝ) ^ n * ((13 : ℝ) / 84) ^ n = 169 * 13 ^ n := by
    rw [mul_assoc, hprod]
  nlinarith [hmul, h169]

/-- First exact value of the upper start-`5/8` orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_one :
    (foldUpperArgMap (6 / 91 : ℝ))^[1] (5 / 8) = 2 / 7 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  norm_num

/-- Second exact value of the upper start-`5/8` orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_two :
    (foldUpperArgMap (6 / 91 : ℝ))^[2] (5 / 8) = 54 / 455 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  norm_num

/-- Third exact value of the upper start-`5/8` orbit. -/
theorem foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths_three :
    (foldUpperArgMap (6 / 91 : ℝ))^[3] (5 / 8) = 3054 / 36491 := by
  rw [foldUpperArgMap_sixNinetyFirsts_iterate_fiveEighths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixNinetyFirsts
