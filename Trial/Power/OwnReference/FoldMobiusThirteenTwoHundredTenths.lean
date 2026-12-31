import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact fold-Möbius iterates at `L = 13/210`

This file develops a fresh rational slice using only
`FoldThresholdMobiusAlgebra`.  The upper map at `13/210` has fixed points
`1/14` and `13/15`, discriminant `(167/210)^2`, and multipliers `28/195`
and `195/28`.

We compute the closed-form orbit from zero and from the fresh nonzero rational
start `1/2`.  Every orbit has a positive-denominator certificate, exact
displacements from both fixed points, range and strict monotonicity laws, a
geometric displacement bound, and its first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThirteenTwoHundredTenths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 13/210` -/

/-- The upper fixed-point discriminant at `13/210` is `(167/210)^2`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_discriminant_sq :
    (13 / 210 : ℝ) ^ 2 - 6 * (13 / 210) + 1 = (167 / 210 : ℝ) ^ 2 := by
  norm_num

/-- The upper map at `13/210` fixes `1/14`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_oneFourteenth :
    foldUpperArgMap (13 / 210 : ℝ) (1 / 14) = 1 / 14 := by
  norm_num [foldUpperArgMap]

/-- The upper map at `13/210` fixes `13/15`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_thirteenFifteenths :
    foldUpperArgMap (13 / 210 : ℝ) (13 / 15) = 13 / 15 := by
  norm_num [foldUpperArgMap]

/-- The multiplier at the attracting fixed point `1/14` is `28/195`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_hasDerivAt_oneFourteenth :
    HasDerivAt (foldUpperArgMap (13 / 210 : ℝ)) (28 / 195) (1 / 14) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (1 / 14 : ℝ)).const_add 1).const_mul (13 / 210 : ℝ)).div
    ((hasDerivAt_const (1 / 14 : ℝ) 1).sub (hasDerivAt_id (1 / 14 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `13/15` is `195/28`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_hasDerivAt_thirteenFifteenths :
    HasDerivAt (foldUpperArgMap (13 / 210 : ℝ)) (195 / 28) (13 / 15) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (13 / 15 : ℝ)).const_add 1).const_mul (13 / 210 : ℝ)).div
    ((hasDerivAt_const (13 / 15 : ℝ) 1).sub (hasDerivAt_id (13 / 15 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (13 / 210 : ℝ) x - x =
      (x - 1 / 14) * (x - 13 / 15) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `1/14`, with pole factor `2/15`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_sub_oneFourteenth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (13 / 210 : ℝ) x - 1 / 14 =
      (2 / 15) * (x - 1 / 14) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `13/15`, with pole factor `13/14`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_sub_thirteenFifteenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (13 / 210 : ℝ) x - 13 / 15 =
      (13 / 14) * (x - 13 / 15) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `13/210` -/

/-- The denominator of the upper zero-start closed form is positive. -/
lemma thirteenTwoHundredTenthsUpperZeroDenominator_pos (n : ℕ) :
    0 < 182 * (195 : ℝ) ^ n - 15 * 28 ^ n := by
  have hpow : (28 : ℝ) ^ n ≤ 195 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h195 : (0 : ℝ) < 195 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper zero-start orbit has the exact closed form
`13 * (195^n - 28^n) / (182 * 195^n - 15 * 28^n)`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 =
      13 * ((195 : ℝ) ^ n - 28 ^ n) / (182 * 195 ^ n - 15 * 28 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 195 ^ n
      let B : ℝ := 28 ^ n
      let D : ℝ := 182 * A - 15 * B
      let N : ℝ := 13 * (A - B)
      let E : ℝ := 182 * (A * 195) - 15 * (B * 28)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (thirteenTwoHundredTenthsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (thirteenTwoHundredTenthsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 195 * A - 28 * B ≠ 0 := by
        have hpos : 0 < 195 * A - 28 * B := by nlinarith
        exact hpos.ne'
      have hM : 169 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 169 * A - 2 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 195 - B * 28 ≠ 0 := by
        have hpos : 0 < A * 195 - B * 28 := by nlinarith
        exact hpos.ne'
      have hM' : A * 169 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 169 - B * 2 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (195 * A - 28 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (169 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (13 / 210 : ℝ) * (1 + N / D) / (1 - N / D) =
        13 * (A * 195 - B * 28) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper zero-start orbit from `1/14`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_sub_oneFourteenth (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 - 1 / 14 =
      -(167 * (28 : ℝ) ^ n) / (14 * (182 * 195 ^ n - 15 * 28 ^ n)) := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  have hD : 182 * (195 : ℝ) ^ n - 15 * 28 ^ n ≠ 0 :=
    (thirteenTwoHundredTenthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (14 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (14 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (14 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper zero-start orbit from `13/15`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_sub_thirteenFifteenths (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 - 13 / 15 =
      -(2171 * (195 : ℝ) ^ n) / (15 * (182 * 195 ^ n - 15 * 28 ^ n)) := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  have hD : 182 * (195 : ℝ) ^ n - 15 * 28 ^ n ≠ 0 :=
    (thirteenTwoHundredTenthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (15 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (15 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (15 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper zero-start iterate is nonnegative and below `1/14`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_nonneg_and_lt_oneFourteenth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 < 1 / 14 := by
  have hden := thirteenTwoHundredTenthsUpperZeroDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 195 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h28 : (0 : ℝ) < 28 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The upper zero-start orbit strictly increases at each step. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 <
      (foldUpperArgMap (13 / 210 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_nonneg_and_lt_oneFourteenth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_thirteenTwoHundredTenths_sub_self
    (x := (foldUpperArgMap (13 / 210 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (13 / 210 : ℝ))^[n] 0 - 1 / 14) *
          ((foldUpperArgMap (13 / 210 : ℝ))^[n] 0 - 13 / 15) /
        (1 - (foldUpperArgMap (13 / 210 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The upper zero-start orbit is strictly monotone. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (13 / 210 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_lt_succ n

/-- Geometric decay of the upper zero-start shortfall, with rate `28/195`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_oneFourteenth_sub_le (n : ℕ) :
    1 / 14 - (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 ≤
      (1 / 14) * ((28 : ℝ) / 195) ^ n := by
  have hsub := foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_sub_oneFourteenth n
  have hden := thirteenTwoHundredTenthsUpperZeroDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 195 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 14 - (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 =
      167 * (28 : ℝ) ^ n / (14 * (182 * 195 ^ n - 15 * 28 ^ n)) := by
    rw [show 1 / 14 - (foldUpperArgMap (13 / 210 : ℝ))^[n] 0 =
      -((foldUpperArgMap (13 / 210 : ℝ))^[n] 0 - 1 / 14) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 14 * (182 * 195 ^ n - 15 * 28 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 167 * (195 : ℝ) ^ n ≤ 182 * 195 ^ n - 15 * 28 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 195) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (195 : ℝ) ^ n * ((28 : ℝ) / 195) ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_one :
    (foldUpperArgMap (13 / 210 : ℝ))^[1] 0 = 13 / 210 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  norm_num

/-- Second exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_two :
    (foldUpperArgMap (13 / 210 : ℝ))^[2] 0 = 2899 / 41370 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  norm_num

/-- Third exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero_three :
    (foldUpperArgMap (13 / 210 : ℝ))^[3] 0 = 575497 / 8078910 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_zero]
  norm_num

/-! ### The fresh start `1/2` for the upper map at `13/210` -/

/-- The denominator of the upper start-`1/2` closed form is positive. -/
lemma thirteenTwoHundredTenthsUpperHalfDenominator_pos (n : ℕ) :
    0 < 154 * (195 : ℝ) ^ n + 180 * 28 ^ n := by
  have h195 : (0 : ℝ) < 195 ^ n := pow_pos (by norm_num) n
  have h28 : (0 : ℝ) < 28 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper orbit from `1/2` has the exact closed form
`(11 * 195^n + 156 * 28^n) / (154 * 195^n + 180 * 28^n)`. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_half (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) =
      (11 * (195 : ℝ) ^ n + 156 * 28 ^ n) / (154 * 195 ^ n + 180 * 28 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 195 ^ n
      let B : ℝ := 28 ^ n
      let D : ℝ := 154 * A + 180 * B
      let N : ℝ := 11 * A + 156 * B
      let E : ℝ := 154 * (A * 195) + 180 * (B * 28)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (thirteenTwoHundredTenthsUpperHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (thirteenTwoHundredTenthsUpperHalfDenominator_pos (n + 1)).ne'
      have hP : 165 * A + 336 * B ≠ 0 := by
        have hpos : 0 < 165 * A + 336 * B := by nlinarith
        exact hpos.ne'
      have hM : 143 * A + 24 * B ≠ 0 := by
        have hpos : 0 < 143 * A + 24 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 165 + B * 336 ≠ 0 := by
        have hpos : 0 < A * 165 + B * 336 := by nlinarith
        exact hpos.ne'
      have hM' : A * 143 + B * 24 ≠ 0 := by
        have hpos : 0 < A * 143 + B * 24 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (165 * A + 336 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (143 * A + 24 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (13 / 210 : ℝ) * (1 + N / D) / (1 - N / D) =
        (11 * (A * 195) + 156 * (B * 28)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper start-`1/2` orbit from `1/14`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_sub_oneFourteenth (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) - 1 / 14 =
      2004 * (28 : ℝ) ^ n / (14 * (154 * 195 ^ n + 180 * 28 ^ n)) := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  have hD : 154 * (195 : ℝ) ^ n + 180 * 28 ^ n ≠ 0 :=
    (thirteenTwoHundredTenthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the upper start-`1/2` orbit from `13/15`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_sub_thirteenFifteenths (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) - 13 / 15 =
      -(1837 * (195 : ℝ) ^ n) / (15 * (154 * 195 ^ n + 180 * 28 ^ n)) := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  have hD : 154 * (195 : ℝ) ^ n + 180 * 28 ^ n ≠ 0 :=
    (thirteenTwoHundredTenthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Every upper start-`1/2` iterate lies strictly above `1/14`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_gt_oneFourteenth (n : ℕ) :
    1 / 14 < (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) := by
  have hsub := foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_sub_oneFourteenth n
  have hD := thirteenTwoHundredTenthsUpperHalfDenominator_pos n
  have h28 : (0 : ℝ) < 28 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 2004 * (28 : ℝ) ^ n /
      (14 * (154 * 195 ^ n + 180 * 28 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every upper start-`1/2` iterate is at most `1/2`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_le_half (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := thirteenTwoHundredTenthsUpperHalfDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 195 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The upper start-`1/2` orbit strictly decreases at each step. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) := by
  have hgt := foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_gt_oneFourteenth n
  have hle := foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_le_half n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_thirteenTwoHundredTenths_sub_self
    (x := (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2)) (by linarith)
  have hneg : ((foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) - 1 / 14) *
        ((foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) - 13 / 15) /
        (1 - (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The upper start-`1/2` orbit is strictly antitone. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_succ_lt n

/-- Geometric decay of the upper start-`1/2` excess, with rate `28/195`. -/
lemma foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_sub_oneFourteenth_le (n : ℕ) :
    (foldUpperArgMap (13 / 210 : ℝ))^[n] (1 / 2) - 1 / 14 ≤
      (2004 / 2156 : ℝ) * ((28 : ℝ) / 195) ^ n := by
  have hsub := foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_sub_oneFourteenth n
  have hden := thirteenTwoHundredTenthsUpperHalfDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 14 * (154 * 195 ^ n + 180 * 28 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 154 * (195 : ℝ) ^ n ≤ 154 * 195 ^ n + 180 * 28 ^ n := by
    have h28 : (0 : ℝ) ≤ 28 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 195) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (195 : ℝ) ^ n * ((28 : ℝ) / 195) ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_one :
    (foldUpperArgMap (13 / 210 : ℝ))^[1] (1 / 2) = 13 / 70 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  norm_num

/-- Second exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_two :
    (foldUpperArgMap (13 / 210 : ℝ))^[2] (1 / 2) = 1079 / 11970 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  norm_num

/-- Third exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_thirteenTwoHundredTenths_iterate_half_three :
    (foldUpperArgMap (13 / 210 : ℝ))^[3] (1 / 2) = 169637 / 2287110 := by
  rw [foldUpperArgMap_thirteenTwoHundredTenths_iterate_half]
  norm_num


end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThirteenTwoHundredTenths
