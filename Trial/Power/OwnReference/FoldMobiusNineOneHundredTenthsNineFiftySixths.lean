import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact fold-Möbius iterates at `L = 9/110` and `L = 9/56`

This file develops two fresh rational slices using only
`FoldThresholdMobiusAlgebra`.  The upper map at `9/110` has fixed points
`1/10` and `9/11`, discriminant `(79/110)^2`, and multipliers `20/99` and
`99/20`.  The lower map at `9/56` has fixed points `1/8` and `-9/7`,
discriminant `(79/56)^2`, and multipliers `-16/63` and `-63/16`.

For each map we compute the closed-form orbit from zero and from a fresh
nonzero rational start (`1/2` above and `3/5` below).  Every orbit has a
positive-denominator certificate, exact displacements from both fixed points,
range and monotonicity or parity-oscillation laws, a geometric displacement
bound, and its first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusNineOneHundredTenthsNineFiftySixths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 9/110` -/

/-- The upper fixed-point discriminant at `9/110` is `(79/110)^2`. -/
lemma foldUpperArgMap_nineOneHundredTenths_discriminant_sq :
    (9 / 110 : ℝ) ^ 2 - 6 * (9 / 110) + 1 = (79 / 110 : ℝ) ^ 2 := by
  norm_num

/-- The upper map at `9/110` fixes `1/10`. -/
theorem foldUpperArgMap_nineOneHundredTenths_oneTenth :
    foldUpperArgMap (9 / 110 : ℝ) (1 / 10) = 1 / 10 := by
  norm_num [foldUpperArgMap]

/-- The upper map at `9/110` fixes `9/11`. -/
theorem foldUpperArgMap_nineOneHundredTenths_nineElevenths :
    foldUpperArgMap (9 / 110 : ℝ) (9 / 11) = 9 / 11 := by
  norm_num [foldUpperArgMap]

/-- The multiplier at the attracting fixed point `1/10` is `20/99`. -/
theorem foldUpperArgMap_nineOneHundredTenths_hasDerivAt_oneTenth :
    HasDerivAt (foldUpperArgMap (9 / 110 : ℝ)) (20 / 99) (1 / 10) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (1 / 10 : ℝ)).const_add 1).const_mul (9 / 110 : ℝ)).div
    ((hasDerivAt_const (1 / 10 : ℝ) 1).sub (hasDerivAt_id (1 / 10 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `9/11` is `99/20`. -/
theorem foldUpperArgMap_nineOneHundredTenths_hasDerivAt_nineElevenths :
    HasDerivAt (foldUpperArgMap (9 / 110 : ℝ)) (99 / 20) (9 / 11) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (9 / 11 : ℝ)).const_add 1).const_mul (9 / 110 : ℝ)).div
    ((hasDerivAt_const (9 / 11 : ℝ) 1).sub (hasDerivAt_id (9 / 11 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldUpperArgMap_nineOneHundredTenths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (9 / 110 : ℝ) x - x =
      (x - 1 / 10) * (x - 9 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `1/10`, with pole factor `2/11`. -/
lemma foldUpperArgMap_nineOneHundredTenths_sub_oneTenth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (9 / 110 : ℝ) x - 1 / 10 =
      (2 / 11) * (x - 1 / 10) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `9/11`, with pole factor `9/10`. -/
lemma foldUpperArgMap_nineOneHundredTenths_sub_nineElevenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (9 / 110 : ℝ) x - 9 / 11 =
      (9 / 10) * (x - 9 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `9/110` -/

/-- The denominator of the upper zero-start closed form is positive. -/
lemma nineOneHundredTenthsUpperZeroDenominator_pos (n : ℕ) :
    0 < 90 * (99 : ℝ) ^ n - 11 * 20 ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 99 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h99 : (0 : ℝ) < 99 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper zero-start orbit has the exact closed form
`9 * (99^n - 20^n) / (90 * 99^n - 11 * 20^n)`. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 =
      9 * ((99 : ℝ) ^ n - 20 ^ n) / (90 * 99 ^ n - 11 * 20 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 99 ^ n
      let B : ℝ := 20 ^ n
      let D : ℝ := 90 * A - 11 * B
      let N : ℝ := 9 * (A - B)
      let E : ℝ := 90 * (A * 99) - 11 * (B * 20)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (nineOneHundredTenthsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (nineOneHundredTenthsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 99 * A - 20 * B ≠ 0 := by
        have hpos : 0 < 99 * A - 20 * B := by nlinarith
        exact hpos.ne'
      have hM : 81 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 81 * A - 2 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 99 - B * 20 ≠ 0 := by
        have hpos : 0 < A * 99 - B * 20 := by nlinarith
        exact hpos.ne'
      have hM' : A * 81 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 81 - B * 2 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (99 * A - 20 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (81 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (9 / 110 : ℝ) * (1 + N / D) / (1 - N / D) =
        9 * (A * 99 - B * 20) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper zero-start orbit from `1/10`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_sub_oneTenth (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 - 1 / 10 =
      -(79 * (20 : ℝ) ^ n) / (10 * (90 * 99 ^ n - 11 * 20 ^ n)) := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  have hD : 90 * (99 : ℝ) ^ n - 11 * 20 ^ n ≠ 0 :=
    (nineOneHundredTenthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (10 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (10 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (10 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper zero-start orbit from `9/11`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_sub_nineElevenths (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 - 9 / 11 =
      -(711 * (99 : ℝ) ^ n) / (11 * (90 * 99 ^ n - 11 * 20 ^ n)) := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  have hD : 90 * (99 : ℝ) ^ n - 11 * 20 ^ n ≠ 0 :=
    (nineOneHundredTenthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper zero-start iterate is nonnegative and below `1/10`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_nonneg_and_lt_oneTenth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 < 1 / 10 := by
  have hden := nineOneHundredTenthsUpperZeroDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 99 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The upper zero-start orbit strictly increases at each step. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 <
      (foldUpperArgMap (9 / 110 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_nineOneHundredTenths_iterate_zero_nonneg_and_lt_oneTenth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_nineOneHundredTenths_sub_self
    (x := (foldUpperArgMap (9 / 110 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (9 / 110 : ℝ))^[n] 0 - 1 / 10) *
          ((foldUpperArgMap (9 / 110 : ℝ))^[n] 0 - 9 / 11) /
        (1 - (foldUpperArgMap (9 / 110 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The upper zero-start orbit is strictly monotone. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (9 / 110 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_nineOneHundredTenths_iterate_zero_lt_succ n

/-- Geometric decay of the upper zero-start shortfall, with rate `20/99`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_zero_oneTenth_sub_le (n : ℕ) :
    1 / 10 - (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 ≤
      (1 / 10) * ((20 : ℝ) / 99) ^ n := by
  have hsub := foldUpperArgMap_nineOneHundredTenths_iterate_zero_sub_oneTenth n
  have hden := nineOneHundredTenthsUpperZeroDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 99 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 10 - (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 =
      79 * (20 : ℝ) ^ n / (10 * (90 * 99 ^ n - 11 * 20 ^ n)) := by
    rw [show 1 / 10 - (foldUpperArgMap (9 / 110 : ℝ))^[n] 0 =
      -((foldUpperArgMap (9 / 110 : ℝ))^[n] 0 - 1 / 10) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 10 * (90 * 99 ^ n - 11 * 20 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 79 * (99 : ℝ) ^ n ≤ 90 * 99 ^ n - 11 * 20 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((20 : ℝ) / 99) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (99 : ℝ) ^ n * ((20 : ℝ) / 99) ^ n = 20 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_zero_one :
    (foldUpperArgMap (9 / 110 : ℝ))^[1] 0 = 9 / 110 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  norm_num

/-- Second exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_zero_two :
    (foldUpperArgMap (9 / 110 : ℝ))^[2] 0 = 1071 / 11110 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  norm_num

/-- Third exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_zero_three :
    (foldUpperArgMap (9 / 110 : ℝ))^[3] 0 = 109629 / 1104290 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_zero]
  norm_num

/-! ### The fresh start `1/2` for the upper map at `9/110` -/

/-- The denominator of the upper start-`1/2` closed form is positive. -/
lemma nineOneHundredTenthsUpperHalfDenominator_pos (n : ℕ) :
    0 < 70 * (99 : ℝ) ^ n + 88 * 20 ^ n := by
  have h99 : (0 : ℝ) < 99 ^ n := pow_pos (by norm_num) n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper orbit from `1/2` has the exact closed form
`(7 * 99^n + 72 * 20^n) / (70 * 99^n + 88 * 20^n)`. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_half (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) =
      (7 * (99 : ℝ) ^ n + 72 * 20 ^ n) / (70 * 99 ^ n + 88 * 20 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 99 ^ n
      let B : ℝ := 20 ^ n
      let D : ℝ := 70 * A + 88 * B
      let N : ℝ := 7 * A + 72 * B
      let E : ℝ := 70 * (A * 99) + 88 * (B * 20)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (nineOneHundredTenthsUpperHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (nineOneHundredTenthsUpperHalfDenominator_pos (n + 1)).ne'
      have hP : 77 * A + 160 * B ≠ 0 := by
        have hpos : 0 < 77 * A + 160 * B := by nlinarith
        exact hpos.ne'
      have hM : 63 * A + 16 * B ≠ 0 := by
        have hpos : 0 < 63 * A + 16 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 77 + B * 160 ≠ 0 := by
        have hpos : 0 < A * 77 + B * 160 := by nlinarith
        exact hpos.ne'
      have hM' : A * 63 + B * 16 ≠ 0 := by
        have hpos : 0 < A * 63 + B * 16 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (77 * A + 160 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (63 * A + 16 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (9 / 110 : ℝ) * (1 + N / D) / (1 - N / D) =
        (7 * (A * 99) + 72 * (B * 20)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper start-`1/2` orbit from `1/10`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_sub_oneTenth (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) - 1 / 10 =
      316 * (20 : ℝ) ^ n / (5 * (70 * 99 ^ n + 88 * 20 ^ n)) := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  have hD : 70 * (99 : ℝ) ^ n + 88 * 20 ^ n ≠ 0 :=
    (nineOneHundredTenthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the upper start-`1/2` orbit from `9/11`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_sub_nineElevenths (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) - 9 / 11 =
      -(553 * (99 : ℝ) ^ n) / (11 * (70 * 99 ^ n + 88 * 20 ^ n)) := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  have hD : 70 * (99 : ℝ) ^ n + 88 * 20 ^ n ≠ 0 :=
    (nineOneHundredTenthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Every upper start-`1/2` iterate lies strictly above `1/10`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_gt_oneTenth (n : ℕ) :
    1 / 10 < (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) := by
  have hsub := foldUpperArgMap_nineOneHundredTenths_iterate_half_sub_oneTenth n
  have hD := nineOneHundredTenthsUpperHalfDenominator_pos n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 316 * (20 : ℝ) ^ n /
      (5 * (70 * 99 ^ n + 88 * 20 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every upper start-`1/2` iterate is at most `1/2`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_le_half (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := nineOneHundredTenthsUpperHalfDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 99 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The upper start-`1/2` orbit strictly decreases at each step. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) := by
  have hgt := foldUpperArgMap_nineOneHundredTenths_iterate_half_gt_oneTenth n
  have hle := foldUpperArgMap_nineOneHundredTenths_iterate_half_le_half n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_nineOneHundredTenths_sub_self
    (x := (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2)) (by linarith)
  have hneg : ((foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) - 1 / 10) *
        ((foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) - 9 / 11) /
        (1 - (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The upper start-`1/2` orbit is strictly antitone. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_nineOneHundredTenths_iterate_half_succ_lt n

/-- Geometric decay of the upper start-`1/2` excess, with rate `20/99`. -/
lemma foldUpperArgMap_nineOneHundredTenths_iterate_half_sub_oneTenth_le (n : ℕ) :
    (foldUpperArgMap (9 / 110 : ℝ))^[n] (1 / 2) - 1 / 10 ≤
      (158 / 175 : ℝ) * ((20 : ℝ) / 99) ^ n := by
  have hsub := foldUpperArgMap_nineOneHundredTenths_iterate_half_sub_oneTenth n
  have hden := nineOneHundredTenthsUpperHalfDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 5 * (70 * 99 ^ n + 88 * 20 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 70 * (99 : ℝ) ^ n ≤ 70 * 99 ^ n + 88 * 20 ^ n := by
    have h20 : (0 : ℝ) ≤ 20 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((20 : ℝ) / 99) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (99 : ℝ) ^ n * ((20 : ℝ) / 99) ^ n = 20 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_half_one :
    (foldUpperArgMap (9 / 110 : ℝ))^[1] (1 / 2) = 27 / 110 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  norm_num

/-- Second exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_half_two :
    (foldUpperArgMap (9 / 110 : ℝ))^[2] (1 / 2) = 1233 / 9130 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  norm_num

/-- Third exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_nineOneHundredTenths_iterate_half_three :
    (foldUpperArgMap (9 / 110 : ℝ))^[3] (1 / 2) = 93267 / 868670 := by
  rw [foldUpperArgMap_nineOneHundredTenths_iterate_half]
  norm_num

/-! ## The lower map at the fresh parameter `L = 9/56` -/

/-- The lower fixed-point discriminant at `9/56` is `(79/56)^2`. -/
lemma foldLowerArgMap_nineFiftySixths_discriminant_sq :
    (9 / 56 : ℝ) ^ 2 + 6 * (9 / 56) + 1 = (79 / 56 : ℝ) ^ 2 := by
  norm_num

/-- The lower map at `9/56` fixes `1/8`. -/
theorem foldLowerArgMap_nineFiftySixths_oneEighth :
    foldLowerArgMap (9 / 56 : ℝ) (1 / 8) = 1 / 8 := by
  norm_num [foldLowerArgMap]

/-- The lower map at `9/56` fixes `-9/7`. -/
theorem foldLowerArgMap_nineFiftySixths_negNineSevenths :
    foldLowerArgMap (9 / 56 : ℝ) (-9 / 7) = -9 / 7 := by
  norm_num [foldLowerArgMap]

/-- The multiplier at the attracting fixed point `1/8` is `-16/63`. -/
theorem foldLowerArgMap_nineFiftySixths_hasDerivAt_oneEighth :
    HasDerivAt (foldLowerArgMap (9 / 56 : ℝ)) (-16 / 63) (1 / 8) := by
  unfold foldLowerArgMap
  convert (((hasDerivAt_const (1 / 8 : ℝ) 1).sub (hasDerivAt_id (1 / 8 : ℝ))).const_mul
    (9 / 56 : ℝ)).div ((hasDerivAt_const (1 / 8 : ℝ) 1).add (hasDerivAt_id (1 / 8 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `-9/7` is `-63/16`. -/
theorem foldLowerArgMap_nineFiftySixths_hasDerivAt_negNineSevenths :
    HasDerivAt (foldLowerArgMap (9 / 56 : ℝ)) (-63 / 16) (-9 / 7) := by
  unfold foldLowerArgMap
  convert (((hasDerivAt_const (-9 / 7 : ℝ) 1).sub (hasDerivAt_id (-9 / 7 : ℝ))).const_mul
    (9 / 56 : ℝ)).div
    ((hasDerivAt_const (-9 / 7 : ℝ) 1).add (hasDerivAt_id (-9 / 7 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldLowerArgMap_nineFiftySixths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (9 / 56 : ℝ) x - x =
      -(x - 1 / 8) * (x + 9 / 7) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement from `1/8`, with pole factor `-2/7`. -/
lemma foldLowerArgMap_nineFiftySixths_sub_oneEighth {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (9 / 56 : ℝ) x - 1 / 8 =
      -(2 / 7) * (x - 1 / 8) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement from `-9/7`, with pole factor `9/8`. -/
lemma foldLowerArgMap_nineFiftySixths_add_nineSevenths {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (9 / 56 : ℝ) x + 9 / 7 =
      (9 / 8) * (x + 9 / 7) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-! ### Absolute-value helpers for powers of `-16` -/

lemma abs_negSixteen_pow_nineFiftySixths (n : ℕ) :
    |(-16 : ℝ) ^ n| = 16 ^ n := by
  rw [abs_pow]
  norm_num

lemma negSixteen_pow_le_sixtyThree_pow_nineFiftySixths (n : ℕ) :
    (-16 : ℝ) ^ n ≤ 63 ^ n := by
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-16 : ℝ) ^ n)
  rw [abs_negSixteen_pow_nineFiftySixths n] at h
  linarith

lemma neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths (n : ℕ) :
    -(63 : ℝ) ^ n ≤ (-16) ^ n := by
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-16 : ℝ) ^ n)
  rw [abs_negSixteen_pow_nineFiftySixths n] at h
  linarith

/-! ### The zero-start orbit of the lower map at `9/56` -/

/-- The denominator of the lower zero-start closed form is positive. -/
lemma nineFiftySixthsLowerZeroDenominator_pos (n : ℕ) :
    0 < 72 * (63 : ℝ) ^ n + 7 * (-16) ^ n := by
  have hC_ge := neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower zero-start orbit has the exact closed form
`9 * (63^n - (-16)^n) / (72 * 63^n + 7 * (-16)^n)`. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] 0 =
      9 * ((63 : ℝ) ^ n - (-16) ^ n) /
        (72 * 63 ^ n + 7 * (-16) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 63 ^ n
      let C : ℝ := (-16) ^ n
      let D : ℝ := 72 * A + 7 * C
      let N : ℝ := 9 * (A - C)
      let E : ℝ := 72 * (A * 63) + 7 * (C * (-16))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (nineFiftySixthsLowerZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (nineFiftySixthsLowerZeroDenominator_pos (n + 1)).ne'
      have hP : 81 * A - 2 * C ≠ 0 := by
        have hpos : 0 < 81 * A - 2 * C := by nlinarith
        exact hpos.ne'
      have hM : 63 * A + 16 * C ≠ 0 := by
        have hpos : 0 < 63 * A + 16 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 81 - C * 2 ≠ 0 := by
        have hpos : 0 < A * 81 - C * 2 := by nlinarith
        exact hpos.ne'
      have hM' : A * 63 + C * 16 ≠ 0 := by
        have hpos : 0 < A * 63 + C * 16 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (63 * A + 16 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (81 * A - 2 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (9 / 56 : ℝ) * (1 - N / D) / (1 + N / D) =
        9 * (A * 63 - C * (-16)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the lower zero-start orbit from `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_sub_oneEighth (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] 0 - 1 / 8 =
      -(79 * (-16 : ℝ) ^ n) / (8 * (72 * 63 ^ n + 7 * (-16) ^ n)) := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  have hD : 72 * (63 : ℝ) ^ n + 7 * (-16) ^ n ≠ 0 :=
    (nineFiftySixthsLowerZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (8 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (8 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the lower zero-start orbit from `-9/7`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_add_nineSevenths (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] 0 + 9 / 7 =
      711 * (63 : ℝ) ^ n / (7 * (72 * 63 ^ n + 7 * (-16) ^ n)) := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  have hD : 72 * (63 : ℝ) ^ n + 7 * (-16) ^ n ≠ 0 :=
    (nineFiftySixthsLowerZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every lower zero-start iterate lies in `[0,1)`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_nonneg_and_lt_one (n : ℕ) :
    0 ≤ (foldLowerArgMap (9 / 56 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (9 / 56 : ℝ))^[n] 0 < 1 := by
  have hden := nineFiftySixthsLowerZeroDenominator_pos n
  have hC_le := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
  have hC_ge := neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Even lower zero-start iterates lie strictly below `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_even_lt_oneEighth (k : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[2 * k] 0 < 1 / 8 := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_zero_sub_oneEighth (2 * k)
  have hC : (0 : ℝ) < (-16 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hD := nineFiftySixthsLowerZeroDenominator_pos (2 * k)
  have hneg : -(79 * (-16 : ℝ) ^ (2 * k)) /
      (8 * (72 * 63 ^ (2 * k) + 7 * (-16) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd lower zero-start iterates lie strictly above `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_odd_gt_oneEighth (k : ℕ) :
    1 / 8 < (foldLowerArgMap (9 / 56 : ℝ))^[2 * k + 1] 0 := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_zero_sub_oneEighth (2 * k + 1)
  have hC : (-16 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-16 : ℝ) ^ (2 * k) = (256 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (256 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := nineFiftySixthsLowerZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(79 * (-16 : ℝ) ^ (2 * k + 1)) /
      (8 * (72 * 63 ^ (2 * k + 1) + 7 * (-16) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement bound for the lower zero-start orbit. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_zero_abs_sub_oneEighth_le (n : ℕ) :
    |(foldLowerArgMap (9 / 56 : ℝ))^[n] 0 - 1 / 8| ≤
      (79 / 520 : ℝ) * ((16 : ℝ) / 63) ^ n := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_zero_sub_oneEighth n
  have hden := nineFiftySixthsLowerZeroDenominator_pos n
  have hC_ge := neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  have habs : |(-16 : ℝ) ^ n| = 16 ^ n := abs_negSixteen_pow_nineFiftySixths n
  have hnumabs : |-(79 * (-16 : ℝ) ^ n)| = 79 * 16 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 79), habs]
  have hdenabs :
      |8 * (72 * (63 : ℝ) ^ n + 7 * (-16) ^ n)| =
        8 * (72 * 63 ^ n + 7 * (-16) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 65 * (63 : ℝ) ^ n ≤ 72 * 63 ^ n + 7 * (-16) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 8 * (72 * 63 ^ n + 7 * (-16) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((16 : ℝ) / 63) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (63 : ℝ) ^ n * ((16 : ℝ) / 63) ^ n = 16 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the lower zero-start orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_zero_one :
    (foldLowerArgMap (9 / 56 : ℝ))^[1] 0 = 9 / 56 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  norm_num

/-- Second exact value of the lower zero-start orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_zero_two :
    (foldLowerArgMap (9 / 56 : ℝ))^[2] 0 = 423 / 3640 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  norm_num

/-- Third exact value of the lower zero-start orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_zero_three :
    (foldLowerArgMap (9 / 56 : ℝ))^[3] 0 = 28953 / 227528 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_zero]
  norm_num

/-! ### The fresh start `3/5` for the lower map at `9/56` -/

/-- The denominator of the lower start-`3/5` closed form is positive. -/
lemma nineFiftySixthsLowerThreeFifthsDenominator_pos (n : ℕ) :
    0 < 528 * (63 : ℝ) ^ n - 133 * (-16) ^ n := by
  have hC_le := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The lower orbit from `3/5` has the exact closed form
`(66 * 63^n + 171 * (-16)^n) / (528 * 63^n - 133 * (-16)^n)`. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_threeFifths (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) =
      (66 * (63 : ℝ) ^ n + 171 * (-16) ^ n) /
        (528 * 63 ^ n - 133 * (-16) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 63 ^ n
      let C : ℝ := (-16) ^ n
      let D : ℝ := 528 * A - 133 * C
      let N : ℝ := 66 * A + 171 * C
      let E : ℝ := 528 * (A * 63) - 133 * (C * (-16))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_sixtyThree_pow_le_negSixteen_pow_nineFiftySixths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (nineFiftySixthsLowerThreeFifthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (nineFiftySixthsLowerThreeFifthsDenominator_pos (n + 1)).ne'
      have hP : 594 * A + 38 * C ≠ 0 := by
        have hpos : 0 < 594 * A + 38 * C := by nlinarith
        exact hpos.ne'
      have hM : 462 * A - 304 * C ≠ 0 := by
        have hpos : 0 < 462 * A - 304 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 594 + C * 38 ≠ 0 := by
        have hpos : 0 < A * 594 + C * 38 := by nlinarith
        exact hpos.ne'
      have hM' : A * 462 - C * 304 ≠ 0 := by
        have hpos : 0 < A * 462 - C * 304 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (462 * A - 304 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (594 * A + 38 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (9 / 56 : ℝ) * (1 - N / D) / (1 + N / D) =
        (66 * (A * 63) + 171 * (C * (-16))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the lower start-`3/5` orbit from `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_sub_oneEighth (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) - 1 / 8 =
      1501 * (-16 : ℝ) ^ n / (8 * (528 * 63 ^ n - 133 * (-16) ^ n)) := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  have hD : 528 * (63 : ℝ) ^ n - 133 * (-16) ^ n ≠ 0 :=
    (nineFiftySixthsLowerThreeFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (8 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (8 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the lower start-`3/5` orbit from `-9/7`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_add_nineSevenths (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) + 9 / 7 =
      5214 * (63 : ℝ) ^ n / (7 * (528 * 63 ^ n - 133 * (-16) ^ n)) := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  have hD : 528 * (63 : ℝ) ^ n - 133 * (-16) ^ n ≠ 0 :=
    (nineFiftySixthsLowerThreeFifthsDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every lower start-`3/5` iterate remains in `[0,3/5]`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_nonneg_and_le_threeFifths
    (n : ℕ) :
    0 ≤ (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) ∧
      (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) ≤ 3 / 5 := by
  have hstep : ∀ {x : ℝ}, 0 ≤ x → x ≤ 3 / 5 →
      0 ≤ foldLowerArgMap (9 / 56 : ℝ) x ∧
        foldLowerArgMap (9 / 56 : ℝ) x ≤ 3 / 5 := by
    intro x hx0 hx1
    unfold foldLowerArgMap
    have hden : (0 : ℝ) < 1 + x := by linarith
    constructor
    · apply div_nonneg
      · exact mul_nonneg (by norm_num) (by linarith)
      · exact hden.le
    · rw [div_le_iff₀ hden]
      nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hstep ih.1 ih.2

/-- Every lower start-`3/5` iterate is at most `3/5` by the closed form. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_le_threeFifths (n : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) ≤ 3 / 5 := by
  have hden := nineFiftySixthsLowerThreeFifthsDenominator_pos n
  have hC_le := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- Even lower start-`3/5` iterates lie strictly above `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_even_gt_oneEighth (k : ℕ) :
    1 / 8 < (foldLowerArgMap (9 / 56 : ℝ))^[2 * k] (3 / 5) := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_threeFifths_sub_oneEighth (2 * k)
  have hC : (0 : ℝ) < (-16 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hD := nineFiftySixthsLowerThreeFifthsDenominator_pos (2 * k)
  have hpos : 0 < 1501 * (-16 : ℝ) ^ (2 * k) /
      (8 * (528 * 63 ^ (2 * k) - 133 * (-16) ^ (2 * k))) := by
    apply div_pos
    · exact mul_pos (by norm_num) hC
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd lower start-`3/5` iterates lie strictly below `1/8`. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_odd_lt_oneEighth (k : ℕ) :
    (foldLowerArgMap (9 / 56 : ℝ))^[2 * k + 1] (3 / 5) < 1 / 8 := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_threeFifths_sub_oneEighth (2 * k + 1)
  have hC : (-16 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-16 : ℝ) ^ (2 * k) = (256 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (256 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := nineFiftySixthsLowerThreeFifthsDenominator_pos (2 * k + 1)
  have hneg : 1501 * (-16 : ℝ) ^ (2 * k + 1) /
      (8 * (528 * 63 ^ (2 * k + 1) - 133 * (-16) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement bound for the lower start-`3/5` orbit. -/
lemma foldLowerArgMap_nineFiftySixths_iterate_threeFifths_abs_sub_oneEighth_le (n : ℕ) :
    |(foldLowerArgMap (9 / 56 : ℝ))^[n] (3 / 5) - 1 / 8| ≤
      (19 / 40 : ℝ) * ((16 : ℝ) / 63) ^ n := by
  have hsub := foldLowerArgMap_nineFiftySixths_iterate_threeFifths_sub_oneEighth n
  have hden := nineFiftySixthsLowerThreeFifthsDenominator_pos n
  have hC_le := negSixteen_pow_le_sixtyThree_pow_nineFiftySixths n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  have habs : |(-16 : ℝ) ^ n| = 16 ^ n := abs_negSixteen_pow_nineFiftySixths n
  have hnumabs : |1501 * (-16 : ℝ) ^ n| = 1501 * 16 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1501), habs]
  have hdenabs :
      |8 * (528 * (63 : ℝ) ^ n - 133 * (-16) ^ n)| =
        8 * (528 * 63 ^ n - 133 * (-16) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 395 * (63 : ℝ) ^ n ≤ 528 * 63 ^ n - 133 * (-16) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 8 * (528 * 63 ^ n - 133 * (-16) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((16 : ℝ) / 63) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (63 : ℝ) ^ n * ((16 : ℝ) / 63) ^ n = 16 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the lower start-`3/5` orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_threeFifths_one :
    (foldLowerArgMap (9 / 56 : ℝ))^[1] (3 / 5) = 9 / 224 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  norm_num

/-- Second exact value of the lower start-`3/5` orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_threeFifths_two :
    (foldLowerArgMap (9 / 56 : ℝ))^[2] (3 / 5) = 1935 / 13048 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  norm_num

/-- Third exact value of the lower start-`3/5` orbit. -/
theorem foldLowerArgMap_nineFiftySixths_iterate_threeFifths_three :
    (foldLowerArgMap (9 / 56 : ℝ))^[3] (3 / 5) = 100017 / 839048 := by
  rw [foldLowerArgMap_nineFiftySixths_iterate_threeFifths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusNineOneHundredTenthsNineFiftySixths
