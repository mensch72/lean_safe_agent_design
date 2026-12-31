import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact fold-Möbius iterates at `L = 14/99`

This file develops a fresh rational slice using only
`FoldThresholdMobiusAlgebra`.  The upper map at `14/99` has fixed points
`2/9` and `7/11`, discriminant `(41/99)^2`, and multipliers `36/77` and
`77/36`.

We compute closed-form orbits from zero and from the fresh rational start
`3/5`.  Every orbit has a positive-denominator certificate, exact
displacements from both fixed points, range and strict monotonicity laws, a
geometric displacement bound, and its first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFourteenNinetyNinths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 14/99` -/

/-- The upper fixed-point discriminant at `14/99` is `(41/99)^2`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_discriminant_sq :
    (14 / 99 : ℝ) ^ 2 - 6 * (14 / 99) + 1 = (41 / 99 : ℝ) ^ 2 := by
  norm_num

/-- The upper map at `14/99` fixes `2/9`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_twoNinths :
    foldUpperArgMap (14 / 99 : ℝ) (2 / 9) = 2 / 9 := by
  norm_num [foldUpperArgMap]

/-- The upper map at `14/99` fixes `7/11`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_sevenElevenths :
    foldUpperArgMap (14 / 99 : ℝ) (7 / 11) = 7 / 11 := by
  norm_num [foldUpperArgMap]

/-- The multiplier at the attracting fixed point `2/9` is `36/77`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_hasDerivAt_twoNinths :
    HasDerivAt (foldUpperArgMap (14 / 99 : ℝ)) (36 / 77) (2 / 9) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (2 / 9 : ℝ)).const_add 1).const_mul (14 / 99 : ℝ)).div
    ((hasDerivAt_const (2 / 9 : ℝ) 1).sub (hasDerivAt_id (2 / 9 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `7/11` is `77/36`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_hasDerivAt_sevenElevenths :
    HasDerivAt (foldUpperArgMap (14 / 99 : ℝ)) (77 / 36) (7 / 11) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (7 / 11 : ℝ)).const_add 1).const_mul (14 / 99 : ℝ)).div
    ((hasDerivAt_const (7 / 11 : ℝ) 1).sub (hasDerivAt_id (7 / 11 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldUpperArgMap_fourteenNinetyNinths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (14 / 99 : ℝ) x - x =
      (x - 2 / 9) * (x - 7 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `2/9`, with pole factor `4/11`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_sub_twoNinths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (14 / 99 : ℝ) x - 2 / 9 =
      (4 / 11) * (x - 2 / 9) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `7/11`, with pole factor `7/9`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_sub_sevenElevenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (14 / 99 : ℝ) x - 7 / 11 =
      (7 / 9) * (x - 7 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `14/99` -/

/-- The denominator of the upper zero-start closed form is positive. -/
lemma fourteenNinetyNinthsUpperZeroDenominator_pos (n : ℕ) :
    0 < 63 * (77 : ℝ) ^ n - 22 * 36 ^ n := by
  have hpow : (36 : ℝ) ^ n ≤ 77 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h77 : (0 : ℝ) < 77 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper zero-start orbit has the exact closed form
`14 * (77^n - 36^n) / (63 * 77^n - 22 * 36^n)`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 =
      14 * ((77 : ℝ) ^ n - 36 ^ n) / (63 * 77 ^ n - 22 * 36 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 77 ^ n
      let B : ℝ := 36 ^ n
      let D : ℝ := 63 * A - 22 * B
      let N : ℝ := 14 * (A - B)
      let E : ℝ := 63 * (A * 77) - 22 * (B * 36)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fourteenNinetyNinthsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fourteenNinetyNinthsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 77 * A - 36 * B ≠ 0 := by
        have hpos : 0 < 77 * A - 36 * B := by nlinarith
        exact hpos.ne'
      have hM : 49 * A - 8 * B ≠ 0 := by
        have hpos : 0 < 49 * A - 8 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 77 - B * 36 ≠ 0 := by
        have hpos : 0 < A * 77 - B * 36 := by nlinarith
        exact hpos.ne'
      have hM' : A * 49 - B * 8 ≠ 0 := by
        have hpos : 0 < A * 49 - B * 8 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (77 * A - 36 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (49 * A - 8 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (14 / 99 : ℝ) * (1 + N / D) / (1 - N / D) =
        14 * (A * 77 - B * 36) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper zero-start orbit from `2/9`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_sub_twoNinths (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 - 2 / 9 =
      -(82 * (36 : ℝ) ^ n) / (9 * (63 * 77 ^ n - 22 * 36 ^ n)) := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  have hD : 63 * (77 : ℝ) ^ n - 22 * 36 ^ n ≠ 0 :=
    (fourteenNinetyNinthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper zero-start orbit from `7/11`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_sub_sevenElevenths (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 - 7 / 11 =
      -(287 * (77 : ℝ) ^ n) / (11 * (63 * 77 ^ n - 22 * 36 ^ n)) := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  have hD : 63 * (77 : ℝ) ^ n - 22 * 36 ^ n ≠ 0 :=
    (fourteenNinetyNinthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper zero-start iterate is nonnegative and below `2/9`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_nonneg_and_lt_twoNinths
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 < 2 / 9 := by
  have hden := fourteenNinetyNinthsUpperZeroDenominator_pos n
  have hpow : (36 : ℝ) ^ n ≤ 77 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h36 : (0 : ℝ) < 36 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The upper zero-start orbit strictly increases at each step. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 <
      (foldUpperArgMap (14 / 99 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_fourteenNinetyNinths_iterate_zero_nonneg_and_lt_twoNinths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fourteenNinetyNinths_sub_self
    (x := (foldUpperArgMap (14 / 99 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (14 / 99 : ℝ))^[n] 0 - 2 / 9) *
          ((foldUpperArgMap (14 / 99 : ℝ))^[n] 0 - 7 / 11) /
        (1 - (foldUpperArgMap (14 / 99 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2])
        (by linarith [hrange.2, hrange.1])
    · linarith [hrange.2]
  linarith

/-- The upper zero-start orbit is strictly monotone. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (14 / 99 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_fourteenNinetyNinths_iterate_zero_lt_succ n

/-- Geometric decay of the upper zero-start shortfall, with rate `36/77`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_zero_twoNinths_sub_le (n : ℕ) :
    2 / 9 - (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 ≤
      (2 / 9) * ((36 : ℝ) / 77) ^ n := by
  have hsub := foldUpperArgMap_fourteenNinetyNinths_iterate_zero_sub_twoNinths n
  have hden := fourteenNinetyNinthsUpperZeroDenominator_pos n
  have hshort : 2 / 9 - (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 =
      82 * (36 : ℝ) ^ n / (9 * (63 * 77 ^ n - 22 * 36 ^ n)) := by
    rw [show 2 / 9 - (foldUpperArgMap (14 / 99 : ℝ))^[n] 0 =
      -((foldUpperArgMap (14 / 99 : ℝ))^[n] 0 - 2 / 9) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 9 * (63 * (77 : ℝ) ^ n - 22 * 36 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hpow : (36 : ℝ) ^ n ≤ 77 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hDlower : 41 * (77 : ℝ) ^ n ≤ 63 * 77 ^ n - 22 * 36 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((36 : ℝ) / 77) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (77 : ℝ) ^ n * ((36 : ℝ) / 77) ^ n = 36 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_zero_one :
    (foldUpperArgMap (14 / 99 : ℝ))^[1] 0 = 14 / 99 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  norm_num

/-- Second exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_zero_two :
    (foldUpperArgMap (14 / 99 : ℝ))^[2] 0 = 1582 / 8415 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  norm_num

/-- Third exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_zero_three :
    (foldUpperArgMap (14 / 99 : ℝ))^[3] 0 = 139958 / 676467 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_zero]
  norm_num

/-! ### The fresh start `3/5` for the upper map at `14/99` -/

/-- The denominator of the upper start-`3/5` closed form is positive. -/
lemma fourteenNinetyNinthsUpperThreeFifthsDenominator_pos (n : ℕ) :
    0 < 18 * (77 : ℝ) ^ n + 187 * 36 ^ n := by
  have h77 : (0 : ℝ) < 77 ^ n := pow_pos (by norm_num) n
  have h36 : (0 : ℝ) < 36 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper orbit from `3/5` has the exact closed form
`(4 * 77^n + 119 * 36^n) / (18 * 77^n + 187 * 36^n)`. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) =
      (4 * (77 : ℝ) ^ n + 119 * 36 ^ n) /
        (18 * 77 ^ n + 187 * 36 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 77 ^ n
      let B : ℝ := 36 ^ n
      let D : ℝ := 18 * A + 187 * B
      let N : ℝ := 4 * A + 119 * B
      let E : ℝ := 18 * (A * 77) + 187 * (B * 36)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fourteenNinetyNinthsUpperThreeFifthsDenominator_pos (n + 1)).ne'
      have hP : 22 * A + 306 * B ≠ 0 := by
        have hpos : 0 < 22 * A + 306 * B := by positivity
        exact hpos.ne'
      have hM : 14 * A + 68 * B ≠ 0 := by
        have hpos : 0 < 14 * A + 68 * B := by positivity
        exact hpos.ne'
      have hP' : A * 22 + B * 306 ≠ 0 := by
        have hpos : 0 < A * 22 + B * 306 := by positivity
        exact hpos.ne'
      have hM' : A * 14 + B * 68 ≠ 0 := by
        have hpos : 0 < A * 14 + B * 68 := by positivity
        exact hpos.ne'
      have hplus : 1 + N / D = (22 * A + 306 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (14 * A + 68 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (14 / 99 : ℝ) * (1 + N / D) / (1 - N / D) =
        (4 * (A * 77) + 119 * (B * 36)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper start-`3/5` orbit from `2/9`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_sub_twoNinths
    (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) - 2 / 9 =
      697 * (36 : ℝ) ^ n / (9 * (18 * 77 ^ n + 187 * 36 ^ n)) := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  have hD : 18 * (77 : ℝ) ^ n + 187 * 36 ^ n ≠ 0 :=
    (fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper start-`3/5` orbit from `7/11`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_sub_sevenElevenths
    (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) - 7 / 11 =
      -(82 * (77 : ℝ) ^ n) / (11 * (18 * 77 ^ n + 187 * 36 ^ n)) := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  have hD : 18 * (77 : ℝ) ^ n + 187 * 36 ^ n ≠ 0 :=
    (fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper start-`3/5` iterate lies strictly above `2/9`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_gt_twoNinths
    (n : ℕ) :
    2 / 9 < (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) := by
  have hsub :=
    foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_sub_twoNinths n
  have hD := fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n
  have h36 : (0 : ℝ) < 36 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 697 * (36 : ℝ) ^ n /
      (9 * (18 * 77 ^ n + 187 * 36 ^ n)) := by
    apply div_pos
    · positivity
    · exact mul_pos (by norm_num) hD
  linarith

/-- Every upper start-`3/5` iterate is at most `3/5`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_le_threeFifths
    (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) ≤ 3 / 5 := by
  have hden := fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n
  have hpow : (36 : ℝ) ^ n ≤ 77 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The upper start-`3/5` orbit strictly decreases at each step. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_succ_lt (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n + 1] (3 / 5) <
      (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) := by
  have hgt :=
    foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_gt_twoNinths n
  have hle :=
    foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_le_threeFifths n
  have hlt : (3 / 5 : ℝ) < 7 / 11 := by norm_num
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fourteenNinetyNinths_sub_self
    (x := (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5)) (by linarith)
  have hneg : ((foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) - 2 / 9) *
        ((foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) - 7 / 11) /
        (1 - (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The upper start-`3/5` orbit is strictly antitone. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_succ_lt n

/-- Geometric decay of the upper start-`3/5` excess, with rate `36/77`. -/
lemma foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_sub_twoNinths_le
    (n : ℕ) :
    (foldUpperArgMap (14 / 99 : ℝ))^[n] (3 / 5) - 2 / 9 ≤
      (697 / 162 : ℝ) * ((36 : ℝ) / 77) ^ n := by
  have hsub :=
    foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_sub_twoNinths n
  have hden := fourteenNinetyNinthsUpperThreeFifthsDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 9 * (18 * (77 : ℝ) ^ n + 187 * 36 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hpow : (36 : ℝ) ^ n ≤ 77 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hDlower : 18 * (77 : ℝ) ^ n ≤ 18 * 77 ^ n + 187 * 36 ^ n := by
    have h36 : (0 : ℝ) ≤ 36 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((36 : ℝ) / 77) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (77 : ℝ) ^ n * ((36 : ℝ) / 77) ^ n = 36 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper start-`3/5` orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_one :
    (foldUpperArgMap (14 / 99 : ℝ))^[1] (3 / 5) = 56 / 99 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  norm_num

/-- Second exact value of the upper start-`3/5` orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_two :
    (foldUpperArgMap (14 / 99 : ℝ))^[2] (3 / 5) = 2170 / 4257 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  norm_num

/-- Third exact value of the upper start-`3/5` orbit. -/
theorem foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths_three :
    (foldUpperArgMap (14 / 99 : ℝ))^[3] (3 / 5) = 89978 / 206613 := by
  rw [foldUpperArgMap_fourteenNinetyNinths_iterate_threeFifths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFourteenNinetyNinths
