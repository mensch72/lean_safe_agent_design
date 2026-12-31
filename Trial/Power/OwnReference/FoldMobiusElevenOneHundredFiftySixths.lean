import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact fold-Möbius iterates at `L = 11/156`

This file develops a fresh rational slice using only
`FoldThresholdMobiusAlgebra`.  The upper map at `11/156` has fixed points
`1/12` and `11/13`, discriminant `(119/156)^2`, and multipliers `24/143`
and `143/24`.

We compute the closed-form orbit from zero and from the fresh nonzero rational
start `1/2`.  Every orbit has a positive-denominator certificate, exact
displacements from both fixed points, range and strict monotonicity laws, a
geometric displacement bound, and its first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusElevenOneHundredFiftySixths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 11/156` -/

/-- The upper fixed-point discriminant at `11/156` is `(119/156)^2`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_discriminant_sq :
    (11 / 156 : ℝ) ^ 2 - 6 * (11 / 156) + 1 = (119 / 156 : ℝ) ^ 2 := by
  norm_num

/-- The upper map at `11/156` fixes `1/12`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_oneTwelfth :
    foldUpperArgMap (11 / 156 : ℝ) (1 / 12) = 1 / 12 := by
  norm_num [foldUpperArgMap]

/-- The upper map at `11/156` fixes `11/13`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_elevenThirteenths :
    foldUpperArgMap (11 / 156 : ℝ) (11 / 13) = 11 / 13 := by
  norm_num [foldUpperArgMap]

/-- The multiplier at the attracting fixed point `1/12` is `24/143`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_hasDerivAt_oneTwelfth :
    HasDerivAt (foldUpperArgMap (11 / 156 : ℝ)) (24 / 143) (1 / 12) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (1 / 12 : ℝ)).const_add 1).const_mul (11 / 156 : ℝ)).div
    ((hasDerivAt_const (1 / 12 : ℝ) 1).sub (hasDerivAt_id (1 / 12 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- The multiplier at the repelling fixed point `11/13` is `143/24`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_hasDerivAt_elevenThirteenths :
    HasDerivAt (foldUpperArgMap (11 / 156 : ℝ)) (143 / 24) (11 / 13) := by
  unfold foldUpperArgMap
  convert (((hasDerivAt_id (11 / 13 : ℝ)).const_add 1).const_mul (11 / 156 : ℝ)).div
    ((hasDerivAt_const (11 / 13 : ℝ) 1).sub (hasDerivAt_id (11 / 13 : ℝ)))
    (by norm_num) using 1 <;> norm_num <;> rfl

/-- Factorisation of the displacement from the identity. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (11 / 156 : ℝ) x - x =
      (x - 1 / 12) * (x - 11 / 13) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `1/12`, with pole factor `2/13`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_sub_oneTwelfth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (11 / 156 : ℝ) x - 1 / 12 =
      (2 / 13) * (x - 1 / 12) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement from `11/13`, with pole factor `11/12`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_sub_elevenThirteenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (11 / 156 : ℝ) x - 11 / 13 =
      (11 / 12) * (x - 11 / 13) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `11/156` -/

/-- The denominator of the upper zero-start closed form is positive. -/
lemma elevenOneHundredFiftySixthsUpperZeroDenominator_pos (n : ℕ) :
    0 < 132 * (143 : ℝ) ^ n - 13 * 24 ^ n := by
  have hpow : (24 : ℝ) ^ n ≤ 143 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h143 : (0 : ℝ) < 143 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper zero-start orbit has the exact closed form
`11 * (143^n - 24^n) / (132 * 143^n - 13 * 24^n)`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 =
      11 * ((143 : ℝ) ^ n - 24 ^ n) / (132 * 143 ^ n - 13 * 24 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 143 ^ n
      let B : ℝ := 24 ^ n
      let D : ℝ := 132 * A - 13 * B
      let N : ℝ := 11 * (A - B)
      let E : ℝ := 132 * (A * 143) - 13 * (B * 24)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (elevenOneHundredFiftySixthsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (elevenOneHundredFiftySixthsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 143 * A - 24 * B ≠ 0 := by
        have hpos : 0 < 143 * A - 24 * B := by nlinarith
        exact hpos.ne'
      have hM : 121 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 121 * A - 2 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 143 - B * 24 ≠ 0 := by
        have hpos : 0 < A * 143 - B * 24 := by nlinarith
        exact hpos.ne'
      have hM' : A * 121 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 121 - B * 2 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (143 * A - 24 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (121 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (11 / 156 : ℝ) * (1 + N / D) / (1 - N / D) =
        11 * (A * 143 - B * 24) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper zero-start orbit from `1/12`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_sub_oneTwelfth (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 - 1 / 12 =
      -(119 * (24 : ℝ) ^ n) / (12 * (132 * 143 ^ n - 13 * 24 ^ n)) := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  have hD : 132 * (143 : ℝ) ^ n - 13 * 24 ^ n ≠ 0 :=
    (elevenOneHundredFiftySixthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (12 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (12 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (12 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the upper zero-start orbit from `11/13`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_sub_elevenThirteenths (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 - 11 / 13 =
      -(1309 * (143 : ℝ) ^ n) / (13 * (132 * 143 ^ n - 13 * 24 ^ n)) := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  have hD : 132 * (143 : ℝ) ^ n - 13 * 24 ^ n ≠ 0 :=
    (elevenOneHundredFiftySixthsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (13 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (13 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (13 : ℝ) ≠ 0) hD)]
  ring

/-- Every upper zero-start iterate is nonnegative and below `1/12`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_nonneg_and_lt_oneTwelfth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 < 1 / 12 := by
  have hden := elevenOneHundredFiftySixthsUpperZeroDenominator_pos n
  have hpow : (24 : ℝ) ^ n ≤ 143 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The upper zero-start orbit strictly increases at each step. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 <
      (foldUpperArgMap (11 / 156 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_nonneg_and_lt_oneTwelfth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_elevenOneHundredFiftySixths_sub_self
    (x := (foldUpperArgMap (11 / 156 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (11 / 156 : ℝ))^[n] 0 - 1 / 12) *
          ((foldUpperArgMap (11 / 156 : ℝ))^[n] 0 - 11 / 13) /
        (1 - (foldUpperArgMap (11 / 156 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The upper zero-start orbit is strictly monotone. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (11 / 156 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_lt_succ n

/-- Geometric decay of the upper zero-start shortfall, with rate `24/143`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_oneTwelfth_sub_le (n : ℕ) :
    1 / 12 - (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 ≤
      (1 / 12) * ((24 : ℝ) / 143) ^ n := by
  have hsub := foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_sub_oneTwelfth n
  have hden := elevenOneHundredFiftySixthsUpperZeroDenominator_pos n
  have hpow : (24 : ℝ) ^ n ≤ 143 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 12 - (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 =
      119 * (24 : ℝ) ^ n / (12 * (132 * 143 ^ n - 13 * 24 ^ n)) := by
    rw [show 1 / 12 - (foldUpperArgMap (11 / 156 : ℝ))^[n] 0 =
      -((foldUpperArgMap (11 / 156 : ℝ))^[n] 0 - 1 / 12) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 12 * (132 * 143 ^ n - 13 * 24 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 119 * (143 : ℝ) ^ n ≤ 132 * 143 ^ n - 13 * 24 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((24 : ℝ) / 143) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (143 : ℝ) ^ n * ((24 : ℝ) / 143) ^ n = 24 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_one :
    (foldUpperArgMap (11 / 156 : ℝ))^[1] 0 = 11 / 156 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  norm_num

/-- Second exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_two :
    (foldUpperArgMap (11 / 156 : ℝ))^[2] 0 = 1837 / 22620 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  norm_num

/-- Third exact value of the upper zero-start orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero_three :
    (foldUpperArgMap (11 / 156 : ℝ))^[3] 0 = 269027 / 3242148 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_zero]
  norm_num

/-! ### The fresh start `1/2` for the upper map at `11/156` -/

/-- The denominator of the upper start-`1/2` closed form is positive. -/
lemma elevenOneHundredFiftySixthsUpperHalfDenominator_pos (n : ℕ) :
    0 < 108 * (143 : ℝ) ^ n + 130 * 24 ^ n := by
  have h143 : (0 : ℝ) < 143 ^ n := pow_pos (by norm_num) n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper orbit from `1/2` has the exact closed form
`(9 * 143^n + 110 * 24^n) / (108 * 143^n + 130 * 24^n)`. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) =
      (9 * (143 : ℝ) ^ n + 110 * 24 ^ n) / (108 * 143 ^ n + 130 * 24 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 143 ^ n
      let B : ℝ := 24 ^ n
      let D : ℝ := 108 * A + 130 * B
      let N : ℝ := 9 * A + 110 * B
      let E : ℝ := 108 * (A * 143) + 130 * (B * 24)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (elevenOneHundredFiftySixthsUpperHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (elevenOneHundredFiftySixthsUpperHalfDenominator_pos (n + 1)).ne'
      have hP : 117 * A + 240 * B ≠ 0 := by
        have hpos : 0 < 117 * A + 240 * B := by nlinarith
        exact hpos.ne'
      have hM : 99 * A + 20 * B ≠ 0 := by
        have hpos : 0 < 99 * A + 20 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 117 + B * 240 ≠ 0 := by
        have hpos : 0 < A * 117 + B * 240 := by nlinarith
        exact hpos.ne'
      have hM' : A * 99 + B * 20 ≠ 0 := by
        have hpos : 0 < A * 99 + B * 20 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (117 * A + 240 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (99 * A + 20 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (11 / 156 : ℝ) * (1 + N / D) / (1 - N / D) =
        (9 * (A * 143) + 110 * (B * 24)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the upper start-`1/2` orbit from `1/12`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_sub_oneTwelfth (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) - 1 / 12 =
      595 * (24 : ℝ) ^ n / (6 * (108 * 143 ^ n + 130 * 24 ^ n)) := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  have hD : 108 * (143 : ℝ) ^ n + 130 * 24 ^ n ≠ 0 :=
    (elevenOneHundredFiftySixthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the upper start-`1/2` orbit from `11/13`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_sub_elevenThirteenths (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) - 11 / 13 =
      -(1071 * (143 : ℝ) ^ n) / (13 * (108 * 143 ^ n + 130 * 24 ^ n)) := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  have hD : 108 * (143 : ℝ) ^ n + 130 * 24 ^ n ≠ 0 :=
    (elevenOneHundredFiftySixthsUpperHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Every upper start-`1/2` iterate lies strictly above `1/12`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_gt_oneTwelfth (n : ℕ) :
    1 / 12 < (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) := by
  have hsub := foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_sub_oneTwelfth n
  have hD := elevenOneHundredFiftySixthsUpperHalfDenominator_pos n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 595 * (24 : ℝ) ^ n /
      (6 * (108 * 143 ^ n + 130 * 24 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every upper start-`1/2` iterate is at most `1/2`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_le_half (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := elevenOneHundredFiftySixthsUpperHalfDenominator_pos n
  have hpow : (24 : ℝ) ^ n ≤ 143 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The upper start-`1/2` orbit strictly decreases at each step. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) := by
  have hgt := foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_gt_oneTwelfth n
  have hle := foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_le_half n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_elevenOneHundredFiftySixths_sub_self
    (x := (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2)) (by linarith)
  have hneg : ((foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) - 1 / 12) *
        ((foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) - 11 / 13) /
        (1 - (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The upper start-`1/2` orbit is strictly antitone. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_succ_lt n

/-- Geometric decay of the upper start-`1/2` excess, with rate `24/143`. -/
lemma foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_sub_oneTwelfth_le (n : ℕ) :
    (foldUpperArgMap (11 / 156 : ℝ))^[n] (1 / 2) - 1 / 12 ≤
      (595 / 648 : ℝ) * ((24 : ℝ) / 143) ^ n := by
  have hsub := foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_sub_oneTwelfth n
  have hden := elevenOneHundredFiftySixthsUpperHalfDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 6 * (108 * 143 ^ n + 130 * 24 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 108 * (143 : ℝ) ^ n ≤ 108 * 143 ^ n + 130 * 24 ^ n := by
    have h24 : (0 : ℝ) ≤ 24 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((24 : ℝ) / 143) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (143 : ℝ) ^ n * ((24 : ℝ) / 143) ^ n = 24 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_one :
    (foldUpperArgMap (11 / 156 : ℝ))^[1] (1 / 2) = 11 / 52 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  norm_num

/-- Second exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_two :
    (foldUpperArgMap (11 / 156 : ℝ))^[2] (1 / 2) = 231 / 2132 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  norm_num

/-- Third exact value of the upper start-`1/2` orbit. -/
theorem foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half_three :
    (foldUpperArgMap (11 / 156 : ℝ))^[3] (1 / 2) = 25993 / 296556 := by
  rw [foldUpperArgMap_elevenOneHundredFiftySixths_iterate_half]
  norm_num


end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusElevenOneHundredFiftySixths
