import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at `L = 3/28` and `L = 3/10`

This file records exact closed-form iterates of the two fold argument maps

`foldUpperArgMap L x = L (1 + x) / (1 - x)`,
`foldLowerArgMap L x = L (1 - x) / (1 + x)`

at the fresh rational parameters `L = 3/28` (upper) and `L = 3/10` (lower),
together with fresh starting points.

* The upper map at `L = 3/28` has the rational fixed points `1/7` and `3/4`,
  with discriminant square `(17/28)^2`, `1/7` attracting and multiplier
  `7/24`.  From zero and from the fresh starting point `2/5` the exact orbits
  are computed, with positive denominators, exact displacements from both
  fixed points, range and monotonicity certificates, geometric shortfall
  bounds and exact early values.
* The lower map at `L = 3/10` has the rational fixed points `1/5` and `-3/2`,
  with discriminant square `(17/10)^2`, `1/5` attracting and multiplier
  `-5/12`.  From zero and from the fresh starting point `1/3` the exact
  orbits are computed, with positive denominators, exact displacements from
  both fixed points, confinement, parity oscillation around `1/5`, geometric
  displacement bounds and exact early values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsThreeTenths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 3/28` -/

/-- The fixed-point discriminant at `L = 3/28` is the square `(17/28)^2`. -/
lemma foldUpperArgMap_threeTwentyEighths_discriminant_sq :
    (3 / 28 : ℝ) ^ 2 - 6 * (3 / 28) + 1 = (17 / 28 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `3/28` fixes `1/7`. -/
theorem foldUpperArgMap_threeTwentyEighths_oneSeventh :
    foldUpperArgMap (3 / 28 : ℝ) (1 / 7) = 1 / 7 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `3/28` fixes `3/4`. -/
theorem foldUpperArgMap_threeTwentyEighths_threeFourths :
    foldUpperArgMap (3 / 28 : ℝ) (3 / 4) = 3 / 4 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `1/7`
and `3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (3 / 28 : ℝ) x - x =
      (x - 1 / 7) * (x - 3 / 4) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `3/28` from the attracting fixed
point `1/7`, showing the multiplier `7/24` through the pole factor. -/
lemma foldUpperArgMap_threeTwentyEighths_sub_oneSeventh {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (3 / 28 : ℝ) x - 1 / 7 =
      (1 / 4) * (x - 1 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `3/28` from the repelling fixed
point `3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_sub_threeFourths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (3 / 28 : ℝ) x - 3 / 4 =
      (6 / 7) * (x - 3 / 4) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit -/

/-- The denominator of the zero-start closed form is positive. -/
lemma upperThreeTwentyEighthsZeroDenominator_pos (n : ℕ) :
    0 < 21 * (24 : ℝ) ^ n - 4 * 7 ^ n := by
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `3/28`, iterated from zero, has the exact
power formula `3 (24^n - 7^n) / (21 * 24^n - 4 * 7^n)`. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 =
      3 * ((24 : ℝ) ^ n - 7 ^ n) / (21 * 24 ^ n - 4 * 7 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 24 ^ n
      let B : ℝ := 7 ^ n
      let D : ℝ := 21 * A - 4 * B
      let N : ℝ := 3 * (A - B)
      let E : ℝ := 21 * (A * 24) - 4 * (B * 7)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperThreeTwentyEighthsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperThreeTwentyEighthsZeroDenominator_pos (n + 1)).ne'
      have hP : 24 * A - 7 * B ≠ 0 := by
        have hpos : 0 < 24 * A - 7 * B := by nlinarith
        exact hpos.ne'
      have hM : 18 * A - B ≠ 0 := by
        have hpos : 0 < 18 * A - B := by nlinarith
        exact hpos.ne'
      have hP' : A * 24 - B * 7 ≠ 0 := by
        have hpos : 0 < A * 24 - B * 7 := by nlinarith
        exact hpos.ne'
      have hM' : A * 18 - B ≠ 0 := by
        have hpos : 0 < A * 18 - B := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (24 * A - 7 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (18 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (3 / 28 : ℝ) * (1 + N / D) / (1 - N / D) =
        3 * (A * 24 - B * 7) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the zero-start orbit from the attracting fixed
point `1/7`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_oneSeventh (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 1 / 7 =
      -(17 * (7 : ℝ) ^ n) / (7 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  have hD : 21 * (24 : ℝ) ^ n - 4 * 7 ^ n ≠ 0 :=
    (upperThreeTwentyEighthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed
point `3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_threeFourths (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 3 / 4 =
      -(51 * (24 : ℝ) ^ n) / (4 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  have hD : 21 * (24 : ℝ) ^ n - 4 * 7 ^ n ≠ 0 :=
    (upperThreeTwentyEighthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (4 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (4 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hD)]
  ring

/-- Every zero-start iterate is nonnegative and strictly below the attracting
fixed point `1/7`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_nonneg_and_lt_oneSeventh
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 < 1 / 7 := by
  have hden := upperThreeTwentyEighthsZeroDenominator_pos n
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The zero-start orbit is strictly increasing. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 <
      (foldUpperArgMap (3 / 28 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_threeTwentyEighths_iterate_zero_nonneg_and_lt_oneSeventh n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_threeTwentyEighths_sub_self
    (x := (foldUpperArgMap (3 / 28 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 1 / 7) *
          ((foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 3 / 4) /
        (1 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit is strictly monotone as a sequence. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (3 / 28 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_threeTwentyEighths_iterate_zero_lt_succ n

/-- Geometric decay of the zero-start shortfall from `1/7`, with rate
`7/24`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_oneSeventh_sub_le (n : ℕ) :
    1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 ≤
      (1 / 7) * ((7 : ℝ) / 24) ^ n := by
  have hsub :=
    foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_oneSeventh n
  have hden := upperThreeTwentyEighthsZeroDenominator_pos n
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 =
      17 * (7 : ℝ) ^ n / (7 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
    rw [show 1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 =
      -((foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 1 / 7) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 7 * (21 * 24 ^ n - 4 * 7 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 17 * (24 : ℝ) ^ n ≤ 21 * 24 ^ n - 4 * 7 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((7 : ℝ) / 24) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (24 : ℝ) ^ n * ((7 : ℝ) / 24) ^ n = 7 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the zero-start orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_zero_one :
    (foldUpperArgMap (3 / 28 : ℝ))^[1] 0 = 3 / 28 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  norm_num

/-- Second exact value of the zero-start orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_zero_two :
    (foldUpperArgMap (3 / 28 : ℝ))^[2] 0 = 93 / 700 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  norm_num

/-- Third exact value of the zero-start orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_zero_three :
    (foldUpperArgMap (3 / 28 : ℝ))^[3] 0 = 2379 / 16996 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  norm_num

/-! ### The fresh starting point `2/5` at the upper parameter `3/28` -/

/-- The denominator of the start-`2/5` closed form is positive. -/
lemma upperThreeTwentyEighthsTwoFifthsDenominator_pos (n : ℕ) :
    0 < 49 * (24 : ℝ) ^ n + 36 * 7 ^ n := by
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `3/28`, started at `2/5`, has the exact
power formula `(7 * 24^n + 27 * 7^n)/(49 * 24^n + 36 * 7^n)`. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoFifths (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) =
      (7 * (24 : ℝ) ^ n + 27 * 7 ^ n) /
        (49 * 24 ^ n + 36 * 7 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 24 ^ n
      let B : ℝ := 7 ^ n
      let D : ℝ := 49 * A + 36 * B
      let N : ℝ := 7 * A + 27 * B
      let E : ℝ := 49 * (A * 24) + 36 * (B * 7)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperThreeTwentyEighthsTwoFifthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperThreeTwentyEighthsTwoFifthsDenominator_pos (n + 1)).ne'
      have hP : 56 * A + 63 * B ≠ 0 := by
        have hpos : 0 < 56 * A + 63 * B := by nlinarith
        exact hpos.ne'
      have hM : 42 * A + 9 * B ≠ 0 := by
        have hpos : 0 < 42 * A + 9 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 56 + B * 63 ≠ 0 := by
        have hpos : 0 < A * 56 + B * 63 := by nlinarith
        exact hpos.ne'
      have hM' : A * 42 + B * 9 ≠ 0 := by
        have hpos : 0 < A * 42 + B * 9 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (56 * A + 63 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (42 * A + 9 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (3 / 28 : ℝ) * (1 + N / D) / (1 - N / D) =
        (7 * (A * 24) + 27 * (B * 7)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`2/5` orbit from the attracting fixed
point `1/7`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_sub_oneSeventh
    (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) - 1 / 7 =
      153 * (7 : ℝ) ^ n / (7 * (49 * 24 ^ n + 36 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
  have hD : 49 * (24 : ℝ) ^ n + 36 * 7 ^ n ≠ 0 :=
    (upperThreeTwentyEighthsTwoFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the start-`2/5` orbit from the repelling fixed
point `3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_sub_threeFourths
    (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) - 3 / 4 =
      -(119 * (24 : ℝ) ^ n) / (4 * (49 * 24 ^ n + 36 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
  have hD : 49 * (24 : ℝ) ^ n + 36 * 7 ^ n ≠ 0 :=
    (upperThreeTwentyEighthsTwoFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (4 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (4 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`2/5` iterate lies strictly above `1/7` and at most `2/5`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_gt_oneSeventh_and_le_twoFifths
    (n : ℕ) :
    1 / 7 < (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) ∧
      (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) ≤ 2 / 5 := by
  have hden := upperThreeTwentyEighthsTwoFifthsDenominator_pos n
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  have hsub :=
    foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_sub_oneSeventh n
  constructor
  · have hden' : (0 : ℝ) < 7 * (49 * 24 ^ n + 36 * 7 ^ n) :=
      mul_pos (by norm_num) hden
    have hnum : (0 : ℝ) < 153 * 7 ^ n := mul_pos (by norm_num) h7
    have hpos : 0 < 153 * (7 : ℝ) ^ n /
        (7 * (49 * 24 ^ n + 36 * 7 ^ n)) := div_pos hnum hden'
    linarith
  · rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- The start-`2/5` orbit is strictly decreasing. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_succ_lt (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n + 1] (2 / 5) <
      (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) := by
  have hrange :=
    foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_gt_oneSeventh_and_le_twoFifths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_threeTwentyEighths_sub_self
    (x := (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5))
    (by linarith [hrange.2])
  have hneg : ((foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) - 1 / 7) *
        ((foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) - 3 / 4) /
        (1 - (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith [hrange.1])
        (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The start-`2/5` orbit is strictly antitone as a sequence. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_succ_lt n

/-- Geometric decay of the start-`2/5` excess over `1/7`, with rate `7/24`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_sub_oneSeventh_le
    (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 5) - 1 / 7 ≤
      (153 / 343 : ℝ) * ((7 : ℝ) / 24) ^ n := by
  have hsub :=
    foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_sub_oneSeventh n
  have hden := upperThreeTwentyEighthsTwoFifthsDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 7 * (49 * 24 ^ n + 36 * 7 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 49 * (24 : ℝ) ^ n ≤ 49 * 24 ^ n + 36 * 7 ^ n := by
    have h7 : (0 : ℝ) ≤ 7 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((7 : ℝ) / 24) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (24 : ℝ) ^ n * ((7 : ℝ) / 24) ^ n = 7 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`2/5` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_one :
    (foldUpperArgMap (3 / 28 : ℝ))^[1] (2 / 5) = 1 / 4 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
  norm_num

/-- Second exact value of the start-`2/5` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_two :
    (foldUpperArgMap (3 / 28 : ℝ))^[2] (2 / 5) = 5 / 28 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
  norm_num

/-- Third exact value of the start-`2/5` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoFifths_three :
    (foldUpperArgMap (3 / 28 : ℝ))^[3] (2 / 5) = 99 / 644 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoFifths]
  norm_num

/-! ## The lower map at the fresh parameter `L = 3/10` -/

/-- The fixed-point discriminant at `L = 3/10` is the square `(17/10)^2`. -/
lemma foldLowerArgMap_threeTenths_discriminant_sq :
    (3 / 10 : ℝ) ^ 2 + 6 * (3 / 10) + 1 = (17 / 10 : ℝ) ^ 2 := by
  norm_num

/-- The lower fold argument map at `3/10` fixes `1/5`. -/
theorem foldLowerArgMap_threeTenths_oneFifth :
    foldLowerArgMap (3 / 10 : ℝ) (1 / 5) = 1 / 5 := by
  norm_num [foldLowerArgMap]

/-- The lower fold argument map at `3/10` fixes `-3/2`. -/
theorem foldLowerArgMap_threeTenths_negThreeHalves :
    foldLowerArgMap (3 / 10 : ℝ) (-3 / 2) = -3 / 2 := by
  norm_num [foldLowerArgMap]

/-- Factorisation of the displacement of the lower map at `3/10` from the
identity, with roots `1/5` and `-3/2`. -/
lemma foldLowerArgMap_threeTenths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (3 / 10 : ℝ) x - x =
      -(x - 1 / 5) * (x + 3 / 2) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `3/10` from the attracting fixed
point `1/5`, showing the multiplier `-5/12` through the pole factor. -/
lemma foldLowerArgMap_threeTenths_sub_oneFifth {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (3 / 10 : ℝ) x - 1 / 5 =
      -(1 / 2) * (x - 1 / 5) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `3/10` from the repelling fixed
point `-3/2`. -/
lemma foldLowerArgMap_threeTenths_add_threeHalves {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (3 / 10 : ℝ) x + 3 / 2 =
      (6 / 5) * (x + 3 / 2) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-! ### Absolute-value helpers for powers of `-5` -/

lemma abs_negFive_pow_threeTenths (n : ℕ) :
    |(-5 : ℝ) ^ n| = 5 ^ n := by
  rw [abs_pow]
  norm_num

lemma negFive_pow_le_twelve_pow_threeTenths (n : ℕ) :
    (-5 : ℝ) ^ n ≤ 12 ^ n := by
  have hpow : (5 : ℝ) ^ n ≤ 12 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-5 : ℝ) ^ n)
  rw [abs_negFive_pow_threeTenths n] at h
  linarith

lemma neg_twelve_pow_le_negFive_pow_threeTenths (n : ℕ) :
    -(12 : ℝ) ^ n ≤ (-5) ^ n := by
  have hpow : (5 : ℝ) ^ n ≤ 12 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-5 : ℝ) ^ n)
  rw [abs_negFive_pow_threeTenths n] at h
  linarith

/-! ### The zero-start orbit of the lower map -/

/-- The denominator of the `L = 3/10`, zero-start closed form is positive. -/
lemma lowerThreeTenthsZeroDenominator_pos (n : ℕ) :
    0 < 15 * (12 : ℝ) ^ n + 2 * (-5) ^ n := by
  have hC_ge := neg_twelve_pow_le_negFive_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `3/10`, iterated from zero, has the exact
power formula `3 (12^n - (-5)^n)/(15 * 12^n + 2 * (-5)^n)`. -/
theorem foldLowerArgMap_threeTenths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] 0 =
      3 * ((12 : ℝ) ^ n - (-5) ^ n) /
        (15 * 12 ^ n + 2 * (-5) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 12 ^ n
      let C : ℝ := (-5) ^ n
      let D : ℝ := 15 * A + 2 * C
      let N : ℝ := 3 * (A - C)
      let E : ℝ := 15 * (A * 12) + 2 * (C * (-5))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negFive_pow_le_twelve_pow_threeTenths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_twelve_pow_le_negFive_pow_threeTenths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerThreeTenthsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerThreeTenthsZeroDenominator_pos (n + 1)).ne'
      have hP : 12 * A + 5 * C ≠ 0 := by
        have hpos : 0 < 12 * A + 5 * C := by nlinarith
        exact hpos.ne'
      have hM : 18 * A - C ≠ 0 := by
        have hpos : 0 < 18 * A - C := by nlinarith
        exact hpos.ne'
      have hP' : A * 12 + C * 5 ≠ 0 := by
        have hpos : 0 < A * 12 + C * 5 := by nlinarith
        exact hpos.ne'
      have hM' : A * 18 - C ≠ 0 := by
        have hpos : 0 < A * 18 - C := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (12 * A + 5 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (18 * A - C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (3 / 10 : ℝ) * (1 - N / D) / (1 + N / D) =
        3 * (A * 12 - C * (-5)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 3/10`, zero-start orbit from the
attracting fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_sub_oneFifth (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] 0 - 1 / 5 =
      -(17 * (-5 : ℝ) ^ n) /
        (5 * (15 * 12 ^ n + 2 * (-5) ^ n)) := by
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  have hD : 15 * (12 : ℝ) ^ n + 2 * (-5) ^ n ≠ 0 :=
    (lowerThreeTenthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 3/10`, zero-start orbit from the
repelling fixed point `-3/2`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_add_threeHalves (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] 0 + 3 / 2 =
      51 * (12 : ℝ) ^ n /
        (2 * (15 * 12 ^ n + 2 * (-5) ^ n)) := by
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  have hD : 15 * (12 : ℝ) ^ n + 2 * (-5) ^ n ≠ 0 :=
    (lowerThreeTenthsZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (2 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 3/10` is nonnegative and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_nonneg_and_lt_one (n : ℕ) :
    0 ≤ (foldLowerArgMap (3 / 10 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (3 / 10 : ℝ))^[n] 0 < 1 := by
  have hden := lowerThreeTenthsZeroDenominator_pos n
  have hC_le := negFive_pow_le_twelve_pow_threeTenths n
  have hC_ge := neg_twelve_pow_le_negFive_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- Even iterates from zero at `L = 3/10` lie strictly below the attracting
fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_even_lt_oneFifth (k : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[2 * k] 0 < 1 / 5 := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_zero_sub_oneFifth (2 * k)
  have hC : (0 : ℝ) < (-5 : ℝ) ^ (2 * k) := by
    have hrewrite : (-5 : ℝ) ^ (2 * k) = (25 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerThreeTenthsZeroDenominator_pos (2 * k)
  have hneg : -(17 * (-5 : ℝ) ^ (2 * k)) /
      (5 * (15 * 12 ^ (2 * k) + 2 * (-5) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from zero at `L = 3/10` lie strictly above the attracting
fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_odd_gt_oneFifth (k : ℕ) :
    1 / 5 < (foldLowerArgMap (3 / 10 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_zero_sub_oneFifth (2 * k + 1)
  have hC : (-5 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-5 : ℝ) ^ (2 * k) = (25 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (25 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerThreeTenthsZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(17 * (-5 : ℝ) ^ (2 * k + 1)) /
      (5 * (15 * 12 ^ (2 * k + 1) + 2 * (-5) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the zero-start orbit at
`L = 3/10`: `|x_n - 1/5| ≤ (17/65) * (5/12)^n`. -/
lemma foldLowerArgMap_threeTenths_iterate_zero_abs_sub_oneFifth_le (n : ℕ) :
    |(foldLowerArgMap (3 / 10 : ℝ))^[n] 0 - 1 / 5| ≤
      (17 / 65 : ℝ) * ((5 : ℝ) / 12) ^ n := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_zero_sub_oneFifth n
  have hden := lowerThreeTenthsZeroDenominator_pos n
  have hC_ge := neg_twelve_pow_le_negFive_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  have habs : |(-5 : ℝ) ^ n| = 5 ^ n :=
    abs_negFive_pow_threeTenths n
  have hnumabs : |-(17 * (-5 : ℝ) ^ n)| = 17 * 5 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 17), habs]
  have hdenabs : |5 * (15 * (12 : ℝ) ^ n + 2 * (-5) ^ n)| =
      5 * (15 * 12 ^ n + 2 * (-5) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 13 * (12 : ℝ) ^ n ≤ 15 * 12 ^ n + 2 * (-5) ^ n := by
    linarith
  have hden' : (0 : ℝ) < 5 * (15 * 12 ^ n + 2 * (-5) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((5 : ℝ) / 12) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (12 : ℝ) ^ n * ((5 : ℝ) / 12) ^ n = 5 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_zero_one :
    (foldLowerArgMap (3 / 10 : ℝ))^[1] 0 = 3 / 10 := by
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_zero_two :
    (foldLowerArgMap (3 / 10 : ℝ))^[2] 0 = 21 / 130 := by
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_zero_three :
    (foldLowerArgMap (3 / 10 : ℝ))^[3] 0 = 327 / 1510 := by
  rw [foldLowerArgMap_threeTenths_iterate_zero]
  norm_num

/-! ### The fresh starting point `1/3` at the lower parameter `3/10` -/

/-- The denominator of the start-`1/3` closed form is positive. -/
lemma lowerThreeTenthsThirdDenominator_pos (n : ℕ) :
    0 < 55 * (12 : ℝ) ^ n - 4 * (-5) ^ n := by
  have hC_le := negFive_pow_le_twelve_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `3/10`, started at `1/3`, has the exact
power formula `(11 * 12^n + 6 * (-5)^n)/(55 * 12^n - 4 * (-5)^n)`. -/
theorem foldLowerArgMap_threeTenths_iterate_third (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) =
      (11 * (12 : ℝ) ^ n + 6 * (-5) ^ n) /
        (55 * 12 ^ n - 4 * (-5) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 12 ^ n
      let C : ℝ := (-5) ^ n
      let D : ℝ := 55 * A - 4 * C
      let N : ℝ := 11 * A + 6 * C
      let E : ℝ := 55 * (A * 12) - 4 * (C * (-5))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negFive_pow_le_twelve_pow_threeTenths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_twelve_pow_le_negFive_pow_threeTenths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerThreeTenthsThirdDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerThreeTenthsThirdDenominator_pos (n + 1)).ne'
      have hP : 44 * A - 10 * C ≠ 0 := by
        have hpos : 0 < 44 * A - 10 * C := by nlinarith
        exact hpos.ne'
      have hM : 66 * A + 2 * C ≠ 0 := by
        have hpos : 0 < 66 * A + 2 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 44 - C * 10 ≠ 0 := by
        have hpos : 0 < A * 44 - C * 10 := by nlinarith
        exact hpos.ne'
      have hM' : A * 66 + C * 2 ≠ 0 := by
        have hpos : 0 < A * 66 + C * 2 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (44 * A - 10 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (66 * A + 2 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (3 / 10 : ℝ) * (1 - N / D) / (1 + N / D) =
        (11 * (A * 12) + 6 * (C * (-5))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 3/10`, start-`1/3` orbit from the
attracting fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_sub_oneFifth (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) - 1 / 5 =
      34 * (-5 : ℝ) ^ n /
        (5 * (55 * 12 ^ n - 4 * (-5) ^ n)) := by
  rw [foldLowerArgMap_threeTenths_iterate_third]
  have hD : 55 * (12 : ℝ) ^ n - 4 * (-5) ^ n ≠ 0 :=
    (lowerThreeTenthsThirdDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 3/10`, start-`1/3` orbit from the
repelling fixed point `-3/2`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_add_threeHalves (n : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) + 3 / 2 =
      187 * (12 : ℝ) ^ n /
        (2 * (55 * 12 ^ n - 4 * (-5) ^ n)) := by
  rw [foldLowerArgMap_threeTenths_iterate_third]
  have hD : 55 * (12 : ℝ) ^ n - 4 * (-5) ^ n ≠ 0 :=
    (lowerThreeTenthsThirdDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (2 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`1/3` iterate at `L = 3/10` is positive and at most `1/3`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_pos_and_le_third (n : ℕ) :
    0 < (foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) ∧
      (foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) ≤ 1 / 3 := by
  have hden := lowerThreeTenthsThirdDenominator_pos n
  have hC_le := negFive_pow_le_twelve_pow_threeTenths n
  have hC_ge := neg_twelve_pow_le_negFive_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_threeTenths_iterate_third]
  constructor
  · apply div_pos
    · nlinarith
    · exact hden
  · apply (div_le_iff₀ hden).2
    nlinarith

/-- Even iterates from `1/3` at `L = 3/10` lie strictly above the attracting
fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_even_gt_oneFifth (k : ℕ) :
    1 / 5 < (foldLowerArgMap (3 / 10 : ℝ))^[2 * k] (1 / 3) := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_third_sub_oneFifth (2 * k)
  have hC : (0 : ℝ) < (-5 : ℝ) ^ (2 * k) := by
    have hrewrite : (-5 : ℝ) ^ (2 * k) = (25 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerThreeTenthsThirdDenominator_pos (2 * k)
  have hpos : 0 < 34 * (-5 : ℝ) ^ (2 * k) /
      (5 * (55 * 12 ^ (2 * k) - 4 * (-5) ^ (2 * k))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from `1/3` at `L = 3/10` lie strictly below the attracting
fixed point `1/5`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_odd_lt_oneFifth (k : ℕ) :
    (foldLowerArgMap (3 / 10 : ℝ))^[2 * k + 1] (1 / 3) < 1 / 5 := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_third_sub_oneFifth (2 * k + 1)
  have hC : (-5 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-5 : ℝ) ^ (2 * k) = (25 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (25 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerThreeTenthsThirdDenominator_pos (2 * k + 1)
  have hneg : 34 * (-5 : ℝ) ^ (2 * k + 1) /
      (5 * (55 * 12 ^ (2 * k + 1) - 4 * (-5) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the start-`1/3` orbit at
`L = 3/10`: `|x_n - 1/5| ≤ (2/15) * (5/12)^n`. -/
lemma foldLowerArgMap_threeTenths_iterate_third_abs_sub_oneFifth_le (n : ℕ) :
    |(foldLowerArgMap (3 / 10 : ℝ))^[n] (1 / 3) - 1 / 5| ≤
      (2 / 15 : ℝ) * ((5 : ℝ) / 12) ^ n := by
  have hsub :=
    foldLowerArgMap_threeTenths_iterate_third_sub_oneFifth n
  have hden := lowerThreeTenthsThirdDenominator_pos n
  have hC_le := negFive_pow_le_twelve_pow_threeTenths n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  have habs : |(-5 : ℝ) ^ n| = 5 ^ n :=
    abs_negFive_pow_threeTenths n
  have hnumabs : |34 * (-5 : ℝ) ^ n| = 34 * 5 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 34), habs]
  have hdenabs : |5 * (55 * (12 : ℝ) ^ n - 4 * (-5) ^ n)| =
      5 * (55 * 12 ^ n - 4 * (-5) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 51 * (12 : ℝ) ^ n ≤ 55 * 12 ^ n - 4 * (-5) ^ n := by
    linarith
  have hden' : (0 : ℝ) < 5 * (55 * 12 ^ n - 4 * (-5) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((5 : ℝ) / 12) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (12 : ℝ) ^ n * ((5 : ℝ) / 12) ^ n = 5 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the start-`1/3` orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_third_one :
    (foldLowerArgMap (3 / 10 : ℝ))^[1] (1 / 3) = 3 / 20 := by
  rw [foldLowerArgMap_threeTenths_iterate_third]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/3` orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_third_two :
    (foldLowerArgMap (3 / 10 : ℝ))^[2] (1 / 3) = 51 / 230 := by
  rw [foldLowerArgMap_threeTenths_iterate_third]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/3` orbit at
`L = 3/10`. -/
theorem foldLowerArgMap_threeTenths_iterate_third_three :
    (foldLowerArgMap (3 / 10 : ℝ))^[3] (1 / 3) = 537 / 2810 := by
  rw [foldLowerArgMap_threeTenths_iterate_third]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsThreeTenths
