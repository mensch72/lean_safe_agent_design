import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at `L = 7/72` and `L = 18/35`

This file records fresh rational slices of the fold argument maps of
`FoldThresholdMobiusAlgebra`.

* The upper map at `L = 7/72` has the rational fixed points `1/8` and `7/9`,
  with fixed-point discriminant the rational square `(47/72)^2`.  The
  attracting fixed point is `1/8`, with multiplier `16/63`, and the repelling
  fixed point `7/9` has multiplier `63/16`.  We compute the exact orbits from
  zero and from the fresh starting point `3/4`.
* The lower map at `L = 18/35` has the rational fixed points `2/7` and `-9/5`,
  with fixed-point discriminant the rational square `(73/35)^2`.  The
  attracting fixed point is `2/7`, with multiplier `-28/45`, and the repelling
  fixed point `-9/5` has multiplier `-45/28`.  We compute the exact orbits from
  zero and from the fresh starting point `3/5`.

Each orbit gets a positive-denominator certificate, exact displacements from
both fixed points, range and monotonicity/parity-oscillation certificates,
geometric displacement bounds and exact rational early values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSevenSeventySecondsEighteenThirtyFifths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 7/72` -/

/-- The fixed-point discriminant at `L = 7/72` is the rational square
`(47/72)^2`. -/
lemma foldUpperArgMap_sevenSeventySeconds_discriminant_sq :
    (7 / 72 : ℝ) ^ 2 - 6 * (7 / 72) + 1 = (47 / 72 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `7/72` fixes `1/8`. -/
theorem foldUpperArgMap_sevenSeventySeconds_oneEighth :
    foldUpperArgMap (7 / 72 : ℝ) (1 / 8) = 1 / 8 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `7/72` fixes `7/9`. -/
theorem foldUpperArgMap_sevenSeventySeconds_sevenNinths :
    foldUpperArgMap (7 / 72 : ℝ) (7 / 9) = 7 / 9 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `1/8` and
`7/9`. -/
lemma foldUpperArgMap_sevenSeventySeconds_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (7 / 72 : ℝ) x - x =
      (x - 1 / 8) * (x - 7 / 9) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `7/72` from the attracting fixed
point `1/8`, showing the multiplier `16/63` through the pole factor. -/
lemma foldUpperArgMap_sevenSeventySeconds_sub_oneEighth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (7 / 72 : ℝ) x - 1 / 8 =
      (2 / 9) * (x - 1 / 8) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `7/72` from the repelling fixed
point `7/9`, showing the multiplier `63/16` through the pole factor. -/
lemma foldUpperArgMap_sevenSeventySeconds_sub_sevenNinths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (7 / 72 : ℝ) x - 7 / 9 =
      (7 / 8) * (x - 7 / 9) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `L = 7/72` -/

/-- The denominator of the zero-start closed form is positive. -/
lemma sevenSeventySecondsUpperZeroDenominator_pos (n : ℕ) :
    0 < 56 * (63 : ℝ) ^ n - 9 * 16 ^ n := by
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `7/72`, iterated from zero, has the exact
power formula `7 (63^n - 16^n) / (56 * 63^n - 9 * 16^n)`. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_zero (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 =
      7 * ((63 : ℝ) ^ n - 16 ^ n) / (56 * 63 ^ n - 9 * 16 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 63 ^ n
      let B : ℝ := 16 ^ n
      let D : ℝ := 56 * A - 9 * B
      let N : ℝ := 7 * (A - B)
      let E : ℝ := 56 * (A * 63) - 9 * (B * 16)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (sevenSeventySecondsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sevenSeventySecondsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 63 * A - 16 * B ≠ 0 := by
        have hpos : 0 < 63 * A - 16 * B := by nlinarith
        exact hpos.ne'
      have hM : 49 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 49 * A - 2 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 63 - B * 16 ≠ 0 := by
        have hpos : 0 < A * 63 - B * 16 := by nlinarith
        exact hpos.ne'
      have hM' : A * 49 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 49 - B * 2 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (63 * A - 16 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (49 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (7 / 72 : ℝ) * (1 + N / D) / (1 - N / D) =
        7 * (A * 63 - B * 16) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the zero-start orbit from the attracting fixed
point `1/8`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_sub_oneEighth (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 - 1 / 8 =
      -(47 * (16 : ℝ) ^ n) / (8 * (56 * 63 ^ n - 9 * 16 ^ n)) := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  have hD : 56 * (63 : ℝ) ^ n - 9 * 16 ^ n ≠ 0 :=
    (sevenSeventySecondsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (8 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (8 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed
point `7/9`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_sub_sevenNinths (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 - 7 / 9 =
      -(329 * (63 : ℝ) ^ n) / (9 * (56 * 63 ^ n - 9 * 16 ^ n)) := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  have hD : 56 * (63 : ℝ) ^ n - 9 * 16 ^ n ≠ 0 :=
    (sevenSeventySecondsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Every zero-start iterate is nonnegative and strictly below the attracting
fixed point `1/8`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_nonneg_and_lt_oneEighth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 < 1 / 8 := by
  have hden := sevenSeventySecondsUpperZeroDenominator_pos n
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h16 : (0 : ℝ) < 16 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The zero-start orbit at `L = 7/72` is strictly increasing. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 <
      (foldUpperArgMap (7 / 72 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_sevenSeventySeconds_iterate_zero_nonneg_and_lt_oneEighth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sevenSeventySeconds_sub_self
    (x := (foldUpperArgMap (7 / 72 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (7 / 72 : ℝ))^[n] 0 - 1 / 8) *
          ((foldUpperArgMap (7 / 72 : ℝ))^[n] 0 - 7 / 9) /
        (1 - (foldUpperArgMap (7 / 72 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2])
        (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit at `L = 7/72` is strictly monotone as a sequence. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (7 / 72 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_sevenSeventySeconds_iterate_zero_lt_succ n

/-- Geometric decay of the zero-start shortfall from `1/8`, with rate
`16/63`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_zero_oneEighth_sub_le (n : ℕ) :
    1 / 8 - (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 ≤
      (1 / 8) * ((16 : ℝ) / 63) ^ n := by
  have hsub :=
    foldUpperArgMap_sevenSeventySeconds_iterate_zero_sub_oneEighth n
  have hden := sevenSeventySecondsUpperZeroDenominator_pos n
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 8 - (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 =
      47 * (16 : ℝ) ^ n / (8 * (56 * 63 ^ n - 9 * 16 ^ n)) := by
    rw [show 1 / 8 - (foldUpperArgMap (7 / 72 : ℝ))^[n] 0 =
      -((foldUpperArgMap (7 / 72 : ℝ))^[n] 0 - 1 / 8) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 8 * (56 * 63 ^ n - 9 * 16 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 47 * (63 : ℝ) ^ n ≤ 56 * 63 ^ n - 9 * 16 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((16 : ℝ) / 63) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (63 : ℝ) ^ n * ((16 : ℝ) / 63) ^ n = 16 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the zero-start orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_zero_one :
    (foldUpperArgMap (7 / 72 : ℝ))^[1] 0 = 7 / 72 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  norm_num

/-- Second exact value of the zero-start orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_zero_two :
    (foldUpperArgMap (7 / 72 : ℝ))^[2] 0 = 553 / 4680 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  norm_num

/-- Third exact value of the zero-start orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_zero_three :
    (foldUpperArgMap (7 / 72 : ℝ))^[3] 0 = 36631 / 297144 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_zero]
  norm_num

/-! ### The fresh starting point `3/4` at the upper parameter `7/72` -/

/-- The denominator of the start-`3/4` closed form is positive. -/
lemma sevenSeventySecondsUpperThreeQuartersDenominator_pos (n : ℕ) :
    0 < 8 * (63 : ℝ) ^ n + 180 * 16 ^ n := by
  have h63 : (0 : ℝ) < 63 ^ n := pow_pos (by norm_num) n
  have h16 : (0 : ℝ) < 16 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `7/72`, started at `3/4`, has the exact
power formula `(63^n + 140 * 16^n) / (8 * 63^n + 180 * 16^n)`. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) =
      ((63 : ℝ) ^ n + 140 * 16 ^ n) / (8 * 63 ^ n + 180 * 16 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 63 ^ n
      let B : ℝ := 16 ^ n
      let D : ℝ := 8 * A + 180 * B
      let N : ℝ := A + 140 * B
      let E : ℝ := 8 * (A * 63) + 180 * (B * 16)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using
          (sevenSeventySecondsUpperThreeQuartersDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sevenSeventySecondsUpperThreeQuartersDenominator_pos (n + 1)).ne'
      have hP : 9 * A + 320 * B ≠ 0 := by
        have hpos : 0 < 9 * A + 320 * B := by nlinarith
        exact hpos.ne'
      have hM : 7 * A + 40 * B ≠ 0 := by
        have hpos : 0 < 7 * A + 40 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 9 + B * 320 ≠ 0 := by
        have hpos : 0 < A * 9 + B * 320 := by nlinarith
        exact hpos.ne'
      have hM' : A * 7 + B * 40 ≠ 0 := by
        have hpos : 0 < A * 7 + B * 40 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (9 * A + 320 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (7 * A + 40 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (7 / 72 : ℝ) * (1 + N / D) / (1 - N / D) =
        (A * 63 + 140 * (B * 16)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`3/4` orbit from the attracting fixed
point `1/8`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_sub_oneEighth
    (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) - 1 / 8 =
      235 * (16 : ℝ) ^ n / (2 * (8 * 63 ^ n + 180 * 16 ^ n)) := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  have hD : 8 * (63 : ℝ) ^ n + 180 * 16 ^ n ≠ 0 :=
    (sevenSeventySecondsUpperThreeQuartersDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the start-`3/4` orbit from the repelling fixed
point `7/9`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_sub_sevenNinths
    (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) - 7 / 9 =
      -(47 * (63 : ℝ) ^ n) / (9 * (8 * 63 ^ n + 180 * 16 ^ n)) := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  have hD : 8 * (63 : ℝ) ^ n + 180 * 16 ^ n ≠ 0 :=
    (sevenSeventySecondsUpperThreeQuartersDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`3/4` iterate lies strictly above `1/8`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_gt_oneEighth
    (n : ℕ) :
    1 / 8 < (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) := by
  have hsub :=
    foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_sub_oneEighth n
  have hD := sevenSeventySecondsUpperThreeQuartersDenominator_pos n
  have h16 : (0 : ℝ) < 16 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 235 * (16 : ℝ) ^ n /
      (2 * (8 * 63 ^ n + 180 * 16 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every start-`3/4` iterate is at most `3/4`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_le_threeQuarters
    (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) ≤ 3 / 4 := by
  have hden := sevenSeventySecondsUpperThreeQuartersDenominator_pos n
  have hpow : (16 : ℝ) ^ n ≤ 63 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The start-`3/4` orbit at `L = 7/72` is strictly decreasing. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_succ_lt
    (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n + 1] (3 / 4) <
      (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) := by
  have hgt :=
    foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_gt_oneEighth n
  have hle :=
    foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_le_threeQuarters n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sevenSeventySeconds_sub_self
    (x := (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4)) (by linarith)
  have hneg : ((foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) - 1 / 8) *
        ((foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) - 7 / 9) /
        (1 - (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`3/4` orbit at `L = 7/72` is strictly antitone as a sequence. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_succ_lt n

/-- Geometric decay of the start-`3/4` excess over `1/8`, with rate
`16/63`. -/
lemma foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_sub_oneEighth_le
    (n : ℕ) :
    (foldUpperArgMap (7 / 72 : ℝ))^[n] (3 / 4) - 1 / 8 ≤
      (235 / 16 : ℝ) * ((16 : ℝ) / 63) ^ n := by
  have hsub :=
    foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_sub_oneEighth n
  have hden := sevenSeventySecondsUpperThreeQuartersDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 2 * (8 * 63 ^ n + 180 * 16 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 8 * (63 : ℝ) ^ n ≤ 8 * 63 ^ n + 180 * 16 ^ n := by
    have h16 : (0 : ℝ) ≤ 16 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((16 : ℝ) / 63) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (63 : ℝ) ^ n * ((16 : ℝ) / 63) ^ n = 16 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`3/4` orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_one :
    (foldUpperArgMap (7 / 72 : ℝ))^[1] (3 / 4) = 49 / 72 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  norm_num

/-- Second exact value of the start-`3/4` orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_two :
    (foldUpperArgMap (7 / 72 : ℝ))^[2] (3 / 4) = 847 / 1656 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  norm_num

/-- Third exact value of the start-`3/4` orbit. -/
theorem foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters_three :
    (foldUpperArgMap (7 / 72 : ℝ))^[3] (3 / 4) = 17521 / 58248 := by
  rw [foldUpperArgMap_sevenSeventySeconds_iterate_threeQuarters]
  norm_num

/-! ## The lower map at the fresh parameter `L = 18/35` -/

/-- The fixed-point discriminant at `L = 18/35` is the rational square
`(73/35)^2`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_discriminant_sq :
    (18 / 35 : ℝ) ^ 2 + 6 * (18 / 35) + 1 = (73 / 35 : ℝ) ^ 2 := by
  norm_num

/-- The lower fold argument map at `18/35` fixes `2/7`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_twoSevenths :
    foldLowerArgMap (18 / 35 : ℝ) (2 / 7) = 2 / 7 := by
  norm_num [foldLowerArgMap]

/-- The lower fold argument map at `18/35` fixes `-9/5`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_negNineFifths :
    foldLowerArgMap (18 / 35 : ℝ) (-9 / 5) = -9 / 5 := by
  norm_num [foldLowerArgMap]

/-- Factorisation of the displacement of the lower map at `18/35` from the
identity, with roots `2/7` and `-9/5`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (18 / 35 : ℝ) x - x =
      -(x - 2 / 7) * (x + 9 / 5) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `18/35` from the attracting fixed
point `2/7`, showing the multiplier `-28/45` through the pole factor. -/
lemma foldLowerArgMap_eighteenThirtyFifths_sub_twoSevenths {x : ℝ}
    (hx : x ≠ -1) :
    foldLowerArgMap (18 / 35 : ℝ) x - 2 / 7 =
      -(4 / 5) * (x - 2 / 7) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `18/35` from the repelling fixed
point `-9/5`, showing the multiplier `-45/28` through the pole factor. -/
lemma foldLowerArgMap_eighteenThirtyFifths_add_nineFifths {x : ℝ}
    (hx : x ≠ -1) :
    foldLowerArgMap (18 / 35 : ℝ) x + 9 / 5 =
      (9 / 7) * (x + 9 / 5) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-! ### Absolute-value helpers for powers of `-28` -/

lemma abs_negTwentyEight_pow_eighteenThirtyFifths (n : ℕ) :
    |(-28 : ℝ) ^ n| = 28 ^ n := by
  rw [abs_pow]
  norm_num

lemma negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths (n : ℕ) :
    (-28 : ℝ) ^ n ≤ 45 ^ n := by
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-28 : ℝ) ^ n)
  rw [abs_negTwentyEight_pow_eighteenThirtyFifths n] at h
  linarith

lemma neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths (n : ℕ) :
    -(45 : ℝ) ^ n ≤ (-28) ^ n := by
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-28 : ℝ) ^ n)
  rw [abs_negTwentyEight_pow_eighteenThirtyFifths n] at h
  linarith

/-! ### The zero-start orbit of the lower map at `L = 18/35` -/

/-- The denominator of the `L = 18/35`, zero-start closed form is positive. -/
lemma eighteenThirtyFifthsLowerZeroDenominator_pos (n : ℕ) :
    0 < 63 * (45 : ℝ) ^ n + 10 * (-28) ^ n := by
  have hC_ge := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `18/35`, iterated from zero, has the exact
power formula `18 (45^n - (-28)^n)/(63 * 45^n + 10 * (-28)^n)`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] 0 =
      18 * ((45 : ℝ) ^ n - (-28) ^ n) /
        (63 * 45 ^ n + 10 * (-28) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 45 ^ n
      let C : ℝ := (-28) ^ n
      let D : ℝ := 63 * A + 10 * C
      let N : ℝ := 18 * (A - C)
      let E : ℝ := 63 * (A * 45) + 10 * (C * (-28))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (eighteenThirtyFifthsLowerZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (eighteenThirtyFifthsLowerZeroDenominator_pos (n + 1)).ne'
      have hP : 81 * A - 8 * C ≠ 0 := by
        have hpos : 0 < 81 * A - 8 * C := by nlinarith
        exact hpos.ne'
      have hM : 45 * A + 28 * C ≠ 0 := by
        have hpos : 0 < 45 * A + 28 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 81 - C * 8 ≠ 0 := by
        have hpos : 0 < A * 81 - C * 8 := by nlinarith
        exact hpos.ne'
      have hM' : A * 45 + C * 28 ≠ 0 := by
        have hpos : 0 < A * 45 + C * 28 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (45 * A + 28 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (81 * A - 8 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (18 / 35 : ℝ) * (1 - N / D) / (1 + N / D) =
        18 * (A * 45 - C * (-28)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 18/35`, zero-start orbit from the
attracting fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_sub_twoSevenths
    (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] 0 - 2 / 7 =
      -(146 * (-28 : ℝ) ^ n) /
        (7 * (63 * 45 ^ n + 10 * (-28) ^ n)) := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  have hD : 63 * (45 : ℝ) ^ n + 10 * (-28) ^ n ≠ 0 :=
    (eighteenThirtyFifthsLowerZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 18/35`, zero-start orbit from the
repelling fixed point `-9/5`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_add_nineFifths
    (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] 0 + 9 / 5 =
      657 * (45 : ℝ) ^ n /
        (5 * (63 * 45 ^ n + 10 * (-28) ^ n)) := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  have hD : 63 * (45 : ℝ) ^ n + 10 * (-28) ^ n ≠ 0 :=
    (eighteenThirtyFifthsLowerZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 18/35` is nonnegative and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_nonneg_and_lt_one
    (n : ℕ) :
    0 ≤ (foldLowerArgMap (18 / 35 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (18 / 35 : ℝ))^[n] 0 < 1 := by
  have hden := eighteenThirtyFifthsLowerZeroDenominator_pos n
  have hC_le := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
  have hC_ge := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Even iterates from zero at `L = 18/35` lie strictly below the attracting
fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_even_lt_twoSevenths
    (k : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[2 * k] 0 < 2 / 7 := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_zero_sub_twoSevenths (2 * k)
  have hC : (0 : ℝ) < (-28 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hD := eighteenThirtyFifthsLowerZeroDenominator_pos (2 * k)
  have hneg : -(146 * (-28 : ℝ) ^ (2 * k)) /
      (7 * (63 * 45 ^ (2 * k) + 10 * (-28) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from zero at `L = 18/35` lie strictly above the attracting
fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_odd_gt_twoSevenths
    (k : ℕ) :
    2 / 7 < (foldLowerArgMap (18 / 35 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_zero_sub_twoSevenths (2 * k + 1)
  have hC : (-28 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-28 : ℝ) ^ (2 * k) = (784 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (784 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := eighteenThirtyFifthsLowerZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(146 * (-28 : ℝ) ^ (2 * k + 1)) /
      (7 * (63 * 45 ^ (2 * k + 1) + 10 * (-28) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the zero-start orbit at
`L = 18/35`: `|x_n - 2/7| ≤ (146/371) * (28/45)^n`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_zero_abs_sub_twoSevenths_le
    (n : ℕ) :
    |(foldLowerArgMap (18 / 35 : ℝ))^[n] 0 - 2 / 7| ≤
      (146 / 371 : ℝ) * ((28 : ℝ) / 45) ^ n := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_zero_sub_twoSevenths n
  have hden := eighteenThirtyFifthsLowerZeroDenominator_pos n
  have hC_ge := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  have habs : |(-28 : ℝ) ^ n| = 28 ^ n :=
    abs_negTwentyEight_pow_eighteenThirtyFifths n
  have hnumabs : |-(146 * (-28 : ℝ) ^ n)| = 146 * 28 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 146), habs]
  have hdenabs :
      |7 * (63 * (45 : ℝ) ^ n + 10 * (-28) ^ n)| =
        7 * (63 * 45 ^ n + 10 * (-28) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 53 * (45 : ℝ) ^ n ≤ 63 * 45 ^ n + 10 * (-28) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 7 * (63 * 45 ^ n + 10 * (-28) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 45) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (45 : ℝ) ^ n * ((28 : ℝ) / 45) ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_zero_one :
    (foldLowerArgMap (18 / 35 : ℝ))^[1] 0 = 18 / 35 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_zero_two :
    (foldLowerArgMap (18 / 35 : ℝ))^[2] 0 = 306 / 1855 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_zero_three :
    (foldLowerArgMap (18 / 35 : ℝ))^[3] 0 = 27882 / 75635 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_zero]
  norm_num

/-! ### The fresh starting point `3/5` at the lower parameter `18/35` -/

/-- The denominator of the start-`3/5` closed form is positive. -/
lemma eighteenThirtyFifthsLowerThreeFifthsDenominator_pos (n : ℕ) :
    0 < 420 * (45 : ℝ) ^ n - 55 * (-28) ^ n := by
  have hC_le := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The numerator of the start-`3/5` closed form is positive. -/
lemma eighteenThirtyFifthsLowerThreeFifthsNumerator_pos (n : ℕ) :
    0 < 120 * (45 : ℝ) ^ n + 99 * (-28) ^ n := by
  have hC_ge := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The lower fold argument map at `18/35`, started at `3/5`, has the exact
power formula `(120 * 45^n + 99 * (-28)^n)/(420 * 45^n - 55 * (-28)^n)`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) =
      (120 * (45 : ℝ) ^ n + 99 * (-28) ^ n) /
        (420 * 45 ^ n - 55 * (-28) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 45 ^ n
      let C : ℝ := (-28) ^ n
      let D : ℝ := 420 * A - 55 * C
      let N : ℝ := 120 * A + 99 * C
      let E : ℝ := 420 * (A * 45) - 55 * (C * (-28))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_fortyFive_pow_le_negTwentyEight_pow_eighteenThirtyFifths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (eighteenThirtyFifthsLowerThreeFifthsDenominator_pos (n + 1)).ne'
      have hP : 540 * A + 44 * C ≠ 0 := by
        have hpos : 0 < 540 * A + 44 * C := by nlinarith
        exact hpos.ne'
      have hM : 300 * A - 154 * C ≠ 0 := by
        have hpos : 0 < 300 * A - 154 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 540 + C * 44 ≠ 0 := by
        have hpos : 0 < A * 540 + C * 44 := by nlinarith
        exact hpos.ne'
      have hM' : A * 300 - C * 154 ≠ 0 := by
        have hpos : 0 < A * 300 - C * 154 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (300 * A - 154 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (540 * A + 44 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (18 / 35 : ℝ) * (1 - N / D) / (1 + N / D) =
        (120 * (A * 45) + 99 * (C * (-28))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 18/35`, start-`3/5` orbit from the
attracting fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_sub_twoSevenths
    (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) - 2 / 7 =
      803 * (-28 : ℝ) ^ n /
        (7 * (420 * 45 ^ n - 55 * (-28) ^ n)) := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  have hD : 420 * (45 : ℝ) ^ n - 55 * (-28) ^ n ≠ 0 :=
    (eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 18/35`, start-`3/5` orbit from the
repelling fixed point `-9/5`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_add_nineFifths
    (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) + 9 / 5 =
      4380 * (45 : ℝ) ^ n /
        (5 * (420 * 45 ^ n - 55 * (-28) ^ n)) := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  have hD : 420 * (45 : ℝ) ^ n - 55 * (-28) ^ n ≠ 0 :=
    (eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`3/5` iterate at `L = 18/35` is positive. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_pos (n : ℕ) :
    0 < (foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) := by
  have hnum := eighteenThirtyFifthsLowerThreeFifthsNumerator_pos n
  have hden := eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  exact div_pos hnum hden

/-- Every start-`3/5` iterate at `L = 18/35` is at most `3/5`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_le_threeFifths
    (n : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) ≤ 3 / 5 := by
  have hden := eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n
  have hC_le := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- Even iterates from `3/5` at `L = 18/35` lie strictly above the attracting
fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_even_gt_twoSevenths
    (k : ℕ) :
    2 / 7 < (foldLowerArgMap (18 / 35 : ℝ))^[2 * k] (3 / 5) := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_sub_twoSevenths
      (2 * k)
  have hC : (0 : ℝ) < (-28 : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hD := eighteenThirtyFifthsLowerThreeFifthsDenominator_pos (2 * k)
  have hpos : 0 < 803 * (-28 : ℝ) ^ (2 * k) /
      (7 * (420 * 45 ^ (2 * k) - 55 * (-28) ^ (2 * k))) := by
    apply div_pos
    · exact mul_pos (by norm_num) hC
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from `3/5` at `L = 18/35` lie strictly below the attracting
fixed point `2/7`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_odd_lt_twoSevenths
    (k : ℕ) :
    (foldLowerArgMap (18 / 35 : ℝ))^[2 * k + 1] (3 / 5) < 2 / 7 := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_sub_twoSevenths
      (2 * k + 1)
  have hC : (-28 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-28 : ℝ) ^ (2 * k) = (784 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (784 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := eighteenThirtyFifthsLowerThreeFifthsDenominator_pos (2 * k + 1)
  have hneg : 803 * (-28 : ℝ) ^ (2 * k + 1) /
      (7 * (420 * 45 ^ (2 * k + 1) - 55 * (-28) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the start-`3/5` orbit at
`L = 18/35`: `|x_n - 2/7| ≤ (11/35) * (28/45)^n`. -/
lemma foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_abs_sub_twoSevenths_le
    (n : ℕ) :
    |(foldLowerArgMap (18 / 35 : ℝ))^[n] (3 / 5) - 2 / 7| ≤
      (11 / 35 : ℝ) * ((28 : ℝ) / 45) ^ n := by
  have hsub :=
    foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_sub_twoSevenths n
  have hden := eighteenThirtyFifthsLowerThreeFifthsDenominator_pos n
  have hC_le := negTwentyEight_pow_le_fortyFive_pow_eighteenThirtyFifths n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  have habs : |(-28 : ℝ) ^ n| = 28 ^ n :=
    abs_negTwentyEight_pow_eighteenThirtyFifths n
  have hnumabs : |803 * (-28 : ℝ) ^ n| = 803 * 28 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 803), habs]
  have hdenabs :
      |7 * (420 * (45 : ℝ) ^ n - 55 * (-28) ^ n)| =
        7 * (420 * 45 ^ n - 55 * (-28) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 365 * (45 : ℝ) ^ n ≤ 420 * 45 ^ n - 55 * (-28) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 7 * (420 * 45 ^ n - 55 * (-28) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 45) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (45 : ℝ) ^ n * ((28 : ℝ) / 45) ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the start-`3/5` orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_one :
    (foldLowerArgMap (18 / 35 : ℝ))^[1] (3 / 5) = 9 / 70 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  norm_num

/-- Second exact rational iterate certificate for the start-`3/5` orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_two :
    (foldLowerArgMap (18 / 35 : ℝ))^[2] (3 / 5) = 1098 / 2765 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  norm_num

/-- Third exact rational iterate certificate for the start-`3/5` orbit at
`L = 18/35`. -/
theorem foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths_three :
    (foldLowerArgMap (18 / 35 : ℝ))^[3] (3 / 5) = 30006 / 135205 := by
  rw [foldLowerArgMap_eighteenThirtyFifths_iterate_threeFifths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSevenSeventySecondsEighteenThirtyFifths
