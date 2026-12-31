import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at fresh rational parameters

This file records exact closed-form iterates of the two fold argument maps

`foldUpperArgMap L x = L (1 + x) / (1 - x)`,
`foldLowerArgMap L x = L (1 - x) / (1 + x)`

at the fresh rational parameters `L = 12/77` (upper) and `L = 14/15`
(lower), together with fresh starting points.

* The upper map at `L = 12/77` has the rational fixed points `3/11` and
  `4/7`, with `3/11` attracting and multiplier `33/56`.  From zero and
  from `1/2` the exact orbits are computed, with positive denominators,
  exact displacements from both fixed points, range and monotonicity
  certificates, geometric shortfall bounds and exact early values.
* The lower map at `L = 14/15` has the rational fixed points `2/5` and
  `-7/3`, with `2/5` attracting and multiplier `-20/21`.  From zero and
  from `1/2` the exact orbits are computed, with positive denominators,
  exact displacements from both fixed points, confinement, parity
  oscillation around `2/5`, geometric displacement bounds and exact early
  values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwelveSeventySeventhsFourteenFifteenths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 12/77` -/

/-- The two rational fixed points of the upper map at `L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_threeElevenths :
    foldUpperArgMap (12 / 77 : ℝ) (3 / 11) = 3 / 11 := by
  norm_num [foldUpperArgMap]

theorem foldUpperArgMap_twelveSeventySevenths_fourSevenths :
    foldUpperArgMap (12 / 77 : ℝ) (4 / 7) = 4 / 7 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement of the upper map at `L = 12/77`
from the identity, with roots `3/11` and `4/7`. -/
lemma foldUpperArgMap_twelveSeventySevenths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (12 / 77 : ℝ) x - x =
      (x - 3 / 11) * (x - 4 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The denominator of the `L = 12/77`, zero-start closed form is positive. -/
lemma upperTwelveSeventySeventhsZeroDenominator_pos (n : ℕ) :
    0 < 44 * (56 : ℝ) ^ n - 21 * 33 ^ n := by
  have hpow : (33 : ℝ) ^ n ≤ 56 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h56 : (0 : ℝ) < 56 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `L = 12/77`, iterated from zero, has the
exact power formula `12 (56^n - 33^n)/(44 * 56^n - 21 * 33^n)`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 =
      12 * ((56 : ℝ) ^ n - 33 ^ n) / (44 * 56 ^ n - 21 * 33 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 56 ^ n
      let B : ℝ := 33 ^ n
      let D : ℝ := 44 * A - 21 * B
      let N : ℝ := 12 * (A - B)
      let E : ℝ := 44 * (A * 56) - 21 * (B * 33)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperTwelveSeventySeventhsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperTwelveSeventySeventhsZeroDenominator_pos (n + 1)).ne'
      have hP : 56 * A - 33 * B ≠ 0 := by
        have hpos : 0 < 56 * A - 33 * B := by nlinarith
        exact hpos.ne'
      have hM : 32 * A - 9 * B ≠ 0 := by
        have hpos : 0 < 32 * A - 9 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 56 - B * 33 ≠ 0 := by
        have hpos : 0 < A * 56 - B * 33 := by nlinarith
        exact hpos.ne'
      have hM' : A * 32 - B * 9 ≠ 0 := by
        have hpos : 0 < A * 32 - B * 9 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (56 * A - 33 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (32 * A - 9 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (12 / 77 : ℝ) * (1 + N / D) / (1 - N / D) =
        12 * (A * 56 - B * 33) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 12/77`, zero-start orbit from the
attracting fixed point `3/11`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_sub_threeElevenths
    (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 - 3 / 11 =
      -(69 * (33 : ℝ) ^ n) / (11 * (44 * 56 ^ n - 21 * 33 ^ n)) := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  have hD : 44 * (56 : ℝ) ^ n - 21 * 33 ^ n ≠ 0 :=
    (upperTwelveSeventySeventhsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 12/77`, zero-start orbit from the
repelling fixed point `4/7`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_sub_fourSevenths
    (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 - 4 / 7 =
      -(92 * (56 : ℝ) ^ n) / (7 * (44 * 56 ^ n - 21 * 33 ^ n)) := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  have hD : 44 * (56 : ℝ) ^ n - 21 * 33 ^ n ≠ 0 :=
    (upperTwelveSeventySeventhsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 12/77` is nonnegative and strictly below
the attracting fixed point `3/11`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_nonneg_and_lt_threeElevenths
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 < 3 / 11 := by
  have hden := upperTwelveSeventySeventhsZeroDenominator_pos n
  have hpow : (33 : ℝ) ^ n ≤ 56 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h33 : (0 : ℝ) < 33 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The zero-start orbit of the upper map at `L = 12/77` is strictly
increasing. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 <
      (foldUpperArgMap (12 / 77 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_twelveSeventySevenths_iterate_zero_nonneg_and_lt_threeElevenths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_twelveSeventySevenths_sub_self
    (x := (foldUpperArgMap (12 / 77 : ℝ))^[n] 0)
    (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (12 / 77 : ℝ))^[n] 0 - 3 / 11) *
          ((foldUpperArgMap (12 / 77 : ℝ))^[n] 0 - 4 / 7) /
        (1 - (foldUpperArgMap (12 / 77 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit of the upper map at `L = 12/77` is strictly monotone
as a sequence. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (12 / 77 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_twelveSeventySevenths_iterate_zero_lt_succ n

/-- Geometric decay certificate for the zero-start orbit at `L = 12/77`: the
shortfall from `3/11` is at most `(3/11) * (33/56)^n`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_zero_threeElevenths_sub_le
    (n : ℕ) :
    3 / 11 - (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 ≤
      (3 / 11) * ((33 : ℝ) / 56) ^ n := by
  have hsub :=
    foldUpperArgMap_twelveSeventySevenths_iterate_zero_sub_threeElevenths n
  have hden := upperTwelveSeventySeventhsZeroDenominator_pos n
  have hpow : (33 : ℝ) ^ n ≤ 56 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 3 / 11 - (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 =
      69 * (33 : ℝ) ^ n / (11 * (44 * 56 ^ n - 21 * 33 ^ n)) := by
    rw [show 3 / 11 - (foldUpperArgMap (12 / 77 : ℝ))^[n] 0 =
      -((foldUpperArgMap (12 / 77 : ℝ))^[n] 0 - 3 / 11) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 11 * (44 * 56 ^ n - 21 * 33 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 23 * (56 : ℝ) ^ n ≤ 44 * 56 ^ n - 21 * 33 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((33 : ℝ) / 56) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((33 : ℝ) / 56) ^ n * 56 ^ n = 33 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_zero_one :
    (foldUpperArgMap (12 / 77 : ℝ))^[1] 0 = 12 / 77 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_zero_two :
    (foldUpperArgMap (12 / 77 : ℝ))^[2] 0 = 1068 / 5005 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_zero_three :
    (foldUpperArgMap (12 / 77 : ℝ))^[3] 0 = 72876 / 303149 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_zero]
  norm_num


/-! ## The fresh starting point `1/2` at the upper parameter `12/77` -/

/-- The denominator of the `L = 12/77`, start-`1/2` closed form is positive. -/
lemma upperTwelveSeventySeventhsHalfDenominator_pos (n : ℕ) :
    0 < 11 * (56 : ℝ) ^ n + 35 * 33 ^ n := by
  have h56 : (0 : ℝ) < 56 ^ n := pow_pos (by norm_num) n
  have h33 : (0 : ℝ) < 33 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `L = 12/77`, started at `1/2`, has the
exact power formula `(3 * 56^n + 20 * 33^n)/(11 * 56^n + 35 * 33^n)`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_half (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) =
      (3 * (56 : ℝ) ^ n + 20 * 33 ^ n) /
        (11 * 56 ^ n + 35 * 33 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 56 ^ n
      let B : ℝ := 33 ^ n
      let D : ℝ := 11 * A + 35 * B
      let N : ℝ := 3 * A + 20 * B
      let E : ℝ := 11 * (A * 56) + 35 * (B * 33)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperTwelveSeventySeventhsHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperTwelveSeventySeventhsHalfDenominator_pos (n + 1)).ne'
      have hP : 14 * A + 55 * B ≠ 0 := by
        have hpos : 0 < 14 * A + 55 * B := by nlinarith
        exact hpos.ne'
      have hM : 8 * A + 15 * B ≠ 0 := by
        have hpos : 0 < 8 * A + 15 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 14 + B * 55 ≠ 0 := by
        have hpos : 0 < A * 14 + B * 55 := by nlinarith
        exact hpos.ne'
      have hM' : A * 8 + B * 15 ≠ 0 := by
        have hpos : 0 < A * 8 + B * 15 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (14 * A + 55 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (8 * A + 15 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (12 / 77 : ℝ) * (1 + N / D) / (1 - N / D) =
        (3 * (A * 56) + 20 * (B * 33)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 12/77`, start-`1/2` orbit from the
attracting fixed point `3/11`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_sub_threeElevenths
    (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) - 3 / 11 =
      115 * (33 : ℝ) ^ n / (11 * (11 * 56 ^ n + 35 * 33 ^ n)) := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
  have hD : 11 * (56 : ℝ) ^ n + 35 * 33 ^ n ≠ 0 :=
    (upperTwelveSeventySeventhsHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 12/77`, start-`1/2` orbit from the
repelling fixed point `4/7`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_sub_fourSevenths
    (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) - 4 / 7 =
      -(23 * (56 : ℝ) ^ n) / (7 * (11 * 56 ^ n + 35 * 33 ^ n)) := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
  have hD : 11 * (56 : ℝ) ^ n + 35 * 33 ^ n ≠ 0 :=
    (upperTwelveSeventySeventhsHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from `1/2` at `L = 12/77` lies strictly above the
attracting fixed point `3/11` and at most `1/2`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_gt_threeElevenths_and_le_half
    (n : ℕ) :
    3 / 11 < (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) ∧
      (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := upperTwelveSeventySeventhsHalfDenominator_pos n
  have hpow : (33 : ℝ) ^ n ≤ 56 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h33 : (0 : ℝ) < 33 ^ n := pow_pos (by norm_num) n
  have hsub := foldUpperArgMap_twelveSeventySevenths_iterate_half_sub_threeElevenths n
  constructor
  · have hden' : (0 : ℝ) < 11 * (11 * 56 ^ n + 35 * 33 ^ n) :=
      mul_pos (by norm_num) hden
    have hnum : (0 : ℝ) < 115 * 33 ^ n := mul_pos (by norm_num) h33
    have hpos : (0 : ℝ) < 115 * (33 : ℝ) ^ n /
        (11 * (11 * 56 ^ n + 35 * 33 ^ n)) := div_pos hnum hden'
    linarith
  · rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- The start-`1/2` orbit of the upper map at `L = 12/77` is strictly
decreasing. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) := by
  have hrange :=
    foldUpperArgMap_twelveSeventySevenths_iterate_half_gt_threeElevenths_and_le_half n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_twelveSeventySevenths_sub_self
    (x := (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2))
    (by linarith [hrange.2])
  have hneg : ((foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) - 3 / 11) *
        ((foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) - 4 / 7) /
        (1 - (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith [hrange.1])
        (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The start-`1/2` orbit of the upper map at `L = 12/77` is strictly
antitone as a sequence. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_twelveSeventySevenths_iterate_half_succ_lt n

/-- Geometric decay certificate for the start-`1/2` orbit at `L = 12/77`:
the excess over `3/11` is at most `(115/121) * (33/56)^n`. -/
lemma foldUpperArgMap_twelveSeventySevenths_iterate_half_sub_threeElevenths_le
    (n : ℕ) :
    (foldUpperArgMap (12 / 77 : ℝ))^[n] (1 / 2) - 3 / 11 ≤
      (115 / 121) * ((33 : ℝ) / 56) ^ n := by
  have hsub :=
    foldUpperArgMap_twelveSeventySevenths_iterate_half_sub_threeElevenths n
  have hden := upperTwelveSeventySeventhsHalfDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 11 * (11 * 56 ^ n + 35 * 33 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 11 * (56 : ℝ) ^ n ≤ 11 * 56 ^ n + 35 * 33 ^ n := by
    have h33 : (0 : ℝ) ≤ 33 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((33 : ℝ) / 56) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((33 : ℝ) / 56) ^ n * 56 ^ n = 33 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the start-`1/2` orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_half_one :
    (foldUpperArgMap (12 / 77 : ℝ))^[1] (1 / 2) = 36 / 77 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/2` orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_half_two :
    (foldUpperArgMap (12 / 77 : ℝ))^[2] (1 / 2) = 1356 / 3157 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/2` orbit at
`L = 12/77`. -/
theorem foldUpperArgMap_twelveSeventySevenths_iterate_half_three :
    (foldUpperArgMap (12 / 77 : ℝ))^[3] (1 / 2) = 54156 / 138677 := by
  rw [foldUpperArgMap_twelveSeventySevenths_iterate_half]
  norm_num

/-! ## The lower map at the fresh parameter `L = 14/15` -/

/-- The two rational fixed points of the lower map at `L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_twoFifths :
    foldLowerArgMap (14 / 15 : ℝ) (2 / 5) = 2 / 5 := by
  norm_num [foldLowerArgMap]

theorem foldLowerArgMap_fourteenFifteenths_negSevenThirds :
    foldLowerArgMap (14 / 15 : ℝ) (-7 / 3) = -7 / 3 := by
  norm_num [foldLowerArgMap]

/-- Factorisation of the displacement of the lower map at `L = 14/15`
from the identity, with roots `2/5` and `-7/3`. -/
lemma foldLowerArgMap_fourteenFifteenths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (14 / 15 : ℝ) x - x =
      -(x - 2 / 5) * (x + 7 / 3) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Absolute-value and comparison helpers for powers of `-20` against `21`. -/
lemma abs_negTwenty_pow_fourteenFifteenths (n : ℕ) :
    |(-20 : ℝ) ^ n| = 20 ^ n := by
  rw [abs_pow]
  norm_num

lemma negTwenty_pow_le_twentyOne_pow_fourteenFifteenths (n : ℕ) :
    (-20 : ℝ) ^ n ≤ 21 ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-20 : ℝ) ^ n)
  rw [abs_negTwenty_pow_fourteenFifteenths n] at h
  linarith

lemma neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths (n : ℕ) :
    -(21 : ℝ) ^ n ≤ (-20) ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-20 : ℝ) ^ n)
  rw [abs_negTwenty_pow_fourteenFifteenths n] at h
  linarith

/-- The denominator of the `L = 14/15`, zero-start closed form is positive. -/
lemma lowerFourteenFifteenthsZeroDenominator_pos (n : ℕ) :
    0 < 35 * (21 : ℝ) ^ n + 6 * (-20) ^ n := by
  have hC_ge := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `L = 14/15`, iterated from zero, has the
exact power formula `14 (21^n - (-20)^n)/(35 * 21^n + 6 * (-20)^n)`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] 0 =
      14 * ((21 : ℝ) ^ n - (-20) ^ n) /
        (35 * 21 ^ n + 6 * (-20) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 21 ^ n
      let C : ℝ := (-20) ^ n
      let D : ℝ := 35 * A + 6 * C
      let N : ℝ := 14 * (A - C)
      let E : ℝ := 35 * (A * 21) + 6 * (C * (-20))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (lowerFourteenFifteenthsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerFourteenFifteenthsZeroDenominator_pos (n + 1)).ne'
      have hP : 49 * A - 8 * C ≠ 0 := by
        have hpos : 0 < 49 * A - 8 * C := by nlinarith
        exact hpos.ne'
      have hM : 21 * A + 20 * C ≠ 0 := by
        have hpos : 0 < 21 * A + 20 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 49 - C * 8 ≠ 0 := by
        have hpos : 0 < A * 49 - C * 8 := by nlinarith
        exact hpos.ne'
      have hM' : A * 21 + C * 20 ≠ 0 := by
        have hpos : 0 < A * 21 + C * 20 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (21 * A + 20 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (49 * A - 8 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (14 / 15 : ℝ) * (1 - N / D) / (1 + N / D) =
        14 * (A * 21 - C * (-20)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 14/15`, zero-start orbit from the
attracting fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_sub_twoFifths (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] 0 - 2 / 5 =
      -(82 * (-20 : ℝ) ^ n) /
        (5 * (35 * 21 ^ n + 6 * (-20) ^ n)) := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  have hD : 35 * (21 : ℝ) ^ n + 6 * (-20) ^ n ≠ 0 :=
    (lowerFourteenFifteenthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 14/15`, zero-start orbit from the
repelling fixed point `-7/3`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_add_sevenThirds (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] 0 + 7 / 3 =
      287 * (21 : ℝ) ^ n /
        (3 * (35 * 21 ^ n + 6 * (-20) ^ n)) := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  have hD : 35 * (21 : ℝ) ^ n + 6 * (-20) ^ n ≠ 0 :=
    (lowerFourteenFifteenthsZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (3 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (3 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 14/15` is nonnegative and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_nonneg_and_lt_one
    (n : ℕ) :
    0 ≤ (foldLowerArgMap (14 / 15 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (14 / 15 : ℝ))^[n] 0 < 1 := by
  have hden := lowerFourteenFifteenthsZeroDenominator_pos n
  have hC_le := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
  have hC_ge := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- Even iterates from zero at `L = 14/15` lie strictly below the attracting
fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_even_lt_twoFifths
    (k : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[2 * k] 0 < 2 / 5 := by
  have hsub :=
    foldLowerArgMap_fourteenFifteenths_iterate_zero_sub_twoFifths (2 * k)
  have hC : (0 : ℝ) < (-20 : ℝ) ^ (2 * k) := by
    have hrewrite : (-20 : ℝ) ^ (2 * k) = (400 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerFourteenFifteenthsZeroDenominator_pos (2 * k)
  have hneg : -(82 * (-20 : ℝ) ^ (2 * k)) /
      (5 * (35 * 21 ^ (2 * k) + 6 * (-20) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from zero at `L = 14/15` lie strictly above the attracting
fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_odd_gt_twoFifths
    (k : ℕ) :
    2 / 5 < (foldLowerArgMap (14 / 15 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_fourteenFifteenths_iterate_zero_sub_twoFifths (2 * k + 1)
  have hC : (-20 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-20 : ℝ) ^ (2 * k) = (400 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (400 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerFourteenFifteenthsZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(82 * (-20 : ℝ) ^ (2 * k + 1)) /
      (5 * (35 * 21 ^ (2 * k + 1) + 6 * (-20) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the zero-start orbit at
`L = 14/15`: `|x_n - 2/5| ≤ (82/145) * (20/21)^n`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_zero_abs_sub_twoFifths_le
    (n : ℕ) :
    |(foldLowerArgMap (14 / 15 : ℝ))^[n] 0 - 2 / 5| ≤
      (82 / 145) * ((20 : ℝ) / 21) ^ n := by
  have hsub := foldLowerArgMap_fourteenFifteenths_iterate_zero_sub_twoFifths n
  have hden := lowerFourteenFifteenthsZeroDenominator_pos n
  have hC_ge := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  have habs : |(-20 : ℝ) ^ n| = 20 ^ n :=
    abs_negTwenty_pow_fourteenFifteenths n
  have hnumabs : |-(82 * (-20 : ℝ) ^ n)| = 82 * 20 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 82), habs]
  have hdenabs : |5 * (35 * (21 : ℝ) ^ n + 6 * (-20) ^ n)| =
      5 * (35 * 21 ^ n + 6 * (-20) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 29 * (21 : ℝ) ^ n ≤ 35 * 21 ^ n + 6 * (-20) ^ n := by
    linarith
  have hden' : (0 : ℝ) < 5 * (35 * 21 ^ n + 6 * (-20) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((20 : ℝ) / 21) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((20 : ℝ) / 21) ^ n * 21 ^ n = 20 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_zero_one :
    (foldLowerArgMap (14 / 15 : ℝ))^[1] 0 = 14 / 15 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_zero_two :
    (foldLowerArgMap (14 / 15 : ℝ))^[2] 0 = 14 / 435 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_zero_three :
    (foldLowerArgMap (14 / 15 : ℝ))^[3] 0 = 5894 / 6735 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_zero]
  norm_num


/-! ## The fresh starting point `1/2` at the lower parameter `14/15` -/

/-- The denominator of the `L = 14/15`, start-`1/2` closed form is positive. -/
lemma lowerFourteenFifteenthsHalfDenominator_pos (n : ℕ) :
    0 < 85 * (21 : ℝ) ^ n - 3 * (-20) ^ n := by
  have hC_le := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `L = 14/15`, started at `1/2`, has the
exact power formula `(34 * 21^n + 7 * (-20)^n)/(85 * 21^n - 3 * (-20)^n)`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_half (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) =
      (34 * (21 : ℝ) ^ n + 7 * (-20) ^ n) /
        (85 * 21 ^ n - 3 * (-20) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 21 ^ n
      let C : ℝ := (-20) ^ n
      let D : ℝ := 85 * A - 3 * C
      let N : ℝ := 34 * A + 7 * C
      let E : ℝ := 85 * (A * 21) - 3 * (C * (-20))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (lowerFourteenFifteenthsHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerFourteenFifteenthsHalfDenominator_pos (n + 1)).ne'
      have hP : 51 * A - 10 * C ≠ 0 := by
        have hpos : 0 < 51 * A - 10 * C := by nlinarith
        exact hpos.ne'
      have hM : 119 * A + 4 * C ≠ 0 := by
        have hpos : 0 < 119 * A + 4 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 51 - C * 10 ≠ 0 := by
        have hpos : 0 < A * 51 - C * 10 := by nlinarith
        exact hpos.ne'
      have hM' : A * 119 + C * 4 ≠ 0 := by
        have hpos : 0 < A * 119 + C * 4 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (51 * A - 10 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (119 * A + 4 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (14 / 15 : ℝ) * (1 - N / D) / (1 + N / D) =
        (34 * (A * 21) + 7 * (C * (-20))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 14/15`, start-`1/2` orbit from the
attracting fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_sub_twoFifths (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) - 2 / 5 =
      41 * (-20 : ℝ) ^ n /
        (5 * (85 * 21 ^ n - 3 * (-20) ^ n)) := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  have hD : 85 * (21 : ℝ) ^ n - 3 * (-20) ^ n ≠ 0 :=
    (lowerFourteenFifteenthsHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 14/15`, start-`1/2` orbit from the
repelling fixed point `-7/3`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_add_sevenThirds (n : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) + 7 / 3 =
      697 * (21 : ℝ) ^ n /
        (3 * (85 * 21 ^ n - 3 * (-20) ^ n)) := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  have hD : 85 * (21 : ℝ) ^ n - 3 * (-20) ^ n ≠ 0 :=
    (lowerFourteenFifteenthsHalfDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (3 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (3 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from `1/2` at `L = 14/15` is positive and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_pos_and_lt_one
    (n : ℕ) :
    0 < (foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) ∧
      (foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) < 1 := by
  have hden := lowerFourteenFifteenthsHalfDenominator_pos n
  have hC_le := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
  have hC_ge := neg_twentyOne_pow_le_negTwenty_pow_fourteenFifteenths n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  constructor
  · apply div_pos
    · nlinarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- Even iterates from `1/2` at `L = 14/15` lie strictly above the attracting
fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_even_gt_twoFifths
    (k : ℕ) :
    2 / 5 < (foldLowerArgMap (14 / 15 : ℝ))^[2 * k] (1 / 2) := by
  have hsub :=
    foldLowerArgMap_fourteenFifteenths_iterate_half_sub_twoFifths (2 * k)
  have hC : (0 : ℝ) < (-20 : ℝ) ^ (2 * k) := by
    have hrewrite : (-20 : ℝ) ^ (2 * k) = (400 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerFourteenFifteenthsHalfDenominator_pos (2 * k)
  have hpos : 0 < 41 * (-20 : ℝ) ^ (2 * k) /
      (5 * (85 * 21 ^ (2 * k) - 3 * (-20) ^ (2 * k))) := by
    apply div_pos
    · exact mul_pos (by norm_num) hC
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from `1/2` at `L = 14/15` lie strictly below the attracting
fixed point `2/5`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_odd_lt_twoFifths
    (k : ℕ) :
    (foldLowerArgMap (14 / 15 : ℝ))^[2 * k + 1] (1 / 2) < 2 / 5 := by
  have hsub :=
    foldLowerArgMap_fourteenFifteenths_iterate_half_sub_twoFifths (2 * k + 1)
  have hC : (-20 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-20 : ℝ) ^ (2 * k) = (400 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (400 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerFourteenFifteenthsHalfDenominator_pos (2 * k + 1)
  have hneg : 41 * (-20 : ℝ) ^ (2 * k + 1) /
      (5 * (85 * 21 ^ (2 * k + 1) - 3 * (-20) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the start-`1/2` orbit at
`L = 14/15`: `|x_n - 2/5| ≤ (1/10) * (20/21)^n`. -/
lemma foldLowerArgMap_fourteenFifteenths_iterate_half_abs_sub_twoFifths_le
    (n : ℕ) :
    |(foldLowerArgMap (14 / 15 : ℝ))^[n] (1 / 2) - 2 / 5| ≤
      (1 / 10) * ((20 : ℝ) / 21) ^ n := by
  have hsub := foldLowerArgMap_fourteenFifteenths_iterate_half_sub_twoFifths n
  have hden := lowerFourteenFifteenthsHalfDenominator_pos n
  have hC_le := negTwenty_pow_le_twentyOne_pow_fourteenFifteenths n
  have habs : |(-20 : ℝ) ^ n| = 20 ^ n :=
    abs_negTwenty_pow_fourteenFifteenths n
  have hnumabs : |41 * (-20 : ℝ) ^ n| = 41 * 20 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 41), habs]
  have hdenabs : |5 * (85 * (21 : ℝ) ^ n - 3 * (-20) ^ n)| =
      5 * (85 * 21 ^ n - 3 * (-20) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 82 * (21 : ℝ) ^ n ≤ 85 * 21 ^ n - 3 * (-20) ^ n := by
    linarith
  have hden' : (0 : ℝ) < 5 * (85 * 21 ^ n - 3 * (-20) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((20 : ℝ) / 21) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((20 : ℝ) / 21) ^ n * 21 ^ n = 20 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the start-`1/2` orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_half_one :
    (foldLowerArgMap (14 / 15 : ℝ))^[1] (1 / 2) = 14 / 45 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/2` orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_half_two :
    (foldLowerArgMap (14 / 15 : ℝ))^[2] (1 / 2) = 434 / 885 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/2` orbit at
`L = 14/15`. -/
theorem foldLowerArgMap_fourteenFifteenths_iterate_half_three :
    (foldLowerArgMap (14 / 15 : ℝ))^[3] (1 / 2) = 6314 / 19785 := by
  rw [foldLowerArgMap_fourteenFifteenths_iterate_half]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwelveSeventySeventhsFourteenFifteenths
