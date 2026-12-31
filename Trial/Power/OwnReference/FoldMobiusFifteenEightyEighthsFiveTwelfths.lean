import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at fresh rational parameters

This file records exact closed-form iterates of the two fold argument maps

`foldUpperArgMap L x = L (1 + x) / (1 - x)`,
`foldLowerArgMap L x = L (1 - x) / (1 + x)`

at the fresh rational parameters `L = 15/88` (upper) and `L = 5/12`
(lower), together with fresh starting points.

* The upper map at `L = 15/88` has the rational fixed points `3/8` and
  `5/11`, with `3/8` attracting and multiplier `48/55`.  From zero and from
  `1/5` the exact orbits are computed, with positive denominators, exact
  displacements from both fixed points, range and monotonicity certificates,
  geometric shortfall bounds and exact early values.
* The lower map at `L = 5/12` has the rational fixed points `1/4` and
  `-5/3`, with `1/4` attracting and multiplier `-8/15`.  From zero and from
  `1/3` the exact orbits are computed, with positive denominators, exact
  displacements from both fixed points, confinement, parity oscillation
  around `1/4`, geometric displacement bounds and exact early values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFifteenEightyEighthsFiveTwelfths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 15/88` -/

/-- The two rational fixed points of the upper map at `L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_threeEighths :
    foldUpperArgMap (15 / 88 : ℝ) (3 / 8) = 3 / 8 := by
  norm_num [foldUpperArgMap]

theorem foldUpperArgMap_fifteenEightyEighths_fiveElevenths :
    foldUpperArgMap (15 / 88 : ℝ) (5 / 11) = 5 / 11 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement of the upper map at `L = 15/88` from
the identity, with roots `3/8` and `5/11`. -/
lemma foldUpperArgMap_fifteenEightyEighths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (15 / 88 : ℝ) x - x =
      (x - 3 / 8) * (x - 5 / 11) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The denominator of the `L = 15/88`, zero-start closed form is positive. -/
lemma upperFifteenEightyEighthsDenominator_pos (n : ℕ) :
    0 < 40 * (55 : ℝ) ^ n - 33 * 48 ^ n := by
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h55 : (0 : ℝ) < 55 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `L = 15/88`, iterated from zero, has the
exact power formula `15 (55^n - 48^n)/(40 * 55^n - 33 * 48^n)`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 =
      15 * ((55 : ℝ) ^ n - 48 ^ n) / (40 * 55 ^ n - 33 * 48 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 55 ^ n
      let B : ℝ := 48 ^ n
      let D : ℝ := 40 * A - 33 * B
      let N : ℝ := 15 * (A - B)
      let E : ℝ := 40 * (A * 55) - 33 * (B * 48)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperFifteenEightyEighthsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperFifteenEightyEighthsDenominator_pos (n + 1)).ne'
      have hP : 55 * A - 48 * B ≠ 0 := by
        have hpos : 0 < 55 * A - 48 * B := by linarith
        exact hpos.ne'
      have hM : 25 * A - 18 * B ≠ 0 := by
        have hpos : 0 < 25 * A - 18 * B := by linarith
        exact hpos.ne'
      have hM' : A * 25 - B * 18 ≠ 0 := by
        have hpos : 0 < A * 25 - B * 18 := by linarith
        exact hpos.ne'
      have hplus : 1 + N / D = (55 * A - 48 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (25 * A - 18 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (15 / 88 : ℝ) * (1 + N / D) / (1 - N / D) =
        15 * (A * 55 - B * 48) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 15/88`, zero-start orbit from the
attracting fixed point `3/8`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_sub_threeEighths (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 - 3 / 8 =
      -(21 * (48 : ℝ) ^ n) / (8 * (40 * 55 ^ n - 33 * 48 ^ n)) := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  have hD : 40 * (55 : ℝ) ^ n - 33 * 48 ^ n ≠ 0 :=
    (upperFifteenEightyEighthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (8 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (8 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 15/88`, zero-start orbit from the
repelling fixed point `5/11`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_sub_fiveElevenths (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 - 5 / 11 =
      -(35 * (55 : ℝ) ^ n) / (11 * (40 * 55 ^ n - 33 * 48 ^ n)) := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  have hD : 40 * (55 : ℝ) ^ n - 33 * 48 ^ n ≠ 0 :=
    (upperFifteenEightyEighthsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 15/88` is nonnegative and strictly below
the attracting fixed point `3/8`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_nonneg_and_lt_threeEighths
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 < 3 / 8 := by
  have hden := upperFifteenEightyEighthsDenominator_pos n
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h48 : (0 : ℝ) < 48 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The zero-start orbit of the upper map at `L = 15/88` is strictly
increasing. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 <
      (foldUpperArgMap (15 / 88 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_fifteenEightyEighths_iterate_zero_nonneg_and_lt_threeEighths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fifteenEightyEighths_sub_self
    (x := (foldUpperArgMap (15 / 88 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (15 / 88 : ℝ))^[n] 0 - 3 / 8) *
          ((foldUpperArgMap (15 / 88 : ℝ))^[n] 0 - 5 / 11) /
        (1 - (foldUpperArgMap (15 / 88 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit of the upper map at `L = 15/88` is strictly monotone
as a sequence. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (15 / 88 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_fifteenEightyEighths_iterate_zero_lt_succ n

/-- Geometric decay certificate for the zero-start orbit at `L = 15/88`: the
shortfall from `3/8` is at most `(3/8) * (48/55)^n`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_zero_threeEighths_sub_le (n : ℕ) :
    3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 ≤
      (3 / 8) * ((48 : ℝ) / 55) ^ n := by
  have hsub :=
    foldUpperArgMap_fifteenEightyEighths_iterate_zero_sub_threeEighths n
  have hden := upperFifteenEightyEighthsDenominator_pos n
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 =
      21 * (48 : ℝ) ^ n / (8 * (40 * 55 ^ n - 33 * 48 ^ n)) := by
    rw [show 3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] 0 =
      -((foldUpperArgMap (15 / 88 : ℝ))^[n] 0 - 3 / 8) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 8 * (40 * 55 ^ n - 33 * 48 ^ n))).2
  have hDlower : 7 * (55 : ℝ) ^ n ≤ 40 * 55 ^ n - 33 * 48 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((48 : ℝ) / 55) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((48 : ℝ) / 55) ^ n * 55 ^ n = 48 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_zero_one :
    (foldUpperArgMap (15 / 88 : ℝ))^[1] 0 = 15 / 88 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_zero_two :
    (foldUpperArgMap (15 / 88 : ℝ))^[2] 0 = 1545 / 6424 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_zero_three :
    (foldUpperArgMap (15 / 88 : ℝ))^[3] 0 = 119535 / 429352 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_zero]
  norm_num


/-! ## The fresh starting point `1/5` at the upper parameter `15/88` -/

/-- The denominator of the `L = 15/88`, start-`1/5` closed form is positive. -/
lemma upperFifteenEightyEighthsFifthDenominator_pos (n : ℕ) :
    0 < 16 * (55 : ℝ) ^ n - 11 * 48 ^ n := by
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h55 : (0 : ℝ) < 55 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `L = 15/88`, started at `1/5`, has the
exact power formula `(6 * 55^n - 5 * 48^n)/(16 * 55^n - 11 * 48^n)`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_fifth (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) =
      (6 * (55 : ℝ) ^ n - 5 * 48 ^ n) / (16 * 55 ^ n - 11 * 48 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 55 ^ n
      let B : ℝ := 48 ^ n
      let D : ℝ := 16 * A - 11 * B
      let N : ℝ := 6 * A - 5 * B
      let E : ℝ := 16 * (A * 55) - 11 * (B * 48)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperFifteenEightyEighthsFifthDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperFifteenEightyEighthsFifthDenominator_pos (n + 1)).ne'
      have hP : 22 * A - 16 * B ≠ 0 := by
        have hpos : 0 < 22 * A - 16 * B := by linarith
        exact hpos.ne'
      have hM : 10 * A - 6 * B ≠ 0 := by
        have hpos : 0 < 10 * A - 6 * B := by linarith
        exact hpos.ne'
      have hP' : A * 22 - B * 16 ≠ 0 := by
        have hpos : 0 < A * 22 - B * 16 := by linarith
        exact hpos.ne'
      have hM' : A * 10 - B * 6 ≠ 0 := by
        have hpos : 0 < A * 10 - B * 6 := by linarith
        exact hpos.ne'
      have hplus : 1 + N / D = (22 * A - 16 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (10 * A - 6 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (15 / 88 : ℝ) * (1 + N / D) / (1 - N / D) =
        (6 * (A * 55) - 5 * (B * 48)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 15/88`, start-`1/5` orbit from the
attracting fixed point `3/8`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_sub_threeEighths (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) - 3 / 8 =
      -(7 * (48 : ℝ) ^ n) / (8 * (16 * 55 ^ n - 11 * 48 ^ n)) := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  have hD : 16 * (55 : ℝ) ^ n - 11 * 48 ^ n ≠ 0 :=
    (upperFifteenEightyEighthsFifthDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (8 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (8 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 15/88`, start-`1/5` orbit from the
repelling fixed point `5/11`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_sub_fiveElevenths (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) - 5 / 11 =
      -(14 * (55 : ℝ) ^ n) / (11 * (16 * 55 ^ n - 11 * 48 ^ n)) := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  have hD : 16 * (55 : ℝ) ^ n - 11 * 48 ^ n ≠ 0 :=
    (upperFifteenEightyEighthsFifthDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from `1/5` at `L = 15/88` is positive and strictly below
the attracting fixed point `3/8`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_pos_and_lt_threeEighths
    (n : ℕ) :
    0 < (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) ∧
      (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) < 3 / 8 := by
  have hden := upperFifteenEightyEighthsFifthDenominator_pos n
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h55 : (0 : ℝ) < 55 ^ n := pow_pos (by norm_num) n
  have h48 : (0 : ℝ) < 48 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  constructor
  · apply div_pos
    · nlinarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The start-`1/5` orbit of the upper map at `L = 15/88` is strictly
increasing. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_lt_succ (n : ℕ) :
    (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) <
      (foldUpperArgMap (15 / 88 : ℝ))^[n + 1] (1 / 5) := by
  have hrange :=
    foldUpperArgMap_fifteenEightyEighths_iterate_fifth_pos_and_lt_threeEighths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fifteenEightyEighths_sub_self
    (x := (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5)) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) - 3 / 8) *
          ((foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) - 5 / 11) /
        (1 - (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5))) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The start-`1/5` orbit of the upper map at `L = 15/88` is strictly monotone
as a sequence. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_fifteenEightyEighths_iterate_fifth_lt_succ n

/-- Geometric decay certificate for the start-`1/5` orbit at `L = 15/88`: the
shortfall from `3/8` is at most `(7/40) * (48/55)^n`. -/
lemma foldUpperArgMap_fifteenEightyEighths_iterate_fifth_threeEighths_sub_le (n : ℕ) :
    3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) ≤
      (7 / 40) * ((48 : ℝ) / 55) ^ n := by
  have hsub :=
    foldUpperArgMap_fifteenEightyEighths_iterate_fifth_sub_threeEighths n
  have hden := upperFifteenEightyEighthsFifthDenominator_pos n
  have hpow : (48 : ℝ) ^ n ≤ 55 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) =
      7 * (48 : ℝ) ^ n / (8 * (16 * 55 ^ n - 11 * 48 ^ n)) := by
    rw [show 3 / 8 - (foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) =
      -((foldUpperArgMap (15 / 88 : ℝ))^[n] (1 / 5) - 3 / 8) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 8 * (16 * 55 ^ n - 11 * 48 ^ n))).2
  have hDlower : 5 * (55 : ℝ) ^ n ≤ 16 * 55 ^ n - 11 * 48 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((48 : ℝ) / 55) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((48 : ℝ) / 55) ^ n * 55 ^ n = 48 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the start-`1/5` orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_fifth_one :
    (foldUpperArgMap (15 / 88 : ℝ))^[1] (1 / 5) = 45 / 176 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/5` orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_fifth_two :
    (foldUpperArgMap (15 / 88 : ℝ))^[2] (1 / 5) = 3315 / 11528 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/5` orbit at
`L = 15/88`. -/
theorem foldUpperArgMap_fifteenEightyEighths_iterate_fifth_three :
    (foldUpperArgMap (15 / 88 : ℝ))^[3] (1 / 5) = 222645 / 722744 := by
  rw [foldUpperArgMap_fifteenEightyEighths_iterate_fifth]
  norm_num


/-! ## The lower map at the fresh parameter `L = 5/12` -/

/-- The two rational fixed points of the lower map at `L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_oneQuarter :
    foldLowerArgMap (5 / 12 : ℝ) (1 / 4) = 1 / 4 := by
  norm_num [foldLowerArgMap]

theorem foldLowerArgMap_fiveTwelfths_negFiveThirds :
    foldLowerArgMap (5 / 12 : ℝ) (-5 / 3) = -5 / 3 := by
  norm_num [foldLowerArgMap]

/-- Factorisation of the displacement of the lower map at `L = 5/12` from
the identity, with roots `1/4` and `-5/3`. -/
lemma foldLowerArgMap_fiveTwelfths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (5 / 12 : ℝ) x - x =
      -(x - 1 / 4) * (x + 5 / 3) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- The denominator of the `L = 5/12`, zero-start closed form is positive. -/
lemma lowerFiveTwelfthsZeroDenominator_pos (n : ℕ) :
    0 < 20 * (15 : ℝ) ^ n + 3 * (-8) ^ n := by
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h15 : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  have habs : |(-8 : ℝ) ^ n| = 8 ^ n := by
    rw [abs_pow]
    norm_num
  have hneg := neg_abs_le ((-8 : ℝ) ^ n)
  rw [habs] at hneg
  linarith

/-- The lower fold argument map at `L = 5/12`, iterated from zero, has the
exact power formula `5 (15^n - (-8)^n)/(20 * 15^n + 3 * (-8)^n)`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] 0 =
      5 * ((15 : ℝ) ^ n - (-8) ^ n) / (20 * 15 ^ n + 3 * (-8) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 15 ^ n
      let C : ℝ := (-8) ^ n
      let D : ℝ := 20 * A + 3 * C
      let N : ℝ := 5 * (A - C)
      let E : ℝ := 20 * (A * 15) + 3 * (C * (-8))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (8 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hC_ge : -A ≤ C := by
        have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (8 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := neg_abs_le C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerFiveTwelfthsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerFiveTwelfthsZeroDenominator_pos (n + 1)).ne'
      have hP : 15 * A + 8 * C ≠ 0 := by
        have hpos : 0 < 15 * A + 8 * C := by linarith
        exact hpos.ne'
      have hM : 25 * A - 2 * C ≠ 0 := by
        have hpos : 0 < 25 * A - 2 * C := by linarith
        exact hpos.ne'
      have hP' : A * 15 + C * 8 ≠ 0 := by
        have hpos : 0 < A * 15 + C * 8 := by linarith
        exact hpos.ne'
      have hM' : A * 25 - C * 2 ≠ 0 := by
        have hpos : 0 < A * 25 - C * 2 := by linarith
        exact hpos.ne'
      have hminus : 1 - N / D = (15 * A + 8 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (25 * A - 2 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 12 : ℝ) * (1 - N / D) / (1 + N / D) =
        5 * (A * 15 - C * (-8)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 5/12`, zero-start orbit from the
attracting fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_sub_oneQuarter (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] 0 - 1 / 4 =
      -(23 * (-8 : ℝ) ^ n) / (4 * (20 * 15 ^ n + 3 * (-8) ^ n)) := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  have hD : 20 * (15 : ℝ) ^ n + 3 * (-8) ^ n ≠ 0 :=
    (lowerFiveTwelfthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (4 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (4 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 5/12`, zero-start orbit from the repelling
fixed point `-5/3`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_add_fiveThirds (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] 0 + 5 / 3 =
      115 * (15 : ℝ) ^ n / (3 * (20 * 15 ^ n + 3 * (-8) ^ n)) := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  have hD : 20 * (15 : ℝ) ^ n + 3 * (-8) ^ n ≠ 0 :=
    (lowerFiveTwelfthsZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (3 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (3 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 5/12` is nonnegative and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_nonneg_and_lt_one (n : ℕ) :
    0 ≤ (foldLowerArgMap (5 / 12 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (5 / 12 : ℝ))^[n] 0 < 1 := by
  have hden := lowerFiveTwelfthsZeroDenominator_pos n
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h15 : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  have hC_le : (-8 : ℝ) ^ n ≤ 15 ^ n := by
    have habs : |(-8 : ℝ) ^ n| = 8 ^ n := by
      rw [abs_pow]
      norm_num
    have h := le_abs_self ((-8 : ℝ) ^ n)
    rw [habs] at h
    linarith
  have hC_ge : -(15 : ℝ) ^ n ≤ (-8) ^ n := by
    have habs : |(-8 : ℝ) ^ n| = 8 ^ n := by
      rw [abs_pow]
      norm_num
    have h := neg_abs_le ((-8 : ℝ) ^ n)
    rw [habs] at h
    linarith
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    linarith

/-- Even iterates from zero at `L = 5/12` lie strictly below the attracting
fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_even_lt_oneQuarter (k : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[2 * k] 0 < 1 / 4 := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_zero_sub_oneQuarter (2 * k)
  have hC : (0 : ℝ) < (-8 : ℝ) ^ (2 * k) := by
    have hrewrite : (-8 : ℝ) ^ (2 * k) = (64 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerFiveTwelfthsZeroDenominator_pos (2 * k)
  have hneg : -(23 * (-8 : ℝ) ^ (2 * k)) /
      (4 * (20 * 15 ^ (2 * k) + 3 * (-8) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Odd iterates from zero at `L = 5/12` lie strictly above the attracting
fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_odd_gt_oneQuarter (k : ℕ) :
    1 / 4 < (foldLowerArgMap (5 / 12 : ℝ))^[2 * k + 1] 0 := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_zero_sub_oneQuarter (2 * k + 1)
  have hC : (-8 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-8 : ℝ) ^ (2 * k) = (64 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (64 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerFiveTwelfthsZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(23 * (-8 : ℝ) ^ (2 * k + 1)) /
      (4 * (20 * 15 ^ (2 * k + 1) + 3 * (-8) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · positivity
  linarith

/-- Geometric displacement certificate for the zero-start orbit at
`L = 5/12`: `|x_n - 1/4| ≤ (23/68) * (8/15)^n`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_zero_abs_sub_oneQuarter_le (n : ℕ) :
    |(foldLowerArgMap (5 / 12 : ℝ))^[n] 0 - 1 / 4| ≤
      (23 / 68) * ((8 : ℝ) / 15) ^ n := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_zero_sub_oneQuarter n
  have hden := lowerFiveTwelfthsZeroDenominator_pos n
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have habs : |(-8 : ℝ) ^ n| = 8 ^ n := by
    rw [abs_pow]
    norm_num
  have hnumabs : |-(23 * (-8 : ℝ) ^ n)| = 23 * 8 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 23), habs]
  have hdenabs : |4 * (20 * (15 : ℝ) ^ n + 3 * (-8) ^ n)| =
      4 * (20 * 15 ^ n + 3 * (-8) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 17 * (15 : ℝ) ^ n ≤ 20 * 15 ^ n + 3 * (-8) ^ n := by
    have hC_ge : -(15 : ℝ) ^ n ≤ (-8) ^ n := by
      have hpow8 : (8 : ℝ) ^ n ≤ 15 ^ n := hpow
      have habs8 : |(-8 : ℝ) ^ n| = 8 ^ n := habs
      have h := neg_abs_le ((-8 : ℝ) ^ n)
      rw [habs8] at h
      linarith
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity :
    (0 : ℝ) < 4 * (20 * 15 ^ n + 3 * (-8) ^ n))]
  have hDpos : (0 : ℝ) < 20 * 15 ^ n + 3 * (-8) ^ n := hden
  have hrnonneg : (0 : ℝ) ≤ ((8 : ℝ) / 15) ^ n := (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_left hDlower hrnonneg
  have hprod : ((8 : ℝ) / 15) ^ n * 15 ^ n = 8 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_zero_one :
    (foldLowerArgMap (5 / 12 : ℝ))^[1] 0 = 5 / 12 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_zero_two :
    (foldLowerArgMap (5 / 12 : ℝ))^[2] 0 = 35 / 204 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_zero_three :
    (foldLowerArgMap (5 / 12 : ℝ))^[3] 0 = 845 / 2868 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_zero]
  norm_num


/-! ## The fresh starting point `1/3` at the lower parameter `5/12` -/

private lemma abs_negEight_pow (n : ℕ) : |(-8 : ℝ) ^ n| = 8 ^ n := by
  rw [abs_pow]
  norm_num

private lemma negEight_pow_le_fifteen_pow (n : ℕ) : (-8 : ℝ) ^ n ≤ 15 ^ n := by
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-8 : ℝ) ^ n)
  rw [abs_negEight_pow n] at h
  linarith

private lemma neg_fifteen_pow_le_negEight_pow (n : ℕ) : -(15 : ℝ) ^ n ≤ (-8) ^ n := by
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-8 : ℝ) ^ n)
  rw [abs_negEight_pow n] at h
  linarith

/-- The denominator of the `L = 5/12`, start-`1/3` closed form is positive. -/
lemma lowerFiveTwelfthsThirdDenominator_pos (n : ℕ) :
    0 < 72 * (15 : ℝ) ^ n - 3 * (-8) ^ n := by
  have hle := negEight_pow_le_fifteen_pow n
  have h15 : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `L = 5/12`, started at `1/3`, has the
exact power formula `(18 * 15^n + 5 * (-8)^n)/(72 * 15^n - 3 * (-8)^n)`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_third (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) =
      (18 * (15 : ℝ) ^ n + 5 * (-8) ^ n) /
        (72 * 15 ^ n - 3 * (-8) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 15 ^ n
      let C : ℝ := (-8) ^ n
      let D : ℝ := 72 * A - 3 * C
      let N : ℝ := 18 * A + 5 * C
      let E : ℝ := 72 * (A * 15) - 3 * (C * (-8))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negEight_pow_le_fifteen_pow n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_fifteen_pow_le_negEight_pow n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerFiveTwelfthsThirdDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerFiveTwelfthsThirdDenominator_pos (n + 1)).ne'
      have hM : 54 * A - 8 * C ≠ 0 := by
        have hpos : 0 < 54 * A - 8 * C := by linarith
        exact hpos.ne'
      have hP : 90 * A + 2 * C ≠ 0 := by
        have hpos : 0 < 90 * A + 2 * C := by linarith
        exact hpos.ne'
      have hM' : A * 54 - C * 8 ≠ 0 := by
        have hpos : 0 < A * 54 - C * 8 := by linarith
        exact hpos.ne'
      have hP' : A * 90 + C * 2 ≠ 0 := by
        have hpos : 0 < A * 90 + C * 2 := by linarith
        exact hpos.ne'
      have hminus : 1 - N / D = (54 * A - 8 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (90 * A + 2 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 12 : ℝ) * (1 - N / D) / (1 + N / D) =
        (18 * (A * 15) + 5 * (C * (-8))) / E
      rw [hminus, hplus]
      field_simp [hD, hM, hP, hM', hP', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 5/12`, start-`1/3` orbit from the
attracting fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_sub_oneQuarter (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) - 1 / 4 =
      23 * (-8 : ℝ) ^ n / (4 * (72 * 15 ^ n - 3 * (-8) ^ n)) := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  have hD : 72 * (15 : ℝ) ^ n - 3 * (-8) ^ n ≠ 0 :=
    (lowerFiveTwelfthsThirdDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (4 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (4 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 5/12`, start-`1/3` orbit from the repelling
fixed point `-5/3`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_add_fiveThirds (n : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) + 5 / 3 =
      138 * (15 : ℝ) ^ n / (72 * 15 ^ n - 3 * (-8) ^ n) := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  have hD : 72 * (15 : ℝ) ^ n - 3 * (-8) ^ n ≠ 0 :=
    (lowerFiveTwelfthsThirdDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (3 : ℝ) ≠ 0)]
  field_simp [hD]
  ring

/-- Every iterate from `1/3` at `L = 5/12` is positive and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_pos_and_lt_one (n : ℕ) :
    0 < (foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) ∧
      (foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) < 1 := by
  have hden := lowerFiveTwelfthsThirdDenominator_pos n
  have hC_le := negEight_pow_le_fifteen_pow n
  have hC_ge := neg_fifteen_pow_le_negEight_pow n
  have h15 : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  constructor
  · apply div_pos
    · linarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    linarith

/-- Even iterates from `1/3` at `L = 5/12` lie strictly above the attracting
fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_even_gt_oneQuarter (k : ℕ) :
    1 / 4 < (foldLowerArgMap (5 / 12 : ℝ))^[2 * k] (1 / 3) := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_third_sub_oneQuarter (2 * k)
  have hC : (0 : ℝ) < (-8 : ℝ) ^ (2 * k) := by
    have hrewrite : (-8 : ℝ) ^ (2 * k) = (64 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerFiveTwelfthsThirdDenominator_pos (2 * k)
  have hpos : 0 < 23 * (-8 : ℝ) ^ (2 * k) /
      (4 * (72 * 15 ^ (2 * k) - 3 * (-8) ^ (2 * k))) := by
    apply div_pos
    · nlinarith
    · positivity
  linarith

/-- Odd iterates from `1/3` at `L = 5/12` lie strictly below the attracting
fixed point `1/4`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_odd_lt_oneQuarter (k : ℕ) :
    (foldLowerArgMap (5 / 12 : ℝ))^[2 * k + 1] (1 / 3) < 1 / 4 := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_third_sub_oneQuarter (2 * k + 1)
  have hC : (-8 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-8 : ℝ) ^ (2 * k) = (64 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (64 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerFiveTwelfthsThirdDenominator_pos (2 * k + 1)
  have hneg : 23 * (-8 : ℝ) ^ (2 * k + 1) /
      (4 * (72 * 15 ^ (2 * k + 1) - 3 * (-8) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Geometric displacement certificate for the start-`1/3` orbit at
`L = 5/12`: `|x_n - 1/4| ≤ (1/12) * (8/15)^n`. -/
lemma foldLowerArgMap_fiveTwelfths_iterate_third_abs_sub_oneQuarter_le (n : ℕ) :
    |(foldLowerArgMap (5 / 12 : ℝ))^[n] (1 / 3) - 1 / 4| ≤
      (1 / 12) * ((8 : ℝ) / 15) ^ n := by
  have hsub := foldLowerArgMap_fiveTwelfths_iterate_third_sub_oneQuarter n
  have hden := lowerFiveTwelfthsThirdDenominator_pos n
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have habs : |(-8 : ℝ) ^ n| = 8 ^ n := abs_negEight_pow n
  have hnumabs : |23 * (-8 : ℝ) ^ n| = 23 * 8 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 23), habs]
  have hdenabs : |4 * (72 * (15 : ℝ) ^ n - 3 * (-8) ^ n)| =
      4 * (72 * 15 ^ n - 3 * (-8) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 69 * (15 : ℝ) ^ n ≤ 72 * 15 ^ n - 3 * (-8) ^ n := by
    have hle := negEight_pow_le_fifteen_pow n
    linarith
  rw [div_le_iff₀ (by positivity :
    (0 : ℝ) < 4 * (72 * 15 ^ n - 3 * (-8) ^ n))]
  have hrnonneg : (0 : ℝ) ≤ ((8 : ℝ) / 15) ^ n := (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_left hDlower hrnonneg
  have hprod : ((8 : ℝ) / 15) ^ n * 15 ^ n = 8 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate for the start-`1/3` orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_third_one :
    (foldLowerArgMap (5 / 12 : ℝ))^[1] (1 / 3) = 5 / 24 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/3` orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_third_two :
    (foldLowerArgMap (5 / 12 : ℝ))^[2] (1 / 3) = 95 / 348 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/3` orbit at
`L = 5/12`. -/
theorem foldLowerArgMap_fiveTwelfths_iterate_third_three :
    (foldLowerArgMap (5 / 12 : ℝ))^[3] (1 / 3) = 1265 / 5316 := by
  rw [foldLowerArgMap_fiveTwelfths_iterate_third]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFifteenEightyEighthsFiveTwelfths
