import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at fresh rational parameters

The merged `FoldMobiusExactIterates` file treats the upper argument map at
`L = 1/6` and the lower argument map at `L = 2/3`, both started at zero.
This file extends that circle of ideas with new exact closed forms:

* the upper map at `L = 3/20` started at zero, whose eigenvalue pair is
  `(3/4, 2/5)` and whose integer-power form has powers `15^n` and `8^n`;
* the lower map at `L = 7/30` started at zero, whose eigenvalue pair is
  `(7/6, -2/5)` and whose integer-power form has powers `35^n` and `(-12)^n`;
* the fresh starting point `1/2` at the new upper parameter `3/20`;
* the fresh starting point `1/4` at the merged upper parameter `1/6`;
* the fresh starting point `1/2` at the new lower parameter `7/30`.

Each closed form comes with a positive-denominator certificate, exact
rational early-iterate values, and exact displacement formulas from the
attracting fixed point which yield range and oscillation certificates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalIterates

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 3/20` -/

/-- The denominator of the `L = 3/20` closed form is strictly positive. -/
lemma upperThreeTwentiethsDenominator_pos (n : ℕ) :
    0 < 12 * (15 : ℝ) ^ n - 5 * 8 ^ n := by
  have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hfifteen : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at the fresh parameter `3/20`, iterated from
zero, has an exact power formula. -/
theorem foldUpperArgMap_threeTwentieths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] 0 =
      3 * ((15 : ℝ) ^ n - 8 ^ n) / (12 * 15 ^ n - 5 * 8 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 15 ^ n
      let B : ℝ := 8 ^ n
      let D : ℝ := 12 * A - 5 * B
      let E : ℝ := 12 * (A * 15) - 5 * (B * 8)
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperThreeTwentiethsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperThreeTwentiethsDenominator_pos (n + 1)).ne'
      have hN : 9 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 9 * A - 2 * B := by linarith
        exact hpos.ne'
      have hM : 15 * A - 8 * B ≠ 0 := by
        have hpos : 0 < 15 * A - 8 * B := by linarith
        exact hpos.ne'
      have hN' : A * 9 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 9 - B * 2 := by linarith
        exact hpos.ne'
      have hM' : A * 15 - B * 8 ≠ 0 := by
        have hpos : 0 < A * 15 - B * 8 := by linarith
        exact hpos.ne'
      have hplus : 1 + 3 * (A - B) / D = (15 * A - 8 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 3 * (A - B) / D = (9 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (3 / 20 : ℝ) * (1 + 3 * (A - B) / D) /
          (1 - 3 * (A - B) / D) =
        3 * (A * 15 - B * 8) / E
      rw [hplus, hminus]
      field_simp [hD, hN, hM, hN', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 3/20`, zero-start orbit from its limit
`1/4`: every iterate is below `1/4` by the stated positive amount. -/
lemma foldUpperArgMap_threeTwentieths_iterate_zero_sub_quarter (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] 0 - 1 / 4 =
      -(7 * (8 : ℝ) ^ n) /
        (4 * (12 * 15 ^ n - 5 * 8 ^ n)) := by
  rw [foldUpperArgMap_threeTwentieths_iterate_zero]
  have hD' : (15 : ℝ) ^ n * 12 - 8 ^ n * 5 ≠ 0 := by
    have h := upperThreeTwentiethsDenominator_pos n
    linarith
  field_simp [hD']
  ring

/-- Every iterate from zero at `L = 3/20` is nonnegative. -/
lemma foldUpperArgMap_threeTwentieths_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldUpperArgMap (3 / 20 : ℝ))^[n] 0 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_zero]
  apply div_nonneg
  · have hpow : (8 : ℝ) ^ n ≤ 15 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith
  · exact (upperThreeTwentiethsDenominator_pos n).le

/-- Every iterate from zero at `L = 3/20` lies strictly below the attracting
fixed point `1/4`, so in particular it never reaches the pole at `1`. -/
lemma foldUpperArgMap_threeTwentieths_iterate_zero_lt_quarter (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] 0 < 1 / 4 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_zero]
  apply (div_lt_iff₀ (upperThreeTwentiethsDenominator_pos n)).2
  have hB : (0 : ℝ) < 8 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- First exact rational iterate certificate at `L = 3/20`. -/
theorem foldUpperArgMap_threeTwentieths_iterate_one :
    (foldUpperArgMap (3 / 20 : ℝ))^[1] 0 = 3 / 20 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate at `L = 3/20`. -/
theorem foldUpperArgMap_threeTwentieths_iterate_two :
    (foldUpperArgMap (3 / 20 : ℝ))^[2] 0 = 69 / 340 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_zero]
  norm_num

/-! ## The lower map at the fresh parameter `L = 7/30` -/

/-- The denominator of the `L = 7/30` closed form is strictly positive. -/
lemma lowerSevenThirtiethsDenominator_pos (n : ℕ) :
    0 < 42 * (35 : ℝ) ^ n + 5 * (-12) ^ n := by
  have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h35 : (0 : ℝ) < 35 ^ n := pow_pos (by norm_num) n
  have habs : |(-12 : ℝ) ^ n| = 12 ^ n := by
    rw [abs_pow]
    norm_num
  have hneg := neg_abs_le ((-12 : ℝ) ^ n)
  rw [habs] at hneg
  linarith

/-- The lower fold argument map at the fresh parameter `7/30`, iterated from
zero, has an exact power formula with alternating correction `(-12)^n`. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (7 / 30 : ℝ))^[n] 0 =
      7 * ((35 : ℝ) ^ n - (-12) ^ n) /
        (42 * 35 ^ n + 5 * (-12) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 35 ^ n
      let C : ℝ := (-12) ^ n
      let D : ℝ := 42 * A + 5 * C
      let E : ℝ := 42 * (A * 35) + 5 * (C * (-12))
      have hA : 0 < A := by simp [A, pow_pos]
      have hCA : C ≤ A := by
        have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (12 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerSevenThirtiethsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerSevenThirtiethsDenominator_pos (n + 1)).ne'
      have hN : 49 * A - 2 * C ≠ 0 := by
        have hpos : 0 < 49 * A - 2 * C := by linarith
        exact hpos.ne'
      have hM : 35 * A + 12 * C ≠ 0 := by
        have hCge : -A ≤ C := by
          have habs : |C| = (12 : ℝ) ^ n := by simp [C, abs_pow]
          have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have h := neg_abs_le C
          rw [habs] at h
          dsimp [A]
          linarith
        have hpos : 0 < 35 * A + 12 * C := by linarith
        exact hpos.ne'
      have hN' : A * 49 - C * 2 ≠ 0 := by
        have hpos : 0 < A * 49 - C * 2 := by linarith
        exact hpos.ne'
      have hM' : A * 35 + C * 12 ≠ 0 := by
        have hCge : -A ≤ C := by
          have habs : |C| = (12 : ℝ) ^ n := by simp [C, abs_pow]
          have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have h := neg_abs_le C
          rw [habs] at h
          dsimp [A]
          linarith
        have hpos : 0 < A * 35 + C * 12 := by linarith
        exact hpos.ne'
      have hplus : 1 + 7 * (A - C) / D = (49 * A - 2 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 7 * (A - C) / D = (35 * A + 12 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (7 / 30 : ℝ) * (1 - 7 * (A - C) / D) /
          (1 + 7 * (A - C) / D) =
        7 * (A * 35 - C * (-12)) / E
      rw [hminus, hplus]
      field_simp [hD, hN, hM, hN', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 7/30`, zero-start orbit from the attracting
fixed point `1/6`; the sign is controlled by the parity of `n`. -/
lemma foldLowerArgMap_sevenThirtieths_iterate_zero_sub_oneSixth (n : ℕ) :
    (foldLowerArgMap (7 / 30 : ℝ))^[n] 0 - 1 / 6 =
      -(47 * (-12 : ℝ) ^ n) /
        (6 * (42 * 35 ^ n + 5 * (-12) ^ n)) := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_zero]
  have hD' : (35 : ℝ) ^ n * 42 + (-12) ^ n * 5 ≠ 0 := by
    have h := lowerSevenThirtiethsDenominator_pos n
    linarith
  field_simp [hD']
  ring

/-- Even iterates at `L = 7/30` lie strictly below the fixed point `1/6`. -/
lemma foldLowerArgMap_sevenThirtieths_iterate_zero_even_lt_oneSixth
    (k : ℕ) :
    (foldLowerArgMap (7 / 30 : ℝ))^[2 * k] 0 < 1 / 6 := by
  have hsub := foldLowerArgMap_sevenThirtieths_iterate_zero_sub_oneSixth (2 * k)
  have hC : (0 : ℝ) < (-12 : ℝ) ^ (2 * k) := by
    have hrewrite : (-12 : ℝ) ^ (2 * k) = (144 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := lowerSevenThirtiethsDenominator_pos (2 * k)
  have hneg : -(47 * (-12 : ℝ) ^ (2 * k)) /
      (6 * (42 * 35 ^ (2 * k) + 5 * (-12) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Odd iterates at `L = 7/30` lie strictly above the fixed point `1/6`. -/
lemma foldLowerArgMap_sevenThirtieths_iterate_zero_odd_gt_oneSixth
    (k : ℕ) :
    1 / 6 < (foldLowerArgMap (7 / 30 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_sevenThirtieths_iterate_zero_sub_oneSixth (2 * k + 1)
  have hC : (-12 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-12 : ℝ) ^ (2 * k) = (144 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (144 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := lowerSevenThirtiethsDenominator_pos (2 * k + 1)
  have hpos : 0 < -(47 * (-12 : ℝ) ^ (2 * k + 1)) /
      (6 * (42 * 35 ^ (2 * k + 1) + 5 * (-12) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · positivity
  linarith

/-- First exact rational iterate certificate at `L = 7/30`. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_one :
    (foldLowerArgMap (7 / 30 : ℝ))^[1] 0 = 7 / 30 := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate at `L = 7/30`. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_two :
    (foldLowerArgMap (7 / 30 : ℝ))^[2] 0 = 161 / 1110 := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_zero]
  norm_num

/-! ## Fresh starting point `1/2` at the upper parameter `3/20` -/

/-- The denominator of the `L = 3/20`, start-`1/2` closed form is positive. -/
lemma upperThreeTwentiethsHalfDenominator_pos (n : ℕ) :
    0 < 4 * (15 : ℝ) ^ n + 10 * 8 ^ n := by
  positivity

/-- The upper fold argument map at `3/20`, started at `1/2`, has an exact
power formula. -/
theorem foldUpperArgMap_threeTwentieths_iterate_half (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] (1 / 2) =
      ((15 : ℝ) ^ n + 6 * 8 ^ n) / (4 * 15 ^ n + 10 * 8 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 15 ^ n
      let B : ℝ := 8 ^ n
      let D : ℝ := 4 * A + 10 * B
      let E : ℝ := 4 * (A * 15) + 10 * (B * 8)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        have hpos : 0 < D := by dsimp [D]; positivity
        exact hpos.ne'
      have hE : E ≠ 0 := by
        have hpos : 0 < E := by dsimp [E]; positivity
        exact hpos.ne'
      have hN : 3 * A + 4 * B ≠ 0 := by
        have hpos : 0 < 3 * A + 4 * B := by linarith
        exact hpos.ne'
      have hM : 5 * A + 16 * B ≠ 0 := by
        have hpos : 0 < 5 * A + 16 * B := by linarith
        exact hpos.ne'
      have hplus : 1 + (A + 6 * B) / D = (5 * A + 16 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (A + 6 * B) / D = (3 * A + 4 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (3 / 20 : ℝ) * (1 + (A + 6 * B) / D) /
          (1 - (A + 6 * B) / D) =
        (A * 15 + 6 * (B * 8)) / E
      rw [hplus, hminus]
      field_simp [hD, hN, hM, hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/2` orbit at `L = 3/20` from `1/4`:
it approaches `1/4` from above. -/
lemma foldUpperArgMap_threeTwentieths_iterate_half_sub_quarter (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] (1 / 2) - 1 / 4 =
      (7 * (8 : ℝ) ^ n) /
        (2 * (4 * 15 ^ n + 10 * 8 ^ n)) := by
  rw [foldUpperArgMap_threeTwentieths_iterate_half]
  have hD := (upperThreeTwentiethsHalfDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Every iterate from `1/2` at `L = 3/20` stays strictly above `1/4`. -/
lemma foldUpperArgMap_threeTwentieths_iterate_half_gt_quarter (n : ℕ) :
    1 / 4 < (foldUpperArgMap (3 / 20 : ℝ))^[n] (1 / 2) := by
  have hsub := foldUpperArgMap_threeTwentieths_iterate_half_sub_quarter n
  have hB : (0 : ℝ) < 8 ^ n := pow_pos (by norm_num) n
  have hD := upperThreeTwentiethsHalfDenominator_pos n
  have hpos : 0 < (7 * (8 : ℝ) ^ n) /
      (2 * (4 * 15 ^ n + 10 * 8 ^ n)) := by positivity
  linarith

/-- Every iterate from `1/2` at `L = 3/20` stays below `1`, hence escapes the
pole at `1`. -/
lemma foldUpperArgMap_threeTwentieths_iterate_half_lt_one (n : ℕ) :
    (foldUpperArgMap (3 / 20 : ℝ))^[n] (1 / 2) < 1 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_half]
  apply (div_lt_iff₀ (upperThreeTwentiethsHalfDenominator_pos n)).2
  have hA : (0 : ℝ) < 15 ^ n := pow_pos (by norm_num) n
  have hB : (0 : ℝ) < 8 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- First exact rational iterate certificate from `1/2` at `L = 3/20`. -/
theorem foldUpperArgMap_threeTwentieths_iterate_half_one :
    (foldUpperArgMap (3 / 20 : ℝ))^[1] (1 / 2) = 9 / 20 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate from `1/2` at `L = 3/20`. -/
theorem foldUpperArgMap_threeTwentieths_iterate_half_two :
    (foldUpperArgMap (3 / 20 : ℝ))^[2] (1 / 2) = 87 / 220 := by
  rw [foldUpperArgMap_threeTwentieths_iterate_half]
  norm_num

/-! ## Fresh starting point `1/4` at the merged upper parameter `1/6` -/

/-- The denominator of the `L = 1/6`, start-`1/4` closed form is positive. -/
lemma upperOneSixthQuarterDenominator_pos (n : ℕ) :
    0 < 6 * (4 : ℝ) ^ n - 2 * 3 ^ n := by
  have hpow : (3 : ℝ) ^ n ≤ 4 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hfour : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper map at `1/6`, started at the fresh rational point `1/4`, has an
exact power formula. -/
theorem foldUpperArgMap_oneSixth_iterate_quarter (n : ℕ) :
    (foldUpperArgMap (1 / 6 : ℝ))^[n] (1 / 4) =
      (2 * (4 : ℝ) ^ n - 3 ^ n) / (6 * 4 ^ n - 2 * 3 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 4 ^ n
      let B : ℝ := 3 ^ n
      let D : ℝ := 6 * A - 2 * B
      let E : ℝ := 6 * (A * 4) - 2 * (B * 3)
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperOneSixthQuarterDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperOneSixthQuarterDenominator_pos (n + 1)).ne'
      have hN : 4 * A - B ≠ 0 := by
        have hpos : 0 < 4 * A - B := by linarith
        exact hpos.ne'
      have hM : 8 * A - 3 * B ≠ 0 := by
        have hpos : 0 < 8 * A - 3 * B := by linarith
        exact hpos.ne'
      have hN' : A * 4 - B ≠ 0 := by
        have hpos : 0 < A * 4 - B := by linarith
        exact hpos.ne'
      have hM' : A * 8 - B * 3 ≠ 0 := by
        have hpos : 0 < A * 8 - B * 3 := by linarith
        exact hpos.ne'
      have hplus : 1 + (2 * A - B) / D = (8 * A - 3 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (2 * A - B) / D = (4 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (1 / 6 : ℝ) * (1 + (2 * A - B) / D) /
          (1 - (2 * A - B) / D) =
        (2 * (A * 4) - B * 3) / E
      rw [hplus, hminus]
      field_simp [hD, hN, hM, hN', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/4` orbit at `L = 1/6` from its limit
`1/3`; the orbit increases to `1/3` from below. -/
lemma foldUpperArgMap_oneSixth_iterate_quarter_sub_third (n : ℕ) :
    (foldUpperArgMap (1 / 6 : ℝ))^[n] (1 / 4) - 1 / 3 =
      -(3 : ℝ) ^ n / (3 * (6 * 4 ^ n - 2 * 3 ^ n)) := by
  rw [foldUpperArgMap_oneSixth_iterate_quarter]
  have hD : 6 * (4 : ℝ) ^ n - 2 * 3 ^ n ≠ 0 :=
    (upperOneSixthQuarterDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (3 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num))
    (mul_ne_zero (by norm_num) hD)]
  ring

/-- Every iterate from `1/4` at `L = 1/6` is positive and strictly below
`1/3`. -/
lemma foldUpperArgMap_oneSixth_iterate_quarter_pos_and_lt_third (n : ℕ) :
    0 < (foldUpperArgMap (1 / 6 : ℝ))^[n] (1 / 4) ∧
      (foldUpperArgMap (1 / 6 : ℝ))^[n] (1 / 4) < 1 / 3 := by
  have hden := upperOneSixthQuarterDenominator_pos n
  have h3 : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_oneSixth_iterate_quarter]
  constructor
  · apply div_pos
    · have hpow : (3 : ℝ) ^ n ≤ 4 ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      nlinarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- First exact rational iterate certificate from `1/4` at `L = 1/6`. -/
theorem foldUpperArgMap_oneSixth_iterate_quarter_one :
    (foldUpperArgMap (1 / 6 : ℝ))^[1] (1 / 4) = 5 / 18 := by
  rw [foldUpperArgMap_oneSixth_iterate_quarter]
  norm_num

/-- Second exact rational iterate certificate from `1/4` at `L = 1/6`. -/
theorem foldUpperArgMap_oneSixth_iterate_quarter_two :
    (foldUpperArgMap (1 / 6 : ℝ))^[2] (1 / 4) = 23 / 78 := by
  rw [foldUpperArgMap_oneSixth_iterate_quarter]
  norm_num

/-! ## Fresh starting point `1/2` at the lower parameter `7/30` -/

/-- The denominator of the `L = 7/30`, start-`1/2` closed form is positive. -/
lemma lowerSevenThirtiethsHalfDenominator_pos (n : ℕ) :
    0 < 114 * (35 : ℝ) ^ n - 20 * (-12) ^ n := by
  have hCA : (-12 : ℝ) ^ n ≤ (35 : ℝ) ^ n := by
    have habs : |(-12 : ℝ) ^ n| = (12 : ℝ) ^ n := by
      rw [abs_pow]
      norm_num
    have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h := le_abs_self ((-12 : ℝ) ^ n)
    rw [habs] at h
    exact h.trans hpow
  have h35 : (0 : ℝ) < 35 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower map at `7/30`, started at the fresh rational point `1/2`, has an
exact power formula. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_half (n : ℕ) :
    (foldLowerArgMap (7 / 30 : ℝ))^[n] (1 / 2) =
      (19 * (35 : ℝ) ^ n + 28 * (-12) ^ n) /
        (114 * 35 ^ n - 20 * (-12) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 35 ^ n
      let C : ℝ := (-12) ^ n
      let D : ℝ := 114 * A - 20 * C
      let E : ℝ := 114 * (A * 35) - 20 * (C * (-12))
      have hA : 0 < A := by simp [A, pow_pos]
      have hCA : C ≤ A := by
        have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (12 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hCge : -A ≤ C := by
        have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (12 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := neg_abs_le C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerSevenThirtiethsHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerSevenThirtiethsHalfDenominator_pos (n + 1)).ne'
      have hN : 133 * A + 8 * C ≠ 0 := by
        have hpos : 0 < 133 * A + 8 * C := by linarith
        exact hpos.ne'
      have hM : 95 * A - 48 * C ≠ 0 := by
        have hpos : 0 < 95 * A - 48 * C := by linarith
        exact hpos.ne'
      have hN' : A * 133 + C * 8 ≠ 0 := by
        have hpos : 0 < A * 133 + C * 8 := by linarith
        exact hpos.ne'
      have hM' : A * 95 - C * 48 ≠ 0 := by
        have hpos : 0 < A * 95 - C * 48 := by linarith
        exact hpos.ne'
      have hplus : 1 + (19 * A + 28 * C) / D = (133 * A + 8 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (19 * A + 28 * C) / D = (95 * A - 48 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (7 / 30 : ℝ) * (1 - (19 * A + 28 * C) / D) /
          (1 + (19 * A + 28 * C) / D) =
        (19 * (A * 35) + 28 * (C * (-12))) / E
      rw [hminus, hplus]
      field_simp [hD, hN, hM, hN', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/2` orbit at `L = 7/30` from the
attracting fixed point `1/6`. -/
lemma foldLowerArgMap_sevenThirtieths_iterate_half_sub_oneSixth (n : ℕ) :
    (foldLowerArgMap (7 / 30 : ℝ))^[n] (1 / 2) - 1 / 6 =
      94 * (-12 : ℝ) ^ n /
        (3 * (114 * 35 ^ n - 20 * (-12) ^ n)) := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_half]
  have hD' : (35 : ℝ) ^ n * 114 - (-12) ^ n * 20 ≠ 0 := by
    have h := lowerSevenThirtiethsHalfDenominator_pos n
    linarith
  field_simp [hD']
  ring

/-- First exact rational iterate certificate from `1/2` at `L = 7/30`. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_half_one :
    (foldLowerArgMap (7 / 30 : ℝ))^[1] (1 / 2) = 7 / 90 := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate from `1/2` at `L = 7/30`. -/
theorem foldLowerArgMap_sevenThirtieths_iterate_half_two :
    (foldLowerArgMap (7 / 30 : ℝ))^[2] (1 / 2) = 581 / 2910 := by
  rw [foldLowerArgMap_sevenThirtieths_iterate_half]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalIterates
