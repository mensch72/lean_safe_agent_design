import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the fold argument maps at `L = 5/42` and `L = 6/55`

This file records fresh rational slices of the fold argument maps of
`FoldThresholdMobiusAlgebra`.

* The upper map at `L = 5/42` has the rational fixed points `1/6` and `5/7`,
  with fixed-point discriminant the rational square `(23/42)^2`.  The
  attracting fixed point is `1/6`, with multiplier `12/35`.  We compute the
  exact orbits from zero and from the fresh starting point `2/3`.
* The lower map at `L = 6/55` has the rational fixed points `1/11` and `-6/5`,
  with fixed-point discriminant the rational square `(71/55)^2`.  The
  attracting fixed point is `1/11`, with multiplier `-11/60`.  We compute the
  exact orbits from zero and from the fresh starting point `1/2`.

Each orbit gets a positive-denominator certificate, exact displacements from
both fixed points, range and monotonicity/parity-oscillation certificates,
geometric displacement bounds and exact rational early values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFiveFortySecondsSixFiftyFifths

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 5/42` -/

/-- The fixed-point discriminant at `L = 5/42` is the rational square
`(23/42)^2`. -/
lemma foldUpperArgMap_fiveFortySeconds_discriminant_sq :
    (5 / 42 : ℝ) ^ 2 - 6 * (5 / 42) + 1 = (23 / 42 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `5/42` fixes `1/6`. -/
theorem foldUpperArgMap_fiveFortySeconds_oneSixth :
    foldUpperArgMap (5 / 42 : ℝ) (1 / 6) = 1 / 6 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `5/42` fixes `5/7`. -/
theorem foldUpperArgMap_fiveFortySeconds_fiveSevenths :
    foldUpperArgMap (5 / 42 : ℝ) (5 / 7) = 5 / 7 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `1/6` and
`5/7`. -/
lemma foldUpperArgMap_fiveFortySeconds_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 42 : ℝ) x - x =
      (x - 1 / 6) * (x - 5 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `5/42` from the attracting fixed
point `1/6`, showing the multiplier `12/35` through the pole factor. -/
lemma foldUpperArgMap_fiveFortySeconds_sub_oneSixth {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 42 : ℝ) x - 1 / 6 =
      (2 / 7) * (x - 1 / 6) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- Exact displacement of the upper map at `5/42` from the repelling fixed
point `5/7`, showing the multiplier `35/12` through the pole factor. -/
lemma foldUpperArgMap_fiveFortySeconds_sub_fiveSevenths {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (5 / 42 : ℝ) x - 5 / 7 =
      (5 / 6) * (x - 5 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ### The zero-start orbit of the upper map at `L = 5/42` -/

/-- The denominator of the zero-start closed form is positive. -/
lemma fiveFortySecondsUpperZeroDenominator_pos (n : ℕ) :
    0 < 30 * (35 : ℝ) ^ n - 7 * 12 ^ n := by
  have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h35 : (0 : ℝ) < 35 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/42`, iterated from zero, has the exact
power formula `5 (35^n - 12^n) / (30 * 35^n - 7 * 12^n)`. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_zero (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 =
      5 * ((35 : ℝ) ^ n - 12 ^ n) / (30 * 35 ^ n - 7 * 12 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 35 ^ n
      let B : ℝ := 12 ^ n
      let D : ℝ := 30 * A - 7 * B
      let N : ℝ := 5 * (A - B)
      let E : ℝ := 30 * (A * 35) - 7 * (B * 12)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fiveFortySecondsUpperZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveFortySecondsUpperZeroDenominator_pos (n + 1)).ne'
      have hP : 35 * A - 12 * B ≠ 0 := by
        have hpos : 0 < 35 * A - 12 * B := by nlinarith
        exact hpos.ne'
      have hM : 25 * A - 2 * B ≠ 0 := by
        have hpos : 0 < 25 * A - 2 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 35 - B * 12 ≠ 0 := by
        have hpos : 0 < A * 35 - B * 12 := by nlinarith
        exact hpos.ne'
      have hM' : A * 25 - B * 2 ≠ 0 := by
        have hpos : 0 < A * 25 - B * 2 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (35 * A - 12 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (25 * A - 2 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 42 : ℝ) * (1 + N / D) / (1 - N / D) =
        5 * (A * 35 - B * 12) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the zero-start orbit from the attracting fixed
point `1/6`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_sub_oneSixth (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 - 1 / 6 =
      -(23 * (12 : ℝ) ^ n) / (6 * (30 * 35 ^ n - 7 * 12 ^ n)) := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  have hD : 30 * (35 : ℝ) ^ n - 7 * 12 ^ n ≠ 0 :=
    (fiveFortySecondsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (6 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (6 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed
point `5/7`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_sub_fiveSevenths (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 - 5 / 7 =
      -(115 * (35 : ℝ) ^ n) / (7 * (30 * 35 ^ n - 7 * 12 ^ n)) := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  have hD : 30 * (35 : ℝ) ^ n - 7 * 12 ^ n ≠ 0 :=
    (fiveFortySecondsUpperZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every zero-start iterate is nonnegative and strictly below the attracting
fixed point `1/6`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_nonneg_and_lt_oneSixth
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 < 1 / 6 := by
  have hden := fiveFortySecondsUpperZeroDenominator_pos n
  have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The zero-start orbit at `L = 5/42` is strictly increasing. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 <
      (foldUpperArgMap (5 / 42 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_fiveFortySeconds_iterate_zero_nonneg_and_lt_oneSixth n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveFortySeconds_sub_self
    (x := (foldUpperArgMap (5 / 42 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (5 / 42 : ℝ))^[n] 0 - 1 / 6) *
          ((foldUpperArgMap (5 / 42 : ℝ))^[n] 0 - 5 / 7) /
        (1 - (foldUpperArgMap (5 / 42 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2])
        (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit at `L = 5/42` is strictly monotone as a sequence. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (5 / 42 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_fiveFortySeconds_iterate_zero_lt_succ n

/-- Geometric decay of the zero-start shortfall from `1/6`, with rate
`12/35`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_zero_oneSixth_sub_le (n : ℕ) :
    1 / 6 - (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 ≤
      (1 / 6) * ((12 : ℝ) / 35) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveFortySeconds_iterate_zero_sub_oneSixth n
  have hden := fiveFortySecondsUpperZeroDenominator_pos n
  have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 6 - (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 =
      23 * (12 : ℝ) ^ n / (6 * (30 * 35 ^ n - 7 * 12 ^ n)) := by
    rw [show 1 / 6 - (foldUpperArgMap (5 / 42 : ℝ))^[n] 0 =
      -((foldUpperArgMap (5 / 42 : ℝ))^[n] 0 - 1 / 6) by ring, hsub]
    ring
  rw [hshort]
  have hden' : (0 : ℝ) < 6 * (30 * 35 ^ n - 7 * 12 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 23 * (35 : ℝ) ^ n ≤ 30 * 35 ^ n - 7 * 12 ^ n := by
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((12 : ℝ) / 35) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (35 : ℝ) ^ n * ((12 : ℝ) / 35) ^ n = 12 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_zero_one :
    (foldUpperArgMap (5 / 42 : ℝ))^[1] 0 = 5 / 42 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  norm_num

/-- Second exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_zero_two :
    (foldUpperArgMap (5 / 42 : ℝ))^[2] 0 = 235 / 1554 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  norm_num

/-- Third exact value of the zero-start orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_zero_three :
    (foldUpperArgMap (5 / 42 : ℝ))^[3] 0 = 8945 / 55398 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_zero]
  norm_num

/-! ### The fresh starting point `2/3` at the upper parameter `5/42` -/

/-- The denominator of the start-`2/3` closed form is positive. -/
lemma fiveFortySecondsUpperTwoThirdsDenominator_pos (n : ℕ) :
    0 < 6 * (35 : ℝ) ^ n + 63 * 12 ^ n := by
  have h35 : (0 : ℝ) < 35 ^ n := pow_pos (by norm_num) n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The upper fold argument map at `5/42`, started at `2/3`, has the exact
power formula `(35^n + 45 * 12^n) / (6 * 35^n + 63 * 12^n)`. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_twoThirds (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) =
      ((35 : ℝ) ^ n + 45 * 12 ^ n) / (6 * 35 ^ n + 63 * 12 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 35 ^ n
      let B : ℝ := 12 ^ n
      let D : ℝ := 6 * A + 63 * B
      let N : ℝ := A + 45 * B
      let E : ℝ := 6 * (A * 35) + 63 * (B * 12)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using
          (fiveFortySecondsUpperTwoThirdsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fiveFortySecondsUpperTwoThirdsDenominator_pos (n + 1)).ne'
      have hP : 7 * A + 108 * B ≠ 0 := by
        have hpos : 0 < 7 * A + 108 * B := by nlinarith
        exact hpos.ne'
      have hM : 5 * A + 18 * B ≠ 0 := by
        have hpos : 0 < 5 * A + 18 * B := by nlinarith
        exact hpos.ne'
      have hP' : A * 7 + B * 108 ≠ 0 := by
        have hpos : 0 < A * 7 + B * 108 := by nlinarith
        exact hpos.ne'
      have hM' : A * 5 + B * 18 ≠ 0 := by
        have hpos : 0 < A * 5 + B * 18 := by nlinarith
        exact hpos.ne'
      have hplus : 1 + N / D = (7 * A + 108 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (5 * A + 18 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (5 / 42 : ℝ) * (1 + N / D) / (1 - N / D) =
        (A * 35 + 45 * (B * 12)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`2/3` orbit from the attracting fixed
point `1/6`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_sub_oneSixth
    (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) - 1 / 6 =
      69 * (12 : ℝ) ^ n / (2 * (6 * 35 ^ n + 63 * 12 ^ n)) := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  have hD : 6 * (35 : ℝ) ^ n + 63 * 12 ^ n ≠ 0 :=
    (fiveFortySecondsUpperTwoThirdsDenominator_pos n).ne'
  field_simp [hD]
  ring

/-- Exact displacement of the start-`2/3` orbit from the repelling fixed
point `5/7`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_sub_fiveSevenths
    (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) - 5 / 7 =
      -(23 * (35 : ℝ) ^ n) / (7 * (6 * 35 ^ n + 63 * 12 ^ n)) := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  have hD : 6 * (35 : ℝ) ^ n + 63 * 12 ^ n ≠ 0 :=
    (fiveFortySecondsUpperTwoThirdsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`2/3` iterate lies strictly above `1/6`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_gt_oneSixth (n : ℕ) :
    1 / 6 < (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) := by
  have hsub :=
    foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_sub_oneSixth n
  have hD := fiveFortySecondsUpperTwoThirdsDenominator_pos n
  have h12 : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 69 * (12 : ℝ) ^ n /
      (2 * (6 * 35 ^ n + 63 * 12 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every start-`2/3` iterate is at most `2/3`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_le_twoThirds (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) ≤ 2 / 3 := by
  have hden := fiveFortySecondsUpperTwoThirdsDenominator_pos n
  have hpow : (12 : ℝ) ^ n ≤ 35 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The start-`2/3` orbit at `L = 5/42` is strictly decreasing. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_succ_lt (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n + 1] (2 / 3) <
      (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) := by
  have hgt :=
    foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_gt_oneSixth n
  have hle :=
    foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_le_twoThirds n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fiveFortySeconds_sub_self
    (x := (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3)) (by linarith)
  have hneg : ((foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) - 1 / 6) *
        ((foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) - 5 / 7) /
        (1 - (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`2/3` orbit at `L = 5/42` is strictly antitone as a sequence. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_succ_lt n

/-- Geometric decay of the start-`2/3` excess over `1/6`, with rate
`12/35`. -/
lemma foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_sub_oneSixth_le
    (n : ℕ) :
    (foldUpperArgMap (5 / 42 : ℝ))^[n] (2 / 3) - 1 / 6 ≤
      (23 / 4 : ℝ) * ((12 : ℝ) / 35) ^ n := by
  have hsub :=
    foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_sub_oneSixth n
  have hden := fiveFortySecondsUpperTwoThirdsDenominator_pos n
  rw [hsub]
  have hden' : (0 : ℝ) < 2 * (6 * 35 ^ n + 63 * 12 ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hDlower : 6 * (35 : ℝ) ^ n ≤ 6 * 35 ^ n + 63 * 12 ^ n := by
    have h12 : (0 : ℝ) ≤ 12 ^ n := (pow_pos (by norm_num) n).le
    nlinarith
  have hrnonneg : (0 : ℝ) ≤ ((12 : ℝ) / 35) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (35 : ℝ) ^ n * ((12 : ℝ) / 35) ^ n = 12 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_one :
    (foldUpperArgMap (5 / 42 : ℝ))^[1] (2 / 3) = 25 / 42 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  norm_num

/-- Second exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_two :
    (foldUpperArgMap (5 / 42 : ℝ))^[2] (2 / 3) = 335 / 714 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  norm_num

/-- Third exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_fiveFortySeconds_iterate_twoThirds_three :
    (foldUpperArgMap (5 / 42 : ℝ))^[3] (2 / 3) = 5245 / 15918 := by
  rw [foldUpperArgMap_fiveFortySeconds_iterate_twoThirds]
  norm_num

/-! ## The lower map at the fresh parameter `L = 6/55` -/

/-- The fixed-point discriminant at `L = 6/55` is the rational square
`(71/55)^2`. -/
lemma foldLowerArgMap_sixFiftyFifths_discriminant_sq :
    (6 / 55 : ℝ) ^ 2 + 6 * (6 / 55) + 1 = (71 / 55 : ℝ) ^ 2 := by
  norm_num

/-- The lower fold argument map at `6/55` fixes `1/11`. -/
theorem foldLowerArgMap_sixFiftyFifths_oneEleventh :
    foldLowerArgMap (6 / 55 : ℝ) (1 / 11) = 1 / 11 := by
  norm_num [foldLowerArgMap]

/-- The lower fold argument map at `6/55` fixes `-6/5`. -/
theorem foldLowerArgMap_sixFiftyFifths_negSixFifths :
    foldLowerArgMap (6 / 55 : ℝ) (-6 / 5) = -6 / 5 := by
  norm_num [foldLowerArgMap]

/-- Factorisation of the displacement of the lower map at `6/55` from the
identity, with roots `1/11` and `-6/5`. -/
lemma foldLowerArgMap_sixFiftyFifths_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (6 / 55 : ℝ) x - x =
      -(x - 1 / 11) * (x + 6 / 5) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `6/55` from the attracting fixed
point `1/11`, showing the multiplier `-11/60` through the pole factor. -/
lemma foldLowerArgMap_sixFiftyFifths_sub_oneEleventh {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (6 / 55 : ℝ) x - 1 / 11 =
      -(1 / 5) * (x - 1 / 11) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- Exact displacement of the lower map at `6/55` from the repelling fixed
point `-6/5`, showing the multiplier `-60/11` through the pole factor. -/
lemma foldLowerArgMap_sixFiftyFifths_add_sixFifths {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (6 / 55 : ℝ) x + 6 / 5 =
      (12 / 11) * (x + 6 / 5) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-! ### Absolute-value helpers for powers of `-11` -/

lemma abs_negEleven_pow_sixFiftyFifths (n : ℕ) :
    |(-11 : ℝ) ^ n| = 11 ^ n := by
  rw [abs_pow]
  norm_num

lemma negEleven_pow_le_sixty_pow_sixFiftyFifths (n : ℕ) :
    (-11 : ℝ) ^ n ≤ 60 ^ n := by
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := le_abs_self ((-11 : ℝ) ^ n)
  rw [abs_negEleven_pow_sixFiftyFifths n] at h
  linarith

lemma neg_sixty_pow_le_negEleven_pow_sixFiftyFifths (n : ℕ) :
    -(60 : ℝ) ^ n ≤ (-11) ^ n := by
  have hpow : (11 : ℝ) ^ n ≤ 60 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h := neg_abs_le ((-11 : ℝ) ^ n)
  rw [abs_negEleven_pow_sixFiftyFifths n] at h
  linarith

lemma fiftyfour_negEleven_pow_lt_seventeen_sixty_pow_sixFiftyFifths
    {n : ℕ} (hn : 0 < n) :
    54 * (11 : ℝ) ^ n < 17 * (60 : ℝ) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
      have hpow : (11 : ℝ) ^ m ≤ 60 ^ m :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h60 : (0 : ℝ) < 60 ^ m := pow_pos (by norm_num) m
      rw [pow_succ, pow_succ]
      nlinarith

/-! ### The zero-start orbit of the lower map at `L = 6/55` -/

/-- The denominator of the `L = 6/55`, zero-start closed form is positive. -/
lemma sixFiftyFifthsLowerZeroDenominator_pos (n : ℕ) :
    0 < 66 * (60 : ℝ) ^ n + 5 * (-11) ^ n := by
  have hC_ge := neg_sixty_pow_le_negEleven_pow_sixFiftyFifths n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `6/55`, iterated from zero, has the exact
power formula `6 (60^n - (-11)^n)/(66 * 60^n + 5 * (-11)^n)`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] 0 =
      6 * ((60 : ℝ) ^ n - (-11) ^ n) /
        (66 * 60 ^ n + 5 * (-11) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let C : ℝ := (-11) ^ n
      let D : ℝ := 66 * A + 5 * C
      let N : ℝ := 6 * (A - C)
      let E : ℝ := 66 * (A * 60) + 5 * (C * (-11))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negEleven_pow_le_sixty_pow_sixFiftyFifths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_sixty_pow_le_negEleven_pow_sixFiftyFifths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (sixFiftyFifthsLowerZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (sixFiftyFifthsLowerZeroDenominator_pos (n + 1)).ne'
      have hP : 72 * A - C ≠ 0 := by
        have hpos : 0 < 72 * A - C := by nlinarith
        exact hpos.ne'
      have hM : 60 * A + 11 * C ≠ 0 := by
        have hpos : 0 < 60 * A + 11 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 72 - C ≠ 0 := by
        have hpos : 0 < A * 72 - C := by nlinarith
        exact hpos.ne'
      have hM' : A * 60 + C * 11 ≠ 0 := by
        have hpos : 0 < A * 60 + C * 11 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (60 * A + 11 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (72 * A - C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (6 / 55 : ℝ) * (1 - N / D) / (1 + N / D) =
        6 * (A * 60 - C * (-11)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 6/55`, zero-start orbit from the
attracting fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_sub_oneEleventh (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] 0 - 1 / 11 =
      -(71 * (-11 : ℝ) ^ n) /
        (11 * (66 * 60 ^ n + 5 * (-11) ^ n)) := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  have hD : 66 * (60 : ℝ) ^ n + 5 * (-11) ^ n ≠ 0 :=
    (sixFiftyFifthsLowerZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 6/55`, zero-start orbit from the
repelling fixed point `-6/5`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_add_sixFifths (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] 0 + 6 / 5 =
      426 * (60 : ℝ) ^ n /
        (5 * (66 * 60 ^ n + 5 * (-11) ^ n)) := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  have hD : 66 * (60 : ℝ) ^ n + 5 * (-11) ^ n ≠ 0 :=
    (sixFiftyFifthsLowerZeroDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Every iterate from zero at `L = 6/55` is nonnegative and strictly below
`1`, hence never reaches the pole at `-1`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_nonneg_and_lt_one (n : ℕ) :
    0 ≤ (foldLowerArgMap (6 / 55 : ℝ))^[n] 0 ∧
      (foldLowerArgMap (6 / 55 : ℝ))^[n] 0 < 1 := by
  have hden := sixFiftyFifthsLowerZeroDenominator_pos n
  have hC_le := negEleven_pow_le_sixty_pow_sixFiftyFifths n
  have hC_ge := neg_sixty_pow_le_negEleven_pow_sixFiftyFifths n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Even iterates from zero at `L = 6/55` lie strictly below the attracting
fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_even_lt_oneEleventh
    (k : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[2 * k] 0 < 1 / 11 := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_zero_sub_oneEleventh (2 * k)
  have hC : (0 : ℝ) < (-11 : ℝ) ^ (2 * k) := by
    have hrewrite : (-11 : ℝ) ^ (2 * k) = (121 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := sixFiftyFifthsLowerZeroDenominator_pos (2 * k)
  have hneg : -(71 * (-11 : ℝ) ^ (2 * k)) /
      (11 * (66 * 60 ^ (2 * k) + 5 * (-11) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from zero at `L = 6/55` lie strictly above the attracting
fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_odd_gt_oneEleventh
    (k : ℕ) :
    1 / 11 < (foldLowerArgMap (6 / 55 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_zero_sub_oneEleventh (2 * k + 1)
  have hC : (-11 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-11 : ℝ) ^ (2 * k) = (121 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (121 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := sixFiftyFifthsLowerZeroDenominator_pos (2 * k + 1)
  have hpos : 0 < -(71 * (-11 : ℝ) ^ (2 * k + 1)) /
      (11 * (66 * 60 ^ (2 * k + 1) + 5 * (-11) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the zero-start orbit at
`L = 6/55`: `|x_n - 1/11| ≤ (71/671) * (11/60)^n`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_zero_abs_sub_oneEleventh_le
    (n : ℕ) :
    |(foldLowerArgMap (6 / 55 : ℝ))^[n] 0 - 1 / 11| ≤
      (71 / 671 : ℝ) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_zero_sub_oneEleventh n
  have hden := sixFiftyFifthsLowerZeroDenominator_pos n
  have hC_ge := neg_sixty_pow_le_negEleven_pow_sixFiftyFifths n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  have habs : |(-11 : ℝ) ^ n| = 11 ^ n :=
    abs_negEleven_pow_sixFiftyFifths n
  have hnumabs : |-(71 * (-11 : ℝ) ^ n)| = 71 * 11 ^ n := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 71), habs]
  have hdenabs : |11 * (66 * (60 : ℝ) ^ n + 5 * (-11) ^ n)| =
      11 * (66 * 60 ^ n + 5 * (-11) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 61 * (60 : ℝ) ^ n ≤ 66 * 60 ^ n + 5 * (-11) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 11 * (66 * 60 ^ n + 5 * (-11) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the zero-start orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_zero_one :
    (foldLowerArgMap (6 / 55 : ℝ))^[1] 0 = 6 / 55 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate for the zero-start orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_zero_two :
    (foldLowerArgMap (6 / 55 : ℝ))^[2] 0 = 294 / 3355 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate for the zero-start orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_zero_three :
    (foldLowerArgMap (6 / 55 : ℝ))^[3] 0 = 18366 / 200695 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_zero]
  norm_num

/-! ### The fresh starting point `1/2` at the lower parameter `6/55` -/

/-- The denominator of the start-`1/2` closed form is positive. -/
lemma sixFiftyFifthsLowerHalfDenominator_pos (n : ℕ) :
    0 < 187 * (60 : ℝ) ^ n - 45 * (-11) ^ n := by
  have hC_le := negEleven_pow_le_sixty_pow_sixFiftyFifths n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The numerator of the start-`1/2` closed form is positive. -/
lemma sixFiftyFifthsLowerHalfNumerator_pos (n : ℕ) :
    0 < 17 * (60 : ℝ) ^ n + 54 * (-11) ^ n := by
  by_cases hn : n = 0
  · subst n
    norm_num
  · have hposn : 0 < n := Nat.pos_of_ne_zero hn
    have hC_ge : -(11 : ℝ) ^ n ≤ (-11) ^ n := by
      have h := neg_abs_le ((-11 : ℝ) ^ n)
      rw [abs_negEleven_pow_sixFiftyFifths n] at h
      exact h
    have hlt := fiftyfour_negEleven_pow_lt_seventeen_sixty_pow_sixFiftyFifths hposn
    nlinarith

/-- The lower fold argument map at `6/55`, started at `1/2`, has the exact
power formula `(17 * 60^n + 54 * (-11)^n)/(187 * 60^n - 45 * (-11)^n)`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_half (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) =
      (17 * (60 : ℝ) ^ n + 54 * (-11) ^ n) /
        (187 * 60 ^ n - 45 * (-11) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 60 ^ n
      let C : ℝ := (-11) ^ n
      let D : ℝ := 187 * A - 45 * C
      let N : ℝ := 17 * A + 54 * C
      let E : ℝ := 187 * (A * 60) - 45 * (C * (-11))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have h := negEleven_pow_le_sixty_pow_sixFiftyFifths n
        simpa [A, C] using h
      have hC_ge : -A ≤ C := by
        have h := neg_sixty_pow_le_negEleven_pow_sixFiftyFifths n
        simpa [A, C] using h
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (sixFiftyFifthsLowerHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (sixFiftyFifthsLowerHalfDenominator_pos (n + 1)).ne'
      have hP : 170 * A - 99 * C ≠ 0 := by
        have hpos : 0 < 170 * A - 99 * C := by nlinarith
        exact hpos.ne'
      have hM : 204 * A + 9 * C ≠ 0 := by
        have hpos : 0 < 204 * A + 9 * C := by nlinarith
        exact hpos.ne'
      have hP' : A * 170 - C * 99 ≠ 0 := by
        have hpos : 0 < A * 170 - C * 99 := by nlinarith
        exact hpos.ne'
      have hM' : A * 204 + C * 9 ≠ 0 := by
        have hpos : 0 < A * 204 + C * 9 := by nlinarith
        exact hpos.ne'
      have hminus : 1 - N / D = (170 * A - 99 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hplus : 1 + N / D = (204 * A + 9 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (6 / 55 : ℝ) * (1 - N / D) / (1 + N / D) =
        (17 * (A * 60) + 54 * (C * (-11))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 6/55`, start-`1/2` orbit from the
attracting fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_sub_oneEleventh (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) - 1 / 11 =
      639 * (-11 : ℝ) ^ n /
        (11 * (187 * 60 ^ n - 45 * (-11) ^ n)) := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  have hD : 187 * (60 : ℝ) ^ n - 45 * (-11) ^ n ≠ 0 :=
    (sixFiftyFifthsLowerHalfDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (11 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (11 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (11 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the `L = 6/55`, start-`1/2` orbit from the
repelling fixed point `-6/5`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_add_sixFifths (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) + 6 / 5 =
      1207 * (60 : ℝ) ^ n /
        (5 * (187 * 60 ^ n - 45 * (-11) ^ n)) := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  have hD : 187 * (60 : ℝ) ^ n - 45 * (-11) ^ n ≠ 0 :=
    (sixFiftyFifthsLowerHalfDenominator_pos n).ne'
  rw [div_add_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (5 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`1/2` iterate at `L = 6/55` is positive. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_pos (n : ℕ) :
    0 < (foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) := by
  have hnum := sixFiftyFifthsLowerHalfNumerator_pos n
  have hden := sixFiftyFifthsLowerHalfDenominator_pos n
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  exact div_pos hnum hden

/-- Every start-`1/2` iterate at `L = 6/55` is at most `1/2`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_le_half (n : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  have hden := sixFiftyFifthsLowerHalfDenominator_pos n
  have hC_le := negEleven_pow_le_sixty_pow_sixFiftyFifths n
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  apply (div_le_iff₀ hden).2
  nlinarith

/-- Even iterates from `1/2` at `L = 6/55` lie strictly above the attracting
fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_even_gt_oneEleventh
    (k : ℕ) :
    1 / 11 < (foldLowerArgMap (6 / 55 : ℝ))^[2 * k] (1 / 2) := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_half_sub_oneEleventh (2 * k)
  have hC : (0 : ℝ) < (-11 : ℝ) ^ (2 * k) := by
    have hrewrite : (-11 : ℝ) ^ (2 * k) = (121 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := sixFiftyFifthsLowerHalfDenominator_pos (2 * k)
  have hpos : 0 < 639 * (-11 : ℝ) ^ (2 * k) /
      (11 * (187 * 60 ^ (2 * k) - 45 * (-11) ^ (2 * k))) := by
    apply div_pos
    · exact mul_pos (by norm_num) hC
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from `1/2` at `L = 6/55` lie strictly below the attracting
fixed point `1/11`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_odd_lt_oneEleventh
    (k : ℕ) :
    (foldLowerArgMap (6 / 55 : ℝ))^[2 * k + 1] (1 / 2) < 1 / 11 := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_half_sub_oneEleventh (2 * k + 1)
  have hC : (-11 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-11 : ℝ) ^ (2 * k) = (121 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (121 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := sixFiftyFifthsLowerHalfDenominator_pos (2 * k + 1)
  have hneg : 639 * (-11 : ℝ) ^ (2 * k + 1) /
      (11 * (187 * 60 ^ (2 * k + 1) - 45 * (-11) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Geometric displacement certificate for the start-`1/2` orbit at
`L = 6/55`: `|x_n - 1/11| ≤ (9/22) * (11/60)^n`. -/
lemma foldLowerArgMap_sixFiftyFifths_iterate_half_abs_sub_oneEleventh_le
    (n : ℕ) :
    |(foldLowerArgMap (6 / 55 : ℝ))^[n] (1 / 2) - 1 / 11| ≤
      (9 / 22 : ℝ) * ((11 : ℝ) / 60) ^ n := by
  have hsub :=
    foldLowerArgMap_sixFiftyFifths_iterate_half_sub_oneEleventh n
  have hden := sixFiftyFifthsLowerHalfDenominator_pos n
  have hC_le := negEleven_pow_le_sixty_pow_sixFiftyFifths n
  have h60 : (0 : ℝ) < 60 ^ n := pow_pos (by norm_num) n
  have habs : |(-11 : ℝ) ^ n| = 11 ^ n :=
    abs_negEleven_pow_sixFiftyFifths n
  have hnumabs : |639 * (-11 : ℝ) ^ n| = 639 * 11 ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 639), habs]
  have hdenabs : |11 * (187 * (60 : ℝ) ^ n - 45 * (-11) ^ n)| =
      11 * (187 * 60 ^ n - 45 * (-11) ^ n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11), abs_of_pos hden]
  rw [hsub, abs_div, hnumabs, hdenabs]
  have hDlower : 142 * (60 : ℝ) ^ n ≤ 187 * 60 ^ n - 45 * (-11) ^ n := by
    nlinarith
  have hden' : (0 : ℝ) < 11 * (187 * 60 ^ n - 45 * (-11) ^ n) :=
    mul_pos (by norm_num) hden
  apply (div_le_iff₀ hden').2
  have hrnonneg : (0 : ℝ) ≤ ((11 : ℝ) / 60) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : (60 : ℝ) ^ n * ((11 : ℝ) / 60) ^ n = 11 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith [hmul, hprod]

/-- First exact rational iterate certificate for the start-`1/2` orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_half_one :
    (foldLowerArgMap (6 / 55 : ℝ))^[1] (1 / 2) = 2 / 55 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate for the start-`1/2` orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_half_two :
    (foldLowerArgMap (6 / 55 : ℝ))^[2] (1 / 2) = 106 / 1045 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  norm_num

/-- Third exact rational iterate certificate for the start-`1/2` orbit at
`L = 6/55`. -/
theorem foldLowerArgMap_sixFiftyFifths_iterate_half_three :
    (foldLowerArgMap (6 / 55 : ℝ))^[3] (1 / 2) = 5634 / 63305 := by
  rw [foldLowerArgMap_sixFiftyFifths_iterate_half]
  norm_num
