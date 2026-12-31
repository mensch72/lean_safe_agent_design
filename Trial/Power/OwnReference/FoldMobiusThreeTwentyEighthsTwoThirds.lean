import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the upper fold argument map at `L = 3/28`

The upper fold argument map at the fresh rational parameter `3/28` has fixed
points `1/7` and `3/4`.  Its fixed-point discriminant is the rational square
`(17/28)^2`; the attracting fixed point is `1/7`, with multiplier `7/24`.
Clearing denominators in the associated Möbius matrix gives eigenvalues `24`
and `7`.

We compute the exact orbit from zero and from the fresh starting point `2/3`.
For both orbits we prove denominator positivity, exact displacements from both
fixed points, confinement, strict monotonicity or antitonicity, geometric
decay at rate `7/24`, and the first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsTwoThirds

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## Fixed points and the displacement factorization -/

/-- The fixed-point discriminant at `L = 3/28` is the square `(17/28)^2`. -/
lemma foldUpperArgMap_threeTwentyEighths_discriminant_sq :
    (3 / 28 : ℝ) ^ 2 - 6 * (3 / 28) + 1 = (17 / 28 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `3/28` fixes the attracting point `1/7`. -/
theorem foldUpperArgMap_threeTwentyEighths_oneSeventh :
    foldUpperArgMap (3 / 28 : ℝ) (1 / 7) = 1 / 7 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `3/28` fixes the repelling point `3/4`. -/
theorem foldUpperArgMap_threeTwentyEighths_threeQuarters :
    foldUpperArgMap (3 / 28 : ℝ) (3 / 4) = 3 / 4 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `1/7` and
`3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (3 / 28 : ℝ) x - x =
      (x - 1 / 7) * (x - 3 / 4) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ## The zero-start orbit -/

/-- The denominator of the zero-start closed form is positive. -/
lemma threeTwentyEighthsZeroDenominator_pos (n : ℕ) :
    0 < 21 * (24 : ℝ) ^ n - 4 * 7 ^ n := by
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  linarith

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
        simpa [D, A, B] using (threeTwentyEighthsZeroDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (threeTwentyEighthsZeroDenominator_pos (n + 1)).ne'
      have hP : 24 * A - 7 * B ≠ 0 := by
        have hpos : 0 < 24 * A - 7 * B := by linarith
        exact hpos.ne'
      have hM : 18 * A - B ≠ 0 := by
        have hpos : 0 < 18 * A - B := by linarith
        exact hpos.ne'
      have hP' : A * 24 - B * 7 ≠ 0 := by
        have hpos : 0 < A * 24 - B * 7 := by linarith
        exact hpos.ne'
      have hM' : A * 18 - B ≠ 0 := by
        have hpos : 0 < A * 18 - B := by linarith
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

/-- Exact displacement of the zero-start orbit from the attracting fixed point
`1/7`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_oneSeventh (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 1 / 7 =
      -(17 * (7 : ℝ) ^ n) / (7 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  have hD : 21 * (24 : ℝ) ^ n - 4 * 7 ^ n ≠ 0 :=
    (threeTwentyEighthsZeroDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed point
`3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_threeQuarters (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 3 / 4 =
      -(51 * (24 : ℝ) ^ n) / (4 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_zero]
  have hD : 21 * (24 : ℝ) ^ n - 4 * 7 ^ n ≠ 0 :=
    (threeTwentyEighthsZeroDenominator_pos n).ne'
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
  have hden := threeTwentyEighthsZeroDenominator_pos n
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

/-- Geometric decay of the zero-start shortfall from `1/7`, with rate `7/24`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_zero_oneSeventh_sub_le (n : ℕ) :
    1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 ≤
      (1 / 7) * ((7 : ℝ) / 24) ^ n := by
  have hsub := foldUpperArgMap_threeTwentyEighths_iterate_zero_sub_oneSeventh n
  have hden := threeTwentyEighthsZeroDenominator_pos n
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 =
      17 * (7 : ℝ) ^ n / (7 * (21 * 24 ^ n - 4 * 7 ^ n)) := by
    rw [show 1 / 7 - (foldUpperArgMap (3 / 28 : ℝ))^[n] 0 =
      -((foldUpperArgMap (3 / 28 : ℝ))^[n] 0 - 1 / 7) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 7 * (21 * 24 ^ n - 4 * 7 ^ n))).2
  have hDlower : 17 * (24 : ℝ) ^ n ≤ 21 * 24 ^ n - 4 * 7 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((7 : ℝ) / 24) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((7 : ℝ) / 24) ^ n * 24 ^ n = 7 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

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

/-! ## The fresh starting point `2/3` -/

/-- The denominator of the start-`2/3` closed form is positive. -/
lemma threeTwentyEighthsTwoThirdsDenominator_pos (n : ℕ) :
    0 < 7 * (24 : ℝ) ^ n + 44 * 7 ^ n := by
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  positivity

/-- The upper fold argument map at `3/28`, started at `2/3`, has the exact
power formula `(24^n + 33 * 7^n) / (7 * 24^n + 44 * 7^n)`. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoThirds (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) =
      ((24 : ℝ) ^ n + 33 * 7 ^ n) / (7 * 24 ^ n + 44 * 7 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 24 ^ n
      let B : ℝ := 7 ^ n
      let D : ℝ := 7 * A + 44 * B
      let N : ℝ := A + 33 * B
      let E : ℝ := 7 * (A * 24) + 44 * (B * 7)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (threeTwentyEighthsTwoThirdsDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (threeTwentyEighthsTwoThirdsDenominator_pos (n + 1)).ne'
      have hP : 8 * A + 77 * B ≠ 0 := by positivity
      have hM : 6 * A + 11 * B ≠ 0 := by positivity
      have hP' : A * 8 + B * 77 ≠ 0 := by positivity
      have hM' : A * 6 + B * 11 ≠ 0 := by positivity
      have hplus : 1 + N / D = (8 * A + 77 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (6 * A + 11 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (3 / 28 : ℝ) * (1 + N / D) / (1 - N / D) =
        (A * 24 + 33 * (B * 7)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`2/3` orbit from the attracting fixed point
`1/7`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_sub_oneSeventh (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) - 1 / 7 =
      187 * (7 : ℝ) ^ n / (7 * (7 * 24 ^ n + 44 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
  have hD : 7 * (24 : ℝ) ^ n + 44 * 7 ^ n ≠ 0 :=
    (threeTwentyEighthsTwoThirdsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the start-`2/3` orbit from the repelling fixed point
`3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_sub_threeQuarters (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) - 3 / 4 =
      -(17 * (24 : ℝ) ^ n) / (4 * (7 * 24 ^ n + 44 * 7 ^ n)) := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
  have hD : 7 * (24 : ℝ) ^ n + 44 * 7 ^ n ≠ 0 :=
    (threeTwentyEighthsTwoThirdsDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (4 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (4 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`2/3` iterate lies strictly above `1/7` and at most `2/3`;
in particular it stays strictly below the other fixed point `3/4`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_gt_oneSeventh_and_le_twoThirds
    (n : ℕ) :
    1 / 7 < (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) ∧
      (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) ≤ 2 / 3 := by
  have hden := threeTwentyEighthsTwoThirdsDenominator_pos n
  have hpow : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  have hsub := foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_sub_oneSeventh n
  constructor
  · have hpos : 0 < 187 * (7 : ℝ) ^ n /
        (7 * (7 * 24 ^ n + 44 * 7 ^ n)) := by
      apply div_pos
      · positivity
      · exact mul_pos (by norm_num) hden
    linarith
  · rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- The start-`2/3` orbit is strictly decreasing. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_succ_lt (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n + 1] (2 / 3) <
      (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) := by
  have hrange :=
    foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_gt_oneSeventh_and_le_twoThirds n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_threeTwentyEighths_sub_self
    (x := (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3)) (by linarith [hrange.2])
  have hneg : ((foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) - 1 / 7) *
        ((foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) - 3 / 4) /
        (1 - (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3)) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by linarith [hrange.1]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The start-`2/3` orbit is strictly antitone as a sequence. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_strictAnti :
    StrictAnti (fun n : ℕ => (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_succ_lt n

/-- Geometric decay of the start-`2/3` excess over `1/7`, with rate `7/24`. -/
lemma foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_sub_oneSeventh_le (n : ℕ) :
    (foldUpperArgMap (3 / 28 : ℝ))^[n] (2 / 3) - 1 / 7 ≤
      (187 / 49) * ((7 : ℝ) / 24) ^ n := by
  have hsub := foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_sub_oneSeventh n
  have hden := threeTwentyEighthsTwoThirdsDenominator_pos n
  have h7 : (0 : ℝ) < 7 ^ n := pow_pos (by norm_num) n
  rw [hsub]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 7 * (7 * 24 ^ n + 44 * 7 ^ n))).2
  have hDlower : 7 * (24 : ℝ) ^ n ≤ 7 * 24 ^ n + 44 * 7 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((7 : ℝ) / 24) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((7 : ℝ) / 24) ^ n * 24 ^ n = 7 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_one :
    (foldUpperArgMap (3 / 28 : ℝ))^[1] (2 / 3) = 15 / 28 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
  norm_num

/-- Second exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_two :
    (foldUpperArgMap (3 / 28 : ℝ))^[2] (2 / 3) = 129 / 364 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
  norm_num

/-- Third exact value of the start-`2/3` orbit. -/
theorem foldUpperArgMap_threeTwentyEighths_iterate_twoThirds_three :
    (foldUpperArgMap (3 / 28 : ℝ))^[3] (2 / 3) = 1479 / 6580 := by
  rw [foldUpperArgMap_threeTwentyEighths_iterate_twoThirds]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusThreeTwentyEighthsTwoThirds
