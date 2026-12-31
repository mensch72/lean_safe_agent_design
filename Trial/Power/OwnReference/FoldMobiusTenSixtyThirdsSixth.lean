import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the upper fold argument map at `L = 10/63`

The upper fold argument map at the fresh rational parameter `10/63` has fixed
points `2/7` and `5/9`.  Its fixed-point discriminant is the rational square
`(17/63)^2`; the attracting fixed point is `2/7`, with multiplier `28/45`.
Clearing denominators in the associated Möbius matrix gives eigenvalues `45`
and `28`.

We compute the exact orbit from zero and from the fresh starting point `1/6`.
For both orbits we prove denominator positivity, exact displacements from both
fixed points, confinement below `2/7`, strict monotonicity, geometric decay at
rate `28/45`, and the first three exact rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTenSixtyThirdsSixth

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## Fixed points and the displacement factorization -/

/-- The fixed-point discriminant at `L = 10/63` is the square `(17/63)^2`. -/
lemma foldUpperArgMap_tenSixtyThirds_discriminant_sq :
    (10 / 63 : ℝ) ^ 2 - 6 * (10 / 63) + 1 = (17 / 63 : ℝ) ^ 2 := by
  norm_num

/-- The upper fold argument map at `10/63` fixes `2/7`. -/
theorem foldUpperArgMap_tenSixtyThirds_twoSevenths :
    foldUpperArgMap (10 / 63 : ℝ) (2 / 7) = 2 / 7 := by
  norm_num [foldUpperArgMap]

/-- The upper fold argument map at `10/63` fixes `5/9`. -/
theorem foldUpperArgMap_tenSixtyThirds_fiveNinths :
    foldUpperArgMap (10 / 63 : ℝ) (5 / 9) = 5 / 9 := by
  norm_num [foldUpperArgMap]

/-- Factorisation of the displacement from the identity, with roots `2/7` and
`5/9`. -/
lemma foldUpperArgMap_tenSixtyThirds_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (10 / 63 : ℝ) x - x =
      (x - 2 / 7) * (x - 5 / 9) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-! ## The zero-start orbit -/

/-- The denominator of the zero-start closed form is positive. -/
lemma tenSixtyThirdsUpperDenominator_pos (n : ℕ) :
    0 < 35 * (45 : ℝ) ^ n - 18 * 28 ^ n := by
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `10/63`, iterated from zero, has the exact
power formula `10 (45^n - 28^n) / (35 * 45^n - 18 * 28^n)`. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_zero (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 =
      10 * ((45 : ℝ) ^ n - 28 ^ n) / (35 * 45 ^ n - 18 * 28 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 45 ^ n
      let B : ℝ := 28 ^ n
      let D : ℝ := 35 * A - 18 * B
      let N : ℝ := 10 * (A - B)
      let E : ℝ := 35 * (A * 45) - 18 * (B * 28)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (tenSixtyThirdsUpperDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (tenSixtyThirdsUpperDenominator_pos (n + 1)).ne'
      have hP : 45 * A - 28 * B ≠ 0 := by
        have hpos : 0 < 45 * A - 28 * B := by linarith
        exact hpos.ne'
      have hM : 25 * A - 8 * B ≠ 0 := by
        have hpos : 0 < 25 * A - 8 * B := by linarith
        exact hpos.ne'
      have hP' : A * 45 - B * 28 ≠ 0 := by
        have hpos : 0 < A * 45 - B * 28 := by linarith
        exact hpos.ne'
      have hM' : A * 25 - B * 8 ≠ 0 := by
        have hpos : 0 < A * 25 - B * 8 := by linarith
        exact hpos.ne'
      have hplus : 1 + N / D = (45 * A - 28 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (25 * A - 8 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (10 / 63 : ℝ) * (1 + N / D) / (1 - N / D) =
        10 * (A * 45 - B * 28) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the zero-start orbit from the attracting fixed point
`2/7`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_sub_twoSevenths (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 - 2 / 7 =
      -(34 * (28 : ℝ) ^ n) / (7 * (35 * 45 ^ n - 18 * 28 ^ n)) := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  have hD : 35 * (45 : ℝ) ^ n - 18 * 28 ^ n ≠ 0 :=
    (tenSixtyThirdsUpperDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the zero-start orbit from the repelling fixed point
`5/9`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_sub_fiveNinths (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 - 5 / 9 =
      -(85 * (45 : ℝ) ^ n) / (9 * (35 * 45 ^ n - 18 * 28 ^ n)) := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  have hD : 35 * (45 : ℝ) ^ n - 18 * 28 ^ n ≠ 0 :=
    (tenSixtyThirdsUpperDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Every zero-start iterate is nonnegative and strictly below the attracting
fixed point `2/7`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_nonneg_and_lt_twoSevenths
    (n : ℕ) :
    0 ≤ (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 ∧
      (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 < 2 / 7 := by
  have hden := tenSixtyThirdsUpperDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h28 : (0 : ℝ) < 28 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  constructor
  · apply div_nonneg
    · nlinarith
    · exact hden.le
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The zero-start orbit is strictly increasing. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 <
      (foldUpperArgMap (10 / 63 : ℝ))^[n + 1] 0 := by
  have hrange :=
    foldUpperArgMap_tenSixtyThirds_iterate_zero_nonneg_and_lt_twoSevenths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_tenSixtyThirds_sub_self
    (x := (foldUpperArgMap (10 / 63 : ℝ))^[n] 0) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (10 / 63 : ℝ))^[n] 0 - 2 / 7) *
          ((foldUpperArgMap (10 / 63 : ℝ))^[n] 0 - 5 / 9) /
        (1 - (foldUpperArgMap (10 / 63 : ℝ))^[n] 0)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The zero-start orbit is strictly monotone as a sequence. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (10 / 63 : ℝ))^[n] 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_tenSixtyThirds_iterate_zero_lt_succ n

/-- Geometric decay of the zero-start shortfall from `2/7`, with rate `28/45`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_zero_twoSevenths_sub_le (n : ℕ) :
    2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 ≤
      (2 / 7) * ((28 : ℝ) / 45) ^ n := by
  have hsub := foldUpperArgMap_tenSixtyThirds_iterate_zero_sub_twoSevenths n
  have hden := tenSixtyThirdsUpperDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 =
      34 * (28 : ℝ) ^ n / (7 * (35 * 45 ^ n - 18 * 28 ^ n)) := by
    rw [show 2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] 0 =
      -((foldUpperArgMap (10 / 63 : ℝ))^[n] 0 - 2 / 7) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 7 * (35 * 45 ^ n - 18 * 28 ^ n))).2
  have hDlower : 17 * (45 : ℝ) ^ n ≤ 35 * 45 ^ n - 18 * 28 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 45) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((28 : ℝ) / 45) ^ n * 45 ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact value of the zero-start orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_zero_one :
    (foldUpperArgMap (10 / 63 : ℝ))^[1] 0 = 10 / 63 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  norm_num

/-- Second exact value of the zero-start orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_zero_two :
    (foldUpperArgMap (10 / 63 : ℝ))^[2] 0 = 730 / 3339 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  norm_num

/-- Third exact value of the zero-start orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_zero_three :
    (foldUpperArgMap (10 / 63 : ℝ))^[3] 0 = 40690 / 164367 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_zero]
  norm_num

/-! ## The fresh starting point `1/6` -/

/-- The denominator of the start-`1/6` closed form is positive. -/
lemma tenSixtyThirdsUpperSixthDenominator_pos (n : ℕ) :
    0 < 147 * (45 : ℝ) ^ n - 45 * 28 ^ n := by
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `10/63`, started at `1/6`, has the exact
power formula `(42 * 45^n - 25 * 28^n) / (147 * 45^n - 45 * 28^n)`. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_sixth (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) =
      (42 * (45 : ℝ) ^ n - 25 * 28 ^ n) /
        (147 * 45 ^ n - 45 * 28 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 45 ^ n
      let B : ℝ := 28 ^ n
      let D : ℝ := 147 * A - 45 * B
      let N : ℝ := 42 * A - 25 * B
      let E : ℝ := 147 * (A * 45) - 45 * (B * 28)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (tenSixtyThirdsUpperSixthDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (tenSixtyThirdsUpperSixthDenominator_pos (n + 1)).ne'
      have hP : 189 * A - 70 * B ≠ 0 := by
        have hpos : 0 < 189 * A - 70 * B := by linarith
        exact hpos.ne'
      have hM : 105 * A - 20 * B ≠ 0 := by
        have hpos : 0 < 105 * A - 20 * B := by linarith
        exact hpos.ne'
      have hP' : A * 189 - B * 70 ≠ 0 := by
        have hpos : 0 < A * 189 - B * 70 := by linarith
        exact hpos.ne'
      have hM' : A * 105 - B * 20 ≠ 0 := by
        have hpos : 0 < A * 105 - B * 20 := by linarith
        exact hpos.ne'
      have hplus : 1 + N / D = (189 * A - 70 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (105 * A - 20 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (10 / 63 : ℝ) * (1 + N / D) / (1 - N / D) =
        (42 * (A * 45) - 25 * (B * 28)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/6` orbit from the attracting fixed point
`2/7`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_sub_twoSevenths (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) - 2 / 7 =
      -(85 * (28 : ℝ) ^ n) / (7 * (147 * 45 ^ n - 45 * 28 ^ n)) := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  have hD : 147 * (45 : ℝ) ^ n - 45 * 28 ^ n ≠ 0 :=
    (tenSixtyThirdsUpperSixthDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (7 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (7 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) hD)]
  ring

/-- Exact displacement of the start-`1/6` orbit from the repelling fixed point
`5/9`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_sub_fiveNinths (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) - 5 / 9 =
      -(357 * (45 : ℝ) ^ n) / (9 * (147 * 45 ^ n - 45 * 28 ^ n)) := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  have hD : 147 * (45 : ℝ) ^ n - 45 * 28 ^ n ≠ 0 :=
    (tenSixtyThirdsUpperSixthDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (9 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num : (9 : ℝ) ≠ 0))
    (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hD)]
  ring

/-- Every start-`1/6` iterate is positive and strictly below `2/7`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_pos_and_lt_twoSevenths
    (n : ℕ) :
    0 < (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) ∧
      (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) < 2 / 7 := by
  have hden := tenSixtyThirdsUpperSixthDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h45 : (0 : ℝ) < 45 ^ n := pow_pos (by norm_num) n
  have h28 : (0 : ℝ) < 28 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  constructor
  · apply div_pos
    · nlinarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- The start-`1/6` orbit is strictly increasing. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_lt_succ (n : ℕ) :
    (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) <
      (foldUpperArgMap (10 / 63 : ℝ))^[n + 1] (1 / 6) := by
  have hrange :=
    foldUpperArgMap_tenSixtyThirds_iterate_sixth_pos_and_lt_twoSevenths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_tenSixtyThirds_sub_self
    (x := (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6)) (by linarith [hrange.2])
  have hpos : 0 <
      (((foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) - 2 / 7) *
          ((foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) - 5 / 9) /
        (1 - (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6))) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The start-`1/6` orbit is strictly monotone as a sequence. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_tenSixtyThirds_iterate_sixth_lt_succ n

/-- Every start-`1/6` iterate is at least the initial point `1/6`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_ge_sixth (n : ℕ) :
    (1 / 6 : ℝ) ≤ (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) := by
  have h := foldUpperArgMap_tenSixtyThirds_iterate_sixth_strictMono.monotone
    (Nat.zero_le n)
  simpa using h

/-- Geometric decay of the start-`1/6` shortfall from `2/7`, with rate `28/45`. -/
lemma foldUpperArgMap_tenSixtyThirds_iterate_sixth_twoSevenths_sub_le (n : ℕ) :
    2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) ≤
      (5 / 42) * ((28 : ℝ) / 45) ^ n := by
  have hsub := foldUpperArgMap_tenSixtyThirds_iterate_sixth_sub_twoSevenths n
  have hden := tenSixtyThirdsUpperSixthDenominator_pos n
  have hpow : (28 : ℝ) ^ n ≤ 45 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) =
      85 * (28 : ℝ) ^ n / (7 * (147 * 45 ^ n - 45 * 28 ^ n)) := by
    rw [show 2 / 7 - (foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) =
      -((foldUpperArgMap (10 / 63 : ℝ))^[n] (1 / 6) - 2 / 7) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 7 * (147 * 45 ^ n - 45 * 28 ^ n))).2
  have hDlower : 102 * (45 : ℝ) ^ n ≤ 147 * 45 ^ n - 45 * 28 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((28 : ℝ) / 45) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((28 : ℝ) / 45) ^ n * 45 ^ n = 28 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact value of the start-`1/6` orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_sixth_one :
    (foldUpperArgMap (10 / 63 : ℝ))^[1] (1 / 6) = 2 / 9 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  norm_num

/-- Second exact value of the start-`1/6` orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_sixth_two :
    (foldUpperArgMap (10 / 63 : ℝ))^[2] (1 / 6) = 110 / 441 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  norm_num

/-- Third exact value of the start-`1/6` orbit. -/
theorem foldUpperArgMap_tenSixtyThirds_iterate_sixth_three :
    (foldUpperArgMap (10 / 63 : ℝ))^[3] (1 / 6) = 5510 / 20853 := by
  rw [foldUpperArgMap_tenSixtyThirds_iterate_sixth]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTenSixtyThirdsSixth
