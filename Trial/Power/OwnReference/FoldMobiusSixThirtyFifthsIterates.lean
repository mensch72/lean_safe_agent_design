import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the upper fold argument map at `L = 6/35`

The upper map at `6/35` has fixed points `2/5` and `3/7`.  Its multiplier
at the attracting fixed point `2/5` is `20/21`; after clearing denominators,
the two eigenvalues give the powers `21^n` and `20^n`.  Starting at `1/4`,
the exact orbit is

`(10 * 21^n - 9 * 20^n) / (25 * 21^n - 21 * 20^n)`.

We prove denominator positivity, the exact displacement from `2/5`, strict
increase and confinement below `2/5`, a geometric shortfall bound, and the
first three rational values.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixThirtyFifthsIterates

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-- The denominator of the `L = 6/35`, start-`1/4` closed form is positive. -/
lemma sixThirtyFifthsQuarterDenominator_pos (n : ℕ) :
    0 < 25 * (21 : ℝ) ^ n - 21 * 20 ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at `6/35`, started at `1/4`, has an exact
power formula with powers `21^n` and `20^n`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_quarter (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) =
      (10 * (21 : ℝ) ^ n - 9 * 20 ^ n) /
        (25 * 21 ^ n - 21 * 20 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 21 ^ n
      let B : ℝ := 20 ^ n
      let N : ℝ := 10 * A - 9 * B
      let D : ℝ := 25 * A - 21 * B
      let E : ℝ := 25 * (A * 21) - 21 * (B * 20)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hN : N ≠ 0 := by
        have hpos : 0 < N := by dsimp [N]; linarith
        exact hpos.ne'
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (sixThirtyFifthsQuarterDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sixThirtyFifthsQuarterDenominator_pos (n + 1)).ne'
      have hP : 35 * A - 30 * B ≠ 0 := by
        have hpos : 0 < 35 * A - 30 * B := by linarith
        exact hpos.ne'
      have hM : 15 * A - 12 * B ≠ 0 := by
        have hpos : 0 < 15 * A - 12 * B := by linarith
        exact hpos.ne'
      have hP' : 35 * (A * 21) - 30 * (B * 20) ≠ 0 := by
        have hpos : 0 < 35 * (A * 21) - 30 * (B * 20) := by
          nlinarith [mul_le_mul_of_nonneg_left hBA (by norm_num : (0 : ℝ) ≤ 20)]
        exact hpos.ne'
      have hM' : 15 * (A * 21) - 12 * (B * 20) ≠ 0 := by
        have hpos : 0 < 15 * (A * 21) - 12 * (B * 20) := by
          nlinarith [mul_le_mul_of_nonneg_left hBA (by norm_num : (0 : ℝ) ≤ 20)]
        exact hpos.ne'
      have hMnormal : A * 15 - B * 12 ≠ 0 := by
        have hpos : 0 < A * 15 - B * 12 := by linarith
        exact hpos.ne'
      have hplus : 1 + N / D = (35 * A - 30 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      have hminus : 1 - N / D = (15 * A - 12 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (6 / 35 : ℝ) * (1 + N / D) / (1 - N / D) =
        (10 * (A * 21) - 9 * (B * 20)) / E
      rw [hplus, hminus]
      field_simp [hD, hN, hP, hM, hP', hM', hMnormal, hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/4` orbit at `L = 6/35` from its
attracting fixed point `2/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_quarter_sub_twoFifths (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) - 2 / 5 =
      -(3 * (20 : ℝ) ^ n) / (5 * (25 * 21 ^ n - 21 * 20 ^ n)) := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_quarter]
  have hD : 25 * (21 : ℝ) ^ n - 21 * 20 ^ n ≠ 0 :=
    (sixThirtyFifthsQuarterDenominator_pos n).ne'
  rw [div_sub_div _ _ hD (by norm_num : (5 : ℝ) ≠ 0)]
  rw [div_eq_div_iff (mul_ne_zero hD (by norm_num))
    (mul_ne_zero (by norm_num) hD)]
  ring

/-- Every iterate from `1/4` at `L = 6/35` is positive and strictly below
the attracting fixed point `2/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_quarter_pos_and_lt_twoFifths (n : ℕ) :
    0 < (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) ∧
      (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) < 2 / 5 := by
  have hden := sixThirtyFifthsQuarterDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  rw [foldUpperArgMap_sixThirtyFifths_iterate_quarter]
  constructor
  · apply div_pos
    · nlinarith
    · exact hden
  · apply (div_lt_iff₀ hden).2
    nlinarith

/-- Factorisation of the displacement of the upper map at `L = 6/35` from
the identity: its fixed points are `2/5` and `3/7`. -/
lemma foldUpperArgMap_sixThirtyFifths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (6 / 35 : ℝ) x - x =
      (x - 2 / 5) * (x - 3 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The two fixed points of the upper map at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_twoFifths :
    foldUpperArgMap (6 / 35 : ℝ) (2 / 5) = 2 / 5 := by
  norm_num [foldUpperArgMap]

theorem foldUpperArgMap_sixThirtyFifths_threeSevenths :
    foldUpperArgMap (6 / 35 : ℝ) (3 / 7) = 3 / 7 := by
  norm_num [foldUpperArgMap]

/-- The zero-based orbit from `1/4` at `L = 6/35` is strictly increasing. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_quarter_lt_succ (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) <
      (foldUpperArgMap (6 / 35 : ℝ))^[n + 1] (1 / 4) := by
  have hrange := foldUpperArgMap_sixThirtyFifths_iterate_quarter_pos_and_lt_twoFifths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sixThirtyFifths_sub_self
    (x := (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4)) (by linarith [hrange.2])
  have hpos : 0 < (((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) - 2 / 5) *
      ((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) - 3 / 7) /
      (1 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4))) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith [hrange.2]) (by linarith [hrange.2])
    · linarith [hrange.2]
  linarith

/-- The whole orbit from `1/4` is strictly monotone as a sequence. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_quarter_strictMono :
    StrictMono (fun n : ℕ => (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact foldUpperArgMap_sixThirtyFifths_iterate_quarter_lt_succ n

/-- Geometric decay certificate: the shortfall from `2/5` is at most
`(3/20) * (20/21)^n`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_quarter_twoFifths_sub_le (n : ℕ) :
    2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) ≤
      (3 / 20) * ((20 : ℝ) / 21) ^ n := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_quarter_sub_twoFifths n
  have hD := sixThirtyFifthsQuarterDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hshort : 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) =
      (3 * (20 : ℝ) ^ n) / (5 * (25 * 21 ^ n - 21 * 20 ^ n)) := by
    rw [show 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) =
      -((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 4) - 2 / 5) by ring, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity :
    (0 : ℝ) < 5 * (25 * 21 ^ n - 21 * 20 ^ n))).2
  have hDlower : 4 * (21 : ℝ) ^ n ≤ 25 * 21 ^ n - 21 * 20 ^ n := by
    linarith
  have hrnonneg : (0 : ℝ) ≤ ((20 : ℝ) / 21) ^ n :=
    (pow_pos (by norm_num) n).le
  have hmul := mul_le_mul_of_nonneg_right hDlower hrnonneg
  have hprod : ((20 : ℝ) / 21) ^ n * 21 ^ n = 20 ^ n := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- First exact rational iterate certificate from `1/4` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_quarter_one :
    (foldUpperArgMap (6 / 35 : ℝ))^[1] (1 / 4) = 2 / 7 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_quarter]
  norm_num

/-- Second exact rational iterate certificate from `1/4` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_quarter_two :
    (foldUpperArgMap (6 / 35 : ℝ))^[2] (1 / 4) = 54 / 175 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_quarter]
  norm_num

/-- Third exact rational iterate certificate from `1/4` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_quarter_three :
    (foldUpperArgMap (6 / 35 : ℝ))^[3] (1 / 4) = 1374 / 4235 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_quarter]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixThirtyFifthsIterates
