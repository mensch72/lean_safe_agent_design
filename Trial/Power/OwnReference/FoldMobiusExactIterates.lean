import Trial.Power.OwnReference.FoldMobiusCrossRatio

/-!
# Exact iterates of two rational fold argument maps

The upper map at parameter `1/6` and the lower map at parameter `2/3`,
both started at zero, have closed forms coming from the eigenvalue pairs
`(1/2, 2/3)` and `(4/3, -1)` of their Möbius matrices (equivalently
`(3, 4)` and `(4, -3)` after clearing denominators).
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusExactIterates

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-- The denominator in the upper closed form is strictly positive. -/
lemma upperIterateDenominator_pos (n : ℕ) :
    0 < 3 * (4 : ℝ) ^ n - 2 * 3 ^ n := by
  have hpow : (3 : ℝ) ^ n ≤ 4 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hfour : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper map at `1/6`, iterated from zero, has an exact power formula. -/
theorem foldUpperArgMap_oneSixth_iterate_zero (n : ℕ) :
    (foldUpperArgMap (1 / 6 : ℝ))^[n] 0 =
      ((4 : ℝ) ^ n - 3 ^ n) / (3 * 4 ^ n - 2 * 3 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 4 ^ n
      let B : ℝ := 3 ^ n
      let D : ℝ := 3 * A - 2 * B
      let E : ℝ := 3 * (A * 4) - 2 * (B * 3)
      let N : ℝ := 2 * A - B
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (upperIterateDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (upperIterateDenominator_pos (n + 1)).ne'
      have hN : N ≠ 0 := by
        dsimp [N]
        linarith
      have heq : 1 - (A - B) / D = N / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (1 / 6 : ℝ) * (1 + (A - B) / D) / (1 - (A - B) / D) =
        (A * 4 - B * 3) / E
      rw [heq]
      field_simp [hD, hN, hE]
      dsimp [D, N, E]
      ring

/-- The denominator in the lower closed form is strictly positive. -/
lemma lowerIterateDenominator_pos (n : ℕ) :
    0 < 6 * (4 : ℝ) ^ n + (-3) ^ n := by
  have hpow : (3 : ℝ) ^ n ≤ 4 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hfour : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  have habs : |(-3 : ℝ) ^ n| = 3 ^ n := by
    rw [abs_pow]
    norm_num
  have hneg := neg_abs_le ((-3 : ℝ) ^ n)
  rw [habs] at hneg
  linarith

/-- The lower map at `2/3`, iterated from zero, has an exact power formula. -/
theorem foldLowerArgMap_twoThirds_iterate_zero (n : ℕ) :
    (foldLowerArgMap (2 / 3 : ℝ))^[n] 0 =
      2 * ((4 : ℝ) ^ n - (-3) ^ n) / (6 * 4 ^ n + (-3) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 4 ^ n
      let C : ℝ := (-3) ^ n
      let D : ℝ := 6 * A + C
      let E : ℝ := 6 * (A * 4) + C * (-3)
      let N : ℝ := 8 * A - C
      have hA : 0 < A := by simp [A, pow_pos]
      have habs : |C| = (3 : ℝ) ^ n := by
        simp [C, abs_pow]
      have hpow : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hCA : C ≤ A := by
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (lowerIterateDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (lowerIterateDenominator_pos (n + 1)).ne'
      have hN : N ≠ 0 := by
        dsimp [N]
        linarith
      have heq : 1 + 2 * (A - C) / D = N / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D, N]
        ring
      change (2 / 3 : ℝ) * (1 - 2 * (A - C) / D) /
          (1 + 2 * (A - C) / D) =
        2 * (A * 4 - C * (-3)) / E
      rw [heq]
      field_simp [hD, hN, hE]
      dsimp [D, N, E]
      ring

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusExactIterates
