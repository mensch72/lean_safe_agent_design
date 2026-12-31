import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Exact iterates of the upper fold argument map at `L = 2/15`

The Möbius matrix of `foldUpperArgMap (2/15)` has eigenvalues `4/5` and
`1/3`.  Clearing denominators gives the integer powers `12^n` and `5^n` in
the closed form below.  The orbit starts at zero, stays nonnegative and
remains strictly below the smaller fixed point `1/5`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwoFifteenthsIterates

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-- The denominator of the `L = 2/15` closed form is strictly positive. -/
lemma twoFifteenthsIterateDenominator_pos (n : ℕ) :
    0 < 10 * (12 : ℝ) ^ n - 3 * 5 ^ n := by
  have hpow : (5 : ℝ) ^ n ≤ 12 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have htwelve : (0 : ℝ) < 12 ^ n := pow_pos (by norm_num) n
  linarith

/-- The numerator of the `L = 2/15` closed form is nonnegative. -/
lemma twoFifteenthsIterateNumerator_nonneg (n : ℕ) :
    0 ≤ 2 * ((12 : ℝ) ^ n - 5 ^ n) := by
  have hpow : (5 : ℝ) ^ n ≤ 12 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith

/-- The upper fold argument map at the fresh parameter `2/15`, iterated from
zero, has an exact power formula. -/
theorem foldUpperArgMap_twoFifteenths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (2 / 15 : ℝ))^[n] 0 =
      2 * ((12 : ℝ) ^ n - 5 ^ n) / (10 * 12 ^ n - 3 * 5 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 12 ^ n
      let B : ℝ := 5 ^ n
      let D : ℝ := 10 * A - 3 * B
      let E : ℝ := 10 * (A * 12) - 3 * (B * 5)
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (twoFifteenthsIterateDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (twoFifteenthsIterateDenominator_pos (n + 1)).ne'
      have hN : 8 * A - B ≠ 0 := by
        have hpos : 0 < 8 * A - B := by linarith
        exact hpos.ne'
      have hN' : A * 8 - B ≠ 0 := by
        have hEq : A * 8 - B = 8 * A - B := by ring
        rw [hEq]
        exact hN
      have hplus : 1 + 2 * (A - B) / D = (12 * A - 5 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 2 * (A - B) / D = (8 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (2 / 15 : ℝ) * (1 + 2 * (A - B) / D) /
          (1 - 2 * (A - B) / D) = 2 * (A * 12 - B * 5) / E
      rw [hplus, hminus]
      field_simp [hD, hN, hN', hE]
      dsimp [D, E]
      ring

/-- Every iterate from zero is nonnegative. -/
lemma foldUpperArgMap_twoFifteenths_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldUpperArgMap (2 / 15 : ℝ))^[n] 0 := by
  rw [foldUpperArgMap_twoFifteenths_iterate_zero]
  exact div_nonneg (twoFifteenthsIterateNumerator_nonneg n)
    (twoFifteenthsIterateDenominator_pos n).le

/-- Every iterate from zero lies strictly below the smaller fixed point
`1/5`; in particular, no iterate reaches the pole at `1`. -/
lemma foldUpperArgMap_twoFifteenths_iterate_zero_lt_oneFifth (n : ℕ) :
    (foldUpperArgMap (2 / 15 : ℝ))^[n] 0 < 1 / 5 := by
  rw [foldUpperArgMap_twoFifteenths_iterate_zero]
  apply (div_lt_iff₀ (twoFifteenthsIterateDenominator_pos n)).2
  have hfive : (0 : ℝ) < 5 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- The first exact rational iterate certificate. -/
theorem foldUpperArgMap_twoFifteenths_iterate_one :
    (foldUpperArgMap (2 / 15 : ℝ))^[1] 0 = 2 / 15 := by
  rw [foldUpperArgMap_twoFifteenths_iterate_zero]
  norm_num

/-- The second exact rational iterate certificate. -/
theorem foldUpperArgMap_twoFifteenths_iterate_two :
    (foldUpperArgMap (2 / 15 : ℝ))^[2] 0 = 34 / 195 := by
  rw [foldUpperArgMap_twoFifteenths_iterate_zero]
  norm_num

/-- The third exact rational iterate certificate. -/
theorem foldUpperArgMap_twoFifteenths_iterate_three :
    (foldUpperArgMap (2 / 15 : ℝ))^[3] 0 = 458 / 2415 := by
  rw [foldUpperArgMap_twoFifteenths_iterate_zero]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusTwoFifteenthsIterates
