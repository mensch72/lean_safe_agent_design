import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Fresh exact iterates of the fold argument maps at `L = 6/35` and `L = 4/21`

This file records two fresh rational slices of the fold argument maps of
`FoldThresholdMobiusAlgebra`.

* The upper map at `L = 6/35` has Möbius eigenvalues `3/5` and `4/7`; clearing
  denominators gives the integer powers `21^n` and `20^n`.  Its attracting
  fixed point is `2/5` and its repelling fixed point is `3/7`.  We treat the
  zero start and the fresh interior start `1/5`.
* The lower map at `L = 4/21` has eigenvalues `8/7` and `-1/3`, giving the
  powers `24^n` and `(-7)^n`.  Its attracting fixed point is `1/7` and its
  repelling fixed point is `-4/3`.  Again we treat the zero start and the fresh
  start `1/2`; the negative eigenvalue makes the orbit oscillate about `1/7`.

Each orbit gets a positive-denominator certificate, exact rational first
values, an exact displacement from the attracting fixed point, geometric
decay and range/parity oscillation certificates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusSixThirtyFifthsFourTwentyFirsts

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 6/35` -/

/-- The denominator of the `L = 6/35` zero-start closed form is positive. -/
lemma sixThirtyFifthsUpperDenominator_pos (n : ℕ) :
    0 < 15 * (21 : ℝ) ^ n - 14 * 20 ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  linarith

/-- The denominator of the `L = 6/35`, start-`1/5` closed form is positive. -/
lemma sixThirtyFifthsUpperOneFifthDenominator_pos (n : ℕ) :
    0 < 40 * (21 : ℝ) ^ n - 35 * 20 ^ n := by
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at the fresh parameter `6/35` fixes `2/5`. -/
theorem foldUpperArgMap_sixThirtyFifths_twoFifths :
    foldUpperArgMap (6 / 35 : ℝ) (2 / 5) = 2 / 5 := by
  unfold foldUpperArgMap
  norm_num

/-- The upper fold argument map at the fresh parameter `6/35` fixes `3/7`. -/
theorem foldUpperArgMap_sixThirtyFifths_threeSevenths :
    foldUpperArgMap (6 / 35 : ℝ) (3 / 7) = 3 / 7 := by
  unfold foldUpperArgMap
  norm_num

/-- Factorisation of the displacement of the upper map at `L = 6/35` from the
identity: its fixed points are `2/5` and `3/7`. -/
lemma foldUpperArgMap_sixThirtyFifths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (6 / 35 : ℝ) x - x =
      (x - 2 / 5) * (x - 3 / 7) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The upper fold argument map at the fresh parameter `6/35`, iterated from
zero, has an exact power formula with powers `21^n` and `20^n`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 =
      6 * ((21 : ℝ) ^ n - 20 ^ n) / (15 * 21 ^ n - 14 * 20 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 21 ^ n
      let B : ℝ := 20 ^ n
      let D : ℝ := 15 * A - 14 * B
      let E : ℝ := 15 * (A * 21) - 14 * (B * 20)
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (sixThirtyFifthsUpperDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sixThirtyFifthsUpperDenominator_pos (n + 1)).ne'
      have hM : 9 * A - 8 * B ≠ 0 := by
        have hpos : 0 < 9 * A - 8 * B := by linarith
        exact hpos.ne'
      have hM' : A * 9 - B * 8 ≠ 0 := by
        have hpos : 0 < A * 9 - B * 8 := by linarith
        exact hpos.ne'
      have hplus : 1 + 6 * (A - B) / D = (21 * A - 20 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 6 * (A - B) / D = (9 * A - 8 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (6 / 35 : ℝ) * (1 + 6 * (A - B) / D) /
          (1 - 6 * (A - B) / D) =
        6 * (A * 21 - B * 20) / E
      rw [hplus, hminus]
      field_simp [hD, hM, hM', hE]
      dsimp [D, E]
      ring

/-- The upper fold argument map at `6/35`, started at the fresh interior point
`1/5`, has an exact power formula with powers `21^n` and `20^n`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_oneFifth (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) =
      (16 * (21 : ℝ) ^ n - 15 * 20 ^ n) /
        (40 * 21 ^ n - 35 * 20 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 21 ^ n
      let B : ℝ := 20 ^ n
      let D : ℝ := 40 * A - 35 * B
      let E : ℝ := 40 * (A * 21) - 35 * (B * 20)
      have hA : 0 < A := by simp [A, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using
          (sixThirtyFifthsUpperOneFifthDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (sixThirtyFifthsUpperOneFifthDenominator_pos (n + 1)).ne'
      have hM : 24 * A - 20 * B ≠ 0 := by
        have hpos : 0 < 24 * A - 20 * B := by linarith
        exact hpos.ne'
      have hM' : A * 24 - B * 20 ≠ 0 := by
        have hpos : 0 < A * 24 - B * 20 := by linarith
        exact hpos.ne'
      have hplus : 1 + (16 * A - 15 * B) / D =
          (56 * A - 50 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (16 * A - 15 * B) / D =
          (24 * A - 20 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (6 / 35 : ℝ) * (1 + (16 * A - 15 * B) / D) /
          (1 - (16 * A - 15 * B) / D) =
        (16 * (A * 21) - 15 * (B * 20)) / E
      rw [hplus, hminus]
      field_simp [hD, hM, hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 6/35`, zero-start orbit from its attracting
fixed point `2/5`: every iterate lies below `2/5` by the stated positive
amount. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_zero_sub_twoFifths (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 - 2 / 5 =
      -(2 * (20 : ℝ) ^ n) / (5 * (15 * 21 ^ n - 14 * 20 ^ n)) := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_zero]
  have hD : 15 * (21 : ℝ) ^ n - 14 * 20 ^ n ≠ 0 :=
    (sixThirtyFifthsUpperDenominator_pos n).ne'
  have hD' : (21 : ℝ) ^ n * 15 - (20 : ℝ) ^ n * 14 ≠ 0 := by
    rw [show (21 : ℝ) ^ n * 15 - (20 : ℝ) ^ n * 14 =
      15 * 21 ^ n - 14 * 20 ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Exact displacement of the `L = 6/35`, start-`1/5` orbit from its attracting
fixed point `2/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_sub_twoFifths (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) - 2 / 5 =
      -(20 : ℝ) ^ n / (40 * 21 ^ n - 35 * 20 ^ n) := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_oneFifth]
  have hD : 40 * (21 : ℝ) ^ n - 35 * 20 ^ n ≠ 0 :=
    (sixThirtyFifthsUpperOneFifthDenominator_pos n).ne'
  have hD' : (21 : ℝ) ^ n * 40 - (20 : ℝ) ^ n * 35 ≠ 0 := by
    rw [show (21 : ℝ) ^ n * 40 - (20 : ℝ) ^ n * 35 =
      40 * 21 ^ n - 35 * 20 ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Every iterate from zero at `L = 6/35` is nonnegative. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_zero]
  apply div_nonneg
  · have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith
  · exact (sixThirtyFifthsUpperDenominator_pos n).le

/-- Every iterate from zero at `L = 6/35` lies strictly below the attracting
fixed point `2/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_zero_lt_twoFifths (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 < 2 / 5 := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_zero_sub_twoFifths n
  have hD := sixThirtyFifthsUpperDenominator_pos n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have hneg : -(2 * (20 : ℝ) ^ n) /
      (5 * (15 * 21 ^ n - 14 * 20 ^ n)) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Every iterate from `1/5` at `L = 6/35` lies strictly below the attracting
fixed point `2/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_lt_twoFifths (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) < 2 / 5 := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_sub_twoFifths n
  have hD := sixThirtyFifthsUpperOneFifthDenominator_pos n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have hneg : -((20 : ℝ) ^ n) / (40 * 21 ^ n - 35 * 20 ^ n) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact hD
  linarith

/-- Every iterate from `1/5` at `L = 6/35` is at least `1/5`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_ge_oneFifth (n : ℕ) :
    (1 / 5 : ℝ) ≤ (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_sub_twoFifths n
  have hD := sixThirtyFifthsUpperOneFifthDenominator_pos n
  have hpow : (20 : ℝ) ^ n ≤ 21 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h20 : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have hden : (0 : ℝ) < 40 * 21 ^ n - 35 * 20 ^ n := hD
  have hle : (20 : ℝ) ^ n / (40 * 21 ^ n - 35 * 20 ^ n) ≤ 1 / 5 := by
    rw [div_le_iff₀ hden]
    nlinarith
  have hsub' : (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) - 2 / 5 =
      -((20 : ℝ) ^ n / (40 * 21 ^ n - 35 * 20 ^ n)) := by
    rw [hsub]
    ring
  linarith

/-- The zero-start orbit of the upper map at `L = 6/35` is strictly
increasing. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 <
      (foldUpperArgMap (6 / 35 : ℝ))^[n + 1] 0 := by
  have hlt := foldUpperArgMap_sixThirtyFifths_iterate_zero_lt_twoFifths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sixThirtyFifths_sub_self
    (x := (foldUpperArgMap (6 / 35 : ℝ))^[n] 0) (by linarith)
  have hpos : 0 < ((foldUpperArgMap (6 / 35 : ℝ))^[n] 0 - 2 / 5) *
      ((foldUpperArgMap (6 / 35 : ℝ))^[n] 0 - 3 / 7) /
      (1 - (foldUpperArgMap (6 / 35 : ℝ))^[n] 0) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- The start-`1/5` orbit of the upper map at `L = 6/35` is strictly
increasing. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_lt_succ (n : ℕ) :
    (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) <
      (foldUpperArgMap (6 / 35 : ℝ))^[n + 1] (1 / 5) := by
  have hlt := foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_lt_twoFifths n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_sixThirtyFifths_sub_self
    (x := (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5)) (by linarith)
  have hpos : 0 < ((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) - 2 / 5) *
      ((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) - 3 / 7) /
      (1 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5)) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- Geometric decay certificate for the zero-start orbit at `L = 6/35`: the
shortfall from the attracting fixed point `2/5` is at most
`(2/5) (20/21)^n`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_zero_twoFifths_sub_le (n : ℕ) :
    2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 ≤
      (2 / 5) * ((20 : ℝ) / 21) ^ n := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_zero_sub_twoFifths n
  have hD := sixThirtyFifthsUpperDenominator_pos n
  have hpow : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  have hDge : (21 : ℝ) ^ n ≤ 15 * 21 ^ n - 14 * 20 ^ n := by
    have hle : (20 : ℝ) ^ n ≤ 21 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    linarith
  have hshort : 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 =
      2 * (20 : ℝ) ^ n / (5 * (15 * 21 ^ n - 14 * 20 ^ n)) := by
    have hneg : 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] 0 =
        -((foldUpperArgMap (6 / 35 : ℝ))^[n] 0 - 2 / 5) := by ring
    rw [hneg, hsub]
    ring
  rw [hshort]
  calc
    2 * (20 : ℝ) ^ n / (5 * (15 * 21 ^ n - 14 * 20 ^ n))
        ≤ 2 * (20 : ℝ) ^ n / (5 * 21 ^ n) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · positivity
      · nlinarith
    _ = (2 / 5) * ((20 : ℝ) / 21) ^ n := by
      rw [div_pow]
      have h21 : (21 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h21]

/-- Geometric decay certificate for the start-`1/5` orbit at `L = 6/35`: the
shortfall from the attracting fixed point `2/5` is at most
`(1/5) (20/21)^n`. -/
lemma foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_twoFifths_sub_le
    (n : ℕ) :
    2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) ≤
      (1 / 5) * ((20 : ℝ) / 21) ^ n := by
  have hsub := foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_sub_twoFifths n
  have hD := sixThirtyFifthsUpperOneFifthDenominator_pos n
  have hpow : (0 : ℝ) < 20 ^ n := pow_pos (by norm_num) n
  have h21 : (0 : ℝ) < 21 ^ n := pow_pos (by norm_num) n
  have hDge : 5 * (21 : ℝ) ^ n ≤ 40 * 21 ^ n - 35 * 20 ^ n := by
    have hle : (20 : ℝ) ^ n ≤ 21 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    linarith
  have hshort : 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) =
      (20 : ℝ) ^ n / (40 * 21 ^ n - 35 * 20 ^ n) := by
    have hneg : 2 / 5 - (foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) =
        -((foldUpperArgMap (6 / 35 : ℝ))^[n] (1 / 5) - 2 / 5) := by ring
    rw [hneg, hsub]
    ring
  rw [hshort]
  calc
    (20 : ℝ) ^ n / (40 * 21 ^ n - 35 * 20 ^ n)
        ≤ (20 : ℝ) ^ n / (5 * 21 ^ n) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · positivity
      · exact hDge
    _ = (1 / 5) * ((20 : ℝ) / 21) ^ n := by
      rw [div_pow]
      have h21 : (21 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h21]

/-- First exact rational iterate certificate from zero at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_zero_one :
    (foldUpperArgMap (6 / 35 : ℝ))^[1] 0 = 6 / 35 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate from zero at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_zero_two :
    (foldUpperArgMap (6 / 35 : ℝ))^[2] 0 = 246 / 1015 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate from zero at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_zero_three :
    (foldUpperArgMap (6 / 35 : ℝ))^[3] 0 = 7566 / 26915 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_zero]
  norm_num

/-- First exact rational iterate certificate from `1/5` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_one :
    (foldUpperArgMap (6 / 35 : ℝ))^[1] (1 / 5) = 9 / 35 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_oneFifth]
  norm_num

/-- Second exact rational iterate certificate from `1/5` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_two :
    (foldUpperArgMap (6 / 35 : ℝ))^[2] (1 / 5) = 132 / 455 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_oneFifth]
  norm_num

/-- Third exact rational iterate certificate from `1/5` at `L = 6/35`. -/
theorem foldUpperArgMap_sixThirtyFifths_iterate_oneFifth_three :
    (foldUpperArgMap (6 / 35 : ℝ))^[3] (1 / 5) = 3522 / 11305 := by
  rw [foldUpperArgMap_sixThirtyFifths_iterate_oneFifth]
  norm_num

/-! ## The lower map at the fresh parameter `L = 4/21` -/

/-- The absolute value of `(-7)^n` is `7^n`. -/
lemma abs_negSevenPow (n : ℕ) : |(-7 : ℝ) ^ n| = (7 : ℝ) ^ n := by
  rw [abs_pow]
  norm_num

/-- The alternating power `(-7)^n` is at least `-7^n`. -/
lemma negSevenPow_ge_neg_sevenPow (n : ℕ) :
    -((7 : ℝ) ^ n) ≤ (-7) ^ n := by
  have h := neg_abs_le ((-7 : ℝ) ^ n)
  rwa [abs_negSevenPow n] at h

/-- The alternating power `(-7)^n` is at most `7^n`. -/
lemma negSevenPow_le_sevenPow (n : ℕ) :
    (-7 : ℝ) ^ n ≤ (7 : ℝ) ^ n := by
  have h := le_abs_self ((-7 : ℝ) ^ n)
  rwa [abs_negSevenPow n] at h

/-- The alternating power `(-7)^n` is at least `-24^n`. -/
lemma negSevenPow_ge_neg_twentyFourPow (n : ℕ) :
    -((24 : ℝ) ^ n) ≤ (-7) ^ n := by
  have h1 := negSevenPow_ge_neg_sevenPow n
  have h2 : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith

/-- The alternating power `(-7)^n` is at most `24^n`. -/
lemma negSevenPow_le_twentyFourPow (n : ℕ) :
    (-7 : ℝ) ^ n ≤ (24 : ℝ) ^ n := by
  have h1 := negSevenPow_le_sevenPow n
  have h2 : (7 : ℝ) ^ n ≤ 24 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  linarith

/-- The denominator of the `L = 4/21` zero-start closed form is positive. -/
lemma fourTwentyFirstsLowerDenominator_pos (n : ℕ) :
    0 < 28 * (24 : ℝ) ^ n + 3 * (-7) ^ n := by
  have hge := negSevenPow_ge_neg_twentyFourPow n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  linarith

/-- The denominator of the `L = 4/21`, start-`1/2` closed form is positive. -/
lemma fourTwentyFirstsLowerHalfDenominator_pos (n : ℕ) :
    0 < 77 * (24 : ℝ) ^ n - 15 * (-7) ^ n := by
  have hle := negSevenPow_le_twentyFourPow n
  have h24 : (0 : ℝ) < 24 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `L = 4/21` fixes `1/7`. -/
theorem foldLowerArgMap_fourTwentyFirsts_oneSeventh :
    foldLowerArgMap (4 / 21 : ℝ) (1 / 7) = 1 / 7 := by
  unfold foldLowerArgMap
  norm_num

/-- The lower fold argument map at `L = 4/21` fixes `-4/3`. -/
theorem foldLowerArgMap_fourTwentyFirsts_negFourThirds :
    foldLowerArgMap (4 / 21 : ℝ) (-4 / 3 : ℝ) = -4 / 3 := by
  unfold foldLowerArgMap
  norm_num

/-- Factorisation of the displacement of the lower map at `L = 4/21` from the
identity: its fixed points are `1/7` and `-4/3`. -/
lemma foldLowerArgMap_fourTwentyFirsts_sub_self {x : ℝ} (hx : x ≠ -1) :
    foldLowerArgMap (4 / 21 : ℝ) x - x =
      -((x - 1 / 7) * (x + 4 / 3)) / (1 + x) := by
  unfold foldLowerArgMap
  have h1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  field_simp [h1]
  ring

/-- The lower fold argument map at `4/21`, iterated from zero, has an exact
power formula with powers `24^n` and the alternating `(-7)^n`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_zero (n : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[n] 0 =
      4 * ((24 : ℝ) ^ n - (-7) ^ n) /
        (28 * 24 ^ n + 3 * (-7) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 24 ^ n
      let C : ℝ := (-7) ^ n
      let D : ℝ := 28 * A + 3 * C
      let E : ℝ := 28 * (A * 24) + 3 * (C * (-7))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        simpa [A] using negSevenPow_le_twentyFourPow n
      have hC_ge : -A ≤ C := by
        simpa [A] using negSevenPow_ge_neg_twentyFourPow n
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (fourTwentyFirstsLowerDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (fourTwentyFirstsLowerDenominator_pos (n + 1)).ne'
      have hP : 24 * A + 7 * C ≠ 0 := by
        have hpos : 0 < 24 * A + 7 * C := by linarith
        exact hpos.ne'
      have hM : 32 * A - C ≠ 0 := by
        have hpos : 0 < 32 * A - C := by linarith
        exact hpos.ne'
      have hP' : A * 24 + C * 7 ≠ 0 := by
        have hpos : 0 < A * 24 + C * 7 := by linarith
        exact hpos.ne'
      have hM' : A * 32 - C ≠ 0 := by
        have hpos : 0 < A * 32 - C := by linarith
        exact hpos.ne'
      have hminus : 1 - 4 * (A - C) / D = (24 * A + 7 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hplus : 1 + 4 * (A - C) / D = (32 * A - C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (4 / 21 : ℝ) * (1 - 4 * (A - C) / D) /
          (1 + 4 * (A - C) / D) =
        4 * (A * 24 - C * (-7)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- The lower fold argument map at `4/21`, started at `1/2`, has an exact
power formula with powers `24^n` and the alternating `(-7)^n`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_half (n : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) =
      (11 * (24 : ℝ) ^ n + 20 * (-7) ^ n) /
        (77 * 24 ^ n - 15 * (-7) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 24 ^ n
      let C : ℝ := (-7) ^ n
      let D : ℝ := 77 * A - 15 * C
      let E : ℝ := 77 * (A * 24) - 15 * (C * (-7))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        simpa [A] using negSevenPow_le_twentyFourPow n
      have hC_ge : -A ≤ C := by
        simpa [A] using negSevenPow_ge_neg_twentyFourPow n
      have hD : D ≠ 0 := by
        simpa [D, A, C] using
          (fourTwentyFirstsLowerHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (fourTwentyFirstsLowerHalfDenominator_pos (n + 1)).ne'
      have hP : 66 * A - 35 * C ≠ 0 := by
        have hpos : 0 < 66 * A - 35 * C := by linarith
        exact hpos.ne'
      have hM : 88 * A + 5 * C ≠ 0 := by
        have hpos : 0 < 88 * A + 5 * C := by linarith
        exact hpos.ne'
      have hP' : A * 66 - C * 35 ≠ 0 := by
        have hpos : 0 < A * 66 - C * 35 := by linarith
        exact hpos.ne'
      have hM' : A * 88 + C * 5 ≠ 0 := by
        have hpos : 0 < A * 88 + C * 5 := by linarith
        exact hpos.ne'
      have hminus : 1 - (11 * A + 20 * C) / D =
          (66 * A - 35 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hplus : 1 + (11 * A + 20 * C) / D =
          (88 * A + 5 * C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (4 / 21 : ℝ) * (1 - (11 * A + 20 * C) / D) /
          (1 + (11 * A + 20 * C) / D) =
        (11 * (A * 24) + 20 * (C * (-7))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 4/21`, zero-start orbit from its attracting
fixed point `1/7`; the sign alternates with the parity of `n`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_sub_oneSeventh (n : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[n] 0 - 1 / 7 =
      -(31 * (-7 : ℝ) ^ n) /
        (7 * (28 * 24 ^ n + 3 * (-7) ^ n)) := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_zero]
  have hD : 28 * (24 : ℝ) ^ n + 3 * (-7) ^ n ≠ 0 :=
    (fourTwentyFirstsLowerDenominator_pos n).ne'
  have hD' : (24 : ℝ) ^ n * 28 + (-7) ^ n * 3 ≠ 0 := by
    rw [show (24 : ℝ) ^ n * 28 + (-7) ^ n * 3 =
      28 * 24 ^ n + 3 * (-7) ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Exact displacement of the `L = 4/21`, start-`1/2` orbit from its
attracting fixed point `1/7`; the sign alternates with the parity of `n`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_sub_oneSeventh (n : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) - 1 / 7 =
      155 * (-7 : ℝ) ^ n /
        (7 * (77 * 24 ^ n - 15 * (-7) ^ n)) := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_half]
  have hD : 77 * (24 : ℝ) ^ n - 15 * (-7) ^ n ≠ 0 :=
    (fourTwentyFirstsLowerHalfDenominator_pos n).ne'
  have hD' : (24 : ℝ) ^ n * 77 - (-7) ^ n * 15 ≠ 0 := by
    rw [show (24 : ℝ) ^ n * 77 - (-7) ^ n * 15 =
      77 * 24 ^ n - 15 * (-7) ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Every iterate from zero at `L = 4/21` is nonnegative. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldLowerArgMap (4 / 21 : ℝ))^[n] 0 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_zero]
  apply div_nonneg
  · have hle := negSevenPow_le_twentyFourPow n
    nlinarith
  · exact (fourTwentyFirstsLowerDenominator_pos n).le

/-- Even iterates from zero at `L = 4/21` lie strictly below the attracting
fixed point `1/7`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_even_lt_oneSeventh
    (k : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[2 * k] 0 < 1 / 7 := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_zero_sub_oneSeventh (2 * k)
  have hC : (0 : ℝ) < (-7 : ℝ) ^ (2 * k) := by
    have hrewrite : (-7 : ℝ) ^ (2 * k) = (49 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := fourTwentyFirstsLowerDenominator_pos (2 * k)
  have hneg : -(31 * (-7 : ℝ) ^ (2 * k)) /
      (7 * (28 * 24 ^ (2 * k) + 3 * (-7) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from zero at `L = 4/21` lie strictly above the attracting
fixed point `1/7`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_odd_gt_oneSeventh
    (k : ℕ) :
    1 / 7 < (foldLowerArgMap (4 / 21 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_zero_sub_oneSeventh (2 * k + 1)
  have hC : (-7 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-7 : ℝ) ^ (2 * k) = (49 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (49 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := fourTwentyFirstsLowerDenominator_pos (2 * k + 1)
  have hpos : 0 < -(31 * (-7 : ℝ) ^ (2 * k + 1)) /
      (7 * (28 * 24 ^ (2 * k + 1) + 3 * (-7) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Even iterates from `1/2` at `L = 4/21` lie strictly above the attracting
fixed point `1/7`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_even_gt_oneSeventh
    (k : ℕ) :
    1 / 7 < (foldLowerArgMap (4 / 21 : ℝ))^[2 * k] (1 / 2) := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_half_sub_oneSeventh (2 * k)
  have hC : (0 : ℝ) < (-7 : ℝ) ^ (2 * k) := by
    have hrewrite : (-7 : ℝ) ^ (2 * k) = (49 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := fourTwentyFirstsLowerHalfDenominator_pos (2 * k)
  have hpos : 0 < 155 * (-7 : ℝ) ^ (2 * k) /
      (7 * (77 * 24 ^ (2 * k) - 15 * (-7) ^ (2 * k))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Odd iterates from `1/2` at `L = 4/21` lie strictly below the attracting
fixed point `1/7`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_odd_lt_oneSeventh
    (k : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[2 * k + 1] (1 / 2) < 1 / 7 := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_half_sub_oneSeventh (2 * k + 1)
  have hC : (-7 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-7 : ℝ) ^ (2 * k) = (49 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (49 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := fourTwentyFirstsLowerHalfDenominator_pos (2 * k + 1)
  have hneg : 155 * (-7 : ℝ) ^ (2 * k + 1) /
      (7 * (77 * 24 ^ (2 * k + 1) - 15 * (-7) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- Absolute displacement bound for the zero-start orbit at `L = 4/21`:
the deviation from the attracting fixed point `1/7` is at most
`(31/175) (7/24)^n`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_oneSeventh_abs_le
    (n : ℕ) :
    |(foldLowerArgMap (4 / 21 : ℝ))^[n] 0 - 1 / 7| ≤
      (31 / 175) * ((7 : ℝ) / 24) ^ n := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_zero_sub_oneSeventh n
  have hD := fourTwentyFirstsLowerDenominator_pos n
  have hCge := negSevenPow_ge_neg_twentyFourPow n
  have hDge : 25 * (24 : ℝ) ^ n ≤ 28 * 24 ^ n + 3 * (-7) ^ n := by
    linarith
  rw [hsub]
  have habsC : |(-7 : ℝ) ^ n| = (7 : ℝ) ^ n := abs_negSevenPow n
  have hdenpos : (0 : ℝ) < 7 * (28 * 24 ^ n + 3 * (-7) ^ n) :=
    mul_pos (by norm_num) hD
  calc
    |-(31 * (-7 : ℝ) ^ n) / (7 * (28 * 24 ^ n + 3 * (-7) ^ n))|
        = 31 * (7 : ℝ) ^ n / (7 * (28 * 24 ^ n + 3 * (-7) ^ n)) := by
      rw [abs_div, abs_neg, abs_mul, habsC, abs_of_pos hdenpos]
      norm_num
    _ ≤ 31 * (7 : ℝ) ^ n / (7 * (25 * 24 ^ n)) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · positivity
      · nlinarith [hDge]
    _ = (31 / 175) * ((7 : ℝ) / 24) ^ n := by
      rw [div_pow]
      have h24 : (24 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h24]
      norm_num

/-- However far the zero-start orbit at `L = 4/21` goes, it stays below
`8/25`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_zero_le_eightTwentyFifths
    (n : ℕ) :
    (foldLowerArgMap (4 / 21 : ℝ))^[n] 0 ≤ 8 / 25 := by
  have hbound :=
    foldLowerArgMap_fourTwentyFirsts_iterate_zero_oneSeventh_abs_le n
  have hpowle : ((7 : ℝ) / 24) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hmul : (31 / 175) * ((7 : ℝ) / 24) ^ n ≤ 31 / 175 := by
    simpa using mul_le_mul_of_nonneg_left hpowle
      (by norm_num : (0 : ℝ) ≤ 31 / 175)
  have hle : (foldLowerArgMap (4 / 21 : ℝ))^[n] 0 - 1 / 7 ≤ 31 / 175 :=
    (abs_le.mp (le_trans hbound hmul)).2
  linarith

/-- Absolute displacement bound for the start-`1/2` orbit at `L = 4/21`:
the deviation from the attracting fixed point `1/7` is at most
`(1/2) (7/24)^n`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_oneSeventh_abs_le
    (n : ℕ) :
    |(foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) - 1 / 7| ≤
      (1 / 2) * ((7 : ℝ) / 24) ^ n := by
  have hsub :=
    foldLowerArgMap_fourTwentyFirsts_iterate_half_sub_oneSeventh n
  have hD := fourTwentyFirstsLowerHalfDenominator_pos n
  have hCle := negSevenPow_le_twentyFourPow n
  have hDge : 62 * (24 : ℝ) ^ n ≤ 77 * 24 ^ n - 15 * (-7) ^ n := by
    linarith
  have hdenpos : (0 : ℝ) < 7 * (77 * 24 ^ n - 15 * (-7) ^ n) :=
    mul_pos (by norm_num) hD
  rw [hsub]
  calc
    |155 * (-7 : ℝ) ^ n / (7 * (77 * 24 ^ n - 15 * (-7) ^ n))|
        = 155 * (7 : ℝ) ^ n / (7 * (77 * 24 ^ n - 15 * (-7) ^ n)) := by
      rw [abs_div, abs_mul, abs_negSevenPow, abs_of_pos hdenpos]
      norm_num
    _ ≤ 155 * (7 : ℝ) ^ n / (7 * (62 * 24 ^ n)) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · positivity
      · nlinarith [hDge]
    _ = (155 / 434) * ((7 : ℝ) / 24) ^ n := by
      rw [div_pow]
      have h24 : (24 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h24]
      norm_num
    _ ≤ (1 / 2) * ((7 : ℝ) / 24) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num

/-- Range certificate for the start-`1/2` orbit at `L = 4/21`: every iterate
lies in `[-5/14, 9/14]`, hence never reaches the lower pole `-1`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_range (n : ℕ) :
    -(5 / 14 : ℝ) ≤ (foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) ∧
      (foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) ≤ 9 / 14 := by
  have hbound :=
    foldLowerArgMap_fourTwentyFirsts_iterate_half_oneSeventh_abs_le n
  have hpowle : ((7 : ℝ) / 24) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hmul : (1 / 2) * ((7 : ℝ) / 24) ^ n ≤ 1 / 2 := by
    simpa using mul_le_mul_of_nonneg_left hpowle
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hle := abs_le.mp (le_trans hbound hmul)
  constructor <;> linarith

/-- Every iterate from `1/2` at `L = 4/21` stays strictly above the pole
`-1`. -/
lemma foldLowerArgMap_fourTwentyFirsts_iterate_half_gt_negOne (n : ℕ) :
    -1 < (foldLowerArgMap (4 / 21 : ℝ))^[n] (1 / 2) := by
  have h := (foldLowerArgMap_fourTwentyFirsts_iterate_half_range n).1
  linarith

/-- First exact rational iterate certificate from zero at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_zero_one :
    (foldLowerArgMap (4 / 21 : ℝ))^[1] 0 = 4 / 21 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate from zero at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_zero_two :
    (foldLowerArgMap (4 / 21 : ℝ))^[2] 0 = 68 / 525 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate from zero at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_zero_three :
    (foldLowerArgMap (4 / 21 : ℝ))^[3] 0 = 1828 / 12453 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_zero]
  norm_num

/-- First exact rational iterate certificate from `1/2` at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_half_one :
    (foldLowerArgMap (4 / 21 : ℝ))^[1] (1 / 2) = 4 / 63 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_half]
  norm_num

/-- Second exact rational iterate certificate from `1/2` at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_half_two :
    (foldLowerArgMap (4 / 21 : ℝ))^[2] (1 / 2) = 236 / 1407 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_half]
  norm_num

/-- Third exact rational iterate certificate from `1/2` at `L = 4/21`. -/
theorem foldLowerArgMap_fourTwentyFirsts_iterate_half_three :
    (foldLowerArgMap (4 / 21 : ℝ))^[3] (1 / 2) = 4684 / 34503 := by
  rw [foldLowerArgMap_fourTwentyFirsts_iterate_half]
  norm_num
