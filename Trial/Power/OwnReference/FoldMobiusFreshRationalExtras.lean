import Trial.Power.OwnReference.FoldThresholdMobiusAlgebra

/-!
# Further exact iterates of the fold argument maps

This file records fresh rational slices of the fold argument maps of
`FoldThresholdMobiusAlgebra`.

* The upper map at `L = 4/45`, whose eigenvalues are `8/9` and `1/5`, so after
  clearing denominators the closed forms involve `40^n` and `9^n`.  Its
  attracting fixed point is `1/9` (the repelling one is `4/5`).  We treat the
  zero start and the fresh start `1/2`.
* The lower map at `L = 5/36`, whose eigenvalues are `10/9` and `-1/4`, giving
  powers `40^n` and `(-9)^n`.  Its attracting fixed point is `1/9` and it has a
  repelling fixed point at `-5/4`.  Again we treat the zero start and the fresh
  start `1/2`; the alternating eigenvalue makes the orbit oscillate about
  `1/9`.

Each orbit gets a positive-denominator certificate, exact rational first
values, exact displacement from the attracting fixed point, and range (and,
where relevant, parity oscillation) certificates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalExtras

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra

/-! ## The upper map at the fresh parameter `L = 4/45` -/

/-- The denominator of the `L = 4/45` zero-start closed form is positive. -/
lemma fourFortyFifthsUpperDenominator_pos (n : ℕ) :
    0 < 36 * (40 : ℝ) ^ n - 5 * 9 ^ n := by
  have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h40 : (0 : ℝ) < 40 ^ n := pow_pos (by norm_num) n
  linarith

/-- The upper fold argument map at the fresh parameter `4/45`, iterated from
zero, has an exact power formula with powers `40^n` and `9^n`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_zero (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 =
      4 * ((40 : ℝ) ^ n - 9 ^ n) / (36 * 40 ^ n - 5 * 9 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 40 ^ n
      let B : ℝ := 9 ^ n
      let D : ℝ := 36 * A - 5 * B
      let E : ℝ := 36 * (A * 40) - 5 * (B * 9)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hBA : B ≤ A := by
        simp only [A, B]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hD : D ≠ 0 := by
        simpa [D, A, B] using (fourFortyFifthsUpperDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, B, pow_succ] using
          (fourFortyFifthsUpperDenominator_pos (n + 1)).ne'
      have hP : 40 * A - 9 * B ≠ 0 := by
        have hpos : 0 < 40 * A - 9 * B := by linarith
        exact hpos.ne'
      have hM : 32 * A - B ≠ 0 := by
        have hpos : 0 < 32 * A - B := by linarith
        exact hpos.ne'
      have hP' : A * 40 - B * 9 ≠ 0 := by
        have hpos : 0 < A * 40 - B * 9 := by linarith
        exact hpos.ne'
      have hM' : A * 32 - B ≠ 0 := by
        have hpos : 0 < A * 32 - B := by linarith
        exact hpos.ne'
      have hplus : 1 + 4 * (A - B) / D = (40 * A - 9 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 4 * (A - B) / D = (32 * A - B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (4 / 45 : ℝ) * (1 + 4 * (A - B) / D) /
          (1 - 4 * (A - B) / D) =
        4 * (A * 40 - B * 9) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 4/45`, zero-start orbit from its attracting
fixed point `1/9`: every iterate lies below `1/9` by the stated positive
amount. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_zero_sub_oneNinth (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 - 1 / 9 =
      -(31 * (9 : ℝ) ^ n) / (9 * (36 * 40 ^ n - 5 * 9 ^ n)) := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_zero]
  have hD : 36 * (40 : ℝ) ^ n - 5 * 9 ^ n ≠ 0 :=
    (fourFortyFifthsUpperDenominator_pos n).ne'
  have hD' : (40 : ℝ) ^ n * 36 - 9 ^ n * 5 ≠ 0 := by
    rw [show (40 : ℝ) ^ n * 36 - 9 ^ n * 5 =
      36 * 40 ^ n - 5 * 9 ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Every iterate from zero at `L = 4/45` is nonnegative. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_zero]
  apply div_nonneg
  · have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith
  · exact (fourFortyFifthsUpperDenominator_pos n).le

/-- Every iterate from zero at `L = 4/45` lies strictly below the attracting
fixed point `1/9`, hence never reaches the upper pole at `1`. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_zero_lt_oneNinth (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 < 1 / 9 := by
  have hsub := foldUpperArgMap_fourFortyFifths_iterate_zero_sub_oneNinth n
  have hD := fourFortyFifthsUpperDenominator_pos n
  have hpow : (0 : ℝ) < 9 ^ n := pow_pos (by norm_num) n
  have hneg : -(31 * (9 : ℝ) ^ n) /
      (9 * (36 * 40 ^ n - 5 * 9 ^ n)) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Factorisation of the displacement of the upper map at `L = 4/45` from the
identity: its fixed points are `1/9` and `4/5`. -/
lemma foldUpperArgMap_fourFortyFifths_sub_self {x : ℝ} (hx : x ≠ 1) :
    foldUpperArgMap (4 / 45 : ℝ) x - x =
      (x - 1 / 9) * (x - 4 / 5) / (1 - x) := by
  unfold foldUpperArgMap
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [h1]
  ring

/-- The zero-start orbit of the upper map at `L = 4/45` is strictly
increasing. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_zero_lt_succ (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 <
      (foldUpperArgMap (4 / 45 : ℝ))^[n + 1] 0 := by
  have hlt := foldUpperArgMap_fourFortyFifths_iterate_zero_lt_oneNinth n
  have hnonneg := foldUpperArgMap_fourFortyFifths_iterate_zero_nonneg n
  rw [Function.iterate_succ_apply']
  have hsub := foldUpperArgMap_fourFortyFifths_sub_self
    (x := (foldUpperArgMap (4 / 45 : ℝ))^[n] 0) (by linarith)
  have hpos : 0 < ((foldUpperArgMap (4 / 45 : ℝ))^[n] 0 - 1 / 9) *
      ((foldUpperArgMap (4 / 45 : ℝ))^[n] 0 - 4 / 5) /
      (1 - (foldUpperArgMap (4 / 45 : ℝ))^[n] 0) := by
    apply div_pos
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith
  linarith

/-- Geometric decay certificate for the zero-start orbit at `L = 4/45`: the
shortfall from the attracting fixed point `1/9` is at most
`(1/9) (9/40)^n`. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_zero_oneNinth_sub_le (n : ℕ) :
    1 / 9 - (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 ≤
      (1 / 9) * ((9 : ℝ) / 40) ^ n := by
  have hsub := foldUpperArgMap_fourFortyFifths_iterate_zero_sub_oneNinth n
  have hD := fourFortyFifthsUpperDenominator_pos n
  have hgeom : ((9 : ℝ) / 40) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow9 : (0 : ℝ) < 9 ^ n := pow_pos (by norm_num) n
  have hshort : 1 / 9 - (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 =
      31 * (9 : ℝ) ^ n / (9 * (36 * 40 ^ n - 5 * 9 ^ n)) := by
    have hneg : 1 / 9 - (foldUpperArgMap (4 / 45 : ℝ))^[n] 0 =
        -((foldUpperArgMap (4 / 45 : ℝ))^[n] 0 - 1 / 9) := by ring
    rw [hneg, hsub]
    ring
  rw [hshort]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 9 * (36 * 40 ^ n - 5 * 9 ^ n))).2
  have hmul : (1 / 9) * ((9 : ℝ) / 40) ^ n *
      (9 * (36 * 40 ^ n - 5 * 9 ^ n)) =
      ((9 : ℝ) / 40) ^ n * (36 * 40 ^ n - 5 * 9 ^ n) := by
    ring
  rw [hmul]
  have hprod40 : ((9 : ℝ) / 40) ^ n * 40 ^ n = 9 ^ n := by
    rw [← mul_pow]
    norm_num
  have hprod9 : ((9 : ℝ) / 40) ^ n * 9 ^ n ≤ 9 ^ n := by
    nlinarith [mul_le_mul_of_nonneg_right hgeom hpow9.le]
  nlinarith [hprod40, hprod9]

/-- First exact rational iterate certificate at `L = 4/45`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_zero_one :
    (foldUpperArgMap (4 / 45 : ℝ))^[1] 0 = 4 / 45 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate at `L = 4/45`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_zero_two :
    (foldUpperArgMap (4 / 45 : ℝ))^[2] 0 = 196 / 1845 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate at `L = 4/45`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_zero_three :
    (foldUpperArgMap (4 / 45 : ℝ))^[3] 0 = 8164 / 74205 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_zero]
  norm_num

/-! ## The fresh starting point `1/2` at the upper parameter `4/45` -/

/-- The denominator of the `L = 4/45`, start-`1/2` closed form is positive. -/
lemma fourFortyFifthsUpperHalfDenominator_pos (n : ℕ) :
    0 < 27 * (40 : ℝ) ^ n + 35 * 9 ^ n := by
  positivity

/-- The upper fold argument map at `4/45`, started at `1/2`, has an exact
power formula. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_half (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) =
      (3 * (40 : ℝ) ^ n + 28 * 9 ^ n) /
        (27 * 40 ^ n + 35 * 9 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldUpperArgMap
      simp only [pow_succ]
      let A : ℝ := 40 ^ n
      let B : ℝ := 9 ^ n
      let D : ℝ := 27 * A + 35 * B
      let E : ℝ := 27 * (A * 40) + 35 * (B * 9)
      have hA : 0 < A := by simp [A, pow_pos]
      have hB : 0 < B := by simp [B, pow_pos]
      have hD : D ≠ 0 := by
        have hpos : 0 < D := by dsimp [D]; positivity
        exact hpos.ne'
      have hE : E ≠ 0 := by
        have hpos : 0 < E := by dsimp [E]; positivity
        exact hpos.ne'
      have hP : 30 * A + 63 * B ≠ 0 := by
        have hpos : 0 < 30 * A + 63 * B := by positivity
        exact hpos.ne'
      have hM : 24 * A + 7 * B ≠ 0 := by
        have hpos : 0 < 24 * A + 7 * B := by positivity
        exact hpos.ne'
      have hP' : A * 30 + B * 63 ≠ 0 := by
        have hpos : 0 < A * 30 + B * 63 := by positivity
        exact hpos.ne'
      have hM' : A * 24 + B * 7 ≠ 0 := by
        have hpos : 0 < A * 24 + B * 7 := by positivity
        exact hpos.ne'
      have hplus : 1 + (3 * A + 28 * B) / D = (30 * A + 63 * B) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (3 * A + 28 * B) / D = (24 * A + 7 * B) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (4 / 45 : ℝ) * (1 + (3 * A + 28 * B) / D) /
          (1 - (3 * A + 28 * B) / D) =
        (3 * (A * 40) + 28 * (B * 9)) / E
      rw [hplus, hminus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/2` orbit at `L = 4/45` from its
attracting fixed point `1/9`: the orbit approaches `1/9` from above. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_half_sub_oneNinth (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) - 1 / 9 =
      217 * (9 : ℝ) ^ n / (9 * (27 * 40 ^ n + 35 * 9 ^ n)) := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_half]
  have hD : 27 * (40 : ℝ) ^ n + 35 * 9 ^ n ≠ 0 :=
    (fourFortyFifthsUpperHalfDenominator_pos n).ne'
  have h9 : (9 : ℝ) ≠ 0 := by norm_num
  field_simp [hD, h9]
  ring

/-- Every iterate from `1/2` at `L = 4/45` stays strictly above `1/9`. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_half_gt_oneNinth (n : ℕ) :
    1 / 9 < (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) := by
  have hsub := foldUpperArgMap_fourFortyFifths_iterate_half_sub_oneNinth n
  have hD := fourFortyFifthsUpperHalfDenominator_pos n
  have hpow : (0 : ℝ) < 9 ^ n := pow_pos (by norm_num) n
  have hpos : 0 < 217 * (9 : ℝ) ^ n /
      (9 * (27 * 40 ^ n + 35 * 9 ^ n)) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Every iterate from `1/2` at `L = 4/45` stays at or below `1/2`; for
positive `n` it is strictly below `1/2`. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_half_le_half (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) ≤ 1 / 2 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_half]
  apply (div_le_iff₀ (fourFortyFifthsUpperHalfDenominator_pos n)).2
  have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  nlinarith

/-- Every iterate from `1/2` at `L = 4/45` is strictly below `1/2` after at
least one step. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_half_succ_lt_half (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n + 1] (1 / 2) < 1 / 2 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_half]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) <
    27 * (40 : ℝ) ^ (n + 1) + 35 * 9 ^ (n + 1))).2
  have hpow : (9 : ℝ) ^ (n + 1) < 40 ^ (n + 1) :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  nlinarith

/-- The start-`1/2` orbit at `L = 4/45` is strictly decreasing. -/
lemma foldUpperArgMap_fourFortyFifths_iterate_half_succ_lt (n : ℕ) :
    (foldUpperArgMap (4 / 45 : ℝ))^[n + 1] (1 / 2) <
      (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) := by
  rw [Function.iterate_succ_apply']
  have hgt := foldUpperArgMap_fourFortyFifths_iterate_half_gt_oneNinth n
  have hle := foldUpperArgMap_fourFortyFifths_iterate_half_le_half n
  have hsub := foldUpperArgMap_fourFortyFifths_sub_self
    (x := (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2)) (by linarith)
  have hneg : ((foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) - 1 / 9) *
      ((foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2) - 4 / 5) /
      (1 - (foldUpperArgMap (4 / 45 : ℝ))^[n] (1 / 2)) < 0 := by
    apply div_neg_of_neg_of_pos
    · apply mul_neg_of_pos_of_neg
      · linarith
      · linarith
    · linarith
  linarith

/-- First exact rational iterate certificate from `1/2` at `L = 4/45`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_half_one :
    (foldUpperArgMap (4 / 45 : ℝ))^[1] (1 / 2) = 4 / 15 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate from `1/2` at `L = 4/45`. -/
theorem foldUpperArgMap_fourFortyFifths_iterate_half_two :
    (foldUpperArgMap (4 / 45 : ℝ))^[2] (1 / 2) = 76 / 495 := by
  rw [foldUpperArgMap_fourFortyFifths_iterate_half]
  norm_num

/-! ## The lower map at the fresh parameter `L = 5/36` -/

/-- The denominator of the `L = 5/36` zero-start closed form is positive. -/
lemma fiveThirtySixthsLowerDenominator_pos (n : ℕ) :
    0 < 45 * (40 : ℝ) ^ n + 4 * (-9) ^ n := by
  have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h40 : (0 : ℝ) < 40 ^ n := pow_pos (by norm_num) n
  have habs : |(-9 : ℝ) ^ n| = 9 ^ n := by
    rw [abs_pow]
    norm_num
  have hneg := neg_abs_le ((-9 : ℝ) ^ n)
  rw [habs] at hneg
  linarith

/-- The lower fold argument map at the fresh parameter `5/36`, iterated from
zero, has an exact power formula with alternating correction `(-9)^n`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_zero (n : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[n] 0 =
      5 * ((40 : ℝ) ^ n - (-9) ^ n) /
        (45 * 40 ^ n + 4 * (-9) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 40 ^ n
      let C : ℝ := (-9) ^ n
      let D : ℝ := 45 * A + 4 * C
      let E : ℝ := 45 * (A * 40) + 4 * (C * (-9))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (9 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hC_ge : -A ≤ C := by
        have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (9 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := neg_abs_le C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (fiveThirtySixthsLowerDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (fiveThirtySixthsLowerDenominator_pos (n + 1)).ne'
      have hP : 50 * A - C ≠ 0 := by
        have hpos : 0 < 50 * A - C := by linarith
        exact hpos.ne'
      have hM : 40 * A + 9 * C ≠ 0 := by
        have hpos : 0 < 40 * A + 9 * C := by linarith
        exact hpos.ne'
      have hP' : A * 50 - C ≠ 0 := by
        have hpos : 0 < A * 50 - C := by linarith
        exact hpos.ne'
      have hM' : A * 40 + C * 9 ≠ 0 := by
        have hpos : 0 < A * 40 + C * 9 := by linarith
        exact hpos.ne'
      have hplus : 1 + 5 * (A - C) / D = (50 * A - C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - 5 * (A - C) / D = (40 * A + 9 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (5 / 36 : ℝ) * (1 - 5 * (A - C) / D) /
          (1 + 5 * (A - C) / D) =
        5 * (A * 40 - C * (-9)) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the `L = 5/36`, zero-start orbit from its attracting
fixed point `1/9`; the sign is controlled by the parity of `n`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_zero_sub_oneNinth (n : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[n] 0 - 1 / 9 =
      -(49 * (-9 : ℝ) ^ n) /
        (9 * (45 * 40 ^ n + 4 * (-9) ^ n)) := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  have hD : 45 * (40 : ℝ) ^ n + 4 * (-9) ^ n ≠ 0 :=
    (fiveThirtySixthsLowerDenominator_pos n).ne'
  have hD' : (40 : ℝ) ^ n * 45 + (-9) ^ n * 4 ≠ 0 := by
    rw [show (40 : ℝ) ^ n * 45 + (-9) ^ n * 4 =
      45 * 40 ^ n + 4 * (-9) ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Every iterate from zero at `L = 5/36` is nonnegative. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_zero_nonneg (n : ℕ) :
    0 ≤ (foldLowerArgMap (5 / 36 : ℝ))^[n] 0 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  apply div_nonneg
  · have hC_le : (-9 : ℝ) ^ n ≤ 40 ^ n := by
      have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have habs : |(-9 : ℝ) ^ n| = 9 ^ n := by
        rw [abs_pow]
        norm_num
      have h := le_abs_self ((-9 : ℝ) ^ n)
      rw [habs] at h
      linarith
    nlinarith
  · exact (fiveThirtySixthsLowerDenominator_pos n).le

/-- Every iterate from zero at `L = 5/36` lies strictly below `1`, hence never
reaches the lower pole at `-1`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_zero_lt_one (n : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[n] 0 < 1 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  apply (div_lt_iff₀ (fiveThirtySixthsLowerDenominator_pos n)).2
  have hC_ge : -(40 : ℝ) ^ n ≤ (-9) ^ n := by
    have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have habs : |(-9 : ℝ) ^ n| = 9 ^ n := by
      rw [abs_pow]
      norm_num
    have h := neg_abs_le ((-9 : ℝ) ^ n)
    rw [habs] at h
    linarith
  have hA : (0 : ℝ) < 40 ^ n := pow_pos (by norm_num) n
  nlinarith

/-- Even iterates from zero at `L = 5/36` lie strictly below the attracting
fixed point `1/9`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_zero_even_lt_oneNinth
    (k : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[2 * k] 0 < 1 / 9 := by
  have hsub := foldLowerArgMap_fiveThirtySixths_iterate_zero_sub_oneNinth (2 * k)
  have hC : (0 : ℝ) < (-9 : ℝ) ^ (2 * k) := by
    have hrewrite : (-9 : ℝ) ^ (2 * k) = (81 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := fiveThirtySixthsLowerDenominator_pos (2 * k)
  have hneg : -(49 * (-9 : ℝ) ^ (2 * k)) /
      (9 * (45 * 40 ^ (2 * k) + 4 * (-9) ^ (2 * k))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- Odd iterates from zero at `L = 5/36` lie strictly above the attracting
fixed point `1/9`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_zero_odd_gt_oneNinth
    (k : ℕ) :
    1 / 9 < (foldLowerArgMap (5 / 36 : ℝ))^[2 * k + 1] 0 := by
  have hsub :=
    foldLowerArgMap_fiveThirtySixths_iterate_zero_sub_oneNinth (2 * k + 1)
  have hC : (-9 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-9 : ℝ) ^ (2 * k) = (81 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (81 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := fiveThirtySixthsLowerDenominator_pos (2 * k + 1)
  have hpos : 0 < -(49 * (-9 : ℝ) ^ (2 * k + 1)) /
      (9 * (45 * 40 ^ (2 * k + 1) + 4 * (-9) ^ (2 * k + 1))) := by
    apply div_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- First exact rational iterate certificate at `L = 5/36`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_zero_one :
    (foldLowerArgMap (5 / 36 : ℝ))^[1] 0 = 5 / 36 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  norm_num

/-- Second exact rational iterate certificate at `L = 5/36`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_zero_two :
    (foldLowerArgMap (5 / 36 : ℝ))^[2] 0 = 155 / 1476 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  norm_num

/-- Third exact rational iterate certificate at `L = 5/36`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_zero_three :
    (foldLowerArgMap (5 / 36 : ℝ))^[3] 0 = 6605 / 58716 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_zero]
  norm_num

/-! ## The fresh starting point `1/2` at the lower parameter `5/36` -/

/-- The denominator of the `L = 5/36`, start-`1/2` closed form is positive. -/
lemma fiveThirtySixthsLowerHalfDenominator_pos (n : ℕ) :
    0 < 18 * (40 : ℝ) ^ n - 4 * (-9) ^ n := by
  have hC_le : (-9 : ℝ) ^ n ≤ 40 ^ n := by
    have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have habs : |(-9 : ℝ) ^ n| = 9 ^ n := by
      rw [abs_pow]
      norm_num
    have h := le_abs_self ((-9 : ℝ) ^ n)
    rw [habs] at h
    linarith
  have h40 : (0 : ℝ) < 40 ^ n := pow_pos (by norm_num) n
  linarith

/-- The lower fold argument map at `5/36`, started at `1/2`, has an exact
power formula. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_half (n : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[n] (1 / 2) =
      (2 * (40 : ℝ) ^ n + 5 * (-9) ^ n) /
        (18 * 40 ^ n - 4 * (-9) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold foldLowerArgMap
      simp only [pow_succ]
      let A : ℝ := 40 ^ n
      let C : ℝ := (-9) ^ n
      let D : ℝ := 18 * A - 4 * C
      let E : ℝ := 18 * (A * 40) - 4 * (C * (-9))
      have hA : 0 < A := by simp [A, pow_pos]
      have hC_le : C ≤ A := by
        have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (9 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := le_abs_self C
        rw [habs] at h
        dsimp [A]
        linarith
      have hC_ge : -A ≤ C := by
        have hpow : (9 : ℝ) ^ n ≤ 40 ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have habs : |C| = (9 : ℝ) ^ n := by
          simp [C, abs_pow]
        have h := neg_abs_le C
        rw [habs] at h
        dsimp [A]
        linarith
      have hD : D ≠ 0 := by
        simpa [D, A, C] using (fiveThirtySixthsLowerHalfDenominator_pos n).ne'
      have hE : E ≠ 0 := by
        simpa [E, A, C, pow_succ] using
          (fiveThirtySixthsLowerHalfDenominator_pos (n + 1)).ne'
      have hP : 20 * A + C ≠ 0 := by
        have hpos : 0 < 20 * A + C := by linarith
        exact hpos.ne'
      have hM : 16 * A - 9 * C ≠ 0 := by
        have hpos : 0 < 16 * A - 9 * C := by linarith
        exact hpos.ne'
      have hP' : A * 20 + C ≠ 0 := by
        have hpos : 0 < A * 20 + C := by linarith
        exact hpos.ne'
      have hM' : A * 16 - C * 9 ≠ 0 := by
        have hpos : 0 < A * 16 - C * 9 := by linarith
        exact hpos.ne'
      have hplus : 1 + (2 * A + 5 * C) / D = (20 * A + C) / D := by
        apply (eq_div_iff hD).2
        rw [add_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      have hminus : 1 - (2 * A + 5 * C) / D = (16 * A - 9 * C) / D := by
        apply (eq_div_iff hD).2
        rw [sub_mul, div_mul_cancel₀ _ hD]
        dsimp [D]
        ring
      change (5 / 36 : ℝ) * (1 - (2 * A + 5 * C) / D) /
          (1 + (2 * A + 5 * C) / D) =
        (2 * (A * 40) + 5 * (C * (-9))) / E
      rw [hminus, hplus]
      field_simp [hD, hP, hM, hP', hM', hE]
      dsimp [D, E]
      ring

/-- Exact displacement of the start-`1/2` orbit at `L = 5/36` from the
attracting fixed point `1/9`; its sign alternates with the parity of `n`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_half_sub_oneNinth (n : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[n] (1 / 2) - 1 / 9 =
      49 * (-9 : ℝ) ^ n /
        (9 * (18 * 40 ^ n - 4 * (-9) ^ n)) := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_half]
  have hD : 18 * (40 : ℝ) ^ n - 4 * (-9) ^ n ≠ 0 :=
    (fiveThirtySixthsLowerHalfDenominator_pos n).ne'
  have hD' : (40 : ℝ) ^ n * 18 - (-9) ^ n * 4 ≠ 0 := by
    rw [show (40 : ℝ) ^ n * 18 - (-9) ^ n * 4 =
      18 * 40 ^ n - 4 * (-9) ^ n by ring]
    exact hD
  field_simp [hD']
  ring

/-- Even iterates from `1/2` at `L = 5/36` lie strictly above `1/9`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_half_even_gt_oneNinth
    (k : ℕ) :
    1 / 9 < (foldLowerArgMap (5 / 36 : ℝ))^[2 * k] (1 / 2) := by
  have hsub :=
    foldLowerArgMap_fiveThirtySixths_iterate_half_sub_oneNinth (2 * k)
  have hC : (0 : ℝ) < (-9 : ℝ) ^ (2 * k) := by
    have hrewrite : (-9 : ℝ) ^ (2 * k) = (81 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    positivity
  have hD := fiveThirtySixthsLowerHalfDenominator_pos (2 * k)
  have hpos : 0 < 49 * (-9 : ℝ) ^ (2 * k) /
      (9 * (18 * 40 ^ (2 * k) - 4 * (-9) ^ (2 * k))) := by
    apply div_pos
    · positivity
    · positivity
  linarith

/-- Odd iterates from `1/2` at `L = 5/36` lie strictly below `1/9`. -/
lemma foldLowerArgMap_fiveThirtySixths_iterate_half_odd_lt_oneNinth
    (k : ℕ) :
    (foldLowerArgMap (5 / 36 : ℝ))^[2 * k + 1] (1 / 2) < 1 / 9 := by
  have hsub :=
    foldLowerArgMap_fiveThirtySixths_iterate_half_sub_oneNinth (2 * k + 1)
  have hC : (-9 : ℝ) ^ (2 * k + 1) < 0 := by
    rw [pow_succ]
    have hrewrite : (-9 : ℝ) ^ (2 * k) = (81 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hrewrite]
    have hpos : (0 : ℝ) < (81 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith
  have hD := fiveThirtySixthsLowerHalfDenominator_pos (2 * k + 1)
  have hneg : 49 * (-9 : ℝ) ^ (2 * k + 1) /
      (9 * (18 * 40 ^ (2 * k + 1) - 4 * (-9) ^ (2 * k + 1))) < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · exact mul_pos (by norm_num) hD
  linarith

/-- First exact rational iterate certificate from `1/2` at `L = 5/36`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_half_one :
    (foldLowerArgMap (5 / 36 : ℝ))^[1] (1 / 2) = 5 / 108 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_half]
  norm_num

/-- Second exact rational iterate certificate from `1/2` at `L = 5/36`. -/
theorem foldLowerArgMap_fiveThirtySixths_iterate_half_two :
    (foldLowerArgMap (5 / 36 : ℝ))^[2] (1 / 2) = 515 / 4068 := by
  rw [foldLowerArgMap_fiveThirtySixths_iterate_half]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusFreshRationalExtras
