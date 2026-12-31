import Trial.Power.OwnReference.StockOwnFoldThresholdLogarithmicRates

/-!
# Second-order expansions of the own-reference fold thresholds

The merged rate files estimate the Möbius threshold maps to first order in the
pure-loss ratio.  This file retains the exact quadratic remainder in the loss
ratio itself.  Throughout, `s = √q` and `t = √q₀`; the identities use
`s - t = (q - q₀) / (s + t)` and `q - q₀ = s² - t²`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint

variable {L q q₀ : ℝ}

/-- The lower Möbius threshold map has an exact first-order expansion in the
loss ratio, with the displayed quadratic remainder. -/
lemma foldLowerMobius_sub_eq_linear_add_quadratic
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) :
    foldLowerMobius L q - foldLowerMobius L q₀ =
      -L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) +
        L * (q - q₀) ^ 2 /
          ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
          (1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q)) := by
  set s := Real.sqrt q with hs
  set t := Real.sqrt q₀ with ht
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hq₀
  have hqs : q = s ^ 2 := by
    rw [hs]
    exact (Real.sq_sqrt hq).symm
  have hqt : q₀ = t ^ 2 := by
    rw [ht]
    exact (Real.sq_sqrt hq₀.le).symm
  have hsum : 0 < s + t := add_pos_of_nonneg_of_pos hs0 ht0
  clear_value s t
  rw [hqs, hqt]
  unfold foldLowerMobius
  rw [Real.sqrt_sq hs0, Real.sqrt_sq ht0.le]
  field_simp [ht0.ne', hsum.ne', show 1 + s ≠ 0 by positivity,
    show 1 + t ≠ 0 by positivity]
  ring

/-- The upper Möbius threshold map has an exact first-order expansion in the
loss ratio below one, with the displayed quadratic remainder. -/
lemma foldUpperMobius_sub_eq_linear_add_quadratic
    (hq : 0 ≤ q) (hq1 : q < 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) :
    foldUpperMobius L q - foldUpperMobius L q₀ =
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) +
        L * (q - q₀) ^ 2 /
          ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
          (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀) := by
  set s := Real.sqrt q with hs
  set t := Real.sqrt q₀ with ht
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hq₀
  have hs1 : s < 1 := by
    rw [hs]
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have ht1 : t < 1 := by
    rw [ht]
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  have hqs : q = s ^ 2 := by
    rw [hs]
    exact (Real.sq_sqrt hq).symm
  have hqt : q₀ = t ^ 2 := by
    rw [ht]
    exact (Real.sq_sqrt hq₀.le).symm
  have hsum : 0 < s + t := add_pos_of_nonneg_of_pos hs0 ht0
  clear_value s t
  rw [hqs, hqt]
  unfold foldUpperMobius
  rw [Real.sqrt_sq hs0, Real.sqrt_sq ht0.le]
  field_simp [ht0.ne', hsum.ne', show 1 - s ≠ 0 by linarith,
    show 1 - t ≠ 0 by linarith]
  ring

/-- The quadratic remainder in the lower Möbius expansion has an explicit
bound, uniform for all `q ≥ 0` once the base ratio `q₀` is positive. -/
lemma abs_foldLowerMobius_secondOrder_remainder_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
        (|L| * (1 + 2 * Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * (q - q₀) ^ 2 := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have hsum : 0 < Real.sqrt q + Real.sqrt q₀ :=
    add_pos_of_nonneg_of_pos hs ht
  have hD : 0 < (1 + Real.sqrt q₀) ^ 2 *
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by positivity
  have hbracket : 0 ≤ 1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q) := by
    positivity
  rw [show foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) =
      L * (q - q₀) ^ 2 /
        ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
        (1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q)) by
    rw [foldLowerMobius_sub_eq_linear_add_quadratic hq hq₀]
    ring]
  have hRabs : |L * (q - q₀) ^ 2 /
      ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
      (1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q))| =
      (|L| * (q - q₀) ^ 2 /
        ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        (1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q)) := by
    simp only [abs_mul, abs_div, abs_of_pos hD, abs_of_nonneg hbracket,
      abs_of_nonneg (sq_nonneg (q - q₀))]
  rw [hRabs]
  have hsum_sq : Real.sqrt q₀ ^ 2 ≤
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt q),
      mul_nonneg hs ht.le]
  have hD₀ : 0 < (1 + Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 := by
    positivity
  have hDle : (1 + Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 ≤
      (1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have htwo : 2 / (1 + Real.sqrt q) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1 + Real.sqrt q)]
    linarith
  have hbracket_le : 1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q) ≤
      1 / Real.sqrt q₀ + 2 := by linarith
  have hdiv : |L| * (q - q₀) ^ 2 /
      ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) ≤
      |L| * (q - q₀) ^ 2 /
        ((1 + Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD₀ hDle
  calc
    (|L| * (q - q₀) ^ 2 /
        ((1 + Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        (1 / Real.sqrt q₀ + 2 / (1 + Real.sqrt q)) ≤
      (|L| * (q - q₀) ^ 2 /
        ((1 + Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2)) *
        (1 / Real.sqrt q₀ + 2) :=
      mul_le_mul hdiv hbracket_le hbracket (by positivity)
    _ = (|L| * (1 + 2 * Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * (q - q₀) ^ 2 := by
      field_simp [ht.ne']

/-- On the one-sided ratio interval `0 ≤ q ≤ q₀ < 1`, the quadratic
remainder in the upper Möbius expansion has an explicit bound. -/
lemma abs_foldUpperMobius_secondOrder_remainder_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₀ : q ≤ q₀) (hq₀1 : q₀ < 1) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        (|L| * (1 + Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * (q - q₀) ^ 2 := by
  have hq1 : q < 1 := hqq₀.trans_lt hq₀1
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have ht1 : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  have hst : Real.sqrt q ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hqq₀
  have hsum : 0 < Real.sqrt q + Real.sqrt q₀ :=
    add_pos_of_nonneg_of_pos hs ht
  have hD : 0 < (1 - Real.sqrt q₀) ^ 2 *
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by positivity
  rw [show foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) =
      L * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
        (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀) by
    rw [foldUpperMobius_sub_eq_linear_add_quadratic hq hq1 hq₀ hq₀1]
    ring]
  have hRabs : |L * (q - q₀) ^ 2 /
      ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
      (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀)| =
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| := by
    simp only [abs_mul, abs_div, abs_of_pos hD,
      abs_of_nonneg (sq_nonneg (q - q₀))]
  rw [hRabs]
  have hsum_sq : Real.sqrt q₀ ^ 2 ≤
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt q), mul_nonneg hs ht.le]
  have hD₀ : 0 < (1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 := by
    positivity
  have hDle : (1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 ≤
      (1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have htwo : 2 / (1 - Real.sqrt q) ≤ 2 / (1 - Real.sqrt q₀) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr ht1) (by linarith)
  have hbracket_abs : |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      2 / (1 - Real.sqrt q₀) + 1 / Real.sqrt q₀ := by
    calc
      |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
          |2 / (1 - Real.sqrt q)| + |1 / Real.sqrt q₀| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (2 / (1 - Real.sqrt q)) (-(1 / Real.sqrt q₀))
      _ = 2 / (1 - Real.sqrt q) + 1 / Real.sqrt q₀ := by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ 2 / (1 - Real.sqrt q₀) + 1 / Real.sqrt q₀ := by linarith
  have hdiv : |L| * (q - q₀) ^ 2 /
      ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) ≤
      |L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD₀ hDle
  calc
    (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2)) *
        (2 / (1 - Real.sqrt q₀) + 1 / Real.sqrt q₀) :=
      mul_le_mul hdiv hbracket_abs (abs_nonneg _) (by positivity)
    _ = (|L| * (1 + Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * (q - q₀) ^ 2 := by
      have ht1' : 1 - Real.sqrt q₀ ≠ 0 := by linarith
      field_simp [ht.ne', ht1']
      ring

/-- A ratio error bound `E` propagates through the lower second-order
expansion as a quadratic remainder bound `E²`. -/
lemma abs_foldLowerMobius_secondOrder_remainder_le_of_error
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) {E : ℝ}
    (hδ : |q - q₀| ≤ E) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
        (|L| * (1 + 2 * Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * E ^ 2 := by
  apply (abs_foldLowerMobius_secondOrder_remainder_le (L := L) hq hq₀).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

/-- A one-sided ratio error bound `E` propagates through the upper
second-order expansion as a quadratic remainder bound `E²`. -/
lemma abs_foldUpperMobius_secondOrder_remainder_le_of_error
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₀ : q ≤ q₀) (hq₀1 : q₀ < 1)
    {E : ℝ} (hδ : |q - q₀| ≤ E) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        (|L| * (1 + Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * E ^ 2 := by
  apply (abs_foldUpperMobius_secondOrder_remainder_le (L := L)
    hq hq₀ hqq₀ hq₀1).trans
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have ht1 : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
