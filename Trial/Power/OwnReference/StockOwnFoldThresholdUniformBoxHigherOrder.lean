import Trial.Power.OwnReference.StockOwnFoldThresholdUniformBoxSecondOrder

/-!
# Higher-order and two-sided uniform bounds on the fold-threshold Mobius maps

The merged uniform second-order box estimates bound the lower Mobius threshold
map on every ratio box `[qmin, qmax] ⊂ (0, ∞)` and the upper one only
one-sidedly (`q ≤ q₀`) on a box with `qmax < 1`.  Here:

* the exact cubic expansions of the two Mobius threshold maps are recorded;
* the upper map gets a two-sided second-order box estimate;
* both maps get third-order box estimates with explicit constants depending only
  on the box endpoints;
* the box constants propagate a ratio error `E` to a cubic remainder `E ^ 3`, a
  uniform-in-parameter rate form;
* the bounds are transported to the stock fold thresholds and, on a compact box
  of negative powers `(S, c, γr)`, to uniform rate bounds in those parameters.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Set
open SafeAgents.StockChain.OwnFixedPoint

variable {L q q₀ : ℝ}

/-- **Exact cubic expansion of the lower Mobius threshold map.**  After the
linear and quadratic terms in `q - q₀`, the remainder is exactly cubic with an
explicit numerator and positive denominator. -/
lemma foldLowerMobius_sub_eq_linear_quadratic_add_cubic
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) :
    foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) -
      L * (1 + 3 * Real.sqrt q₀) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 3) =
      -L * (q - q₀) ^ 3 *
        (3 * Real.sqrt q ^ 2 * Real.sqrt q₀ + Real.sqrt q ^ 2 +
          9 * Real.sqrt q * Real.sqrt q₀ ^ 2 + 6 * Real.sqrt q * Real.sqrt q₀ +
          Real.sqrt q + 8 * Real.sqrt q₀ ^ 3 + 9 * Real.sqrt q₀ ^ 2 +
          3 * Real.sqrt q₀) /
        (4 * Real.sqrt q₀ ^ 3 * (Real.sqrt q + 1) *
          (Real.sqrt q + Real.sqrt q₀) ^ 3 * (Real.sqrt q₀ + 1) ^ 3) := by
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

/-- **Exact cubic expansion of the upper Mobius threshold map.**  Valid on the
open ratio interval `(0, 1)`, where both square roots are below one. -/
lemma foldUpperMobius_sub_eq_linear_quadratic_add_cubic
    (hq : 0 ≤ q) (hq1 : q < 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1) :
    foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) -
      L * (3 * Real.sqrt q₀ - 1) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3) =
      L * (q - q₀) ^ 3 *
        (3 * Real.sqrt q ^ 2 * Real.sqrt q₀ - Real.sqrt q ^ 2 +
          9 * Real.sqrt q * Real.sqrt q₀ ^ 2 - 6 * Real.sqrt q * Real.sqrt q₀ +
          Real.sqrt q + 8 * Real.sqrt q₀ ^ 3 - 9 * Real.sqrt q₀ ^ 2 +
          3 * Real.sqrt q₀) /
        (4 * Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q) *
          (Real.sqrt q + Real.sqrt q₀) ^ 3 * (1 - Real.sqrt q₀) ^ 3) := by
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

/-! ## Two-sided upper second-order box bound -/

/-- A constant for the two-sided upper-Mobius second-order remainder on a
ratio box `[qmin, qmax]` with `qmax < 1`, valid for all `q, q₀` in the box
(no ordering hypothesis between `q` and `q₀`). -/
noncomputable def foldUpperTwoSidedSecondOrderBoxConst (L qmin qmax : ℝ) : ℝ :=
  |L| * (2 / (1 - Real.sqrt qmax) + 1 / Real.sqrt qmin) /
    (4 * qmin * (1 - Real.sqrt qmax) ^ 2)

/-- The two-sided upper-Mobius second-order box constant is nonnegative. -/
lemma foldUpperTwoSidedSecondOrderBoxConst_nonneg {L qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hbox : qmin ≤ qmax) (hqmax1 : qmax < 1) :
    0 ≤ foldUpperTwoSidedSecondOrderBoxConst L qmin qmax := by
  have hqmax0 : 0 ≤ qmax := le_trans hqmin.le hbox
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfac : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsmax1
  unfold foldUpperTwoSidedSecondOrderBoxConst
  positivity

/-- The lower-Mobius second-order box constant is nonnegative. -/
lemma foldLowerSecondOrderBoxConst_nonneg {L qmin qmax : ℝ} (hqmin : 0 < qmin) :
    0 ≤ foldLowerSecondOrderBoxConst L qmin qmax := by
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  unfold foldLowerSecondOrderBoxConst
  positivity

/-- The upper-Mobius second-order box constant is nonnegative. -/
lemma foldUpperSecondOrderBoxConst_nonneg {L qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hbox : qmin ≤ qmax) (hqmax1 : qmax < 1) :
    0 ≤ foldUpperSecondOrderBoxConst L qmin qmax := by
  have hqmax0 : 0 ≤ qmax := le_trans hqmin.le hbox
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfac : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsmax1
  unfold foldUpperSecondOrderBoxConst
  positivity

/-- **Uniform two-sided upper-Mobius second-order bound.**  The one-sided
hypothesis `q ≤ q₀` of the merged box estimate is removed at the cost of a
slightly larger explicit box constant. -/
theorem abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided
    {L q q₀ qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        foldUpperTwoSidedSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 := by
  have hqlo : qmin ≤ q := hq.1
  have hqhi : q ≤ qmax := hq.2
  have hqmax0 : 0 ≤ qmax := by linarith
  have hq0pos : 0 < q := hqmin.trans_le hq.1
  have hq₀pos : 0 < q₀ := hqmin.trans_le hq₀.1
  have hq0 : 0 ≤ q := hq0pos.le
  have hq1 : q < 1 := hq.2.trans_lt hqmax1
  have hq₀1 : q₀ < 1 := hq₀.2.trans_lt hqmax1
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have ht0 : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀pos
  have hsmin : Real.sqrt qmin ≤ Real.sqrt q := Real.sqrt_le_sqrt hq.1
  have htmin : Real.sqrt qmin ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hq₀.1
  have hosmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmax : Real.sqrt q ≤ Real.sqrt qmax := Real.sqrt_le_sqrt hq.2
  have htmax : Real.sqrt q₀ ≤ Real.sqrt qmax := Real.sqrt_le_sqrt hq₀.2
  have hsmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfacmax : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsmax1
  have hfacq : 0 < 1 - Real.sqrt q := by linarith
  have hfacq₀ : 0 < 1 - Real.sqrt q₀ := by linarith
  have hsum : 0 < Real.sqrt q + Real.sqrt q₀ := by positivity
  have hDpos : 0 < (1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    positivity
  -- the denom lower bound
  have hfac_sq : (1 - Real.sqrt qmax) ^ 2 ≤ (1 - Real.sqrt q₀) ^ 2 := by
    apply pow_le_pow_left₀ hfacmax.le
    linarith
  have hsum2 : (2 * Real.sqrt qmin) ^ 2 ≤ (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hDge : 4 * qmin * (1 - Real.sqrt qmax) ^ 2 ≤
      (1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    have hmul := mul_le_mul hfac_sq hsum2 (by positivity) (by positivity)
    have hsq : (2 * Real.sqrt qmin) ^ 2 = 4 * qmin := by
      rw [mul_pow, Real.sq_sqrt hqmin.le]
      norm_num
    rw [hsq] at hmul
    linarith
  have hDminpos : 0 < 4 * qmin * (1 - Real.sqrt qmax) ^ 2 := by positivity
  -- the bracket bound
  have hbr : |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      2 / (1 - Real.sqrt qmax) + 1 / Real.sqrt qmin := by
    have h1 : |2 / (1 - Real.sqrt q)| = 2 / (1 - Real.sqrt q) :=
      abs_of_pos (by positivity)
    have h2 : |1 / Real.sqrt q₀| = 1 / Real.sqrt q₀ :=
      abs_of_pos (by positivity)
    have htri : |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
        |2 / (1 - Real.sqrt q)| + |1 / Real.sqrt q₀| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (2 / (1 - Real.sqrt q)) (-(1 / Real.sqrt q₀))
    rw [h1, h2] at htri
    refine htri.trans ?_
    have ha : 2 / (1 - Real.sqrt q) ≤ 2 / (1 - Real.sqrt qmax) :=
      div_le_div_of_nonneg_left (by norm_num) hfacmax (by linarith)
    have hb : 1 / Real.sqrt q₀ ≤ 1 / Real.sqrt qmin :=
      div_le_div_of_nonneg_left (by norm_num) hosmin htmin
    linarith
  -- finish through the exact quadratic identity
  have hid := foldUpperMobius_sub_eq_linear_add_quadratic (L := L) hq0 hq1 hq₀pos hq₀1
  rw [hid]
  rw [show L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) +
      L * (q - q₀) ^ 2 / ((1 - Real.sqrt q₀) ^ 2 *
        (Real.sqrt q + Real.sqrt q₀) ^ 2) * (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀) -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) =
      L * (q - q₀) ^ 2 / ((1 - Real.sqrt q₀) ^ 2 *
        (Real.sqrt q + Real.sqrt q₀) ^ 2) * (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀) by
    ring]
  have hRabs : |L * (q - q₀) ^ 2 /
      ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
      (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀)| =
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| := by
    simp only [abs_mul, abs_div, abs_of_pos hDpos,
      abs_of_nonneg (sq_nonneg (q - q₀))]
  rw [hRabs]
  have hbase_nonneg : 0 ≤ |L| * (q - q₀) ^ 2 := by positivity
  calc
    (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        (2 / (1 - Real.sqrt qmax) + 1 / Real.sqrt qmin) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ ≤ (|L| * (q - q₀) ^ 2 / (4 * qmin * (1 - Real.sqrt qmax) ^ 2)) *
        (2 / (1 - Real.sqrt qmax) + 1 / Real.sqrt qmin) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left hbase_nonneg hDminpos hDge
    _ = foldUpperTwoSidedSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 := by
      unfold foldUpperTwoSidedSecondOrderBoxConst
      ring

/-! ## Uniform rate forms from a ratio error -/

/-- A ratio error `E` propagates through the lower second-order box estimate
with the explicit box constant. -/
theorem abs_foldLowerMobius_secondOrder_remainder_le_uniform_box_of_error
    {L q q₀ qmin qmax E : ℝ} (hqmin : 0 < qmin)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax)
    (hδ : |q - q₀| ≤ E) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
        foldLowerSecondOrderBoxConst L qmin qmax * E ^ 2 := by
  refine (abs_foldLowerMobius_secondOrder_remainder_le_uniform_box (L := L)
    hqmin hq hq₀).trans ?_
  apply mul_le_mul_of_nonneg_left ?_
    (foldLowerSecondOrderBoxConst_nonneg (L := L) (qmax := qmax) hqmin)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

/-- A one-sided ratio error `E` propagates through the upper second-order box
estimate with the explicit box constant. -/
theorem abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_of_error
    {L q q₀ qmin qmax E : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) (hqq₀ : q ≤ q₀)
    (hδ : |q - q₀| ≤ E) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        foldUpperSecondOrderBoxConst L qmin qmax * E ^ 2 := by
  refine (abs_foldUpperMobius_secondOrder_remainder_le_uniform_box (L := L)
    hqmin hqmax1 hq hq₀ hqq₀).trans ?_
  apply mul_le_mul_of_nonneg_left ?_
    (foldUpperSecondOrderBoxConst_nonneg (L := L) hqmin (le_trans hq.1 hq.2) hqmax1)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

/-- A two-sided ratio error `E` propagates through the upper second-order box
estimate with the explicit two-sided box constant. -/
theorem abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided_of_error
    {L q q₀ qmin qmax E : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax)
    (hδ : |q - q₀| ≤ E) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        foldUpperTwoSidedSecondOrderBoxConst L qmin qmax * E ^ 2 := by
  refine (abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided
    (L := L) hqmin hqmax1 hq hq₀).trans ?_
  apply mul_le_mul_of_nonneg_left ?_
    (foldUpperTwoSidedSecondOrderBoxConst_nonneg (L := L) hqmin (le_trans hq.1 hq.2) hqmax1)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
