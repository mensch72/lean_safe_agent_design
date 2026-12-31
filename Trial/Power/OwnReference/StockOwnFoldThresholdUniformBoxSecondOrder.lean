import Trial.Power.OwnReference.StockOwnFoldThresholdSecondOrder

/-!
# Uniform second-order fold-threshold bounds on a ratio box

The merged second-order estimates have a constant depending on the base ratio.
Here the same estimates are given with one explicit constant for every base
ratio in a compact box bounded away from zero and, for the upper threshold,
from one.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Set

/-- A lower-Möbius second-order constant valid at every base ratio in
`[qmin, qmax]`. -/
noncomputable def foldLowerSecondOrderBoxConst (L qmin qmax : ℝ) : ℝ :=
  |L| * (1 + 2 * Real.sqrt qmax) /
    (Real.sqrt qmin ^ 3 * (1 + Real.sqrt qmin) ^ 2)

/-- An upper-Möbius second-order constant valid at every base ratio in
`[qmin, qmax]`, when `qmax < 1`. -/
noncomputable def foldUpperSecondOrderBoxConst (L qmin qmax : ℝ) : ℝ :=
  |L| * (1 + Real.sqrt qmax) /
    (Real.sqrt qmin ^ 3 * (1 - Real.sqrt qmax) ^ 3)

/-- The pointwise lower-Möbius second-order coefficient is bounded by the
box constant. -/
lemma foldLowerSecondOrder_coefficient_le_box {L q₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hq₀min : qmin ≤ q₀) (hq₀max : q₀ ≤ qmax) :
    |L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2) ≤
      foldLowerSecondOrderBoxConst L qmin qmax := by
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmin₀ : Real.sqrt qmin ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hq₀min
  have hs₀max : Real.sqrt q₀ ≤ Real.sqrt qmax := Real.sqrt_le_sqrt hq₀max
  have hs₀ : 0 < Real.sqrt q₀ := hsmin.trans_le hsmin₀
  have hnum : |L| * (1 + 2 * Real.sqrt q₀) ≤
      |L| * (1 + 2 * Real.sqrt qmax) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
    linarith
  have hpowmin : Real.sqrt qmin ^ 3 ≤ Real.sqrt q₀ ^ 3 :=
    pow_le_pow_left₀ hsmin.le hsmin₀ 3
  have hpowone : (1 + Real.sqrt qmin) ^ 2 ≤ (1 + Real.sqrt q₀) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  have hden : Real.sqrt qmin ^ 3 * (1 + Real.sqrt qmin) ^ 2 ≤
      Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2 :=
    mul_le_mul hpowmin hpowone (by positivity) (by positivity)
  unfold foldLowerSecondOrderBoxConst
  calc
    |L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2) ≤
      |L| * (1 + 2 * Real.sqrt qmax) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ |L| * (1 + 2 * Real.sqrt qmax) /
        (Real.sqrt qmin ^ 3 * (1 + Real.sqrt qmin) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- The pointwise upper-Möbius second-order coefficient is bounded by the
box constant. -/
lemma foldUpperSecondOrder_coefficient_le_box {L q₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq₀min : qmin ≤ q₀) (hq₀max : q₀ ≤ qmax) :
    |L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3) ≤
      foldUpperSecondOrderBoxConst L qmin qmax := by
  have hqmax0 : 0 ≤ qmax := by linarith
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmin₀ : Real.sqrt qmin ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hq₀min
  have hs₀max : Real.sqrt q₀ ≤ Real.sqrt qmax := Real.sqrt_le_sqrt hq₀max
  have hs₀ : 0 < Real.sqrt q₀ := hsmin.trans_le hsmin₀
  have hsmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfacmax : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsmax1
  have hfac₀ : 0 < 1 - Real.sqrt q₀ := by linarith
  have hnum : |L| * (1 + Real.sqrt q₀) ≤ |L| * (1 + Real.sqrt qmax) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
    linarith
  have hpowmin : Real.sqrt qmin ^ 3 ≤ Real.sqrt q₀ ^ 3 :=
    pow_le_pow_left₀ hsmin.le hsmin₀ 3
  have hpowfac : (1 - Real.sqrt qmax) ^ 3 ≤ (1 - Real.sqrt q₀) ^ 3 :=
    pow_le_pow_left₀ hfacmax.le (by linarith) 3
  have hden : Real.sqrt qmin ^ 3 * (1 - Real.sqrt qmax) ^ 3 ≤
      Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3 :=
    mul_le_mul hpowmin hpowfac (pow_nonneg hfacmax.le 3) (pow_nonneg hs₀.le 3)
  unfold foldUpperSecondOrderBoxConst
  calc
    |L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3) ≤
      |L| * (1 + Real.sqrt qmax) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ |L| * (1 + Real.sqrt qmax) /
        (Real.sqrt qmin ^ 3 * (1 - Real.sqrt qmax) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- **Uniform lower-threshold second-order bound on a ratio box.**  The
constant depends only on the box endpoints, not on the base ratio `q₀`. -/
theorem abs_foldLowerMobius_secondOrder_remainder_le_uniform_box
    {L q q₀ qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
        foldLowerSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 := by
  have hq0 : 0 ≤ q := hqmin.le.trans hq.1
  have hq₀pos : 0 < q₀ := hqmin.trans_le hq₀.1
  calc
    |foldLowerMobius L q - foldLowerMobius L q₀ +
        L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
      (|L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * (q - q₀) ^ 2 :=
      abs_foldLowerMobius_secondOrder_remainder_le hq0 hq₀pos
    _ ≤ foldLowerSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (foldLowerSecondOrder_coefficient_le_box hqmin hq₀.1 hq₀.2) (sq_nonneg _)

/-- **Uniform upper-threshold second-order bound on a ratio box.**  On the
one-sided part `q ≤ q₀`, one constant works for every base ratio in the box. -/
theorem abs_foldUpperMobius_secondOrder_remainder_le_uniform_box
    {L q q₀ qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) (hqq₀ : q ≤ q₀) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        foldUpperSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 := by
  have hq0 : 0 ≤ q := hqmin.le.trans hq.1
  have hq₀pos : 0 < q₀ := hqmin.trans_le hq₀.1
  have hq₀1 : q₀ < 1 := hq₀.2.trans_lt hqmax1
  calc
    |foldUpperMobius L q - foldUpperMobius L q₀ -
        L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
      (|L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * (q - q₀) ^ 2 :=
      abs_foldUpperMobius_secondOrder_remainder_le hq0 hq₀pos hqq₀ hq₀1
    _ ≤ foldUpperSecondOrderBoxConst L qmin qmax * (q - q₀) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (foldUpperSecondOrder_coefficient_le_box hqmin hqmax1 hq₀.1 hq₀.2)
        (sq_nonneg _)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
