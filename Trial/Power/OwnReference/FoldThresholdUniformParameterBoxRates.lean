import Trial.Power.OwnReference.FoldThresholdUniformParameterBox

/-!
# Uniform first-order fold-threshold rates on a parameter box

The merged quantitative estimates bound the Möbius maps pointwise in the loss
ratio.  Here the endpoint-ratio box and the joint Lipschitz estimate for
`foldLossRatio` give one constant, directly in the two parameter errors, for
every pair of points in a negative-power parameter box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Set
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

/-- The explicit joint parameter-error modulus for the pure-loss ratio. -/
noncomputable def foldParameterError (S S₀ c c₀ r : ℝ) : ℝ :=
  |S - S₀| / r + (r / (1 + r)) * |c - c₀|

/-- The joint Lipschitz estimate for `foldLossRatio` in the packaged parameter
error. -/
lemma abs_foldLossRatio_sub_le_foldParameterError {S S₀ c c₀ r : ℝ}
    (hS : 0 ≤ S) (hS₀ : 0 ≤ S₀) (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r) :
    |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      foldParameterError S S₀ c c₀ r := by
  exact abs_foldLossRatio_sub_le hS hS₀ hc hc1 hr

/-- **Uniform lower-Möbius Lipschitz bound directly in parameter errors.**
The constant depends only on the lowest endpoint ratio of the box. -/
theorem abs_foldLowerMobius_foldLossRatio_sub_le_uniform_parameter_box
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldLowerMobius L (foldLossRatio S c r) -
      foldLowerMobius L (foldLossRatio S₀ c₀ r)| ≤
      (|L| / Real.sqrt (foldLossRatio Smin cmin r)) *
        foldParameterError S S₀ c c₀ r := by
  have hq := foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  have hq₀ := foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      foldParameterError S S₀ c c₀ r :=
    abs_foldLossRatio_sub_le_foldParameterError (hSmin.trans hSlo)
      (hSmin.trans hS₀lo) (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  have hcoef : 0 ≤ |L| / Real.sqrt (foldLossRatio Smin cmin r) :=
    div_nonneg (abs_nonneg L) (Real.sqrt_nonneg _)
  calc
    |foldLowerMobius L (foldLossRatio S c r) -
        foldLowerMobius L (foldLossRatio S₀ c₀ r)| ≤
        (|L| / Real.sqrt (foldLossRatio Smin cmin r)) *
          |foldLossRatio S c r - foldLossRatio S₀ c₀ r| :=
      abs_foldLowerMobius_sub_le_of_ratio_bounds hqmin hq.1 hq₀.1
    _ ≤ (|L| / Real.sqrt (foldLossRatio Smin cmin r)) *
        foldParameterError S S₀ c c₀ r :=
      mul_le_mul_of_nonneg_left hδ hcoef

/-- **Uniform upper-Möbius Lipschitz bound directly in parameter errors.**
The constant uses both endpoint ratios and is valid independently of the
ordering of the two interior parameter pairs. -/
theorem abs_foldUpperMobius_foldLossRatio_sub_le_uniform_parameter_box
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hqmax1 : foldLossRatio Smax cmax r < 1)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldUpperMobius L (foldLossRatio S c r) -
      foldUpperMobius L (foldLossRatio S₀ c₀ r)| ≤
      (|L| / ((1 - Real.sqrt (foldLossRatio Smax cmax r)) ^ 2 *
        Real.sqrt (foldLossRatio Smin cmin r))) *
        foldParameterError S S₀ c c₀ r := by
  have hq := foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  have hq₀ := foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi
  have hbox : foldLossRatio Smin cmin r ≤ foldLossRatio Smax cmax r :=
    hq.1.trans hq.2
  have hqmax0 : 0 ≤ foldLossRatio Smax cmax r := hqmin.le.trans hbox
  have hsqrtmax : Real.sqrt (foldLossRatio Smax cmax r) < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hsqrtmin : 0 < Real.sqrt (foldLossRatio Smin cmin r) :=
    Real.sqrt_pos.mpr hqmin
  have hfactor : 0 < 1 - Real.sqrt (foldLossRatio Smax cmax r) :=
    sub_pos.mpr hsqrtmax
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      foldParameterError S S₀ c c₀ r :=
    abs_foldLossRatio_sub_le_foldParameterError (hSmin.trans hSlo)
      (hSmin.trans hS₀lo) (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  have hcoef : 0 ≤ |L| / ((1 - Real.sqrt (foldLossRatio Smax cmax r)) ^ 2 *
      Real.sqrt (foldLossRatio Smin cmin r)) :=
    div_nonneg (abs_nonneg L)
      (mul_pos (sq_pos_of_pos hfactor) hsqrtmin).le
  calc
    |foldUpperMobius L (foldLossRatio S c r) -
        foldUpperMobius L (foldLossRatio S₀ c₀ r)| ≤
        (|L| / ((1 - Real.sqrt (foldLossRatio Smax cmax r)) ^ 2 *
          Real.sqrt (foldLossRatio Smin cmin r))) *
          |foldLossRatio S c r - foldLossRatio S₀ c₀ r| :=
      abs_foldUpperMobius_sub_le_of_ratio_bounds hqmin hq.1 hq₀.1
        (Real.sqrt_le_sqrt hq.2) (Real.sqrt_le_sqrt hq₀.2) hsqrtmax
    _ ≤ (|L| / ((1 - Real.sqrt (foldLossRatio Smax cmax r)) ^ 2 *
        Real.sqrt (foldLossRatio Smin cmin r))) *
        foldParameterError S S₀ c c₀ r :=
      mul_le_mul_of_nonneg_left hδ hcoef

/-- **Uniform lower third-order remainder directly in parameter errors.**
The linear and quadratic terms still use the exact ratio difference, while
the cubic remainder uses the common parameter-error modulus. -/
theorem abs_foldLowerMobius_foldLossRatio_thirdOrder_remainder_le_uniform_parameter_box_of_error
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldLowerMobius L (foldLossRatio S c r) -
      foldLowerMobius L (foldLossRatio S₀ c₀ r) +
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 + Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2) -
      L * (1 + 3 * Real.sqrt (foldLossRatio S₀ c₀ r)) *
        (foldLossRatio S c r - foldLossRatio S₀ c₀ r) ^ 2 /
        (4 * Real.sqrt (foldLossRatio S₀ c₀ r) ^ 3 *
          (1 + Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 3)| ≤
      foldLowerThirdOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (foldParameterError S S₀ c c₀ r) ^ 3 := by
  have hq := foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  have hq₀ := foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      foldParameterError S S₀ c c₀ r :=
    abs_foldLossRatio_sub_le_foldParameterError (hSmin.trans hSlo)
      (hSmin.trans hS₀lo) (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  exact abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box_of_error
    (L := L) (q := foldLossRatio S c r) (q₀ := foldLossRatio S₀ c₀ r)
    (qmin := foldLossRatio Smin cmin r) (qmax := foldLossRatio Smax cmax r)
    (E := foldParameterError S S₀ c c₀ r) hqmin hq hq₀ hδ

/-- **Uniform upper third-order remainder directly in parameter errors.**
One explicit constant works for every ordered or unordered pair of interior
parameter points in the box. -/
theorem abs_foldUpperMobius_foldLossRatio_thirdOrder_remainder_le_uniform_parameter_box_of_error
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hqmax1 : foldLossRatio Smax cmax r < 1)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldUpperMobius L (foldLossRatio S c r) -
      foldUpperMobius L (foldLossRatio S₀ c₀ r) -
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 - Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2) -
      L * (3 * Real.sqrt (foldLossRatio S₀ c₀ r) - 1) *
        (foldLossRatio S c r - foldLossRatio S₀ c₀ r) ^ 2 /
        (4 * Real.sqrt (foldLossRatio S₀ c₀ r) ^ 3 *
          (1 - Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 3)| ≤
      foldUpperThirdOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (foldParameterError S S₀ c c₀ r) ^ 3 := by
  have hq := foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  have hq₀ := foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      foldParameterError S S₀ c c₀ r :=
    abs_foldLossRatio_sub_le_foldParameterError (hSmin.trans hSlo)
      (hSmin.trans hS₀lo) (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  exact abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box_of_error
    (L := L) (q := foldLossRatio S c r) (q₀ := foldLossRatio S₀ c₀ r)
    (qmin := foldLossRatio Smin cmin r) (qmax := foldLossRatio Smax cmax r)
    (E := foldParameterError S S₀ c c₀ r) hqmin hqmax1 hq hq₀ hδ

/-- The lower endpoint ratio of the rational test box. -/
lemma foldLossRatio_zero_one_half_one :
    foldLossRatio 0 (1 / 2) 1 = (1 / 4 : ℝ) := by
  norm_num [foldLossRatio]

/-- The upper endpoint ratio of the rational test box. -/
lemma foldLossRatio_one_half_three_fifths_one :
    foldLossRatio (1 / 2) (3 / 5) 1 = (16 / 25 : ℝ) := by
  norm_num [foldLossRatio]

private lemma sqrt_one_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_sixteen_twentyfifths : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The lower third-order box constant evaluated on the rational endpoint
ratios `1/4` and `16/25`. -/
lemma foldLowerThirdOrderBoxConst_rational_box (L : ℝ) :
    foldLowerThirdOrderBoxConst L (1 / 4) (16 / 25) =
      (9472 / 25 : ℝ) * |L| := by
  simp only [foldLowerThirdOrderBoxConst, foldThirdOrderNumeratorBound,
    sqrt_one_quarter, sqrt_sixteen_twentyfifths]
  ring

/-- The upper third-order box constant evaluated on the same rational
endpoint ratios. -/
lemma foldUpperThirdOrderBoxConst_rational_box (L : ℝ) :
    foldUpperThirdOrderBoxConst L (1 / 4) (16 / 25) =
      236800 * |L| := by
  simp only [foldUpperThirdOrderBoxConst, foldThirdOrderNumeratorBound,
    sqrt_one_quarter, sqrt_sixteen_twentyfifths]
  ring

/-- **Explicit uniform lower rate on a rational parameter box.**  On
`S ∈ [0,1/2]`, `c ∈ [1/2,3/5]` and `r = 1`, the endpoint ratios are `1/4`
and `16/25`, and the lower Lipschitz constant evaluates to `2 * |L|`. -/
theorem abs_foldLowerMobius_foldLossRatio_sub_le_uniform_rational_box
    {L S S₀ c c₀ : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5))
    (hS₀ : S₀ ∈ Icc 0 (1 / 2)) (hc₀ : c₀ ∈ Icc (1 / 2) (3 / 5)) :
    |foldLowerMobius L (foldLossRatio S c 1) -
      foldLowerMobius L (foldLossRatio S₀ c₀ 1)| ≤
      2 * |L| * foldParameterError S S₀ c c₀ 1 := by
  have h := abs_foldLowerMobius_foldLossRatio_sub_le_uniform_parameter_box
    (L := L) (Smin := 0) (Smax := 1 / 2) (cmin := 1 / 2) (cmax := 3 / 5)
    (r := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [foldLossRatio_zero_one_half_one]; norm_num)
    hS.1 hS.2 hc.1 hc.2 hS₀.1 hS₀.2 hc₀.1 hc₀.2
  rw [foldLossRatio_zero_one_half_one, sqrt_one_quarter] at h
  convert h using 1
  ring

/-- **Explicit uniform upper rate on a rational parameter box.**  The same
endpoint calculation makes the upper Lipschitz constant exactly `50 * |L|`. -/
theorem abs_foldUpperMobius_foldLossRatio_sub_le_uniform_rational_box
    {L S S₀ c c₀ : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5))
    (hS₀ : S₀ ∈ Icc 0 (1 / 2)) (hc₀ : c₀ ∈ Icc (1 / 2) (3 / 5)) :
    |foldUpperMobius L (foldLossRatio S c 1) -
      foldUpperMobius L (foldLossRatio S₀ c₀ 1)| ≤
      50 * |L| * foldParameterError S S₀ c c₀ 1 := by
  have h := abs_foldUpperMobius_foldLossRatio_sub_le_uniform_parameter_box
    (L := L) (Smin := 0) (Smax := 1 / 2) (cmin := 1 / 2) (cmax := 3 / 5)
    (r := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [foldLossRatio_zero_one_half_one]; norm_num)
    (by rw [foldLossRatio_one_half_three_fifths_one]; norm_num)
    hS.1 hS.2 hc.1 hc.2 hS₀.1 hS₀.2 hc₀.1 hc₀.2
  rw [foldLossRatio_zero_one_half_one, foldLossRatio_one_half_three_fifths_one,
    sqrt_one_quarter, sqrt_sixteen_twentyfifths] at h
  convert h using 1
  ring

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
