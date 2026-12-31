import Trial.Power.OwnReference.FoldThresholdUniformParameterBoxRates

/-!
# Derivative bounds for the fold-threshold characterisation

The fold thresholds are the upper and lower Möbius maps of the square root of
the loss ratio.  This file records their explicit derivatives with respect to
the loss ratio and with respect to the two negative-power parameters, together
with uniform derivative bounds on an explicit compact parameter box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldSensitivityDerivatives

open Filter Set
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

variable {L q S c r : ℝ}

/-- Derivative of the upper Möbius map in the loss ratio. -/
lemma hasDerivAt_foldUpperMobius (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun q : ℝ => foldUpperMobius L q)
      (L / (Real.sqrt q * (1 - Real.sqrt q) ^ 2)) q := by
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt y) (1 / (2 * Real.sqrt q)) q :=
    Real.hasDerivAt_sqrt hq.ne'
  have hsqrt_lt : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq.le hq1
    simpa using h
  have hden : 1 - Real.sqrt q ≠ 0 := by linarith
  have hn : HasDerivAt (fun y : ℝ => L * (1 + Real.sqrt y))
      (L * (1 / (2 * Real.sqrt q))) q := by
    simpa [mul_comm] using ((hs.const_add 1).const_mul L)
  have hd : HasDerivAt (fun y : ℝ => 1 - Real.sqrt y)
      (-(1 / (2 * Real.sqrt q))) q := by
    simpa using (hs.const_sub 1)
  have h := hn.div hd hden
  unfold foldUpperMobius
  convert h using 1
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hs0, hden]
  ring

/-- Derivative of the lower Möbius map in the loss ratio. -/
lemma hasDerivAt_foldLowerMobius (hq : 0 < q) :
    HasDerivAt (fun q : ℝ => foldLowerMobius L q)
      (-L / (Real.sqrt q * (1 + Real.sqrt q) ^ 2)) q := by
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt y) (1 / (2 * Real.sqrt q)) q :=
    Real.hasDerivAt_sqrt hq.ne'
  have hden : 1 + Real.sqrt q ≠ 0 := by positivity
  have hn : HasDerivAt (fun y : ℝ => L * (1 - Real.sqrt y))
      (L * (-(1 / (2 * Real.sqrt q)))) q := by
    simpa [mul_comm] using ((hs.const_sub 1).const_mul L)
  have hd : HasDerivAt (fun y : ℝ => 1 + Real.sqrt y)
      (1 / (2 * Real.sqrt q)) q := by
    simpa using (hs.const_add 1)
  have h := hn.div hd hden
  unfold foldLowerMobius
  convert h using 1
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hs0, hden]
  ring

/-- Partial derivative of the two-power loss ratio in the first power. -/
lemma hasDerivAt_foldLossRatio_left (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => foldLossRatio s c r)
      (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2) S := by
  have hnum : HasDerivAt (fun s : ℝ => s * (1 + r) + c * r ^ 2) (1 + r) S := by
    simpa using ((hasDerivAt_id S).mul_const (1 + r)).add_const (c * r ^ 2)
  have hden' : HasDerivAt (fun s : ℝ => s + r + r ^ 2) 1 S := by
    simpa using (hasDerivAt_id S).add_const (r + r ^ 2)
  have h := hnum.div hden' hden
  unfold foldLossRatio
  convert h using 1
  field_simp [hden]
  ring

/-- Partial derivative of the two-power loss ratio in the second power. -/
lemma hasDerivAt_foldLossRatio_right (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => foldLossRatio S t r)
      (r ^ 2 / (S + r + r ^ 2)) c := by
  have hnum : HasDerivAt (fun t : ℝ => S * (1 + r) + t * r ^ 2) (r ^ 2) c := by
    simpa using (hasDerivAt_id c).mul_const (r ^ 2) |> fun h => h.const_add (S * (1 + r))
  have hden' : HasDerivAt (fun _t : ℝ => S + r + r ^ 2) 0 c := hasDerivAt_const c _
  have h := hnum.div hden' hden
  unfold foldLossRatio
  convert h using 1
  field_simp [hden]
  ring

/-- Derivative of the upper fold threshold with respect to the first negative
power, obtained by composing the Möbius derivative with the loss-ratio
derivative. -/
lemma hasDerivAt_foldUpperMobius_foldLossRatio_left
    (hq0 : 0 < foldLossRatio S c r) (hq1 : foldLossRatio S c r < 1)
    (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => foldUpperMobius L (foldLossRatio s c r))
      ((L / (Real.sqrt (foldLossRatio S c r) *
          (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
        (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)) S :=
  by
    have h := (hasDerivAt_foldUpperMobius (L := L) hq0 hq1).comp S
      (hasDerivAt_foldLossRatio_left (c := c) (r := r) (S := S) hden)
    simpa [Function.comp_def] using h

/-- Derivative of the upper fold threshold with respect to the second negative
power. -/
lemma hasDerivAt_foldUpperMobius_foldLossRatio_right
    (hq0 : 0 < foldLossRatio S c r) (hq1 : foldLossRatio S c r < 1)
    (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => foldUpperMobius L (foldLossRatio S t r))
      ((L / (Real.sqrt (foldLossRatio S c r) *
          (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
        (r ^ 2 / (S + r + r ^ 2))) c :=
  by
    have h := (hasDerivAt_foldUpperMobius (L := L) hq0 hq1).comp c
      (hasDerivAt_foldLossRatio_right (S := S) (r := r) (c := c) hden)
    simpa [Function.comp_def] using h

/-- Derivative of the lower fold threshold with respect to the first negative
power. -/
lemma hasDerivAt_foldLowerMobius_foldLossRatio_left
    (hq0 : 0 < foldLossRatio S c r) (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => foldLowerMobius L (foldLossRatio s c r))
      ((-L / (Real.sqrt (foldLossRatio S c r) *
          (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
        (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)) S :=
  by
    have h := (hasDerivAt_foldLowerMobius (L := L) hq0).comp S
      (hasDerivAt_foldLossRatio_left (c := c) (r := r) (S := S) hden)
    simpa [Function.comp_def] using h

/-- Derivative of the lower fold threshold with respect to the second negative
power. -/
lemma hasDerivAt_foldLowerMobius_foldLossRatio_right
    (hq0 : 0 < foldLossRatio S c r) (hden : S + r + r ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => foldLowerMobius L (foldLossRatio S t r))
      ((-L / (Real.sqrt (foldLossRatio S c r) *
          (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
        (r ^ 2 / (S + r + r ^ 2))) c :=
  by
    have h := (hasDerivAt_foldLowerMobius (L := L) hq0).comp c
      (hasDerivAt_foldLossRatio_right (S := S) (r := r) (c := c) hden)
    simpa [Function.comp_def] using h

/-- Uniform bound on the derivative of the upper Möbius map, on any ratio box
inside `(0,1)`. -/
lemma abs_deriv_foldUpperMobius_le_of_mem_Icc
    {qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) :
    |L / (Real.sqrt q * (1 - Real.sqrt q) ^ 2)| ≤
      |L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2) := by
  have hqpos : 0 < q := hqmin.trans_le hq.1
  have hqmax0 : 0 ≤ qmax := hqmin.le.trans hq.1 |>.trans hq.2
  have hsqmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hle : Real.sqrt qmin ≤ Real.sqrt q := Real.sqrt_le_sqrt hq.1
  have hqle : Real.sqrt q ≤ Real.sqrt qmax := Real.sqrt_le_sqrt hq.2
  have hsqmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfacmax : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsqmax1
  have hfac : 0 < 1 - Real.sqrt q := by linarith
  have hdenpos : 0 < Real.sqrt q * (1 - Real.sqrt q) ^ 2 := by positivity
  have hdenmin : 0 < Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hdenpos]
  apply div_le_div_of_nonneg_left (abs_nonneg L) hdenmin
  have hfac_le : (1 - Real.sqrt qmax) ^ 2 ≤ (1 - Real.sqrt q) ^ 2 := by
    apply pow_le_pow_left₀ hfacmax.le
    linarith
  exact mul_le_mul hle hfac_le (sq_nonneg _) hsq.le

/-- Uniform bound on the derivative of the lower Möbius map, on any ratio box
inside `(0,∞)`. -/
lemma abs_deriv_foldLowerMobius_le_of_mem_Icc
    {qmin qmax : ℝ} (hqmin : 0 < qmin) (hq : q ∈ Icc qmin qmax) :
    |-L / (Real.sqrt q * (1 + Real.sqrt q) ^ 2)| ≤
      |L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2) := by
  have hqpos : 0 < q := hqmin.trans_le hq.1
  have hsqmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hle : Real.sqrt qmin ≤ Real.sqrt q := Real.sqrt_le_sqrt hq.1
  have hdenpos : 0 < Real.sqrt q * (1 + Real.sqrt q) ^ 2 := by positivity
  have hdenmin : 0 < Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_of_pos hdenpos]
  apply div_le_div_of_nonneg_left (abs_nonneg L) hdenmin
  have hpow : (1 + Real.sqrt qmin) ^ 2 ≤ (1 + Real.sqrt q) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  exact mul_le_mul hle hpow (sq_nonneg _) hsq.le

/-- Derivative bound for the two-power loss ratio in the first negative power. -/
lemma abs_foldLossRatio_deriv_left_le (hS : 0 ≤ S) (hc : 0 ≤ c)
    (hc1 : c < 1) (hr : 0 < r) :
    |((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2| ≤ 1 / r := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hbpos : 0 < (r + r ^ 2) * (1 + r) - c * r ^ 2 :=
    foldLossRatio_bracket_pos hc1 hr
  have hble : (r + r ^ 2) * (1 + r) - c * r ^ 2 ≤ (r + r ^ 2) * (1 + r) :=
    foldLossRatio_bracket_le hc
  rw [abs_of_pos (div_pos hbpos (sq_pos_of_pos hD))]
  rw [div_le_iff₀ (sq_pos_of_pos hD)]
  calc
    (r + r ^ 2) * (1 + r) - c * r ^ 2 ≤ (r + r ^ 2) * (1 + r) := hble
    _ = (1 / r) * (r + r ^ 2) ^ 2 := by
      field_simp [hr.ne']
    _ ≤ (1 / r) * (S + r + r ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- Derivative bound for the two-power loss ratio in the second negative power. -/
lemma abs_foldLossRatio_deriv_right_le (hS : 0 ≤ S) (hr : 0 < r) :
    |r ^ 2 / (S + r + r ^ 2)| ≤ r / (1 + r) := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  rw [abs_of_pos (div_pos (sq_pos_of_pos hr) hD)]
  rw [div_le_div_iff₀ hD (by positivity)]
  nlinarith [mul_nonneg hr.le hS]

/-! ## Uniform bounds in the two negative-power parameters -/

/-- Uniform derivative bound for the upper fold threshold in the first
negative power. -/
theorem abs_deriv_foldUpperMobius_foldLossRatio_left_le
    {qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hS : 0 ≤ S) (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r)
    (hq : foldLossRatio S c r ∈ Icc qmin qmax) :
    |(L / (Real.sqrt (foldLossRatio S c r) *
        (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)| ≤
      (|L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2)) * (1 / r) := by
  have hA := abs_deriv_foldUpperMobius_le_of_mem_Icc (L := L) hqmin hqmax1 hq
  have hB := abs_foldLossRatio_deriv_left_le (S := S) (c := c) (r := r)
    hS hc hc1 hr
  have hqmax0 : 0 ≤ qmax := hqmin.le.trans hq.1 |>.trans hq.2
  have hsqmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hC : 0 ≤ |L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2) :=
    div_nonneg (abs_nonneg L) (by
      have h1 : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
      have h2 : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsqmax1
      positivity)
  calc
    |(L / (Real.sqrt (foldLossRatio S c r) *
        (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)| =
        |L / (Real.sqrt (foldLossRatio S c r) *
          (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)| *
        |((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2| :=
      abs_mul _ _
    _ ≤ (|L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2)) * (1 / r) :=
      mul_le_mul hA hB (abs_nonneg _) hC

/-- Uniform derivative bound for the upper fold threshold in the second
negative power. -/
theorem abs_deriv_foldUpperMobius_foldLossRatio_right_le
    {qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hS : 0 ≤ S) (hr : 0 < r)
    (hq : foldLossRatio S c r ∈ Icc qmin qmax) :
    |(L / (Real.sqrt (foldLossRatio S c r) *
        (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (r ^ 2 / (S + r + r ^ 2))| ≤
      (|L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2)) * (r / (1 + r)) := by
  have hA := abs_deriv_foldUpperMobius_le_of_mem_Icc (L := L) hqmin hqmax1 hq
  have hB := abs_foldLossRatio_deriv_right_le (S := S) (r := r) hS hr
  have hqmax0 : 0 ≤ qmax := hqmin.le.trans hq.1 |>.trans hq.2
  have hsqmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hC : 0 ≤ |L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2) :=
    div_nonneg (abs_nonneg L) (by
      have h1 : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
      have h2 : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsqmax1
      positivity)
  calc
    |(L / (Real.sqrt (foldLossRatio S c r) *
        (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (r ^ 2 / (S + r + r ^ 2))| =
        |L / (Real.sqrt (foldLossRatio S c r) *
          (1 - Real.sqrt (foldLossRatio S c r)) ^ 2)| *
        |r ^ 2 / (S + r + r ^ 2)| :=
      abs_mul _ _
    _ ≤ (|L| / (Real.sqrt qmin * (1 - Real.sqrt qmax) ^ 2)) *
        (r / (1 + r)) :=
      mul_le_mul hA hB (abs_nonneg _) hC

/-- Uniform derivative bound for the lower fold threshold in the first
negative power. -/
theorem abs_deriv_foldLowerMobius_foldLossRatio_left_le
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hS : 0 ≤ S) (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r)
    (hq : foldLossRatio S c r ∈ Icc qmin qmax) :
    |(-L / (Real.sqrt (foldLossRatio S c r) *
        (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)| ≤
      (|L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2)) * (1 / r) := by
  have hA := abs_deriv_foldLowerMobius_le_of_mem_Icc (L := L) hqmin hq
  have hB := abs_foldLossRatio_deriv_left_le (S := S) (c := c) (r := r)
    hS hc hc1 hr
  have hC : 0 ≤ |L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2) :=
    div_nonneg (abs_nonneg L) (by
      have h1 : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
      positivity)
  calc
    |(-L / (Real.sqrt (foldLossRatio S c r) *
        (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2)| =
        |-L / (Real.sqrt (foldLossRatio S c r) *
          (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)| *
        |((r + r ^ 2) * (1 + r) - c * r ^ 2) / (S + r + r ^ 2) ^ 2| :=
      abs_mul _ _
    _ ≤ (|L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2)) * (1 / r) :=
      mul_le_mul hA hB (abs_nonneg _) hC

/-- Uniform derivative bound for the lower fold threshold in the second
negative power. -/
theorem abs_deriv_foldLowerMobius_foldLossRatio_right_le
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hS : 0 ≤ S) (hr : 0 < r)
    (hq : foldLossRatio S c r ∈ Icc qmin qmax) :
    |(-L / (Real.sqrt (foldLossRatio S c r) *
        (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (r ^ 2 / (S + r + r ^ 2))| ≤
      (|L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2)) * (r / (1 + r)) := by
  have hA := abs_deriv_foldLowerMobius_le_of_mem_Icc (L := L) hqmin hq
  have hB := abs_foldLossRatio_deriv_right_le (S := S) (r := r) hS hr
  have hC : 0 ≤ |L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2) :=
    div_nonneg (abs_nonneg L) (by
      have h1 : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
      positivity)
  calc
    |(-L / (Real.sqrt (foldLossRatio S c r) *
        (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)) *
      (r ^ 2 / (S + r + r ^ 2))| =
        |-L / (Real.sqrt (foldLossRatio S c r) *
          (1 + Real.sqrt (foldLossRatio S c r)) ^ 2)| *
        |r ^ 2 / (S + r + r ^ 2)| :=
      abs_mul _ _
    _ ≤ (|L| / (Real.sqrt qmin * (1 + Real.sqrt qmin) ^ 2)) *
        (r / (1 + r)) :=
      mul_le_mul hA hB (abs_nonneg _) hC

/-! ## The explicit rational parameter box `S ∈ [0,1/2]`, `c ∈ [1/2,3/5]`, `r = 1` -/

/-- On the rational negative-power box, the loss ratio lies in
`[1/4, 16/25]`. -/
lemma foldLossRatio_mem_rational_box {S c : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    foldLossRatio S c 1 ∈ Icc (1 / 4) (16 / 25) := by
  have h := foldLossRatio_mem_box (Smin := 0) (Smax := 1 / 2)
    (cmin := 1 / 2) (cmax := 3 / 5) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) hS.1 hS.2 hc.1 hc.2
  rw [foldLossRatio_zero_one_half_one, foldLossRatio_one_half_three_fifths_one] at h
  exact h

lemma sqrt_one_quarter_rational_box : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

lemma sqrt_sixteen_twentyfifths_rational_box :
    Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The upper Möbius derivative is bounded by `50 * |L|` on the rational ratio
box `[1/4,16/25]`. -/
lemma abs_deriv_foldUpperMobius_le_rational_ratio_box {q : ℝ}
    (hq : q ∈ Icc (1 / 4) (16 / 25)) :
    |L / (Real.sqrt q * (1 - Real.sqrt q) ^ 2)| ≤ 50 * |L| := by
  have h := abs_deriv_foldUpperMobius_le_of_mem_Icc (L := L)
    (qmin := 1 / 4) (qmax := 16 / 25) (by norm_num) (by norm_num) hq
  rw [sqrt_one_quarter_rational_box, sqrt_sixteen_twentyfifths_rational_box] at h
  convert h using 1
  field_simp
  ring

/-- The lower Möbius derivative is bounded by `|L|` on the rational ratio box
`[1/4,16/25]`. -/
lemma abs_deriv_foldLowerMobius_le_rational_ratio_box {q : ℝ}
    (hq : q ∈ Icc (1 / 4) (16 / 25)) :
    |-L / (Real.sqrt q * (1 + Real.sqrt q) ^ 2)| ≤ |L| := by
  have h := abs_deriv_foldLowerMobius_le_of_mem_Icc (L := L)
    (qmin := 1 / 4) (qmax := 16 / 25) (by norm_num) hq
  rw [sqrt_one_quarter_rational_box] at h
  calc
    |-L / (Real.sqrt q * (1 + Real.sqrt q) ^ 2)| ≤
        |L| / (1 / 2 * (1 + 1 / 2) ^ 2) := h
    _ = (8 / 9 : ℝ) * |L| := by norm_num; ring
    _ ≤ |L| := by nlinarith [abs_nonneg L]

/-- Explicit uniform derivative bound for the upper fold threshold in `S` on
the rational parameter box. -/
theorem abs_deriv_foldUpperMobius_foldLossRatio_left_le_rational_box
    {S c : ℝ} (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    |(Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2)| ≤
      50 * Real.log 2 := by
  have hq := foldLossRatio_mem_rational_box hS hc
  have hA : |Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
      (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)| ≤
      50 * Real.log 2 := by
    have h := abs_deriv_foldUpperMobius_le_rational_ratio_box (L := Real.log 2) hq
    rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h
    exact h
  have hB : |((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2| ≤ 1 := by
    have h := abs_foldLossRatio_deriv_left_le (S := S) (c := c) (r := 1)
      hS.1 (by linarith [hc.1]) (by linarith [hc.2]) (by norm_num)
    simpa using h
  calc
    |(Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2)| =
        |Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
          (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)| *
        |((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2| :=
      abs_mul _ _
    _ ≤ (50 * Real.log 2) * 1 :=
      mul_le_mul hA hB (abs_nonneg _) (by positivity)
    _ = 50 * Real.log 2 := by ring

/-- Explicit uniform derivative bound for the upper fold threshold in `c` on
the rational parameter box. -/
theorem abs_deriv_foldUpperMobius_foldLossRatio_right_le_rational_box
    {S c : ℝ} (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    |(Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (1 ^ 2 / (S + 1 + 1 ^ 2))| ≤ 25 * Real.log 2 := by
  have hq := foldLossRatio_mem_rational_box hS hc
  have hA : |Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
      (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)| ≤
      50 * Real.log 2 := by
    have h := abs_deriv_foldUpperMobius_le_rational_ratio_box (L := Real.log 2) hq
    rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h
    exact h
  have hB : |1 ^ 2 / (S + 1 + 1 ^ 2)| ≤ 1 / 2 := by
    have h := abs_foldLossRatio_deriv_right_le (S := S) (r := 1)
      hS.1 (by norm_num)
    norm_num at h
    simpa using h
  calc
    |(Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (1 ^ 2 / (S + 1 + 1 ^ 2))| =
        |Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
          (1 - Real.sqrt (foldLossRatio S c 1)) ^ 2)| *
        |1 ^ 2 / (S + 1 + 1 ^ 2)| :=
      abs_mul _ _
    _ ≤ (50 * Real.log 2) * (1 / 2) :=
      mul_le_mul hA hB (abs_nonneg _) (by positivity)
    _ = 25 * Real.log 2 := by ring

/-- Explicit uniform derivative bound for the lower fold threshold in `S` on
the rational parameter box. -/
theorem abs_deriv_foldLowerMobius_foldLossRatio_left_le_rational_box
    {S c : ℝ} (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    |(-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2)| ≤
      Real.log 2 := by
  have hq := foldLossRatio_mem_rational_box hS hc
  have hA : |-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
      (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)| ≤ Real.log 2 := by
    have h := abs_deriv_foldLowerMobius_le_rational_ratio_box (L := Real.log 2) hq
    rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h
    exact h
  have hB : |((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2| ≤ 1 := by
    have h := abs_foldLossRatio_deriv_left_le (S := S) (c := c) (r := 1)
      hS.1 (by linarith [hc.1]) (by linarith [hc.2]) (by norm_num)
    simpa using h
  calc
    |(-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2)| =
        |-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
          (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)| *
        |((1 + 1 ^ 2) * (1 + 1) - c * 1 ^ 2) / (S + 1 + 1 ^ 2) ^ 2| :=
      abs_mul _ _
    _ ≤ Real.log 2 * 1 :=
      mul_le_mul hA hB (abs_nonneg _) (Real.log_pos (by norm_num)).le
    _ = Real.log 2 := by ring

/-- Explicit uniform derivative bound for the lower fold threshold in `c` on
the rational parameter box. -/
theorem abs_deriv_foldLowerMobius_foldLossRatio_right_le_rational_box
    {S c : ℝ} (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    |(-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (1 ^ 2 / (S + 1 + 1 ^ 2))| ≤ Real.log 2 / 2 := by
  have hq := foldLossRatio_mem_rational_box hS hc
  have hA : |-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
      (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)| ≤ Real.log 2 := by
    have h := abs_deriv_foldLowerMobius_le_rational_ratio_box (L := Real.log 2) hq
    rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h
    exact h
  have hB : |1 ^ 2 / (S + 1 + 1 ^ 2)| ≤ 1 / 2 := by
    have h := abs_foldLossRatio_deriv_right_le (S := S) (r := 1)
      hS.1 (by norm_num)
    norm_num at h
    simpa using h
  calc
    |(-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
        (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)) *
      (1 ^ 2 / (S + 1 + 1 ^ 2))| =
        |-Real.log 2 / (Real.sqrt (foldLossRatio S c 1) *
          (1 + Real.sqrt (foldLossRatio S c 1)) ^ 2)| *
        |1 ^ 2 / (S + 1 + 1 ^ 2)| :=
      abs_mul _ _
    _ ≤ Real.log 2 * (1 / 2) :=
      mul_le_mul hA hB (abs_nonneg _) (Real.log_pos (by norm_num)).le
    _ = Real.log 2 / 2 := by ring

end SafeAgents.StockChain.OwnFixedPoint.FoldSensitivityDerivatives
