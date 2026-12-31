import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryRates

/-!
# Sharpened explicit rates for the own-reference fold thresholds

The earlier Möbius error bounds discard factors in the exact denominator.
This file retains those factors, giving strictly smaller constants relative to
a fixed positive limiting ratio, and propagates the improvements to the
explicit large-`ζ` and small-`γh` threshold rates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.GammahInfinity
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

variable {L a b r γh ζ γr η : ℝ}

/-- Exact difference formula for the lower Möbius expression in the loss-ratio
variable.  Unlike the square-root difference formula, this keeps the factor
`√a + √b` coming from rationalising the square roots. -/
lemma foldLowerMobius_sub_ratio_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    foldLowerMobius L a - foldLowerMobius L b =
      2 * L * (b - a) /
        ((Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
          (1 + Real.sqrt b)) := by
  have hx : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos hx hy
  have hxa : 1 + Real.sqrt a ≠ 0 := by positivity
  have hyb : 1 + Real.sqrt b ≠ 0 := by positivity
  have hid : Real.sqrt b - Real.sqrt a =
      (b - a) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsum.ne']
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  unfold foldLowerMobius
  rw [foldLowerMobius_sub_eq (L := L) (s := Real.sqrt a) (t := Real.sqrt b)
    hxa hyb, hid]
  field_simp [hsum.ne', hxa, hyb]

/-- Sharpened lower-Möbius error bound relative to a fixed positive ratio.
The previous constant was `2 * |L| / √b`; retaining the factor `1 + √b`
in the exact denominator gives the strictly smaller constant below. -/
lemma abs_foldLowerMobius_sub_le_of_right_pos_sharpened {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    |foldLowerMobius L a - foldLowerMobius L b| ≤
      (2 * |L| / (Real.sqrt b * (1 + Real.sqrt b))) * |a - b| := by
  have hx : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos hx hy
  have hD : 0 < (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
      (1 + Real.sqrt b) := by positivity
  have hD₀ : 0 < Real.sqrt b * (1 + Real.sqrt b) := by positivity
  have hden : Real.sqrt b * (1 + Real.sqrt b) ≤
      (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
        (1 + Real.sqrt b) := by
    have h₁ : Real.sqrt b * (1 + Real.sqrt b) ≤
        (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h₂ : (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b) ≤
        (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
          (1 + Real.sqrt b) := by
      have hA : 0 ≤ (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b) := by
        positivity
      have h := mul_le_mul_of_nonneg_left
        (show 1 ≤ 1 + Real.sqrt a by linarith) hA
      calc
        (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b) =
            ((Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b)) * 1 := by ring
        _ ≤ ((Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt b)) *
            (1 + Real.sqrt a) := h
        _ = (Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
            (1 + Real.sqrt b) := by ring
    exact h₁.trans h₂
  rw [foldLowerMobius_sub_ratio_eq (L := L) ha hb, abs_div, abs_of_pos hD]
  have hnum : |2 * L * (b - a)| = 2 * |L| * |a - b| := by
    calc
      |2 * L * (b - a)| = |2 * L| * |b - a| := abs_mul _ _
      _ = 2 * |L| * |a - b| := by rw [abs_mul, abs_sub_comm]; norm_num
  rw [hnum]
  calc
    2 * |L| * |a - b| /
        ((Real.sqrt a + Real.sqrt b) * (1 + Real.sqrt a) *
          (1 + Real.sqrt b)) ≤
        2 * |L| * |a - b| / (Real.sqrt b * (1 + Real.sqrt b)) :=
      div_le_div_of_nonneg_left (by positivity) hD₀ hden
    _ = (2 * |L| / (Real.sqrt b * (1 + Real.sqrt b))) * |a - b| := by ring

/-- Sharpened explicit convergence rate for the lower fold threshold as
`ζ → ∞`.  The additional factor `1 + √q∞` in the denominator improves the
constant in `abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le_sharpened
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 + Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)))) *
        ((1 / γr + γr / (1 + γr)) * (η / ζ)) := by
  rw [← foldLowerMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Sharpened explicit convergence rate for the lower fold threshold as
positive `γh` tends to zero.  The additional factor `1 + √q₀` improves the
constant in
`abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_sub_limit_le`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_sub_limit_le_sharpened
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)))) *
        ((η / ζ) * (γh ^ ζ / γr)) := by
  rw [← foldLowerMobius_gammah_zero_right_eq_radical hγr.le,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_pos_of_right_pos zero_le_one (stockLossC_pos ζ η) hγr
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 1 (stockLossC ζ η) γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_zero_right_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Exact difference formula for the upper Möbius expression in the loss-ratio
variable, below ratio one. -/
lemma foldUpperMobius_sub_ratio_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ha1 : Real.sqrt a < 1) (hb1 : Real.sqrt b < 1) :
    foldUpperMobius L a - foldUpperMobius L b =
      2 * L * (a - b) /
        ((Real.sqrt a + Real.sqrt b) * (1 - Real.sqrt a) *
          (1 - Real.sqrt b)) := by
  have hx : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos hx hy
  have hxa : 1 - Real.sqrt a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hyb : 1 - Real.sqrt b ≠ 0 := (sub_pos.mpr hb1).ne'
  have hid : Real.sqrt a - Real.sqrt b =
      (a - b) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsum.ne']
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  unfold foldUpperMobius
  rw [foldUpperMobius_sub_eq (L := L) (s := Real.sqrt a) (t := Real.sqrt b)
    hxa hyb, hid]
  field_simp [hsum.ne', hxa, hyb]

/-- Sharpened one-sided upper-Möbius error bound for `0 ≤ a ≤ b < 1`.
On this interval the exact denominator is minimised at an endpoint.  The
resulting `min` factor retains that endpoint information and improves the
former constant `2 * |L| / (√b * (1 - √b)^2)`. -/
lemma abs_foldUpperMobius_sub_le_of_left_le_sharpened {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (hb1 : b < 1) :
    |foldUpperMobius L a - foldUpperMobius L b| ≤
      (2 * |L| /
        (Real.sqrt b * (1 - Real.sqrt b) *
          min 1 (2 * (1 - Real.sqrt b)))) * |a - b| := by
  have hx : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hy1 : Real.sqrt b < 1 := by
    have h := Real.sqrt_lt_sqrt hb.le hb1
    simpa using h
  have hx1 : Real.sqrt a < 1 := hxy.trans_lt hy1
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos hx hy
  have hD : 0 < (Real.sqrt a + Real.sqrt b) * (1 - Real.sqrt a) *
      (1 - Real.sqrt b) := by positivity
  have hmin : 0 < min 1 (2 * (1 - Real.sqrt b)) :=
    lt_min zero_lt_one (by linarith)
  have hD₀ : 0 < Real.sqrt b * (1 - Real.sqrt b) *
      min 1 (2 * (1 - Real.sqrt b)) := by positivity
  have hden : Real.sqrt b * (1 - Real.sqrt b) *
      min 1 (2 * (1 - Real.sqrt b)) ≤
      (Real.sqrt a + Real.sqrt b) * (1 - Real.sqrt a) *
        (1 - Real.sqrt b) := by
    rcases le_total (Real.sqrt b) (1 / 2) with hyhalf | hyhalf
    · have hmin_eq : min 1 (2 * (1 - Real.sqrt b)) = 1 :=
        min_eq_left (by linarith)
      rw [hmin_eq]
      have h₁ : 0 ≤ Real.sqrt a *
          (1 - Real.sqrt a - Real.sqrt b) :=
        mul_nonneg hx (by linarith)
      have hfactor := mul_nonneg (sub_nonneg.mpr hy1.le) h₁
      nlinarith [hfactor]
    · have hmin_eq : min 1 (2 * (1 - Real.sqrt b)) =
          2 * (1 - Real.sqrt b) :=
        min_eq_right (by linarith)
      rw [hmin_eq]
      have h₁ : 0 ≤ (Real.sqrt b - Real.sqrt a) *
          (Real.sqrt a + 2 * Real.sqrt b - 1) :=
        mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
      have hfactor := mul_nonneg (sub_nonneg.mpr hy1.le) h₁
      nlinarith [hfactor]
  rw [foldUpperMobius_sub_ratio_eq (L := L) ha hb hx1 hy1,
    abs_div, abs_of_pos hD]
  have hnum : |2 * L * (a - b)| = 2 * |L| * |a - b| := by
    calc
      |2 * L * (a - b)| = |2 * L| * |a - b| := abs_mul _ _
      _ = 2 * |L| * |a - b| := by rw [abs_mul]; norm_num
  rw [hnum]
  calc
    2 * |L| * |a - b| /
        ((Real.sqrt a + Real.sqrt b) * (1 - Real.sqrt a) *
          (1 - Real.sqrt b)) ≤
        2 * |L| * |a - b| /
          (Real.sqrt b * (1 - Real.sqrt b) *
            min 1 (2 * (1 - Real.sqrt b))) :=
      div_le_div_of_nonneg_left (by positivity) hD₀ hden
    _ = (2 * |L| /
        (Real.sqrt b * (1 - Real.sqrt b) *
          min 1 (2 * (1 - Real.sqrt b)))) * |a - b| := by ring

/-- Sharpened explicit convergence rate for the upper fold threshold as
`ζ → ∞` in the nondegenerate regime `1 < γh`.  The one-sided loss-ratio
estimate replaces the former two-sided square-root box constant. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt_sharpened
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hγh1 : 1 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 - Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) *
          min 1 (2 * (1 - Real.sqrt
            (foldLossRatio (stockZetaInfPower γh η) 1 γr))))) *
        ((1 / γr + γr / (1 + γr)) * (η / ζ)) := by
  rw [← foldUpperMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stock_zeta_le_limit_of_one_lt hγh hγh1 hζ hη hγr
  have hqinf1 : foldLossRatio (stockZetaInfPower γh η) 1 γr < 1 :=
    foldLossRatio_stockZetaInf_lt_one_of_one_lt hγh1 hη hγr
  have hy1 : Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hqinf.le hqinf1
    simpa using h
  have hmin : 0 < min 1 (2 * (1 -
      Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr))) :=
    lt_min zero_lt_one (by linarith)
  have hmob := abs_foldUpperMobius_sub_le_of_left_le_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr) hq0 hqinf hqle hqinf1
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Sharpened explicit convergence rate for the upper fold threshold as
positive `γh` tends to zero, using the one-sided loss-ratio estimate. -/
theorem abs_stockOwnFoldStrengthThreshold_gammah_zero_right_sub_limit_le_sharpened
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) *
          min 1 (2 * (1 - Real.sqrt
            (foldLossRatio 1 (stockLossC ζ η) γr))))) *
        ((η / ζ) * (γh ^ ζ / γr)) := by
  rw [← foldUpperMobius_gammah_zero_right_eq_radical hγr.le,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_pos_of_right_pos zero_le_one (stockLossC_pos ζ η) hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_stock_gammah_zero_right_le_limit hγh hζ hη hγr
  have hqinf1 : foldLossRatio 1 (stockLossC ζ η) γr < 1 :=
    foldLossRatio_lt_one zero_le_one le_rfl hC1 hγr
  have hy1 : Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hqinf.le hqinf1
    simpa using h
  have hmin : 0 < min 1 (2 * (1 -
      Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr))) :=
    lt_min zero_lt_one (by linarith)
  have hmob := abs_foldUpperMobius_sub_le_of_left_le_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 1 (stockLossC ζ η) γr) hq0 hqinf hqle hqinf1
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_zero_right_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- The sharpened lower-Möbius coefficient is no larger than the former
coefficient `2 * |L| / √b`. -/
lemma sharpened_lowerMobius_coefficient_le {L b : ℝ} (hb : 0 < b) :
    2 * |L| / (Real.sqrt b * (1 + Real.sqrt b)) ≤
      2 * |L| / Real.sqrt b := by
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hden : Real.sqrt b ≤ Real.sqrt b * (1 + Real.sqrt b) := by
    nlinarith [mul_nonneg hy.le (Real.sqrt_nonneg b)]
  exact div_le_div_of_nonneg_left (by positivity) hy hden

/-- The sharpened one-sided upper-Möbius coefficient is no larger than the
former coefficient `2 * |L| / ((1 - √b)^2 * √b)`. -/
lemma sharpened_upperMobius_coefficient_le {L b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    2 * |L| /
        (Real.sqrt b * (1 - Real.sqrt b) *
          min 1 (2 * (1 - Real.sqrt b))) ≤
      2 * |L| / ((1 - Real.sqrt b) ^ 2 * Real.sqrt b) := by
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hy1 : Real.sqrt b < 1 := by
    have h := Real.sqrt_lt_sqrt hb.le hb1
    simpa using h
  have hmin : 1 - Real.sqrt b ≤ min 1 (2 * (1 - Real.sqrt b)) := by
    apply le_min <;> linarith
  have hfactor := mul_le_mul_of_nonneg_left hmin
    (mul_nonneg hy.le (sub_nonneg.mpr hy1.le))
  have hden : (1 - Real.sqrt b) ^ 2 * Real.sqrt b ≤
      Real.sqrt b * (1 - Real.sqrt b) *
        min 1 (2 * (1 - Real.sqrt b)) := by
    calc
      (1 - Real.sqrt b) ^ 2 * Real.sqrt b =
          Real.sqrt b * (1 - Real.sqrt b) * (1 - Real.sqrt b) := by ring
      _ ≤ Real.sqrt b * (1 - Real.sqrt b) *
          min 1 (2 * (1 - Real.sqrt b)) := hfactor
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
