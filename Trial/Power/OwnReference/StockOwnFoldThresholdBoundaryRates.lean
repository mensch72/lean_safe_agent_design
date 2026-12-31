import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryQuantitative

/-!
# Explicit convergence rates for the own-reference fold-threshold boundaries

The estimates below are pointwise inequalities, not merely qualitative limit
statements.  The main analytic input is a square-root error bound relative to
a fixed positive limiting ratio.  The stock-power estimates use only the
elementary inequality `1 - A ^ (-θ) ≤ θ * (A - 1)` for `A ≥ 1` and `θ ≥ 0`.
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

variable {L S S₀ c c₀ r q q₀ m R γh ζ γr η a b : ℝ}

/-! ## Square-root and Möbius error bounds relative to a fixed limit -/

/-- If `b > 0` and `a ≥ 0`, the square-root error is at most `|a-b| / √b`.
Unlike the two-sided compact-box estimate, this needs no positive lower bound
on the varying value `a`. -/
lemma abs_sqrt_sub_le_div_sqrt_right (ha : 0 ≤ a) (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hb0 : 0 ≤ b := hb.le
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) (Real.sqrt_pos.mpr hb)
  have hid : Real.sqrt a - Real.sqrt b =
      (a - b) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsum.ne']
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb0]
  rw [hid, abs_div, abs_of_pos hsum]
  exact div_le_div_of_nonneg_left (abs_nonneg (a - b)) (Real.sqrt_pos.mpr hb)
    (by linarith [Real.sqrt_nonneg a])

/-- The lower Möbius expression has an explicit error bound relative to any
fixed positive ratio `b`, uniformly for all varying ratios `a ≥ 0`. -/
lemma abs_foldLowerMobius_sub_le_of_right_pos {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    |foldLowerMobius L a - foldLowerMobius L b| ≤
      (2 * |L| / Real.sqrt b) * |a - b| := by
  have h₁ := abs_foldLowerMobius_sub_le (L := L) (s := Real.sqrt a)
    (t := Real.sqrt b) (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have h₂ := abs_sqrt_sub_le_div_sqrt_right ha hb
  calc
    |foldLowerMobius L a - foldLowerMobius L b| ≤
        2 * |L| * |Real.sqrt a - Real.sqrt b| := by
      simpa only [foldLowerMobius] using h₁
    _ ≤ 2 * |L| * (|a - b| / Real.sqrt b) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (2 * |L| / Real.sqrt b) * |a - b| := by ring

/-- The upper Möbius expression has an explicit error bound relative to a
fixed positive ratio `b`, on a square-root box bounded by `r < 1`. -/
lemma abs_foldUpperMobius_sub_le_of_right_pos {a b r : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hra : Real.sqrt a ≤ r)
    (hrb : Real.sqrt b ≤ r) (hr : r < 1) :
    |foldUpperMobius L a - foldUpperMobius L b| ≤
      (2 * |L| / ((1 - r) ^ 2 * Real.sqrt b)) * |a - b| := by
  have h₁ := abs_foldUpperMobius_sub_le (L := L) (s := Real.sqrt a)
    (t := Real.sqrt b) (r := r) hra hrb hr
  have h₂ := abs_sqrt_sub_le_div_sqrt_right ha hb
  have hr0 : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  have hb0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  calc
    |foldUpperMobius L a - foldUpperMobius L b| ≤
        (2 * |L| / (1 - r) ^ 2) * |Real.sqrt a - Real.sqrt b| := by
      simpa only [foldUpperMobius] using h₁
    _ ≤ (2 * |L| / (1 - r) ^ 2) * (|a - b| / Real.sqrt b) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (2 * |L| / ((1 - r) ^ 2 * Real.sqrt b)) * |a - b| := by
      field_simp [hr0, hb0]

/-! ## Explicit errors of the two stock powers -/

/-- The second stock power is at most one for a nonnegative exponent ratio. -/
lemma stockLossC_le_one_of_nonneg {ζ η : ℝ} (hθ : 0 ≤ η / ζ) :
    stockLossC ζ η ≤ 1 := by
  unfold stockLossC
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hθ)

/-- The first stock power is at most one for nonnegative `γh` and exponent
ratio. -/
lemma stockLossS_le_one_of_nonneg {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hθ : 0 ≤ η / ζ) : stockLossS γh ζ η ≤ 1 := by
  unfold stockLossS
  apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr hθ)
  unfold stockStartCount
  linarith [Real.rpow_nonneg hγh ζ]

/-- Linear error bound for the second stock power. -/
lemma one_sub_stockLossC_le {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 ≤ η) :
    1 - stockLossC ζ η ≤ η / ζ := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have h := one_sub_rpow_neg_le_mul_sub_one
    (A := (2 : ℝ)) (θ := η / ζ) (by norm_num) hθ
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  rw [htwo, mul_one] at h
  simpa only [stockLossC] using h

/-- Absolute error bound for the second stock power. -/
lemma abs_stockLossC_sub_one_le {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 ≤ η) :
    |stockLossC ζ η - 1| ≤ η / ζ := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hC1)]
  exact one_sub_stockLossC_le hζ hη

/-- Linear error bound for the first stock power at the small-`γh` endpoint. -/
lemma one_sub_stockLossS_le_gammah_pow {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    1 - stockLossS γh ζ η ≤ (η / ζ) * γh ^ ζ := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hA : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith [Real.rpow_nonneg hγh ζ]
  have h := one_sub_rpow_neg_le_mul_sub_one hA hθ
  have hAsub : stockStartCount γh ζ - 1 = γh ^ ζ := by
    unfold stockStartCount
    ring
  rw [hAsub] at h
  simpa only [stockLossS] using h

/-- For `0 ≤ γh ≤ 1`, the first stock power lies above the second one. -/
lemma stockLossC_le_stockLossS_of_le_one {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hγh1 : γh ≤ 1) (hζ : 0 ≤ ζ) (hθ : 0 ≤ η / ζ) :
    stockLossC ζ η ≤ stockLossS γh ζ η := by
  have hpow : γh ^ ζ ≤ 1 := by
    simpa using Real.rpow_le_rpow hγh hγh1 hζ
  have hA : stockStartCount γh ζ ≤ 2 := by
    unfold stockStartCount
    linarith
  have h := Real.rpow_le_rpow_of_nonpos (stockStartCount_pos hγh) hA
    (neg_nonpos.mpr hθ)
  simpa only [stockLossC, stockLossS] using h

/-- For `γh ≥ 1`, the first stock power is at most its large-`ζ` limit. -/
lemma stockLossS_le_stockZetaInfPower_of_one_le {γh ζ η : ℝ}
    (hγh : 0 < γh) (hγh1 : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    stockLossS γh ζ η ≤ stockZetaInfPower γh η := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hgpos : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
  have hAle : γh ^ ζ ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith
  have h := Real.rpow_le_rpow_of_nonpos hgpos hAle (neg_nonpos.mpr hθ)
  have hpow : (γh ^ ζ) ^ (-(η / ζ)) = γh ^ (-η) := by
    rw [← Real.rpow_mul hγh.le]
    congr 1
    field_simp [hζ.ne']
  rw [stockZetaInfPower, max_eq_right hγh1]
  simpa only [stockLossS, hpow] using h

/-- For `γh ≥ 1`, the first stock power is bounded below by its limit times
the second stock power. -/
lemma stockZetaInfPower_mul_stockLossC_le_stockLossS_of_one_le {γh ζ η : ℝ}
    (hγh : 0 < γh) (hγh1 : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    stockZetaInfPower γh η * stockLossC ζ η ≤ stockLossS γh ζ η := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hgpos : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
  have hg1 : 1 ≤ γh ^ ζ := Real.one_le_rpow hγh1 hζ.le
  have hA : stockStartCount γh ζ ≤ 2 * γh ^ ζ := by
    unfold stockStartCount
    linarith
  have h := Real.rpow_le_rpow_of_nonpos (stockStartCount_pos hγh.le) hA
    (neg_nonpos.mpr hθ)
  have hpow : (γh ^ ζ) ^ (-(η / ζ)) = γh ^ (-η) := by
    rw [← Real.rpow_mul hγh.le]
    congr 1
    field_simp [hζ.ne']
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hgpos.le, hpow] at h
  rw [stockZetaInfPower, max_eq_right hγh1]
  simpa only [stockLossC, stockLossS, mul_comm] using h

/-- Uniform absolute error bound for the first stock power at large `ζ`. -/
lemma abs_stockLossS_sub_stockZetaInfPower_le {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    |stockLossS γh ζ η - stockZetaInfPower γh η| ≤ η / ζ := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  rcases le_total γh 1 with hγh1 | hγh1
  · have hS1 := stockLossS_le_one_of_nonneg (γh := γh) (ζ := ζ) (η := η)
      hγh.le hθ
    have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
    have hSC := stockLossC_le_stockLossS_of_le_one (γh := γh) (ζ := ζ) (η := η)
      hγh.le hγh1 hζ.le hθ
    have hC := one_sub_stockLossC_le (ζ := ζ) (η := η) hζ hη
    rw [stockZetaInfPower, max_eq_left hγh1, Real.one_rpow,
      abs_of_nonpos (sub_nonpos.mpr hS1)]
    linarith
  · have hs0 : 0 < stockZetaInfPower γh η := stockZetaInfPower_pos γh η
    have hs1 : stockZetaInfPower γh η ≤ 1 := by
      rw [stockZetaInfPower, max_eq_right hγh1]
      exact Real.rpow_le_one_of_one_le_of_nonpos hγh1 (neg_nonpos.mpr hη)
    have hSs := stockLossS_le_stockZetaInfPower_of_one_le hγh hγh1 hζ hη
    have hlow := stockZetaInfPower_mul_stockLossC_le_stockLossS_of_one_le
      hγh hγh1 hζ hη
    have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
    have hC := one_sub_stockLossC_le (ζ := ζ) (η := η) hζ hη
    rw [abs_of_nonpos (sub_nonpos.mpr hSs)]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hC1),
      mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hC1)]

/-! ## Ratio error at the large-`ζ` boundary -/

/-- The pure-loss ratio is below one when the first power is below one and
the second power is at most one. -/
lemma foldLossRatio_lt_one_of_left_lt_one {S c r : ℝ}
    (hS : 0 ≤ S) (hS1 : S < 1) (hc : c ≤ 1) (hr : 0 < r) :
    foldLossRatio S c r < 1 := by
  rw [foldLossRatio, div_lt_one (foldLossRatio_denom_pos hS hr)]
  nlinarith [mul_pos hr (sub_pos.mpr hS1),
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg r)]

/-- The pure-loss ratio is strictly positive when its second power is
strictly positive. -/
lemma foldLossRatio_pos_of_right_pos {S c r : ℝ}
    (hS : 0 ≤ S) (hc : 0 < c) (hr : 0 < r) : 0 < foldLossRatio S c r := by
  unfold foldLossRatio
  apply div_pos
  · have hcr : 0 < c * r ^ 2 := mul_pos hc (sq_pos_of_pos hr)
    have hSr : 0 ≤ S * (1 + r) := mul_nonneg hS (by linarith)
    linarith
  · exact foldLossRatio_denom_pos hS hr

/-- Explicit `O(η/ζ)` error bound for the pure-loss ratio at large `ζ`. -/
lemma abs_foldLossRatio_stock_zeta_atTop_le {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio (stockZetaInfPower γh η) 1 γr| ≤
        (1 / γr + γr / (1 + γr)) * (η / ζ) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hs0 : 0 ≤ stockZetaInfPower γh η := (stockZetaInfPower_pos γh η).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hratio := abs_foldLossRatio_sub_le (S := stockLossS γh ζ η)
    (S₀ := stockZetaInfPower γh η) (c := stockLossC ζ η) (c₀ := 1) (r := γr)
    hS0 hs0 hC0 hC1 hγr
  have hS := abs_stockLossS_sub_stockZetaInfPower_le hγh hζ hη.le
  have hC := abs_stockLossC_sub_one_le (ζ := ζ) (η := η) hζ hη.le
  have hleft : |stockLossS γh ζ η - stockZetaInfPower γh η| / γr ≤
      (η / ζ) / γr := div_le_div_of_nonneg_right hS hγr.le
  have hright : (γr / (1 + γr)) * |stockLossC ζ η - 1| ≤
      (γr / (1 + γr)) * (η / ζ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
        foldLossRatio (stockZetaInfPower γh η) 1 γr| ≤
        |stockLossS γh ζ η - stockZetaInfPower γh η| / γr +
          (γr / (1 + γr)) * |stockLossC ζ η - 1| := hratio
    _ ≤ (η / ζ) / γr + (γr / (1 + γr)) * (η / ζ) :=
      add_le_add hleft hright
    _ = (1 / γr + γr / (1 + γr)) * (η / ζ) := by ring

/-- In the nondegenerate large-`ζ` regime, the varying ratio lies below its
limiting ratio. -/
lemma foldLossRatio_stock_zeta_le_limit_of_one_lt {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hγh1 : 1 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio (stockZetaInfPower γh η) 1 γr := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hSs := stockLossS_le_stockZetaInfPower_of_one_le
    hγh hγh1.le hζ hη.le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  calc
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
        foldLossRatio (stockZetaInfPower γh η) (stockLossC ζ η) γr :=
      foldLossRatio_mono_left hS0 hSs hC1 hγr
    _ ≤ foldLossRatio (stockZetaInfPower γh η) 1 γr :=
      foldLossRatio_mono_right (hS0.trans hSs) hC1.le hγr

/-- The nondegenerate large-`ζ` limiting ratio is strictly positive. -/
lemma foldLossRatio_stockZetaInf_pos {γh γr η : ℝ} (hγr : 0 < γr) :
    0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
  foldLossRatio_pos_of_right_pos (stockZetaInfPower_pos γh η).le zero_lt_one hγr

/-- The nondegenerate large-`ζ` limiting ratio is strictly below one. -/
lemma foldLossRatio_stockZetaInf_lt_one_of_one_lt {γh γr η : ℝ}
    (hγh1 : 1 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    foldLossRatio (stockZetaInfPower γh η) 1 γr < 1 := by
  have hs0 : 0 ≤ stockZetaInfPower γh η := (stockZetaInfPower_pos γh η).le
  have hs1 : stockZetaInfPower γh η < 1 := by
    rw [stockZetaInfPower, max_eq_right hγh1.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hγh1 (neg_neg_of_pos hη)
  exact foldLossRatio_lt_one_of_left_lt_one hs0 hs1 le_rfl hγr

/-! ## Fold-threshold rates at the large-`ζ` boundary -/

/-- The Möbius limiting ratio agrees with the ratio of the explicit limiting
losses. -/
lemma foldLossRatio_stockZetaInf_eq_div (γh γr η : ℝ) :
    foldLossRatio (stockZetaInfPower γh η) 1 γr =
      stockZetaInfHoldLoss γh γr η / stockZetaInfUseLoss γh γr η := by
  unfold foldLossRatio stockZetaInfHoldLoss stockZetaInfUseLoss
  ring

/-- The lower Möbius limit is exactly the radical limit used in
`StockOwnFoldThresholdBoundaries.lean`. -/
lemma foldLowerMobius_stockZetaInf_eq_radical {γh γr η : ℝ} (hγr : 0 < γr) :
    foldLowerMobius (Real.log 2) (foldLossRatio (stockZetaInfPower γh η) 1 γr) =
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) := by
  rw [foldLossRatio_stockZetaInf_eq_div]
  exact foldLowerMobius_div_eq (stockZetaInfUseLoss_pos γh η hγr.le)
    (stockZetaInfHoldLoss_pos γh η hγr.le).le

/-- The upper Möbius limit is exactly the radical limit used in
`StockOwnFoldThresholdBoundaries.lean`. -/
lemma foldUpperMobius_stockZetaInf_eq_radical {γh γr η : ℝ} (hγr : 0 < γr) :
    foldUpperMobius (Real.log 2) (foldLossRatio (stockZetaInfPower γh η) 1 γr) =
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) := by
  rw [foldLossRatio_stockZetaInf_eq_div]
  exact foldUpperMobius_div_eq (stockZetaInfUseLoss_pos γh η hγr.le)
    (stockZetaInfHoldLoss_pos γh η hγr.le).le

/-- Explicit convergence rate for the lower fold threshold as `ζ → ∞`, in
all regimes.  The limit is the existing radical expression. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 / Real.sqrt
        (foldLossRatio (stockZetaInfPower γh η) 1 γr)) *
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
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Explicit convergence rate for the upper fold threshold as `ζ → ∞` in the
nondegenerate regime `1 < γh`.  The limit is the existing radical expression. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hγh1 : 1 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 /
        ((1 - Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) ^ 2 *
          Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr))) *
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
  have hr : Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hqinf.le hqinf1
    simpa using h
  have hmob := abs_foldUpperMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr)
    (r := Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr))
    hq0 hqinf (Real.sqrt_le_sqrt hqle) le_rfl hr
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-! ## The small-`γh` boundary -/

/-- Absolute power error at the small-`γh` endpoint. -/
lemma abs_stockLossS_sub_one_le_gammah_pow {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    |stockLossS γh ζ η - 1| ≤ (η / ζ) * γh ^ ζ := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hS1 := stockLossS_le_one_of_nonneg (γh := γh) (ζ := ζ) (η := η) hγh hθ
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hS1)]
  exact one_sub_stockLossS_le_gammah_pow hγh hζ hη

/-- Explicit ratio error at the small-`γh` endpoint. -/
lemma abs_foldLossRatio_stock_gammah_zero_right_le {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 1 (stockLossC ζ η) γr| ≤
        (η / ζ) * (γh ^ ζ / γr) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hratio := abs_foldLossRatio_sub_le_of_left (S := stockLossS γh ζ η)
    (S₀ := 1) (c := stockLossC ζ η) (r := γr) hS0 zero_le_one hC0 hC1 hγr
  have hS := abs_stockLossS_sub_one_le_gammah_pow hγh.le hζ hη.le
  have hleft : |stockLossS γh ζ η - 1| / γr ≤
      ((η / ζ) * γh ^ ζ) / γr := div_le_div_of_nonneg_right hS hγr.le
  calc
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
        foldLossRatio 1 (stockLossC ζ η) γr| ≤
        |stockLossS γh ζ η - 1| / γr := hratio
    _ ≤ ((η / ζ) * γh ^ ζ) / γr := hleft
    _ = (η / ζ) * (γh ^ ζ / γr) := by ring

/-- At small `γh`, the varying ratio lies below the endpoint ratio. -/
lemma foldLossRatio_stock_gammah_zero_right_le_limit {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 := stockLossS_le_one_of_nonneg (γh := γh) (ζ := ζ) (η := η)
    hγh.le hθ.le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  exact foldLossRatio_mono_left hS0 hS1 hC1 hγr

/-- The small-`γh` endpoint ratio is the ratio of the two explicit endpoint
losses. -/
lemma foldLossRatio_one_stockLossC_eq_div (ζ γr η : ℝ) :
    foldLossRatio 1 (stockLossC ζ η) γr =
      (1 + γr + stockLossC ζ η * γr ^ 2) / (1 + γr + γr ^ 2) := by
  unfold foldLossRatio
  ring

/-- The lower small-`γh` Möbius limit agrees with the existing radical limit. -/
lemma foldLowerMobius_gammah_zero_right_eq_radical {ζ γr η : ℝ} (hγr : 0 ≤ γr) :
    foldLowerMobius (Real.log 2) (foldLossRatio 1 (stockLossC ζ η) γr) =
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) := by
  have hC : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hH : 0 ≤ 1 + γr + stockLossC ζ η * γr ^ 2 := by
    nlinarith [sq_nonneg γr, mul_nonneg hC.le (sq_nonneg γr)]
  have hU : 0 < 1 + γr + γr ^ 2 := by positivity
  rw [foldLossRatio_one_stockLossC_eq_div]
  exact foldLowerMobius_div_eq hU hH

/-- The upper small-`γh` Möbius limit agrees with the existing radical limit. -/
lemma foldUpperMobius_gammah_zero_right_eq_radical {ζ γr η : ℝ} (hγr : 0 ≤ γr) :
    foldUpperMobius (Real.log 2) (foldLossRatio 1 (stockLossC ζ η) γr) =
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) := by
  have hC : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hH : 0 ≤ 1 + γr + stockLossC ζ η * γr ^ 2 := by
    nlinarith [sq_nonneg γr, mul_nonneg hC.le (sq_nonneg γr)]
  have hU : 0 < 1 + γr + γr ^ 2 := by positivity
  rw [foldLossRatio_one_stockLossC_eq_div]
  exact foldUpperMobius_div_eq hU hH

/-- Explicit convergence rate for the lower fold threshold as positive `γh`
tends to zero. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_sub_limit_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2))| ≤
      (2 * Real.log 2 / Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) *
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
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 1 (stockLossC ζ η) γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_zero_right_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Explicit convergence rate for the upper fold threshold as positive `γh`
tends to zero. -/
theorem abs_stockOwnFoldStrengthThreshold_gammah_zero_right_sub_limit_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2))| ≤
      (2 * Real.log 2 /
        ((1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2 *
          Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr))) *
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
  have hr : Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hqinf.le hqinf1
    simpa using h
  have hmob := abs_foldUpperMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 1 (stockLossC ζ η) γr)
    (r := Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr))
    hq0 hqinf (Real.sqrt_le_sqrt hqle) le_rfl hr
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_zero_right_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
