import Trial.Power.OwnReference.StockOwnFoldThresholdContinuity
import Trial.Power.OwnReference.StockOwnGammahInfinity
import Trial.Power.OwnReference.StockOwnZetaZeroBoundary

/-!
# Boundary limits of the explicit own-reference fold thresholds

This file completes the one-parameter boundary limits left open in
`StockOwnFoldThresholdContinuity`.  The large-`ζ` answer is piecewise: when
`γh ≤ 1` the two limiting losses coincide, while when `1 < γh` they remain
strictly ordered and both thresholds have finite radical limits.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity
open SafeAgents.StockChain.OwnFixedPoint.GammahInfinity
open SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

variable {γh ζ γr η : ℝ}

/-! ## The right boundary `ζ = 0` -/

/-- Both fold thresholds tend to `log 2` as `ζ → 0⁺`. -/
theorem tendsto_stockOwnFoldThresholds_zeta_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) (𝓝[>] 0)
        (𝓝 (Real.log 2)) ∧
      Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) (𝓝[>] 0)
        (𝓝 (Real.log 2)) := by
  have hH := ZetaZeroBoundary.tendsto_stockHoldLoss_zero_right hγh hη hγr.le
  have hU := ZetaZeroBoundary.tendsto_stockUseLoss_zero_right hγh hη hγr.le
  have hA : 0 < γr + γr ^ 2 := by positivity
  have hsqrt : Real.sqrt (γr + γr ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  constructor
  · have h := tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU
      (by simpa using hsqrt)
    simpa [stockOwnFoldStrengthThreshold, hsqrt] using h
  · have h := tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU
      (by simpa using hsqrt)
    simpa [stockOwnFoldLowerStrengthThreshold, hsqrt] using h

/-- The upper fold threshold tends to `log 2` as `ζ → 0⁺`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_zeta_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) (𝓝[>] 0)
      (𝓝 (Real.log 2)) :=
  (tendsto_stockOwnFoldThresholds_zeta_zero_right hγh hη hγr).1

/-- The lower fold threshold tends to `log 2` as `ζ → 0⁺`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_zeta_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) (𝓝[>] 0)
      (𝓝 (Real.log 2)) :=
  (tendsto_stockOwnFoldThresholds_zeta_zero_right hγh hη hγr).2

/-! ## The large-`γh` boundary -/

/-- Both fold thresholds have explicit finite limits as `γh → ∞`. -/
theorem tendsto_stockOwnFoldThresholds_gammah_atTop
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldStrengthThreshold g ζ γr η) atTop
        (𝓝 (Real.log 2 *
          (Real.sqrt (γr * (1 + γr)) +
            Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
          (Real.sqrt (γr * (1 + γr)) -
            Real.sqrt (γr ^ 2 * stockLossC ζ η)))) ∧
      Tendsto (fun g : ℝ => stockOwnFoldLowerStrengthThreshold g ζ γr η) atTop
        (𝓝 (Real.log 2 *
          (Real.sqrt (γr * (1 + γr)) -
            Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
          (Real.sqrt (γr * (1 + γr)) +
            Real.sqrt (γr ^ 2 * stockLossC ζ η)))) := by
  have hH : Tendsto (fun g : ℝ => stockHoldLoss g ζ γr η) atTop
      (𝓝 (γr ^ 2 * stockLossC ζ η)) := by
    simpa only [stockGammahInfHoldLoss, stockLossC] using
      GammahInfinity.tendsto_stockHoldLoss_gammah_atTop hζ hη γr
  have hU : Tendsto (fun g : ℝ => stockUseLoss g ζ γr η) atTop
      (𝓝 (γr * (1 + γr))) := by
    simpa only [stockGammahInfUseLoss] using
      GammahInfinity.tendsto_stockUseLoss_gammah_atTop hζ hη γr
  have hc : stockLossC ζ η < 1 := stockLossC_lt_one (div_pos hη hζ)
  have hHpos : 0 < γr ^ 2 * stockLossC ζ η :=
    mul_pos (sq_pos_of_pos hγr) (stockLossC_pos ζ η)
  have hHU : γr ^ 2 * stockLossC ζ η < γr * (1 + γr) := by
    nlinarith [mul_pos (sq_pos_of_pos hγr) (sub_pos.mpr hc)]
  have hdiff : Real.sqrt (γr * (1 + γr)) -
      Real.sqrt (γr ^ 2 * stockLossC ζ η) ≠ 0 :=
    (sub_pos.mpr (Real.sqrt_lt_sqrt hHpos.le hHU)).ne'
  have hsum : Real.sqrt (γr * (1 + γr)) +
      Real.sqrt (γr ^ 2 * stockLossC ζ η) ≠ 0 := by
    have : 0 < γr * (1 + γr) := mul_pos hγr (by linarith)
    positivity
  constructor
  · simpa only [stockOwnFoldStrengthThreshold] using
      tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU hdiff
  · simpa only [stockOwnFoldLowerStrengthThreshold] using
      tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU hsum

/-- The upper fold threshold has an explicit finite limit as `γh → ∞`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_gammah_atTop
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldStrengthThreshold g ζ γr η) atTop
      (𝓝 (Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η)))) :=
  (tendsto_stockOwnFoldThresholds_gammah_atTop hζ hη hγr).1

/-- The lower fold threshold has an explicit finite limit as `γh → ∞`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_gammah_atTop
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldLowerStrengthThreshold g ζ γr η) atTop
      (𝓝 (Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η)))) :=
  (tendsto_stockOwnFoldThresholds_gammah_atTop hζ hη hγr).2

/-! ## The right boundary `γh = 0` -/

/-- The first loss constant tends to one as `γh → 0⁺`. -/
theorem tendsto_stockLossS_gammah_zero_right (hζ : 0 < ζ) (η : ℝ) :
    Tendsto (fun g : ℝ => stockLossS g ζ η) (𝓝[>] 0) (𝓝 1) := by
  have hpow : Tendsto (fun g : ℝ => g ^ ζ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun g : ℝ => g ^ ζ) 0 :=
      continuousAt_id.rpow_const (Or.inr hζ.le)
    have h : Tendsto (fun g : ℝ => g ^ ζ) (𝓝[>] 0) (𝓝 (0 ^ ζ)) :=
      hcont.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hζ.ne'] using h
  have hstart : Tendsto (fun g : ℝ => stockStartCount g ζ) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hpow
    simpa only [stockStartCount, add_zero] using h
  have h := hstart.rpow_const (p := -(η / ζ))
    (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  simpa only [stockLossS, Real.one_rpow] using h

/-- The pure hold loss has an explicit right limit at `γh = 0`. -/
theorem tendsto_stockHoldLoss_gammah_zero_right (hζ : 0 < ζ) (γr η : ℝ) :
    Tendsto (fun g : ℝ => stockHoldLoss g ζ γr η) (𝓝[>] 0)
      (𝓝 (1 + γr + stockLossC ζ η * γr ^ 2)) := by
  have hS := tendsto_stockLossS_gammah_zero_right (ζ := ζ) hζ η
  have h := (hS.mul_const (1 + γr)).add
    (tendsto_const_nhds (x := stockLossC ζ η * γr ^ 2) (f := 𝓝[>] (0 : ℝ)))
  simpa only [stockHoldLoss_eq_formula, one_mul] using h

/-- The pure use loss has an explicit right limit at `γh = 0`. -/
theorem tendsto_stockUseLoss_gammah_zero_right (hζ : 0 < ζ) (γr η : ℝ) :
    Tendsto (fun g : ℝ => stockUseLoss g ζ γr η) (𝓝[>] 0)
      (𝓝 (1 + γr + γr ^ 2)) := by
  have hS := tendsto_stockLossS_gammah_zero_right (ζ := ζ) hζ η
  have h := hS.add
    (tendsto_const_nhds (x := γr + γr ^ 2) (f := 𝓝[>] (0 : ℝ)))
  simpa only [stockUseLoss_eq_formula, add_assoc] using h

/-- Both fold thresholds have explicit finite limits as `γh → 0⁺`. -/
theorem tendsto_stockOwnFoldThresholds_gammah_zero_right
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldStrengthThreshold g ζ γr η) (𝓝[>] 0)
        (𝓝 (Real.log 2 *
          (Real.sqrt (1 + γr + γr ^ 2) +
            Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
          (Real.sqrt (1 + γr + γr ^ 2) -
            Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)))) ∧
      Tendsto (fun g : ℝ => stockOwnFoldLowerStrengthThreshold g ζ γr η) (𝓝[>] 0)
        (𝓝 (Real.log 2 *
          (Real.sqrt (1 + γr + γr ^ 2) -
            Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
          (Real.sqrt (1 + γr + γr ^ 2) +
            Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)))) := by
  have hH := tendsto_stockHoldLoss_gammah_zero_right (ζ := ζ) hζ γr η
  have hU := tendsto_stockUseLoss_gammah_zero_right (ζ := ζ) hζ γr η
  have hc : stockLossC ζ η < 1 := stockLossC_lt_one (div_pos hη hζ)
  have hHpos : 0 < 1 + γr + stockLossC ζ η * γr ^ 2 := by
    have := stockLossC_pos ζ η
    positivity
  have hUpos : 0 < 1 + γr + γr ^ 2 := by positivity
  have hHU : 1 + γr + stockLossC ζ η * γr ^ 2 < 1 + γr + γr ^ 2 := by
    nlinarith [mul_pos (sq_pos_of_pos hγr) (sub_pos.mpr hc)]
  have hdiff : Real.sqrt (1 + γr + γr ^ 2) -
      Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2) ≠ 0 :=
    (sub_pos.mpr (Real.sqrt_lt_sqrt hHpos.le hHU)).ne'
  have hsum : Real.sqrt (1 + γr + γr ^ 2) +
      Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2) ≠ 0 := by
    positivity
  constructor
  · simpa only [stockOwnFoldStrengthThreshold] using
      tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU hdiff
  · simpa only [stockOwnFoldLowerStrengthThreshold] using
      tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU hsum

/-- The upper fold threshold has an explicit finite limit as `γh → 0⁺`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_gammah_zero_right
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldStrengthThreshold g ζ γr η) (𝓝[>] 0)
      (𝓝 (Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)))) :=
  (tendsto_stockOwnFoldThresholds_gammah_zero_right hζ hη hγr).1

/-- The lower fold threshold has an explicit finite limit as `γh → 0⁺`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_gammah_zero_right
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun g : ℝ => stockOwnFoldLowerStrengthThreshold g ζ γr η) (𝓝[>] 0)
      (𝓝 (Real.log 2 *
        (Real.sqrt (1 + γr + γr ^ 2) -
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)) /
        (Real.sqrt (1 + γr + γr ^ 2) +
          Real.sqrt (1 + γr + stockLossC ζ η * γr ^ 2)))) :=
  (tendsto_stockOwnFoldThresholds_gammah_zero_right hζ hη hγr).2

/-! ## The large-`ζ` boundary -/

/-- When `1 < γh`, the limiting losses remain strictly ordered as `ζ → ∞`,
and both fold thresholds have finite radical limits. -/
theorem tendsto_stockOwnFoldThresholds_zeta_atTop_of_one_lt
    (hγh : 0 < γh) (hγh1 : 1 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) atTop
        (𝓝 (Real.log 2 *
          (Real.sqrt (stockZetaInfUseLoss γh γr η) +
            Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
          (Real.sqrt (stockZetaInfUseLoss γh γr η) -
            Real.sqrt (stockZetaInfHoldLoss γh γr η)))) ∧
      Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) atTop
        (𝓝 (Real.log 2 *
          (Real.sqrt (stockZetaInfUseLoss γh γr η) -
            Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
          (Real.sqrt (stockZetaInfUseLoss γh γr η) +
            Real.sqrt (stockZetaInfHoldLoss γh γr η)))) := by
  have hH := ZetaInfinity.tendsto_stockHoldLoss_atTop hγh η γr
  have hU := ZetaInfinity.tendsto_stockUseLoss_atTop hγh η γr
  have hs : stockZetaInfPower γh η < 1 := by
    rw [stockZetaInfPower, max_eq_right hγh1.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hγh1 (neg_neg_of_pos hη)
  have hHpos : 0 < stockZetaInfHoldLoss γh γr η :=
    stockZetaInfHoldLoss_pos γh η hγr.le
  have hHU : stockZetaInfHoldLoss γh γr η < stockZetaInfUseLoss γh γr η := by
    unfold stockZetaInfHoldLoss stockZetaInfUseLoss
    nlinarith [mul_pos hγr (sub_pos.mpr hs)]
  have hUpos : 0 < stockZetaInfUseLoss γh γr η := hHpos.trans hHU
  have hdiff : Real.sqrt (stockZetaInfUseLoss γh γr η) -
      Real.sqrt (stockZetaInfHoldLoss γh γr η) ≠ 0 :=
    (sub_pos.mpr (Real.sqrt_lt_sqrt hHpos.le hHU)).ne'
  have hsum : Real.sqrt (stockZetaInfUseLoss γh γr η) +
      Real.sqrt (stockZetaInfHoldLoss γh γr η) ≠ 0 := by
    positivity
  constructor
  · simpa only [stockOwnFoldStrengthThreshold] using
      tendsto_foldStrengthThreshold_aux (L := Real.log 2) hH hU hdiff
  · simpa only [stockOwnFoldLowerStrengthThreshold] using
      tendsto_foldLowerStrengthThreshold_aux (L := Real.log 2) hH hU hsum

/-- When `0 < γh ≤ 1`, the limiting losses coincide as `ζ → ∞`; the upper
threshold blows up and the lower threshold tends to zero. -/
theorem tendsto_stockOwnFoldThresholds_zeta_atTop_of_le_one
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) atTop atTop ∧
      Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) atTop
        (𝓝 0) := by
  have hpower : stockZetaInfPower γh η = 1 := by
    rw [stockZetaInfPower, max_eq_left hγh1, Real.one_rpow]
  have hH0 : stockZetaInfHoldLoss γh γr η = 1 + γr + γr ^ 2 := by
    unfold stockZetaInfHoldLoss
    rw [hpower]
    ring
  have hU0 : stockZetaInfUseLoss γh γr η = 1 + γr + γr ^ 2 := by
    unfold stockZetaInfUseLoss
    rw [hpower]
  have hH : Tendsto (fun z : ℝ => stockHoldLoss γh z γr η) atTop
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h := ZetaInfinity.tendsto_stockHoldLoss_atTop hγh η γr
    rwa [hH0] at h
  have hU : Tendsto (fun z : ℝ => stockUseLoss γh z γr η) atTop
      (𝓝 (1 + γr + γr ^ 2)) := by
    have h := ZetaInfinity.tendsto_stockUseLoss_atTop hγh η γr
    rwa [hU0] at h
  have hA : 0 < 1 + γr + γr ^ 2 := by positivity
  have hHpos : ∀ᶠ z : ℝ in atTop, 0 < stockHoldLoss γh z γr η :=
    Filter.Eventually.of_forall fun _ => stockHoldLoss_pos hγh.le hγr.le
  have hHU : ∀ᶠ z : ℝ in atTop, stockHoldLoss γh z γr η < stockUseLoss γh z γr η := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact stockHoldLoss_lt_stockUseLoss hγh (div_pos hη hz) hγr
  constructor
  · unfold stockOwnFoldStrengthThreshold
    exact tendsto_foldStrengthThreshold_atTop_of_common_limit
      (Real.log_pos (by norm_num)) hA hH hU hHpos hHU
  · unfold stockOwnFoldLowerStrengthThreshold
    exact tendsto_foldLowerStrengthThreshold_of_common_limit hA hH hU

/-- The upper fold threshold has the explicit finite radical limit obtained by
substituting `S = γh ^ (-η)` and `c = 1` as `ζ → ∞` when `1 < γh`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_zeta_atTop_of_one_lt
    (hγh : 0 < γh) (hγh1 : 1 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) atTop
      (𝓝 (Real.log 2 *
        (Real.sqrt (γh ^ (-η) + γr + γr ^ 2) +
          Real.sqrt (γh ^ (-η) * (1 + γr) + γr ^ 2)) /
        (Real.sqrt (γh ^ (-η) + γr + γr ^ 2) -
          Real.sqrt (γh ^ (-η) * (1 + γr) + γr ^ 2)))) := by
  simpa only [stockZetaInfUseLoss, stockZetaInfHoldLoss, stockZetaInfPower,
    max_eq_right hγh1.le] using
    (tendsto_stockOwnFoldThresholds_zeta_atTop_of_one_lt hγh hγh1 hη hγr).1

/-- The lower fold threshold has the explicit finite radical limit obtained by
substituting `S = γh ^ (-η)` and `c = 1` as `ζ → ∞` when `1 < γh`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_zeta_atTop_of_one_lt
    (hγh : 0 < γh) (hγh1 : 1 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) atTop
      (𝓝 (Real.log 2 *
        (Real.sqrt (γh ^ (-η) + γr + γr ^ 2) -
          Real.sqrt (γh ^ (-η) * (1 + γr) + γr ^ 2)) /
        (Real.sqrt (γh ^ (-η) + γr + γr ^ 2) +
          Real.sqrt (γh ^ (-η) * (1 + γr) + γr ^ 2)))) := by
  simpa only [stockZetaInfUseLoss, stockZetaInfHoldLoss, stockZetaInfPower,
    max_eq_right hγh1.le] using
    (tendsto_stockOwnFoldThresholds_zeta_atTop_of_one_lt hγh hγh1 hη hγr).2

/-- The upper fold threshold tends to `+∞` as `ζ → ∞` when `0 < γh ≤ 1`. -/
theorem tendsto_stockOwnFoldStrengthThreshold_zeta_atTop_of_le_one
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldStrengthThreshold γh z γr η) atTop atTop :=
  (tendsto_stockOwnFoldThresholds_zeta_atTop_of_le_one hγh hγh1 hη hγr).1

/-- The lower fold threshold tends to zero as `ζ → ∞` when `0 < γh ≤ 1`. -/
theorem tendsto_stockOwnFoldLowerStrengthThreshold_zeta_atTop_of_le_one
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr) :
    Tendsto (fun z : ℝ => stockOwnFoldLowerStrengthThreshold γh z γr η) atTop
      (𝓝 0) :=
  (tendsto_stockOwnFoldThresholds_zeta_atTop_of_le_one hγh hγh1 hη hγr).2

/-! ## Exact relation between the two thresholds -/

/-- The two square-root expressions are reciprocal up to the factor `L²`. -/
lemma foldStrengthThreshold_mul_foldLowerStrengthThreshold_aux
    {H U L : ℝ} (hH : 0 < H) (hHU : H < U) :
    (L * (Real.sqrt U + Real.sqrt H) / (Real.sqrt U - Real.sqrt H)) *
      (L * (Real.sqrt U - Real.sqrt H) / (Real.sqrt U + Real.sqrt H)) = L ^ 2 := by
  have hU : 0 < U := hH.trans hHU
  have hdiff : Real.sqrt U - Real.sqrt H ≠ 0 :=
    (sub_pos.mpr (Real.sqrt_lt_sqrt hH.le hHU)).ne'
  have hsum : Real.sqrt U + Real.sqrt H ≠ 0 := by positivity
  field_simp [hdiff, hsum]

/-- In the nondegenerate regime, the product of the upper and lower fold
thresholds is exactly `(log 2)²`. -/
theorem stockOwnFoldStrengthThreshold_mul_lower
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldStrengthThreshold γh ζ γr η *
      stockOwnFoldLowerStrengthThreshold γh ζ γr η = (Real.log 2) ^ 2 := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  simpa only [stockOwnFoldStrengthThreshold, stockOwnFoldLowerStrengthThreshold] using
    foldStrengthThreshold_mul_foldLowerStrengthThreshold_aux
      (L := Real.log 2) hH hHU

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
