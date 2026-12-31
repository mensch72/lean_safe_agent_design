import Trial.Power.OwnReference.StockOwnExactThreshold
import Trial.Power.OwnReference.LossRatioEqualityRefinements
import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaries

/-!
# One-sided monotonicity of the fold thresholds at the loss-ratio peak

For `0 < S < c < 1`, the quadratic relative loss gap has its unique positive
stationary point at `lossPeakGamma S c`.  This file proves the one-sided
monotonicity algebraically, without derivatives, and transfers it to the two
explicit fold-strength thresholds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.LossRatioEqualityRefinements
open Set

/-- The relative gap of the two quadratic losses. -/
noncomputable def quadraticLossRatio (S c γ : ℝ) : ℝ :=
  (γ * (1 - S) + γ ^ 2 * (1 - c)) / (S * (1 + γ) + c * γ ^ 2)

/-- The relative gap of the actual stock use and hold losses. -/
noncomputable def stockOwnLossRatio (γh ζ γr η : ℝ) : ℝ :=
  (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
    stockHoldLoss γh ζ γr η

/-- The symmetric bracket in the cross-product of two quadratic loss ratios. -/
noncomputable def quadraticLossRatioBracket (S c r s : ℝ) : ℝ :=
  S * (1 - S) + S * (1 - c) * (r + s) + (S - c) * r * s

/-- The exact cross-product factorization for the quadratic loss ratio. -/
lemma quadraticLossRatio_cross_mul_sub (S c r s : ℝ) :
    (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) =
      (s - r) * quadraticLossRatioBracket S c r s := by
  unfold quadraticLossRatioBracket
  ring

/-- At the positive stationary point, the linear coefficient in the diagonal
bracket factorization is strictly positive. -/
lemma lossPeak_linear_pos {S c t : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (_hc1 : c < 1) (_hsc : S < c)
    (ht : 0 < t)
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S)) :
    0 < (c - S) * t - 2 * S * (1 - c) := by
  have hA : 0 < S * (1 - S) := mul_pos hS (sub_pos.mpr hS1)
  have hfactor : t * ((c - S) * t - 2 * S * (1 - c)) = S * (1 - S) := by
    linear_combination hroot
  have hprod : 0 < t * ((c - S) * t - 2 * S * (1 - c)) := by
    rw [hfactor]
    exact hA
  exact pos_of_mul_pos_right hprod ht.le

/-- The diagonal bracket factors around a stationary point `t`. -/
lemma quadraticLossRatioBracket_diag_eq {S c t : ℝ}
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S)) (x : ℝ) :
    quadraticLossRatioBracket S c x x =
      (t - x) * ((c - S) * (t + x) - 2 * S * (1 - c)) := by
  unfold quadraticLossRatioBracket
  linear_combination -hroot

/-- The bracket is strictly positive below the positive stationary point. -/
lemma quadraticLossRatioBracket_pos_of_lt_of_le {S c r s t : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc1 : c < 1) (hsc : S < c)
    (ht : 0 < t)
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S))
    (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) :
    0 < quadraticLossRatioBracket S c r s := by
  have hA : 0 < S * (1 - S) := mul_pos hS (sub_pos.mpr hS1)
  have hB : 0 < S * (1 - c) := mul_pos hS (sub_pos.mpr hc1)
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hs : 0 < s := hr.trans_lt hrs
  have hlinear := lossPeak_linear_pos hS hS1 hc1 hsc ht hroot
  have hfactor_pos (x : ℝ) (hx : 0 ≤ x) :
      0 < (c - S) * (t + x) - 2 * S * (1 - c) := by
    have hx' : 0 ≤ (c - S) * x := mul_nonneg hd.le hx
    nlinarith
  have hdiag : 0 ≤ quadraticLossRatioBracket S c s s := by
    rw [quadraticLossRatioBracket_diag_eq hroot]
    exact mul_nonneg (sub_nonneg.mpr hst) (hfactor_pos s hs.le).le
  have hq0 : 0 < quadraticLossRatioBracket S c 0 s := by
    unfold quadraticLossRatioBracket
    have hBs : 0 ≤ S * (1 - c) * s := mul_nonneg hB.le hs.le
    nlinarith
  have hidentity : s * quadraticLossRatioBracket S c r s =
      (s - r) * quadraticLossRatioBracket S c 0 s +
        r * quadraticLossRatioBracket S c s s := by
    unfold quadraticLossRatioBracket
    ring
  have hfirst : 0 < (s - r) * quadraticLossRatioBracket S c 0 s :=
    mul_pos (sub_pos.mpr hrs) hq0
  have hsecond : 0 ≤ r * quadraticLossRatioBracket S c s s :=
    mul_nonneg hr hdiag
  have hprod : 0 < s * quadraticLossRatioBracket S c r s := by
    rw [hidentity]
    exact add_pos_of_pos_of_nonneg hfirst hsecond
  exact pos_of_mul_pos_right hprod hs.le

/-- The bracket is strictly negative above the positive stationary point. -/
lemma quadraticLossRatioBracket_neg_of_le_of_lt {S c r s t : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc1 : c < 1) (hsc : S < c)
    (ht : 0 < t)
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S))
    (htr : t ≤ r) (hrs : r < s) :
    quadraticLossRatioBracket S c r s < 0 := by
  have hB : 0 < S * (1 - c) := mul_pos hS (sub_pos.mpr hc1)
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hr : 0 ≤ r := ht.le.trans htr
  have hlinear := lossPeak_linear_pos hS hS1 hc1 hsc ht hroot
  have hfactor_pos (x : ℝ) (hx : 0 ≤ x) :
      0 < (c - S) * (t + x) - 2 * S * (1 - c) := by
    have hx' : 0 ≤ (c - S) * x := mul_nonneg hd.le hx
    nlinarith
  have hdiag : quadraticLossRatioBracket S c r r ≤ 0 := by
    rw [quadraticLossRatioBracket_diag_eq hroot]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr)
      (hfactor_pos r hr).le
  have hcoeff : S * (1 - c) - (c - S) * r < 0 := by
    have htr' : (c - S) * t ≤ (c - S) * r :=
      mul_le_mul_of_nonneg_left htr hd.le
    nlinarith
  have hidentity : quadraticLossRatioBracket S c r s =
      quadraticLossRatioBracket S c r r +
        (s - r) * (S * (1 - c) - (c - S) * r) := by
    unfold quadraticLossRatioBracket
    ring
  rw [hidentity]
  have hsecond : (s - r) * (S * (1 - c) - (c - S) * r) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hrs) hcoeff
  linarith

/-- The quadratic loss ratio strictly increases up to the positive stationary
point. -/
lemma quadraticLossRatio_lt_of_lt_of_le_lossPeak {S c r s t : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c)
    (ht : 0 < t)
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S))
    (hr : 0 ≤ r) (hrs : r < s) (hst : s ≤ t) :
    quadraticLossRatio S c r < quadraticLossRatio S c s := by
  have hs : 0 ≤ s := hr.trans hrs.le
  have hDr : 0 < S * (1 + r) + c * r ^ 2 := by positivity
  have hDs : 0 < S * (1 + s) + c * s ^ 2 := by positivity
  simp only [quadraticLossRatio]
  rw [div_lt_div_iff₀ hDr hDs]
  have hpos : 0 <
      (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) := by
    rw [quadraticLossRatio_cross_mul_sub]
    exact mul_pos (sub_pos.mpr hrs)
      (quadraticLossRatioBracket_pos_of_lt_of_le
        hS hS1 hc1 hsc ht hroot hr hrs hst)
  linarith

/-- The quadratic loss ratio strictly decreases beyond the positive stationary
point. -/
lemma quadraticLossRatio_lt_of_lossPeak_le_of_lt {S c r s t : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c)
    (ht : 0 < t)
    (hroot : (c - S) * t ^ 2 = 2 * S * (1 - c) * t + S * (1 - S))
    (htr : t ≤ r) (hrs : r < s) :
    quadraticLossRatio S c s < quadraticLossRatio S c r := by
  have hr : 0 ≤ r := ht.le.trans htr
  have hs : 0 ≤ s := hr.trans hrs.le
  have hDr : 0 < S * (1 + r) + c * r ^ 2 := by positivity
  have hDs : 0 < S * (1 + s) + c * s ^ 2 := by positivity
  simp only [quadraticLossRatio]
  rw [div_lt_div_iff₀ hDs hDr]
  have hneg :
      (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) < 0 := by
    rw [quadraticLossRatio_cross_mul_sub]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hrs)
      (quadraticLossRatioBracket_neg_of_le_of_lt
        hS hS1 hc1 hsc ht hroot htr hrs)
  linarith

/-- Strict monotonicity of the quadratic loss ratio on the closed interval from
zero to its positive stationary point. -/
theorem quadraticLossRatio_strictMonoOn_lossPeak {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    StrictMonoOn (quadraticLossRatio S c) (Icc 0 (lossPeakGamma S c)) := by
  intro r hr s hs hrs
  exact quadraticLossRatio_lt_of_lt_of_le_lossPeak hS hS1 hc hc1 hsc
    (lossPeakGamma_pos hS hS1 hc hc1 hsc)
    (lossPeakGamma_spec hS hS1 hc hc1 hsc) hr.1 hrs hs.2

/-- Strict antitonicity of the quadratic loss ratio beyond its positive
stationary point. -/
theorem quadraticLossRatio_strictAntiOn_lossPeak {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    StrictAntiOn (quadraticLossRatio S c) (Ici (lossPeakGamma S c)) := by
  intro r hr s hs hrs
  exact quadraticLossRatio_lt_of_lossPeak_le_of_lt hS hS1 hc hc1 hsc
    (lossPeakGamma_pos hS hS1 hc hc1 hsc)
    (lossPeakGamma_spec hS hS1 hc hc1 hsc) hr hrs

/-- The actual stock loss ratio is the quadratic ratio of the two pure losses. -/
lemma stockOwnLossRatio_eq_quadraticLossRatio (γh ζ γr η : ℝ) :
    stockOwnLossRatio γh ζ γr η =
      quadraticLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr := by
  unfold stockOwnLossRatio quadraticLossRatio
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula]

/-- The actual stock loss ratio strictly increases up to `lossPeakGamma`. -/
theorem stockOwnLossRatio_strictMonoOn_lossPeak {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictMonoOn (stockOwnLossRatio γh ζ · η)
      (Icc 0 (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  simp only [stockOwnLossRatio_eq_quadraticLossRatio]
  exact quadraticLossRatio_strictMonoOn_lossPeak
    (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
    (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc

/-- The actual stock loss ratio strictly decreases beyond `lossPeakGamma`. -/
theorem stockOwnLossRatio_strictAntiOn_lossPeak {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictAntiOn (stockOwnLossRatio γh ζ · η)
      (Ici (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  simp only [stockOwnLossRatio_eq_quadraticLossRatio]
  exact quadraticLossRatio_strictAntiOn_lossPeak
    (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
    (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc

/-- The upper fold threshold strictly decreases on the positive part of the
interval up to the loss-ratio peak. -/
theorem stockOwnFoldStrengthThreshold_strictAntiOn_lossPeak_left {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictAntiOn (fun γr => stockOwnFoldStrengthThreshold γh ζ γr η)
      (Ioc 0 (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  intro r hr s hs hrs
  have hrpos : 0 < r := hr.1
  have hspos : 0 < s := hrpos.trans hrs
  have hratio : stockOwnLossRatio γh ζ r η < stockOwnLossRatio γh ζ s η :=
    stockOwnLossRatio_strictMonoOn_lossPeak hγh hθ hsc
      ⟨hrpos.le, hr.2⟩ ⟨hspos.le, hs.2⟩ hrs
  apply stockOwnFoldStrengthThreshold_lt_of_lossRatio_lt
    hγh hθ hγh hθ hrpos hspos
  exact hratio

/-- The upper fold threshold strictly increases beyond the loss-ratio peak. -/
theorem stockOwnFoldStrengthThreshold_strictMonoOn_lossPeak_right {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictMonoOn (fun γr => stockOwnFoldStrengthThreshold γh ζ γr η)
      (Ici (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  have ht : 0 < lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η) :=
    lossPeakGamma_pos (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
      (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc
  intro r hr s hs hrs
  have hrpos : 0 < r := ht.trans_le hr
  have hspos : 0 < s := hrpos.trans hrs
  have hratio : stockOwnLossRatio γh ζ s η < stockOwnLossRatio γh ζ r η :=
    stockOwnLossRatio_strictAntiOn_lossPeak hγh hθ hsc hr hs hrs
  apply stockOwnFoldStrengthThreshold_lt_of_lossRatio_lt
    (γr₁ := s) (γr₂ := r) hγh hθ hγh hθ hspos hrpos
  exact hratio

/-- Since the product of the two fold thresholds is constant, a strict increase
of the upper threshold gives a strict decrease of the lower one. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt {γh ζ η r s : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hr : 0 < r) (hs : 0 < s)
    (hupper : stockOwnFoldStrengthThreshold γh ζ r η <
      stockOwnFoldStrengthThreshold γh ζ s η) :
    stockOwnFoldLowerStrengthThreshold γh ζ s η <
      stockOwnFoldLowerStrengthThreshold γh ζ r η := by
  have hUr : 0 < stockOwnFoldStrengthThreshold γh ζ r η :=
    stockOwnFoldStrengthThreshold_pos hγh hθ hr
  have hLs : 0 < stockOwnFoldLowerStrengthThreshold γh ζ s η :=
    stockOwnFoldLowerStrengthThreshold_pos hγh hθ hs
  have hprod_r := stockOwnFoldStrengthThreshold_mul_lower (γr := r) hγh hθ hr
  have hprod_s := stockOwnFoldStrengthThreshold_mul_lower (γr := s) hγh hθ hs
  have hmul : stockOwnFoldStrengthThreshold γh ζ r η *
      stockOwnFoldLowerStrengthThreshold γh ζ s η <
      stockOwnFoldStrengthThreshold γh ζ r η *
        stockOwnFoldLowerStrengthThreshold γh ζ r η := by
    calc
      stockOwnFoldStrengthThreshold γh ζ r η *
          stockOwnFoldLowerStrengthThreshold γh ζ s η <
          stockOwnFoldStrengthThreshold γh ζ s η *
            stockOwnFoldLowerStrengthThreshold γh ζ s η :=
        mul_lt_mul_of_pos_right hupper hLs
      _ = (Real.log 2) ^ 2 := hprod_s
      _ = stockOwnFoldStrengthThreshold γh ζ r η *
          stockOwnFoldLowerStrengthThreshold γh ζ r η := hprod_r.symm
  exact lt_of_mul_lt_mul_left hmul hUr.le

/-- The lower fold threshold strictly increases on the positive part of the
interval up to the loss-ratio peak. -/
theorem stockOwnFoldLowerStrengthThreshold_strictMonoOn_lossPeak_left {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictMonoOn (fun γr => stockOwnFoldLowerStrengthThreshold γh ζ γr η)
      (Ioc 0 (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  intro r hr s hs hrs
  have hrpos : 0 < r := hr.1
  have hspos : 0 < s := hrpos.trans hrs
  have hupper : stockOwnFoldStrengthThreshold γh ζ s η <
      stockOwnFoldStrengthThreshold γh ζ r η :=
    stockOwnFoldStrengthThreshold_strictAntiOn_lossPeak_left hγh hθ hsc hr hs hrs
  exact stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt
    hγh hθ hspos hrpos hupper

/-- The lower fold threshold strictly decreases beyond the loss-ratio peak. -/
theorem stockOwnFoldLowerStrengthThreshold_strictAntiOn_lossPeak_right {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictAntiOn (fun γr => stockOwnFoldLowerStrengthThreshold γh ζ γr η)
      (Ici (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  have ht : 0 < lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η) :=
    lossPeakGamma_pos (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
      (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc
  intro r hr s hs hrs
  have hrpos : 0 < r := ht.trans_le hr
  have hspos : 0 < s := hrpos.trans hrs
  have hupper : stockOwnFoldStrengthThreshold γh ζ r η <
      stockOwnFoldStrengthThreshold γh ζ s η :=
    stockOwnFoldStrengthThreshold_strictMonoOn_lossPeak_right hγh hθ hsc hr hs hrs
  exact stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt
    hγh hθ hrpos hspos hupper

/-- The upper fold threshold has a strict global minimum at the loss-ratio peak
on positive robot discounts. -/
theorem stockOwnFoldStrengthThreshold_lossPeak_lt_of_ne {γh ζ η r : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hr : 0 < r) (hne : r ≠ lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) :
    stockOwnFoldStrengthThreshold γh ζ
        (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) η <
      stockOwnFoldStrengthThreshold γh ζ r η := by
  have ht : 0 < lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η) :=
    lossPeakGamma_pos (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
      (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc
  rcases lt_or_gt_of_ne hne with hrt | htr
  · exact stockOwnFoldStrengthThreshold_strictAntiOn_lossPeak_left hγh hθ hsc
      ⟨hr, hrt.le⟩ ⟨ht, le_rfl⟩ hrt
  · exact stockOwnFoldStrengthThreshold_strictMonoOn_lossPeak_right hγh hθ hsc
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr htr.le) htr

/-- The lower fold threshold has a strict global maximum at the loss-ratio peak
on positive robot discounts. -/
theorem stockOwnFoldLowerStrengthThreshold_lt_lossPeak_of_ne {γh ζ η r : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hr : 0 < r) (hne : r ≠ lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) :
    stockOwnFoldLowerStrengthThreshold γh ζ r η <
      stockOwnFoldLowerStrengthThreshold γh ζ
        (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) η := by
  have ht : 0 < lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η) :=
    lossPeakGamma_pos (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
      (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc
  rcases lt_or_gt_of_ne hne with hrt | htr
  · exact stockOwnFoldLowerStrengthThreshold_strictMonoOn_lossPeak_left hγh hθ hsc
      ⟨hr, hrt.le⟩ ⟨ht, le_rfl⟩ hrt
  · exact stockOwnFoldLowerStrengthThreshold_strictAntiOn_lossPeak_right hγh hθ hsc
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr htr.le) htr

end SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak
