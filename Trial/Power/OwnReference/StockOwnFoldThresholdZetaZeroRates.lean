import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaries
import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryQuantitative

/-!
# Explicit convergence rates for the fold thresholds at `ζ → 0⁺`

The boundary limits `tendsto_stockOwnFoldThresholds_zeta_zero_right` send both
fold thresholds to `log 2` as `ζ → 0⁺`. This file supplies explicit
exponential rates for that convergence. In the small-`ζ` regime where
`1 + γh ^ ζ ≥ 3 / 2`, both pure powers are bounded by `(3 / 2) ^ (-(η / ζ))`;
the loss ratio is therefore at most
`foldZetaZeroRatioBound γr * (3 / 2) ^ (-(η / ζ))`, and the Möbius forms of
the thresholds yield the two rate theorems.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

variable {γh ζ γr η : ℝ}

/-- The small-`ζ` multiplicative constant for the pure loss ratio. -/
noncomputable def foldZetaZeroRatioBound (r : ℝ) : ℝ :=
  (1 + r + r ^ 2) / (r + r ^ 2)

/-- The small-`ζ` ratio constant is positive for positive discounting. -/
lemma foldZetaZeroRatioBound_pos {r : ℝ} (hr : 0 < r) :
    0 < foldZetaZeroRatioBound r := by
  unfold foldZetaZeroRatioBound
  positivity

/-- If both pure powers are at most `d`, then the pure loss ratio is at most
`foldZetaZeroRatioBound r * d`. -/
lemma foldLossRatio_le_of_powers_le {S c r d : ℝ}
    (hS : 0 ≤ S) (hr : 0 < r) (hd : 0 ≤ d)
    (hSd : S ≤ d) (hcd : c ≤ d) :
    foldLossRatio S c r ≤ foldZetaZeroRatioBound r * d := by
  unfold foldLossRatio foldZetaZeroRatioBound
  have hU : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  rw [div_le_iff₀ hU]
  have hnum : S * (1 + r) + c * r ^ 2 ≤ d * (1 + r + r ^ 2) := by
    have h1 : S * (1 + r) ≤ d * (1 + r) :=
      mul_le_mul_of_nonneg_right hSd (by linarith)
    have h2 : c * r ^ 2 ≤ d * r ^ 2 :=
      mul_le_mul_of_nonneg_right hcd (sq_nonneg r)
    nlinarith
  have hrr : 0 < r + r ^ 2 := by positivity
  have hden : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  have hcoef : 0 ≤ (1 + r + r ^ 2) / (r + r ^ 2) * d := by positivity
  calc
    S * (1 + r) + c * r ^ 2 ≤ d * (1 + r + r ^ 2) := hnum
    _ = ((1 + r + r ^ 2) / (r + r ^ 2) * d) * (r + r ^ 2) := by
      field_simp [hrr.ne']
    _ ≤ ((1 + r + r ^ 2) / (r + r ^ 2) * d) * (S + r + r ^ 2) :=
      mul_le_mul_of_nonneg_left hden hcoef

/-- In the regime `stockStartCount γh ζ ≥ 3 / 2`, the first pure power is at
most `(3 / 2) ^ (-(η / ζ))`. -/
lemma stockLossS_le_three_halves_of_startCount_ge
    (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ) :
    stockLossS γh ζ η ≤ (3 / 2 : ℝ) ^ (-(η / ζ)) := by
  unfold stockLossS
  exact Real.rpow_le_rpow_of_nonpos (by norm_num)
    hbase (neg_nonpos.mpr (div_nonneg hη hζ.le))

/-- The second pure power is at most `(3 / 2) ^ (-(η / ζ))`. -/
lemma stockLossC_le_three_halves (hζ : 0 < ζ) (hη : 0 ≤ η) :
    stockLossC ζ η ≤ (3 / 2 : ℝ) ^ (-(η / ζ)) := by
  unfold stockLossC
  exact Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by norm_num : (3 / 2 : ℝ) ≤ 2)
    (neg_nonpos.mpr (div_nonneg hη hζ.le))

/-- Explicit small-`ζ` bound for the pure loss ratio. -/
lemma foldLossRatio_stock_zeta_zero_right_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ) :
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ)) := by
  have hd : 0 ≤ (3 / 2 : ℝ) ^ (-(η / ζ)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  exact foldLossRatio_le_of_powers_le
    (stockLossS_pos hγh.le).le hγr hd
    (stockLossS_le_three_halves_of_startCount_ge hζ hη.le hbase)
    (stockLossC_le_three_halves hζ hη.le)

/-- At ratio zero the lower Möbius expression equals its limit, with a linear
square-root error bound. -/
lemma abs_foldLowerMobius_sub_self_le {L q : ℝ} (hL : 0 ≤ L) (hq : 0 ≤ q) :
    |foldLowerMobius L q - L| ≤ 2 * L * Real.sqrt q := by
  set s := Real.sqrt q
  have hs : 0 ≤ s := Real.sqrt_nonneg q
  have hden : 0 < 1 + s := by positivity
  have heq : foldLowerMobius L q - L = -(2 * L * s) / (1 + s) := by
    unfold foldLowerMobius
    field_simp [hden.ne']
    ring
  rw [heq, abs_div, abs_of_pos hden]
  have hnum : |-(2 * L * s)| = 2 * L * s := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [hnum, div_le_iff₀ hden]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * L * s) hs]

/-- At ratio zero the upper Möbius expression equals its limit, with a
square-root error bound on the box `q ≤ 1 / 4`. -/
lemma abs_foldUpperMobius_sub_self_le {L q : ℝ}
    (hL : 0 ≤ L) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    |foldUpperMobius L q - L| ≤ 4 * L * Real.sqrt q := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs_half : Real.sqrt q ≤ 1 / 2 := by
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
    nlinarith [hs, hsq, hq]
  have hden : 0 < 1 - Real.sqrt q := by linarith
  have heq : foldUpperMobius L q - L = (2 * L * Real.sqrt q) / (1 - Real.sqrt q) := by
    unfold foldUpperMobius
    field_simp [hden.ne']
    ring
  rw [heq, abs_div, abs_of_pos hden]
  have hnum : |2 * L * Real.sqrt q| = 2 * L * Real.sqrt q := abs_of_nonneg (by positivity)
  rw [hnum, div_le_iff₀ hden]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * L * Real.sqrt q)
    (by linarith : 0 ≤ 1 - 2 * Real.sqrt q)]

/-- Explicit exponential rate for the lower fold threshold as `ζ → 0⁺`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_sub_log_two_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2| ≤
      2 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
        Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg (stockLossS_pos hγh.le).le (stockLossC_pos ζ η).le hγr.le
  have hmob := abs_foldLowerMobius_sub_self_le (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) hlog hq0
  have hratio := foldLossRatio_stock_zeta_zero_right_le hγh hζ hη hγr hbase
  have hC0 : 0 ≤ foldZetaZeroRatioBound γr := (foldZetaZeroRatioBound_pos hγr).le
  have hsqrtle : Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      Real.sqrt (foldZetaZeroRatioBound γr) *
        Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
    calc
      Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
          Real.sqrt (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) :=
        Real.sqrt_le_sqrt hratio
      _ = Real.sqrt (foldZetaZeroRatioBound γr) *
            Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
        rw [Real.sqrt_mul hC0]
  calc
    |foldLowerMobius (Real.log 2)
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) - Real.log 2| ≤
        2 * Real.log 2 *
          Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) := hmob
    _ ≤ 2 * Real.log 2 *
          (Real.sqrt (foldZetaZeroRatioBound γr) *
            Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ)))) :=
      mul_le_mul_of_nonneg_left hsqrtle (by positivity)
    _ = 2 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
          Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by ring

/-- Explicit exponential rate for the upper fold threshold as `ζ → 0⁺`,
under the small-ratio hypothesis `foldZetaZeroRatioBound γr * (3 / 2) ^ (-(η / ζ)) ≤ 1 / 4`. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_zero_right_sub_log_two_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ)
    (hsmall : foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ)) ≤ 1 / 4) :
    |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2| ≤
      4 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
        Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg (stockLossS_pos hγh.le).le (stockLossC_pos ζ η).le hγr.le
  have hratio := foldLossRatio_stock_zeta_zero_right_le hγh hζ hη hγr hbase
  have hqsmall : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤ 1 / 4 :=
    hratio.trans hsmall
  have hmob := abs_foldUpperMobius_sub_self_le (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) hlog hq0 hqsmall
  have hC0 : 0 ≤ foldZetaZeroRatioBound γr := (foldZetaZeroRatioBound_pos hγr).le
  have hsqrtle : Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      Real.sqrt (foldZetaZeroRatioBound γr) *
        Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
    calc
      Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
          Real.sqrt (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) :=
        Real.sqrt_le_sqrt hratio
      _ = Real.sqrt (foldZetaZeroRatioBound γr) *
            Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
        rw [Real.sqrt_mul hC0]
  calc
    |foldUpperMobius (Real.log 2)
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) - Real.log 2| ≤
        4 * Real.log 2 *
          Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) := hmob
    _ ≤ 4 * Real.log 2 *
          (Real.sqrt (foldZetaZeroRatioBound γr) *
            Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ)))) :=
      mul_le_mul_of_nonneg_left hsqrtle (by positivity)
    _ = 4 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
          Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by ring

/-- `(3 / 2) ^ (-(η / ζ))` tends to zero as `ζ → 0⁺`. -/
lemma tendsto_three_halves_rpow_neg_eta_div_zero_right {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => (3 / 2 : ℝ) ^ (-(η / ζ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hneg : Tendsto (fun ζ : ℝ => -(η / ζ)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_eta_div_zero_right hη)
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hmul : Tendsto (fun ζ : ℝ => Real.log (3 / 2 : ℝ) * (-(η / ζ)))
      (𝓝[>] (0 : ℝ)) atBot :=
    Filter.Tendsto.pos_mul_atBot hlog tendsto_const_nhds hneg
  have hexp := Real.tendsto_exp_atBot.comp hmul
  simpa only [Function.comp_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    using hexp

/-- The square-root rate factor tends to zero as `ζ → 0⁺`. -/
lemma tendsto_sqrt_three_halves_rpow_neg_eta_div_zero_right {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_three_halves_rpow_neg_eta_div_zero_right hη)
  simpa only [Function.comp_def, Real.sqrt_zero] using h

/-- Eventual explicit exponential rate for the lower fold threshold as `ζ → 0⁺`. -/
theorem eventually_abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_sub_log_two_le
    {γh γr η : ℝ} (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2| ≤
        2 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
          Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
  have hevbase : ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      (3 / 2 : ℝ) ≤ stockStartCount γh ζ :=
    (tendsto_stockStartCount_zero_right hγh).eventually
      (eventually_ge_nhds (by norm_num : (3 / 2 : ℝ) < 2))
  filter_upwards [self_mem_nhdsWithin, hevbase] with ζ hζ hbase
  exact abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_sub_log_two_le
    hγh hζ hη hγr hbase

/-- Eventual explicit exponential rate for the upper fold threshold as `ζ → 0⁺`. -/
theorem eventually_abs_stockOwnFoldStrengthThreshold_zeta_zero_right_sub_log_two_le
    {γh γr η : ℝ} (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr) :
    ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2| ≤
        4 * Real.log 2 * Real.sqrt (foldZetaZeroRatioBound γr) *
          Real.sqrt ((3 / 2 : ℝ) ^ (-(η / ζ))) := by
  have hevbase : ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      (3 / 2 : ℝ) ≤ stockStartCount γh ζ :=
    (tendsto_stockStartCount_zero_right hγh).eventually
      (eventually_ge_nhds (by norm_num : (3 / 2 : ℝ) < 2))
  have hdlim : Tendsto
      (fun ζ : ℝ => foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => foldZetaZeroRatioBound γr)
        (𝓝[>] (0 : ℝ)) (𝓝 (foldZetaZeroRatioBound γr)) := tendsto_const_nhds
    have h := hconst.mul (tendsto_three_halves_rpow_neg_eta_div_zero_right hη)
    simpa only [zero_mul, mul_zero] using h
  have hevsmall : ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ)) ≤ 1 / 4 :=
    hdlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [self_mem_nhdsWithin, hevbase, hevsmall] with ζ hζ hbase hsmall
  exact abs_stockOwnFoldStrengthThreshold_zeta_zero_right_sub_log_two_le
    hγh hζ hη hγr hbase hsmall

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
