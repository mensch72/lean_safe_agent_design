import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryRates

/-!
# Explicit convergence rates for the remaining fold-threshold boundaries

The merged boundary-limit files treat the one-parameter limits of the two
explicit own-reference fold thresholds at `ζ → 0⁺`, `γh → 0⁺`, `γh → ∞` and
`ζ → ∞`.  This file supplies explicit rate statements for the remaining
parameters `η`, `γr`: the small-`η` blow-up and small-`γr` blow-up, and the
large-`η` and large-`γr` convergence to the explicit limits.  All estimates are
pointwise and reuse the two-power representation `foldLossRatio` and the Möbius
forms of the thresholds.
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

variable {S S₀ c c₀ r H U L γh ζ γr η A θ : ℝ}

/-! ## Elementary two-power identities and bounds -/

/-- Exact gap between the denominator and numerator of `foldLossRatio`:
the use loss minus the hold loss in the two-power coordinates. -/
lemma foldLossRatio_denom_sub_num (S c r : ℝ) :
    (S + r + r ^ 2) - (S * (1 + r) + c * r ^ 2) =
      (1 - S) * r + (1 - c) * r ^ 2 := by
  ring

/-- Exact difference of the two-power ratio from a fixed second power. -/
lemma foldLossRatio_sub_right_eq (S c r : ℝ) (hD : S + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r - c =
      (S * (1 - c) + r * (S - c)) / (S + r + r ^ 2) := by
  unfold foldLossRatio
  field_simp [hD]
  ring

/-- The two-power ratio is at most the ratio with the first power increased
to `S₀` and the denominator reduced to its minimal part `r + r ^ 2`. -/
lemma foldLossRatio_le_of_left_le {S c r S₀ : ℝ}
    (hS0 : 0 ≤ S) (hc0 : 0 ≤ c) (hSle : S ≤ S₀) (hr : 0 < r) :
    foldLossRatio S c r ≤ (S₀ * (1 + r) + c * r ^ 2) / (r + r ^ 2) := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS0 hr
  have hD0 : 0 < r + r ^ 2 := by positivity
  have hnum0 : 0 ≤ S * (1 + r) + c * r ^ 2 := by positivity
  have hnum : S * (1 + r) + c * r ^ 2 ≤ S₀ * (1 + r) + c * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hSle (by linarith : 0 ≤ 1 + r)]
  have hden : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  unfold foldLossRatio
  calc
    (S * (1 + r) + c * r ^ 2) / (S + r + r ^ 2) ≤
        (S * (1 + r) + c * r ^ 2) / (r + r ^ 2) :=
      div_le_div_of_nonneg_left hnum0 hD0 hden
    _ ≤ (S₀ * (1 + r) + c * r ^ 2) / (r + r ^ 2) :=
      div_le_div_of_nonneg_right hnum hD0.le

/-- A global lower bound for the sum of the two square roots in terms of the
smaller loss. -/
lemma four_mul_le_sq_sqrt_add {S H U : ℝ}
    (hS : 0 < S) (hSH : S ≤ H) (hSU : S ≤ U) :
    4 * S ≤ (Real.sqrt U + Real.sqrt H) ^ 2 := by
  have hH : 0 < H := hS.trans_le hSH
  have hU : 0 < U := hS.trans_le hSU
  have hsH : Real.sqrt S ≤ Real.sqrt H := Real.sqrt_le_sqrt hSH
  have hsU : Real.sqrt S ≤ Real.sqrt U := Real.sqrt_le_sqrt hSU
  have hsum : 2 * Real.sqrt S ≤ Real.sqrt U + Real.sqrt H := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt S) hsum 2
  calc
    4 * S = (2 * Real.sqrt S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS.le]
      ring
    _ ≤ (Real.sqrt U + Real.sqrt H) ^ 2 := hsq

/-- The lower Möbius expression is bounded by the loss gap divided by the
squared sum of square roots, and hence by `L * (U - H) / (4 * S)` when
`S ≤ H ≤ U`. -/
lemma foldLowerMobius_div_le_of_gap {L H U S : ℝ}
    (hL : 0 ≤ L) (hS : 0 < S) (hSH : S ≤ H) (hSU : S ≤ U) (hHU : H ≤ U) :
    foldLowerMobius L (H / U) ≤ L * (U - H) / (4 * S) := by
  have hH : 0 < H := hS.trans_le hSH
  have hU : 0 < U := hS.trans_le hSU
  have hUpos : 0 < U := hU
  have hsumpos : 0 < Real.sqrt U + Real.sqrt H := by positivity
  have hsumsq : 4 * S ≤ (Real.sqrt U + Real.sqrt H) ^ 2 :=
    four_mul_le_sq_sqrt_add hS hSH hSU
  have hrew : foldLowerMobius L (H / U) =
      L * ((U - H) / (Real.sqrt U + Real.sqrt H) ^ 2) := by
    rw [foldLowerMobius_div_eq hUpos hH.le]
    have hdiff : Real.sqrt U - Real.sqrt H =
        (U - H) / (Real.sqrt U + Real.sqrt H) := by
      rw [eq_div_iff hsumpos.ne']
      nlinarith [Real.sq_sqrt hU.le, Real.sq_sqrt hH.le]
    rw [hdiff]
    field_simp [hsumpos.ne']
  rw [hrew]
  have hnonneg : 0 ≤ U - H := sub_nonneg.mpr hHU
  calc
    L * ((U - H) / (Real.sqrt U + Real.sqrt H) ^ 2) ≤
        L * ((U - H) / (4 * S)) := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact div_le_div_of_nonneg_left hnonneg (by positivity) hsumsq
    _ = L * (U - H) / (4 * S) := by ring

/-! ## Small `γr`: linear decay of the lower threshold -/

/-- The use loss exceeds the hold loss in the two-power coordinates. -/
lemma stockUseLoss_sub_stockHoldLoss_eq (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      (1 - stockLossS γh ζ η) * γr + (1 - stockLossC ζ η) * γr ^ 2 := by
  rw [stockUseLoss_eq_formula, stockHoldLoss_eq_formula]
  ring

/-- At small `γr`, the lower fold threshold is `O(γr)` with the explicit
constant `log 2 / (4 * stockLossS)`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammaR_zero_right_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η| ≤
      Real.log 2 * (γr + γr ^ 2) / (4 * stockLossS γh ζ η) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hSpos : 0 < stockLossS γh ζ η := stockLossS_pos hγh.le
  have hSlt : stockLossS γh ζ η < 1 := stockLossS_lt_one hγh hθ
  have hCpos : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hClt : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hHpos : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hUpos : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hSH : stockLossS γh ζ η ≤ stockHoldLoss γh ζ γr η := by
    rw [stockHoldLoss_eq_formula]
    have h1 : 0 ≤ stockLossS γh ζ η * γr := by positivity
    have h2 : 0 < stockLossC ζ η * γr ^ 2 := by positivity
    nlinarith
  have hSU : stockLossS γh ζ η ≤ stockUseLoss γh ζ γr η := by
    rw [stockUseLoss_eq_formula]
    have h1 : 0 < γr := hγr
    have h2 : 0 < γr ^ 2 := by positivity
    nlinarith
  have hlow : stockOwnFoldLowerStrengthThreshold γh ζ γr η =
      foldLowerMobius (Real.log 2)
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) := by
    rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
      stockOwnLossRatio_eq_foldLossRatio]
  have hlowpos : 0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η :=
    stockOwnFoldLowerStrengthThreshold_pos hγh hθ hγr
  rw [abs_of_pos hlowpos, hlow]
  have hqeq : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr =
      stockHoldLoss γh ζ γr η / stockUseLoss γh ζ γr η := by
    unfold foldLossRatio
    rw [stockHoldLoss_eq_formula, stockUseLoss_eq_formula]
  rw [hqeq]
  have hmob := foldLowerMobius_div_le_of_gap
    (L := Real.log 2) (H := stockHoldLoss γh ζ γr η)
    (U := stockUseLoss γh ζ γr η) (S := stockLossS γh ζ η)
    (Real.log_pos (by norm_num)).le hSpos hSH hSU hHU.le
  refine hmob.trans ?_
  have hgap := stockUseLoss_sub_stockHoldLoss_eq γh ζ γr η
  have hgap_le : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      γr + γr ^ 2 := by
    rw [hgap]
    have h1 : (1 - stockLossS γh ζ η) * γr ≤ 1 * γr := by
      apply mul_le_mul_of_nonneg_right _ hγr.le
      linarith
    have h2 : (1 - stockLossC ζ η) * γr ^ 2 ≤ 1 * γr ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg γr)
      linarith
    nlinarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap_le (Real.log_pos (by norm_num)).le)
    (by positivity)

/-! ## Small `γr`: explicit blow-up lower bound for the upper threshold -/

/-- At small `γr`, the upper fold threshold is bounded below by the exact
reciprocal rate `4 * log 2 * S / (γr + γr^2)`. -/
theorem stockOwnFoldStrengthThreshold_gammaR_zero_right_ge
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    (4 * Real.log 2 * stockLossS γh ζ η) / (γr + γr ^ 2) ≤
      stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hLpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlowpos : 0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η :=
    stockOwnFoldLowerStrengthThreshold_pos hγh hθ hγr
  have hmul := stockOwnFoldStrengthThreshold_mul_lower hγh hθ hγr
  have hlowle := abs_stockOwnFoldLowerStrengthThreshold_gammaR_zero_right_le
    hγh hζ hη hγr
  rw [abs_of_pos hlowpos] at hlowle
  have hlowpos' : 0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η := hlowpos
  have hDpos : 0 < Real.log 2 * (γr + γr ^ 2) / (4 * stockLossS γh ζ η) := by
    have hSpos : 0 < stockLossS γh ζ η := stockLossS_pos hγh.le
    have hrr : 0 < γr + γr ^ 2 := by positivity
    positivity
  have hSQpos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hLpos
  have hupper_eq : stockOwnFoldStrengthThreshold γh ζ γr η =
      (Real.log 2) ^ 2 / stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
    rw [eq_div_iff hlowpos.ne']
    linarith [hmul]
  rw [hupper_eq]
  have hdiv := div_le_div_of_nonneg_left hSQpos.le hlowpos hlowle
  refine le_trans ?_ hdiv
  have hSpos : 0 < stockLossS γh ζ η := stockLossS_pos hγh.le
  have hrr : 0 < γr + γr ^ 2 := by positivity
  have hcalc : (Real.log 2) ^ 2 /
        (Real.log 2 * (γr + γr ^ 2) / (4 * stockLossS γh ζ η)) =
      (4 * Real.log 2 * stockLossS γh ζ η) / (γr + γr ^ 2) := by
    field_simp [hLpos.ne', hrr.ne', hSpos.ne']
  rw [hcalc]

/-! ## Large `γr`: explicit `O(1/γr)` convergence -/

/-- Exact difference of the two-power ratio from its large-`γr` limit. -/
lemma abs_foldLossRatio_sub_stockLossC_le {S c r : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 1 ≤ r) :
    |foldLossRatio S c r - c| ≤ (1 - c + |S - c|) / r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS0 hr0
  have hDge : r ^ 2 ≤ S + r + r ^ 2 := by nlinarith [sq_nonneg r]
  rw [foldLossRatio_sub_right_eq S c r hD.ne', abs_div, abs_of_pos hD]
  have hnum : |S * (1 - c) + r * (S - c)| ≤ (1 - c) + r * |S - c| := by
    calc
      |S * (1 - c) + r * (S - c)| ≤ |S * (1 - c)| + |r * (S - c)| :=
        abs_add_le _ _
      _ = S * (1 - c) + r * |S - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hS0,
          abs_of_nonneg (by linarith : 0 ≤ 1 - c), abs_of_pos hr0]
      _ ≤ 1 * (1 - c) + r * |S - c| := by
        have h := mul_le_mul_of_nonneg_right hS1 (by linarith : 0 ≤ 1 - c)
        nlinarith
      _ = (1 - c) + r * |S - c| := by ring
  calc
    |S * (1 - c) + r * (S - c)| / (S + r + r ^ 2) ≤
        ((1 - c) + r * |S - c|) / (S + r + r ^ 2) :=
      div_le_div_of_nonneg_right hnum hD.le
    _ ≤ ((1 - c) + r * |S - c|) / r ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr0) hDge
    _ = (1 - c) / r ^ 2 + |S - c| / r := by
      field_simp [hr0.ne']
    _ ≤ (1 - c) / r + |S - c| / r := by
      have h1 : (1 - c) / r ^ 2 ≤ (1 - c) / r := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hr0) hr0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sub_nonneg.mpr hr)]
      gcongr
    _ = ((1 - c) + |S - c|) / r := by ring

/-- For `γr ≥ 2`, the pure-loss ratio is at most `(1 + c)/2`. -/
lemma foldLossRatio_le_half_add_of_two_le {S c r : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hc1 : c < 1) (hr : 2 ≤ r) :
    foldLossRatio S c r ≤ (1 + c) / 2 := by
  have hr0 : 0 < r := by linarith
  have hmono := foldLossRatio_mono_left (S := S) (c := c) (r := r)
    hS0 hS1 hc1 hr0
  refine hmono.trans ?_
  unfold foldLossRatio
  rw [div_le_iff₀ (foldLossRatio_denom_pos zero_le_one hr0)]
  have hpoly : 2 * (1 * (1 + r) + c * r ^ 2) ≤
      (1 + c) * (1 + r + r ^ 2) := by
    have hneg : 1 + r - r ^ 2 ≤ 0 := by nlinarith
    have hc_nonneg : 0 ≤ 1 - c := by linarith
    have hprod : (1 - c) * (1 + r - r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_nonneg hneg
    nlinarith
  linarith

/-- Explicit `O(1/γr)` convergence of the lower fold threshold to its
large-`γr` limit. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammaR_atTop_sub_limit_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 1 ≤ γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 * (1 - Real.sqrt (stockLossC ζ η)) /
        (1 + Real.sqrt (stockLossC ζ η))| ≤
      (2 * Real.log 2 / Real.sqrt (stockLossC ζ η)) *
        ((1 - stockLossC ζ η +
          |stockLossS γh ζ η - stockLossC ζ η|) / γr) := by
  have hγr0 : 0 < γr := zero_lt_one.trans_le hγr
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 := (stockLossS_lt_one hγh hθ).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hlimit : foldLowerMobius (Real.log 2) (stockLossC ζ η) =
      Real.log 2 * (1 - Real.sqrt (stockLossC ζ η)) /
        (1 + Real.sqrt (stockLossC ζ η)) := rfl
  rw [← hlimit]
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr0.le).le
      (stockUseLoss_pos hγh.le hγr0.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr0.le
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos
    (L := Real.log 2)
    (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := stockLossC ζ η) hq0 (stockLossC_pos ζ η)
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_sub_stockLossC_le
    (S := stockLossS γh ζ η) (c := stockLossC ζ η) (r := γr)
    hS0 hS1 hc0 hc1 hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Explicit `O(1/γr)` convergence of the upper fold threshold to its
large-`γr` limit, with a uniform square-root box `c ↦ √((1 + c)/2)`. -/
theorem abs_stockOwnFoldStrengthThreshold_gammaR_atTop_sub_limit_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 2 ≤ γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 * (1 + Real.sqrt (stockLossC ζ η)) /
        (1 - Real.sqrt (stockLossC ζ η))| ≤
      (2 * Real.log 2 /
        ((1 - Real.sqrt ((1 + stockLossC ζ η) / 2)) ^ 2 *
          Real.sqrt (stockLossC ζ η))) *
        ((1 - stockLossC ζ η +
          |stockLossS γh ζ η - stockLossC ζ η|) / γr) := by
  have hγr0 : 0 < γr := by linarith
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 := (stockLossS_lt_one hγh hθ).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hlimit : foldUpperMobius (Real.log 2) (stockLossC ζ η) =
      Real.log 2 * (1 + Real.sqrt (stockLossC ζ η)) /
        (1 - Real.sqrt (stockLossC ζ η)) := rfl
  rw [← hlimit]
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr0.le).le
      (stockUseLoss_pos hγh.le hγr0.le),
    stockOwnLossRatio_eq_foldLossRatio]
  let r₀ := Real.sqrt ((1 + stockLossC ζ η) / 2)
  have hr₀nonneg : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀lt : r₀ < 1 := by
    have h1 : (1 + stockLossC ζ η) / 2 < 1 := by linarith
    have h := Real.sqrt_lt_sqrt (by positivity : 0 ≤ (1 + stockLossC ζ η) / 2)
      h1
    simpa only [r₀, Real.sqrt_one] using h
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      (1 + stockLossC ζ η) / 2 :=
    foldLossRatio_le_half_add_of_two_le hS0 hS1 hc1 hγr
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr0.le
  have hsqrt_q : Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
      ≤ r₀ := Real.sqrt_le_sqrt hqle
  have hsqrt_c : Real.sqrt (stockLossC ζ η) ≤ r₀ := by
    apply Real.sqrt_le_sqrt
    linarith
  have hmob := abs_foldUpperMobius_sub_le_of_right_pos
    (L := Real.log 2)
    (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := stockLossC ζ η) (r := r₀) hq0 (stockLossC_pos ζ η)
    hsqrt_q hsqrt_c hr₀lt
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_sub_stockLossC_le
    (S := stockLossS γh ζ η) (c := stockLossC ζ η) (r := γr)
    hS0 hS1 hc0 hc1 (by linarith)
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
