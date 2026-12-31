import Trial.Power.OwnReference.StockOwnFoldGammaRPeak
import Trial.Power.OwnReference.StockOwnSharpThreshold

/-!
# The sharp uniform loss-ratio threshold in every regime

`StockOwnExactThreshold` computes the exact best uniform constant for the
quadratic relative loss gap when `S < c`.  This file covers the complementary
regime `c ≤ S`: the loss ratio is strictly increasing in `γ` and tends to
`(1 - c) / c`, so this limiting ratio is the least uniform upper bound (although
it is never attained at finite `γ`).

Combining the two regimes gives `uniformLossRatio S c`, which is the exact
uniform loss-ratio constant for all `0 < S, c < 1`.  For `c ≤ S` it coincides
with the older `max ((1 - S) / S) ((1 - c) / c)` bound; for `S < c` it is
strictly smaller.  Applied to the stock losses, `c ≤ S` is exactly `γh ≤ 1`,
so the older sharp criterion is optimal precisely when `γh ≤ 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExactThreshold

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak
open SafeAgents.StockChain.OwnFixedPoint.SharperThreshold
open Set Filter
open scoped Topology

/-- The limiting loss ratio `(1 - c) / c`, the sharp universal bound in the
regime `c ≤ S`. -/
noncomputable def limitLossRatio (c : ℝ) : ℝ :=
  (1 - c) / c

/-- The exact uniform loss-ratio constant in all regimes `0 < S, c < 1`:
the finite maximum when `S < c`, and the limiting ratio `(1 - c) / c` when
`c ≤ S`. -/
noncomputable def uniformLossRatio (S c : ℝ) : ℝ :=
  if S < c then optimalLossRatio S c else limitLossRatio c

/-! ## The regime `c ≤ S` -/

theorem limitLossRatio_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < limitLossRatio c := by
  unfold limitLossRatio
  exact div_pos (sub_pos.mpr hc1) hc

/-- Exact difference between the limiting ratio bound and the quadratic gap. -/
theorem limitLossRatio_mul_hold_sub_gap (S c γ : ℝ) (hc : c ≠ 0) :
    limitLossRatio c * (S * (1 + γ) + c * γ ^ 2) -
        (γ * (1 - S) + γ ^ 2 * (1 - c)) =
      ((1 - c) * S + (S - c) * γ) / c := by
  unfold limitLossRatio
  field_simp [hc]
  ring

theorem quadraticGap_lt_limitLossRatio_mul_hold {S c γ : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) (hγ : 0 ≤ γ) :
    γ * (1 - S) + γ ^ 2 * (1 - c) <
      limitLossRatio c * (S * (1 + γ) + c * γ ^ 2) := by
  have hdiff := limitLossRatio_mul_hold_sub_gap S c γ (ne_of_gt hc)
  have hposnum : 0 < (1 - c) * S + (S - c) * γ := by
    have h1 : 0 < (1 - c) * S := mul_pos (sub_pos.mpr hc1) hS
    have h2 : 0 ≤ (S - c) * γ := mul_nonneg (sub_nonneg.mpr hcS) hγ
    linarith
  have hpos : 0 < ((1 - c) * S + (S - c) * γ) / c := div_pos hposnum hc
  linarith

theorem quadraticLossRatio_lt_limitLossRatio_of_c_le_S {S c γ : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) (hγ : 0 ≤ γ) :
    quadraticLossRatio S c γ < limitLossRatio c := by
  have hD : 0 < S * (1 + γ) + c * γ ^ 2 := by
    have h1γ : 0 < 1 + γ := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hS h1γ) (mul_nonneg hc.le (sq_nonneg γ))
  rw [quadraticLossRatio, div_lt_iff₀ hD]
  exact quadraticGap_lt_limitLossRatio_mul_hold hS hc hc1 hcS hγ

/-- For `c ≤ S` the quadratic loss ratio is strictly increasing on `[0, ∞)`. -/
theorem quadraticLossRatio_lt_of_nonneg_of_c_le_S {S c r s : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S)
    (hr : 0 ≤ r) (hrs : r < s) :
    quadraticLossRatio S c r < quadraticLossRatio S c s := by
  have hs : 0 ≤ s := hr.trans hrs.le
  have hDr : 0 < S * (1 + r) + c * r ^ 2 := by
    have h1r : 0 < 1 + r := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hS h1r) (mul_nonneg hc.le (sq_nonneg r))
  have hDs : 0 < S * (1 + s) + c * s ^ 2 := by
    have h1s : 0 < 1 + s := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hS h1s) (mul_nonneg hc.le (sq_nonneg s))
  rw [quadraticLossRatio, quadraticLossRatio, div_lt_div_iff₀ hDr hDs]
  have hbr : 0 < quadraticLossRatioBracket S c r s := by
    unfold quadraticLossRatioBracket
    have h0 : 0 < S * (1 - S) := mul_pos hS (sub_pos.mpr hS1)
    have h1 : 0 ≤ S * (1 - c) * (r + s) :=
      mul_nonneg (mul_nonneg hS.le (sub_nonneg.mpr hc1.le))
        (by linarith : 0 ≤ r + s)
    have h2 : 0 ≤ (S - c) * r * s :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hcS) hr) hs
    linarith
  have hpos : 0 <
      (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) := by
    rw [quadraticLossRatio_cross_mul_sub]
    exact mul_pos (sub_pos.mpr hrs) hbr
  linarith

theorem quadraticLossRatio_strictMonoOn_of_c_le_S {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) :
    StrictMonoOn (quadraticLossRatio S c) (Ici 0) := by
  intro r hr s hs hrs
  exact quadraticLossRatio_lt_of_nonneg_of_c_le_S hS hS1 hc hc1 hcS hr hrs

/-- The quadratic loss ratio has the explicit limit `(1 - c) / c` at infinity. -/
theorem tendsto_quadraticLossRatio_atTop (S c : ℝ) (hc : 0 < c) :
    Tendsto (quadraticLossRatio S c) atTop (𝓝 (limitLossRatio c)) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun r : ℝ => (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hN : Tendsto (fun r : ℝ => (1 - S) * r⁻¹ + (1 - c)) atTop
      (𝓝 (1 - c)) := by
    have h := (tendsto_const_nhds (x := 1 - S)).mul hinv |>.add
      (tendsto_const_nhds (x := 1 - c))
    simpa using h
  have hD : Tendsto (fun r : ℝ => S * ((r⁻¹) ^ 2 + r⁻¹) + c) atTop
      (𝓝 c) := by
    have h := (tendsto_const_nhds (x := S)).mul (hinv2.add hinv) |>.add
      (tendsto_const_nhds (x := c))
    simpa using h
  have hdiv := hN.div hD hc.ne'
  rw [limitLossRatio]
  refine Filter.Tendsto.congr' (f₁ := fun r : ℝ =>
    ((1 - S) * r⁻¹ + (1 - c)) / (S * ((r⁻¹) ^ 2 + r⁻¹) + c)) ?_ hdiv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold quadraticLossRatio
  field_simp [hr.ne']

/-- The actual stock loss ratio is strictly increasing in `γr` when `c ≤ S`. -/
theorem stockOwnLossRatio_strictMonoOn_of_lossC_le_lossS {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    StrictMonoOn (stockOwnLossRatio γh ζ · η) (Ici 0) := by
  intro r hr s hs hrs
  simp only [stockOwnLossRatio_eq_quadraticLossRatio]
  exact quadraticLossRatio_lt_of_nonneg_of_c_le_S
    (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
    (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hcS hr hrs

/-- The actual stock loss ratio tends to `(1 - c) / c` as `γr → ∞`. -/
theorem tendsto_stockOwnLossRatio_atTop {γh ζ η : ℝ} :
    Tendsto (stockOwnLossRatio γh ζ · η) atTop
      (𝓝 (limitLossRatio (stockLossC ζ η))) := by
  simp only [stockOwnLossRatio_eq_quadraticLossRatio]
  exact tendsto_quadraticLossRatio_atTop _ _ (stockLossC_pos ζ η)

/-- In the regime `c ≤ S`, no uniform constant below `(1 - c) / c` bounds the
quadratic gap: the ratio approaches the limiting value from below. -/
theorem limitLossRatio_le_of_forall {S c R : ℝ}
    (hS : 0 < S) (_hS1 : S < 1) (hc : 0 < c) (_hc1 : c < 1) (_hcS : c ≤ S)
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - S) + γ ^ 2 * (1 - c) ≤
        R * (S * (1 + γ) + c * γ ^ 2)) :
    limitLossRatio c ≤ R := by
  have hD (γ : ℝ) (hγ : 0 ≤ γ) : 0 < S * (1 + γ) + c * γ ^ 2 := by
    have h1γ : 0 < 1 + γ := by linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hS h1γ)
      (mul_nonneg hc.le (sq_nonneg γ))
  apply le_of_tendsto (tendsto_quadraticLossRatio_atTop S c hc)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  rw [quadraticLossRatio, div_le_iff₀ (hD γ hγ)]
  exact h γ hγ

/-! ## The combined uniform ratio -/

theorem uniformLossRatio_eq_optimalLossRatio_of_lt {S c : ℝ} (hsc : S < c) :
    uniformLossRatio S c = optimalLossRatio S c := by
  unfold uniformLossRatio
  rw [if_pos hsc]

theorem uniformLossRatio_eq_limitLossRatio_of_ge {S c : ℝ} (hcS : c ≤ S) :
    uniformLossRatio S c = limitLossRatio c := by
  unfold uniformLossRatio
  rw [if_neg (not_lt.mpr hcS)]

/-- In the regime `c ≤ S`, the older `max` bound is exactly `(1 - c) / c`. -/
theorem max_lossRatio_eq_limitLossRatio_of_c_le_S {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hcS : c ≤ S) :
    max ((1 - S) / S) ((1 - c) / c) = limitLossRatio c := by
  have hle : (1 - S) / S ≤ (1 - c) / c := by
    rw [div_le_div_iff₀ hS hc]
    nlinarith [hcS]
  rw [max_eq_right hle]
  rfl

theorem uniformLossRatio_eq_sharp_of_c_le_S {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hcS : c ≤ S) :
    uniformLossRatio S c = max ((1 - S) / S) ((1 - c) / c) := by
  rw [uniformLossRatio_eq_limitLossRatio_of_ge hcS,
    max_lossRatio_eq_limitLossRatio_of_c_le_S hS hc hcS]

/-- When `S < c`, the exact constant is strictly below the older `max` bound. -/
theorem optimalLossRatio_lt_max_of_lt {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    optimalLossRatio S c < max ((1 - S) / S) ((1 - c) / c) := by
  exact (optimalLossRatio_le_improvedLossRatio hS hS1 hc hc1 hsc).trans_lt
    (improvedLossRatio_lt_max hS hS1 hc hsc)

theorem uniformLossRatio_lt_sharp_of_lt_c {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    uniformLossRatio S c < max ((1 - S) / S) ((1 - c) / c) := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt hsc]
  exact optimalLossRatio_lt_max_of_lt hS hS1 hc hc1 hsc

theorem uniformLossRatio_le_sharp {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) :
    uniformLossRatio S c ≤ max ((1 - S) / S) ((1 - c) / c) := by
  rcases lt_or_ge S c with hsc | hcS
  · exact (uniformLossRatio_lt_sharp_of_lt_c hS hS1 hc hc1 hsc).le
  · rw [uniformLossRatio_eq_sharp_of_c_le_S hS hc hcS]

theorem uniformLossRatio_eq_sharp_iff {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) :
    uniformLossRatio S c = max ((1 - S) / S) ((1 - c) / c) ↔ c ≤ S := by
  constructor
  · intro heq
    by_contra hcS
    have hsc : S < c := lt_of_not_ge hcS
    have hlt := uniformLossRatio_lt_sharp_of_lt_c hS hS1 hc hc1 hsc
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hcS
    exact uniformLossRatio_eq_sharp_of_c_le_S hS hc hcS

theorem loss_gap_le_uniformLossRatio {S c γ : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1) (hγ : 0 ≤ γ) :
    γ * (1 - S) + γ ^ 2 * (1 - c) ≤
      uniformLossRatio S c * (S * (1 + γ) + c * γ ^ 2) := by
  rcases lt_or_ge S c with hsc | hcS
  · rw [uniformLossRatio_eq_optimalLossRatio_of_lt hsc]
    exact loss_gap_le_optimalLossRatio hS hS1 hc hc1 hsc γ
  · rw [uniformLossRatio_eq_limitLossRatio_of_ge hcS]
    exact (quadraticGap_lt_limitLossRatio_mul_hold hS hc hc1 hcS hγ).le

theorem uniformLossRatio_le_of_forall {S c R : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c < 1)
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - S) + γ ^ 2 * (1 - c) ≤
        R * (S * (1 + γ) + c * γ ^ 2)) :
    uniformLossRatio S c ≤ R := by
  rcases lt_or_ge S c with hsc | hcS
  · rw [uniformLossRatio_eq_optimalLossRatio_of_lt hsc]
    exact optimalLossRatio_le_of_forall hS hS1 hc hc1 hsc h
  · rw [uniformLossRatio_eq_limitLossRatio_of_ge hcS]
    exact limitLossRatio_le_of_forall hS hS1 hc hc1 hcS h

/-! ## Physical regimes of the stock losses -/

theorem stockLossS_eq_stockLossC_iff_one {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    stockLossS γh ζ η = stockLossC ζ η ↔ γh = 1 := by
  have hSbase : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh.le ζ
    linarith
  have hneg : -(η / ζ) < 0 := by linarith
  have hle_iff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x ^ (-(η / ζ)) = y ^ (-(η / ζ)) ↔ x = y := by
    constructor
    · intro hxy
      rcases lt_trichotomy x y with hlt | heq | hgt
      · have : y ^ (-(η / ζ)) < x ^ (-(η / ζ)) :=
          Real.rpow_lt_rpow_of_neg hx hlt hneg
        linarith
      · exact heq
      · have : x ^ (-(η / ζ)) < y ^ (-(η / ζ)) :=
          Real.rpow_lt_rpow_of_neg hy hgt hneg
        linarith
    · intro hxy
      rw [hxy]
  rw [stockLossS, stockLossC]
  have hiff := hle_iff (stockStartCount γh ζ) 2 hSbase zero_lt_two
  rw [hiff]
  constructor
  · intro hbase
    have hpow : γh ^ ζ = 1 := by
      unfold stockStartCount at hbase
      linarith
    have hle : (1 : ℝ) ≤ γh := by
      by_contra hlt
      push_neg at hlt
      have hpow_lt : γh ^ ζ < 1 ^ ζ := Real.rpow_lt_rpow hγh.le hlt hζ
      rw [Real.one_rpow] at hpow_lt
      linarith
    have hge : γh ≤ 1 := by
      by_contra hlt
      push_neg at hlt
      have hpow_lt : (1 : ℝ) ^ ζ < γh ^ ζ := Real.rpow_lt_rpow zero_le_one hlt hζ
      rw [Real.one_rpow] at hpow_lt
      linarith
    linarith
  · intro hγh1
    unfold stockStartCount
    rw [hγh1, Real.one_rpow]
    norm_num

theorem stockLossS_lt_stockLossC_iff_one_lt {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    stockLossS γh ζ η < stockLossC ζ η ↔ 1 < γh := by
  have hSbase : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh.le ζ
    linarith
  have hneg : -(η / ζ) < 0 := by linarith
  rw [stockLossS, stockLossC]
  rw [Real.rpow_lt_rpow_iff_of_neg hSbase zero_lt_two hneg]
  have hbaseiff : (2 : ℝ) < stockStartCount γh ζ ↔ (1 : ℝ) < γh ^ ζ := by
    constructor
    · intro h
      unfold stockStartCount at h
      linarith
    · intro h
      unfold stockStartCount
      linarith
  rw [hbaseiff]
  simpa only [Real.one_rpow] using
    (Real.rpow_lt_rpow_iff (x := (1 : ℝ)) (y := γh) (z := ζ) zero_le_one hγh.le hζ)

theorem stockLossS_le_stockLossC_iff_one_le {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    stockLossS γh ζ η ≤ stockLossC ζ η ↔ 1 ≤ γh := by
  have hSbase : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh.le ζ
    linarith
  have hneg : -(η / ζ) < 0 := by linarith
  rw [stockLossS, stockLossC]
  rw [Real.rpow_le_rpow_iff_of_neg hSbase zero_lt_two hneg]
  have hbaseiff : (2 : ℝ) ≤ stockStartCount γh ζ ↔ (1 : ℝ) ≤ γh ^ ζ := by
    constructor
    · intro h
      unfold stockStartCount at h
      linarith
    · intro h
      unfold stockStartCount
      linarith
  rw [hbaseiff]
  simpa only [Real.one_rpow] using
    (Real.rpow_le_rpow_iff (x := (1 : ℝ)) (y := γh) (z := ζ) zero_le_one hγh.le hζ)

theorem stockLossC_le_stockLossS_iff_le_one {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    stockLossC ζ η ≤ stockLossS γh ζ η ↔ γh ≤ 1 := by
  have hneg : -(η / ζ) < 0 := by linarith
  have hSbase : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh.le ζ
    linarith
  rw [stockLossC, stockLossS]
  rw [Real.rpow_le_rpow_iff_of_neg zero_lt_two hSbase hneg]
  have hbaseiff : stockStartCount γh ζ ≤ 2 ↔ γh ^ ζ ≤ 1 := by
    constructor
    · intro h
      unfold stockStartCount at h
      linarith
    · intro h
      unfold stockStartCount
      linarith
  rw [hbaseiff]
  simpa only [Real.one_rpow] using
    (Real.rpow_le_rpow_iff (x := γh) (y := (1 : ℝ)) (z := ζ) hγh.le zero_le_one hζ)

theorem stockLossS_le_stockLossC_iff_one_le' {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    stockLossS γh ζ η ≤ stockLossC ζ η ↔ 1 ≤ γh :=
  stockLossS_le_stockLossC_iff_one_le hγh hζ hθ

/-- For the actual stock losses the exact uniform constant equals the older
`max` bound exactly when `γh ≤ 1`. -/
theorem uniformLossRatio_stock_eq_sharp_iff {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) :
    uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) =
        max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
          ((1 - stockLossC ζ η) / stockLossC ζ η) ↔
      γh ≤ 1 := by
  rw [uniformLossRatio_eq_sharp_iff (stockLossS_pos hγh.le)
    (stockLossS_lt_one hγh hθ) (stockLossC_pos ζ η) (stockLossC_lt_one hθ)]
  exact stockLossC_le_stockLossS_iff_le_one hγh hζ hθ

/-- The exact uniform loss-gap bound for the actual stock losses, valid for all
positive `γh`. -/
theorem stockUseLoss_sub_stockHoldLoss_le_uniform
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) {γr : ℝ} (hγr : 0 ≤ γr) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
        stockHoldLoss γh ζ γr η := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula]
  exact loss_gap_le_uniformLossRatio (stockLossS_pos hγh.le)
    (stockLossS_lt_one hγh hθ) (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hγr

/-- No smaller uniform constant bounds the actual stock loss gap for all
`γr ≥ 0`: `uniformLossRatio` is sharp. -/
theorem uniformLossRatio_stock_le_of_forall {γh ζ η R : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
        R * stockHoldLoss γh ζ γr η) :
    uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤ R := by
  apply uniformLossRatio_le_of_forall (stockLossS_pos hγh.le)
    (stockLossS_lt_one hγh hθ) (stockLossC_pos ζ η) (stockLossC_lt_one hθ)
  intro γ hγ
  have hh := h γ hγ
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula] at hh
  exact hh

/-- Uniform existence and uniqueness for every `γr ≥ 0` under the exact
uniform small-strength bound, covering both `γh ≤ 1` and `γh > 1`. -/
theorem stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ}
    (hβ : 0 ≤ β)
    (hsmall : β * uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2)
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ (γr : ℝ) η β x := by
  have hr : 0 ≤ (γr : ℝ) := γr.property
  have hH : 0 < stockHoldLoss γh ζ (γr : ℝ) η := stockHoldLoss_pos hγh.le hr
  have hΔ := stockUseLoss_sub_stockHoldLoss_le_uniform hγh hθ (γr := (γr : ℝ)) hr
  have hmain : β * (stockUseLoss γh ζ (γr : ℝ) η -
      stockHoldLoss γh ζ (γr : ℝ) η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ (γr : ℝ) η := by
    calc
      β * (stockUseLoss γh ζ (γr : ℝ) η - stockHoldLoss γh ζ (γr : ℝ) η) ≤
          β * (uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
            stockHoldLoss γh ζ (γr : ℝ) η) :=
        mul_le_mul_of_nonneg_left hΔ hβ
      _ = (β * uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η)) *
            stockHoldLoss γh ζ (γr : ℝ) η := by ring
      _ ≤ (4 * Real.log 2) * stockHoldLoss γh ζ (γr : ℝ) η :=
        mul_le_mul_of_nonneg_right hsmall hH.le
  exact existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hr hβ hmain

/-- Under the exact uniform small-strength bound the subtype-valued map has a
unique fixed point in every `γr` fibre. -/
theorem gammaRMap_existsUnique_of_small_beta_uniform
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ}
    (hβ : 0 ≤ β)
    (hsmall : β * uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y := by
  intro γr
  obtain ⟨x, hx, hxu⟩ :=
    stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
      hγh hζ hθ hβ hsmall γr
  have hxhalf : 1 / 2 ≤ x :=
    stockOwnFixedPoint_ge_half hγh hθ γr.property hβ hx
  have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
  let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ (γr : ℝ) η β x = x
    exact hx.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ (γr : ℝ) η β y'.1 := by
      have hval := congrArg Subtype.val hy'
      change stockOwnNext γh ζ (γr : ℝ) η β y'.1 = y'.1 at hval
      change y'.1 = stockOwnNext γh ζ (γr : ℝ) η β y'.1
      exact hval.symm
    simpa [y] using hxu y'.1 hy''

/-- The exact uniform small-strength homotopy: the component through the
zero-discount fixed point projects onto all of `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_small_beta_uniform
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ}
    (hβ : 0 ≤ β)
    (hsmall : β * uniformLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  have hunique := gammaRMap_existsUnique_of_small_beta_uniform hγh hζ hθ hβ hsmall
  have hx₀ : stockOwnFixedPoint γh ζ 0 η β
      (stockLogistic (β * stockHoldAfter γh ζ 0 η)) :=
    stockOwnFixedPoint_zero_discount hγh hθ β
  have hx₀half : 1 / 2 ≤ stockLogistic (β * stockHoldAfter γh ζ 0 η) :=
    stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀
  have hx₀1 : stockLogistic (β * stockHoldAfter γh ζ 0 η) ≤ 1 :=
    (stockOwnFixedPoint_bounds hx₀).2.le
  exact fst_connectedComponentIn_stockOwnSγr_of_unique γh ζ η β hγh hζ hθ hβ
    hunique hx₀ hx₀half hx₀1

end SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
