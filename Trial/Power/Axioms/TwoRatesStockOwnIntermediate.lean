import Trial.Power.Axioms.TwoRatesStockOwnBetaStatics
import Trial.Power.Axioms.TwoRatesStockOwnRoot

/-!
# Fixed points in the intermediate regime of the own-reference stock map

This file studies the case where neither endpoint of the known bracket
`[1/2, p_soft]` is fixed: the own reference at `1/2` exceeds the use power,
while the own reference at the soft benchmark `p_soft` is below the hold
power.  We show that a fixed point exists strictly between `1/2` and
`p_soft` (by the intermediate value theorem applied to
`φ(x) = β Δ(x) - log((1-x)/x)`), and record a general four-point sign
criterion producing three distinct fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Intermediate

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.RootAnalysis
open Filter
open scoped Topology

variable {γh ζ γr η β : ℝ}

/-! ## Elementary properties of the soft benchmark -/

/-- For positive strength and distinct continuation powers, the soft benchmark
lies strictly above `1/2`. -/
theorem stockSoftBenchmark_gt_half {β ℓh ℓu : ℝ} (hβ : 0 < β) (hℓ : ℓu < ℓh) :
    1 / 2 < stockSoftBenchmark β ℓh ℓu := by
  have harg : 0 < β * (ℓh - ℓu) := mul_pos hβ (sub_pos.mpr hℓ)
  have h := stockLogistic_strictMono harg
  simpa only [stockSoftBenchmark, stockLogistic_zero] using h

/-- The logarithm of the odds at the soft benchmark is minus `β` times the
full power gap. -/
theorem log_softBenchmark_ratio {β ℓh ℓu : ℝ} (hβ : 0 < β) (hℓ : ℓu < ℓh) :
    Real.log ((1 - stockSoftBenchmark β ℓh ℓu) / stockSoftBenchmark β ℓh ℓu) =
      -(β * (ℓh - ℓu)) := by
  set t : ℝ := β * (ℓh - ℓu) with ht
  have htpos : 0 < t := mul_pos hβ (sub_pos.mpr hℓ)
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have hp : stockSoftBenchmark β ℓh ℓu = 1 / (1 + Real.exp (-t)) := by
    rfl
  have hratio : (1 - stockSoftBenchmark β ℓh ℓu) / stockSoftBenchmark β ℓh ℓu =
      Real.exp (-t) := by
    rw [hp]
    field_simp [ne_of_gt hE]
    ring
  rw [hratio, Real.log_exp]

/-! ## Signs of `φ` at the two endpoints -/

/-- If `r(1/2) < ℓ_hold`, then `φ(1/2) < 0` for positive strength. -/
theorem stockOwnPhi_half_neg
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 < β)
    (hlow : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    (hhigh : stockOwnRef γh ζ γr η
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) <
        stockHoldAfter γh ζ γr η) :
    stockOwnPhi γh ζ γr η β (1 / 2) < 0 := by
  let ℓh := stockHoldAfter γh ζ γr η
  let ℓu := stockUseAfter γr
  let p := stockSoftBenchmark β ℓh ℓu
  have hℓ : ℓu < ℓh := stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hp_half : 1 / 2 < p := stockSoftBenchmark_gt_half hβ hℓ
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one β ℓh ℓu
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hp_lt_one.le⟩
  have href_half_lt : stockOwnRef γh ζ γr η (1 / 2) < ℓh := by
    have hm := stockOwnRef_monotoneOn_unit hγh hθ hγr hhalf_mem hp_mem hp_half.le
    exact lt_of_le_of_lt hm hhigh
  have hΔ : stockOwnDelta γh ζ γr η (1 / 2) =
      -(stockOwnRef γh ζ γr η (1 / 2) - ℓu) :=
    stockOwnDelta_eq_of_between hlow.le href_half_lt.le
  have hℓupos : 0 < stockOwnRef γh ζ γr η (1 / 2) - ℓu := sub_pos.mpr hlow
  unfold stockOwnPhi
  rw [hΔ]
  have hratio : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hratio, Real.log_one]
  nlinarith [mul_pos hβ hℓupos]

/-- If `ℓ_use < r(p) < ℓ_hold`, then `φ(p) > 0` for positive strength. -/
theorem stockOwnPhi_soft_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 < β)
    (hlow : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    (hhigh : stockOwnRef γh ζ γr η
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) <
        stockHoldAfter γh ζ γr η) :
    0 < stockOwnPhi γh ζ γr η β
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
  let ℓh := stockHoldAfter γh ζ γr η
  let ℓu := stockUseAfter γr
  let p := stockSoftBenchmark β ℓh ℓu
  have hℓ : ℓu < ℓh := stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hp_half : 1 / 2 < p := stockSoftBenchmark_gt_half hβ hℓ
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one β ℓh ℓu
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hp_lt_one.le⟩
  have href_half_le : stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η p :=
    stockOwnRef_monotoneOn_unit hγh hθ hγr hhalf_mem hp_mem hp_half.le
  have hlow_p : ℓu < stockOwnRef γh ζ γr η p := lt_of_lt_of_le hlow href_half_le
  have hΔ : stockOwnDelta γh ζ γr η p =
      -(stockOwnRef γh ζ γr η p - ℓu) :=
    stockOwnDelta_eq_of_between hlow_p.le hhigh.le
  have hlog := log_softBenchmark_ratio (β := β) (ℓh := ℓh) (ℓu := ℓu) hβ hℓ
  change Real.log ((1 - p) / p) = -(β * (ℓh - ℓu)) at hlog
  unfold stockOwnPhi
  rw [hΔ, hlog]
  have hgap : 0 < ℓh - stockOwnRef γh ζ γr η p := sub_pos.mpr hhigh
  nlinarith [mul_pos hβ hgap]

/-! ## Existence in the intermediate interval -/

/-- **Intermediate-regime existence.**  If the own reference at `1/2` is strictly
above the use power and the own reference at the soft benchmark `p` is strictly
below the hold power (with `β > 0`), then the own-reference equation has a fixed
point strictly between `1/2` and `p`. -/
theorem exists_stockOwnFixedPoint_between_half_soft
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 < β)
    (hlow : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    (hhigh : stockOwnRef γh ζ γr η
      (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) <
        stockHoldAfter γh ζ γr η) :
    ∃ x ∈ Set.Ioo (1 / 2)
        (stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr)),
      stockOwnFixedPoint γh ζ γr η β x := by
  let ℓh := stockHoldAfter γh ζ γr η
  let ℓu := stockUseAfter γr
  let p := stockSoftBenchmark β ℓh ℓu
  have hℓ : ℓu < ℓh := stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hp_half : 1 / 2 < p := stockSoftBenchmark_gt_half hβ hℓ
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one β ℓh ℓu
  have hφa : stockOwnPhi γh ζ γr η β (1 / 2) < 0 :=
    stockOwnPhi_half_neg hγh hθ hγr hβ hlow hhigh
  have hφb : 0 < stockOwnPhi γh ζ γr η β p :=
    stockOwnPhi_soft_pos hγh hθ hγr hβ hlow hhigh
  have hcont : ContinuousOn (fun x => stockOwnPhi γh ζ γr η β x)
      (Set.Icc (1 / 2) p) :=
    stockOwnPhi_continuousOn (ζ := ζ) (η := η) (β := β) hγh.le hγr
      (by norm_num) hp_lt_one
  obtain ⟨x, hx, hxφ⟩ := intermediate_value_Ioo hp_half.le hcont ⟨hφa, hφb⟩
  refine ⟨x, hx, ?_⟩
  exact (stockOwnFixedPoint_iff_phi (ζ := ζ) (η := η)
    (by linarith [hx.1]) (by linarith [hx.1, hx.2])).2 hxφ

/-! ## A four-point sign criterion for three distinct fixed points -/

/-- **Three fixed points from alternating signs of `φ`.**  If
`φ(a) < 0 < φ(b)`, `φ(c) < 0`, and `0 < φ(d)` at four ordered points
`0 < a < b < c < d < 1`, then there are three distinct fixed points,
one in each of `(a,b)`, `(b,c)`, `(c,d)`. -/
theorem exists_three_stockOwnFixedPoint_of_phi_signs
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {a b c d : ℝ} (ha : 0 < a) (hd : d < 1)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpa : stockOwnPhi γh ζ γr η β a < 0)
    (hpb : 0 < stockOwnPhi γh ζ γr η β b)
    (hpc : stockOwnPhi γh ζ γr η β c < 0)
    (hpd : 0 < stockOwnPhi γh ζ γr η β d) :
    ∃ x y z : ℝ,
      a < x ∧ x < b ∧ b < y ∧ y < c ∧ c < z ∧ z < d ∧
        stockOwnFixedPoint γh ζ γr η β x ∧
        stockOwnFixedPoint γh ζ γr η β y ∧
        stockOwnFixedPoint γh ζ γr η β z := by
  have hb_lt_one : b < 1 := by linarith
  have hc_lt_one : c < 1 := by linarith
  obtain ⟨x, hx, hxφ⟩ := intermediate_value_Ioo hab.le
    (stockOwnPhi_continuousOn (ζ := ζ) (η := η) (β := β) hγh hγr ha hb_lt_one)
    ⟨hpa, hpb⟩
  obtain ⟨y, hy, hyφ⟩ := intermediate_value_Ioo' hbc.le
    (stockOwnPhi_continuousOn (ζ := ζ) (η := η) (β := β) hγh hγr (by linarith) hc_lt_one)
    ⟨hpc, hpb⟩
  obtain ⟨z, hz, hzφ⟩ := intermediate_value_Ioo hcd.le
    (stockOwnPhi_continuousOn (ζ := ζ) (η := η) (β := β) hγh hγr (by linarith) hd)
    ⟨hpc, hpd⟩
  have hfix (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (htφ : stockOwnPhi γh ζ γr η β t = 0) :
      stockOwnFixedPoint γh ζ γr η β t :=
    (stockOwnFixedPoint_iff_phi (ζ := ζ) (η := η) ht0 ht1).2 htφ
  refine ⟨x, y, z, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, ?_⟩
  refine ⟨hfix x (by linarith [hx.1]) (by linarith [hx.2]) hxφ,
    hfix y (by linarith [hy.1]) (by linarith [hy.2]) hyφ,
    hfix z (by linarith [hz.1]) (by linarith [hz.2]) hzφ⟩

end SafeAgents.StockChain.OwnFixedPoint.Intermediate
