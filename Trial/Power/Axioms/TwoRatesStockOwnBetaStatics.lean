import Trial.Power.Axioms.TwoRatesStockOwnOrder
import Trial.Power.Axioms.TwoRatesStockOwnSoftComparison
import Trial.Power.Axioms.TwoRatesStockOwnLimit
import Trial.Power.Axioms.TwoRatesStockOwnSmallBeta

/-!
# Comparative statics in the strength `β` and endpoint structure

This file continues the own-reference fixed-point analysis of the five-state stock
chain (`Trial/Power/Axioms/TwoRatesStockOwn*.lean`) for the general regime `γr > 0`.

We prove:

* `β ↦ stockOwnIterHalf`, `β ↦ stockOwnIterOne`, `β ↦ stockOwnLeast` and
  `β ↦ stockOwnGreatest` are nondecreasing on `[0, ∞)`;
* sharp strictness/constancy dichotomy: if `r(1/2) ≤ ℓu` then the least fixed point
  is `1/2` for every `β ≥ 0` (and `β = 0` has the unique fixed point `1/2`); if
  `r(1/2) > ℓu` then every fixed point is strictly above `1/2` for `β > 0` and both
  extreme fixed points are strictly increasing in `β` and tend to `1` as `β → ∞`;
* in the boundary case `r(1/2) = ℓu` the greatest fixed point still tends to `1`
  (more generally whenever `r(1) > ℓu`), so for large `β` there are at least two
  distinct fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BetaStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open Filter
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-! ## Monotonicity of the iteration in the strength -/

/-- The iterate from `1/2` is nondecreasing in the strength `β ≥ 0`. -/
theorem stockOwnIterHalf_monotone_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    stockOwnIterHalf γh ζ γr η a n ≤ stockOwnIterHalf γh ζ γr η b n := by
  have hb : 0 ≤ b := le_trans ha hab
  induction n with
  | zero => rw [stockOwnIterHalf_zero, stockOwnIterHalf_zero]
  | succ n ih =>
      rw [stockOwnIterHalf_succ, stockOwnIterHalf_succ]
      calc stockOwnNext γh ζ γr η a (stockOwnIterHalf γh ζ γr η a n)
          ≤ stockOwnNext γh ζ γr η b (stockOwnIterHalf γh ζ γr η a n) :=
            stockOwnNext_monotone_beta_stock hγh hθ hγr
              (stockOwnIterHalf γh ζ γr η a n) hab
        _ ≤ stockOwnNext γh ζ γr η b (stockOwnIterHalf γh ζ γr η b n) := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hb
            · exact ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr ha n).1],
                (stockOwnIterHalf_mem hγh hθ hγr ha n).2.le⟩
            · exact ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hb n).1],
                (stockOwnIterHalf_mem hγh hθ hγr hb n).2.le⟩
            · exact ih

/-- The iterate from `1` is nondecreasing in the strength `β ≥ 0`. -/
theorem stockOwnIterOne_monotone_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    stockOwnIterOne γh ζ γr η a n ≤ stockOwnIterOne γh ζ γr η b n := by
  have hb : 0 ≤ b := le_trans ha hab
  induction n with
  | zero => rw [stockOwnIterOne_zero, stockOwnIterOne_zero]
  | succ n ih =>
      rw [stockOwnIterOne_succ, stockOwnIterOne_succ]
      calc stockOwnNext γh ζ γr η a (stockOwnIterOne γh ζ γr η a n)
          ≤ stockOwnNext γh ζ γr η b (stockOwnIterOne γh ζ γr η a n) :=
            stockOwnNext_monotone_beta_stock hγh hθ hγr
              (stockOwnIterOne γh ζ γr η a n) hab
        _ ≤ stockOwnNext γh ζ γr η b (stockOwnIterOne γh ζ γr η b n) := by
            apply stockOwnNext_monotoneOn_unit hγh hθ hγr hb
            · exact ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr ha n).1],
                (stockOwnIterOne_mem hγh hθ hγr ha n).2⟩
            · exact ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hb n).1],
                (stockOwnIterOne_mem hγh hθ hγr hb n).2⟩
            · exact ih

/-- The least own-reference fixed point is nondecreasing in the strength `β ≥ 0`. -/
theorem stockOwnLeast_monotone_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    stockOwnLeast γh ζ γr η a ≤ stockOwnLeast γh ζ γr η b := by
  have hb : 0 ≤ b := le_trans ha hab
  unfold stockOwnLeast
  refine ciSup_le fun n => ?_
  exact le_trans (stockOwnIterHalf_monotone_beta hγh hθ hγr ha hab n)
    (le_ciSup (stockOwnIterHalf_bddAbove hγh hθ hγr hb) n)

/-- The greatest own-reference fixed point is nondecreasing in the strength `β ≥ 0`. -/
theorem stockOwnGreatest_monotone_beta (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    stockOwnGreatest γh ζ γr η a ≤ stockOwnGreatest γh ζ γr η b := by
  have hb : 0 ≤ b := le_trans ha hab
  unfold stockOwnGreatest
  refine le_ciInf fun n => ?_
  exact le_trans (ciInf_le (stockOwnIterOne_bddBelow hγh hθ hγr ha) n)
    (stockOwnIterOne_monotone_beta hγh hθ hγr ha hab n)

/-! ## Endpoint facts: zero strength and the `1/2` regime -/

/-- At zero strength the own-reference map is constantly `1/2`. -/
theorem stockOwnNext_zero_beta (γh ζ γr η x : ℝ) :
    stockOwnNext γh ζ γr η 0 x = 1 / 2 := by
  unfold stockOwnNext stockPowerScore
  norm_num

/-- At zero strength the unique own-reference fixed point is `1/2`. -/
theorem stockOwnFixedPoint_zero_beta_iff (γh ζ γr η x : ℝ) :
    stockOwnFixedPoint γh ζ γr η 0 x ↔ x = 1 / 2 := by
  unfold stockOwnFixedPoint
  rw [stockOwnNext_zero_beta]

/-- **When the own reference at `1/2` is at most the use power, `1/2` is the least
own-reference fixed point for every nonnegative strength.** -/
theorem stockOwnLeast_eq_half_of_ref_half_le (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr)
    {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  have hhalf : stockOwnFixedPoint γh ζ γr η β (1 / 2) :=
    stockOwnFixedPoint_half hℓ href
  apply le_antisymm
  · exact stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hhalf
  · exact (stockOwnLeast_mem hγh hθ hγr hβ).1

/-- For positive strength, the least fixed point equals `1/2` exactly when the own
reference at `1/2` is at most the use power. -/
theorem stockOwnLeast_eq_half_iff (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 < β) :
    stockOwnLeast γh ζ γr η β = 1 / 2 ↔
      stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr := by
  constructor
  · intro h
    have hfix : stockOwnFixedPoint γh ζ γr η β (1 / 2) := by
      rw [← h]
      exact stockOwnLeast_fixedPoint hγh hθ hγr hβ.le
    exact (SoftComparison.stockOwnFixedPoint_half_iff
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr) hβ).mp hfix
  · intro h
    exact stockOwnLeast_eq_half_of_ref_half_le hγh hθ hγr h hβ.le

/-- If the own reference at `1/2` strictly exceeds the use power, then for every
positive strength every own-reference fixed point is strictly above `1/2`. -/
theorem stockOwnFixedPoint_gt_half_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β x : ℝ} (hβ : 0 < β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    1 / 2 < x := by
  have hcpos : 0 < min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
      (stockHoldAfter γh ζ γr η - stockUseAfter γr) :=
    lt_min (by linarith) (by linarith [stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le])
  have hlog := stockOwnFixedPoint_ge_logistic hγh hθ hγr href hβ.le hx
  have hlt : NoDiscount.stockLogistic 0 <
      NoDiscount.stockLogistic (β * min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
        (stockHoldAfter γh ζ γr η - stockUseAfter γr)) :=
    NoDiscount.stockLogistic_strictMono (mul_pos hβ hcpos)
  have hzero : NoDiscount.stockLogistic 0 = 1 / 2 := by
    norm_num [NoDiscount.stockLogistic]
  rw [hzero] at hlt
  exact lt_of_lt_of_le hlt hlog

/-! ## Strict monotonicity in `β` when `r(1/2) > ℓ_use` -/

/-- If one point `x` is a fixed point at two distinct strengths then its own reference
cannot exceed the use power. -/
theorem stockRefGap_eq_zero_of_fixedPoint_cross
    {a b x : ℝ} (hab : a ≠ b)
    (ha : stockOwnFixedPoint γh ζ γr η a x)
    (hb : stockOwnFixedPoint γh ζ γr η b x) :
    SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr) = 0 := by
  have ha' : x = NoDiscount.stockLogistic
      (a * SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
    have h := ha
    unfold stockOwnFixedPoint at h
    rwa [SoftComparison.stockOwnNext_eq_stockLogistic_gap] at h
  have hb' : x = NoDiscount.stockLogistic
      (b * SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) := by
    have h := hb
    unfold stockOwnFixedPoint at h
    rwa [SoftComparison.stockOwnNext_eq_stockLogistic_gap] at h
  have harg : a * SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) =
      b * SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
    apply NoDiscount.stockLogistic_strictMono.injective
    rw [← ha', ← hb']
  have hsub : (a - b) * SoftComparison.stockRefGap (stockOwnRef γh ζ γr η x)
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h | h
  · exact absurd (sub_eq_zero.mp h) hab
  · exact h

/-- **Strict comparative statics of the least fixed point**: if `r(1/2) > ℓ_use`,
then `β ↦ stockOwnLeast` is strictly increasing on `[0, ∞)`. -/
theorem stockOwnLeast_strictMonoOn_beta_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    StrictMonoOn (fun β : ℝ => stockOwnLeast γh ζ γr η β) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hle := stockOwnLeast_monotone_beta hγh hθ hγr.le ha0 hab.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  change stockOwnLeast γh ζ γr η a = stockOwnLeast γh ζ γr η b at heq
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hfixa : stockOwnFixedPoint γh ζ γr η a (stockOwnLeast γh ζ γr η a) :=
    stockOwnLeast_fixedPoint hγh hθ hγr.le ha0
  have hfixb : stockOwnFixedPoint γh ζ γr η b (stockOwnLeast γh ζ γr η b) :=
    stockOwnLeast_fixedPoint hγh hθ hγr.le hb0
  rw [heq] at hfixa
  have hgap0 := stockRefGap_eq_zero_of_fixedPoint_cross (ne_of_lt hab) hfixa hfixb
  have hrx : stockOwnRef γh ζ γr η (stockOwnLeast γh ζ γr η b) ≤ stockUseAfter γr :=
    (SoftComparison.stockRefGap_eq_zero_iff hℓ).mp hgap0
  have hmem := stockOwnLeast_mem hγh hθ hγr.le hb0
  rcases eq_or_lt_of_le hmem.1 with heqhalf | hgt
  · rw [← heqhalf] at hrx
    linarith
  · have hmono := SoftComparison.stockOwnRef_strictMonoOn hγh hθ hγr
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show stockOwnLeast γh ζ γr η b ∈ Set.Icc (0 : ℝ) 1 by
        constructor <;> linarith [hmem.1, hmem.2])
      hgt
    linarith

/-- **Strict comparative statics of the greatest fixed point**: if `r(1/2) > ℓ_use`,
then `β ↦ stockOwnGreatest` is strictly increasing on `[0, ∞)`. -/
theorem stockOwnGreatest_strictMonoOn_beta_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    StrictMonoOn (fun β : ℝ => stockOwnGreatest γh ζ γr η β) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hle := stockOwnGreatest_monotone_beta hγh hθ hγr.le ha0 hab.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  change stockOwnGreatest γh ζ γr η a = stockOwnGreatest γh ζ γr η b at heq
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hfixa : stockOwnFixedPoint γh ζ γr η a (stockOwnGreatest γh ζ γr η a) :=
    stockOwnGreatest_fixedPoint hγh hθ hγr.le ha0
  have hfixb : stockOwnFixedPoint γh ζ γr η b (stockOwnGreatest γh ζ γr η b) :=
    stockOwnGreatest_fixedPoint hγh hθ hγr.le hb0
  rw [heq] at hfixa
  have hgap0 := stockRefGap_eq_zero_of_fixedPoint_cross (ne_of_lt hab) hfixa hfixb
  have hrx : stockOwnRef γh ζ γr η (stockOwnGreatest γh ζ γr η b) ≤ stockUseAfter γr :=
    (SoftComparison.stockRefGap_eq_zero_iff hℓ).mp hgap0
  have hmem := stockOwnGreatest_mem hγh hθ hγr.le hb0
  rcases eq_or_lt_of_le hmem.1 with heqhalf | hgt
  · rw [← heqhalf] at hrx
    linarith
  · have hmono := SoftComparison.stockOwnRef_strictMonoOn hγh hθ hγr
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show stockOwnGreatest γh ζ γr η b ∈ Set.Icc (0 : ℝ) 1 by
        constructor <;> linarith [hmem.1, hmem.2])
      hgt
    linarith

/-! ## The extreme fixed points tend to `1` as `β → ∞` -/

/-- **When `r(1/2) > ℓ_use`, the least fixed point tends to `1` as `β → ∞`.** -/
theorem tendsto_stockOwnLeast_atTop_one_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    Tendsto (fun β : ℝ => stockOwnLeast γh ζ γr η β) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ :=
    stockOwnFixedPoint_tendsto_one_of_ref_half_gt hγh hθ hγr href ε hε
  refine ⟨max B 0, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := le_trans (le_max_right B 0) hβ
  have hBβ : B ≤ β := le_trans (le_max_left B 0) hβ
  have hfix := stockOwnLeast_fixedPoint hγh hθ hγr.le hβ0
  have hgt := hB β hBβ (stockOwnLeast γh ζ γr η β) hfix
  have hle := (stockOwnLeast_mem hγh hθ hγr.le hβ0).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **When `r(1/2) > ℓ_use`, the greatest fixed point tends to `1` as `β → ∞`.** -/
theorem tendsto_stockOwnGreatest_atTop_one_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    Tendsto (fun β : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ :=
    stockOwnFixedPoint_tendsto_one_of_ref_half_gt hγh hθ hγr href ε hε
  refine ⟨max B 0, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := le_trans (le_max_right B 0) hβ
  have hBβ : B ≤ β := le_trans (le_max_left B 0) hβ
  have hfix := stockOwnGreatest_fixedPoint hγh hθ hγr.le hβ0
  have hgt := hB β hBβ (stockOwnGreatest γh ζ γr η β) hfix
  have hle := (stockOwnGreatest_mem hγh hθ hγr.le hβ0).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Sub-fixed points bound the greatest fixed point from below -/

/-- A point of `[1/2, 1]` that is weakly raised by the own-reference map is at most
the greatest own-reference fixed point. -/
theorem le_stockOwnGreatest_of_le_next (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β y : ℝ} (hβ : 0 ≤ β) (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 1)
    (hy : y ≤ stockOwnNext γh ζ γr η β y) :
    y ≤ stockOwnGreatest γh ζ γr η β := by
  have hmem : ∀ n, y ≤ stockOwnIterOne γh ζ γr η β n := by
    intro n
    induction n with
    | zero => simpa using hy2
    | succ n ih =>
        rw [stockOwnIterOne_succ]
        refine le_trans hy ?_
        exact stockOwnNext_monotoneOn_unit hγh hθ hγr hβ ⟨by linarith, hy2⟩
          ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ n).1],
            (stockOwnIterOne_mem hγh hθ hγr hβ n).2⟩ ih
  unfold stockOwnGreatest
  exact le_ciInf hmem

/-- If a point `y ∈ [1/2, 1)` has own reference strictly above the use power, then
for all sufficiently large strengths it lies below the greatest fixed point. -/
theorem eventually_le_stockOwnGreatest_of_ref_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y < 1)
    (hyref : stockUseAfter γr < stockOwnRef γh ζ γr η y) :
    ∀ᶠ β : ℝ in atTop, y ≤ stockOwnGreatest γh ζ γr η β := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
  have hℓ' : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hgappos : 0 < SoftComparison.stockRefGap (stockOwnRef γh ζ γr η y)
      (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
    have hne : SoftComparison.stockRefGap (stockOwnRef γh ζ γr η y)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) ≠ 0 := fun h0 => by
      have hle := (SoftComparison.stockRefGap_eq_zero_iff hℓ').mp h0
      linarith
    have hnonneg : 0 ≤ SoftComparison.stockRefGap (stockOwnRef γh ζ γr η y)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr) :=
      SoftComparison.stockRefGap_nonneg (r := stockOwnRef γh ζ γr η y) hℓ
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have htend : Tendsto (fun β : ℝ => stockOwnNext γh ζ γr η β y) atTop (𝓝 1) := by
    have h := NoDiscount.stockLogistic_mul_tendsto_one hgappos
    simpa only [SoftComparison.stockOwnNext_eq_stockLogistic_gap] using h
  have hev : ∀ᶠ β : ℝ in atTop, y < stockOwnNext γh ζ γr η β y :=
    htend.eventually (Ioi_mem_nhds hy2)
  filter_upwards [hev, Filter.eventually_ge_atTop (0 : ℝ)] with β hgt hβ0
  exact le_stockOwnGreatest_of_le_next hγh hθ hγr.le hβ0 hy1 hy2.le hgt.le

/-- **Whenever `r(1) > ℓ_use`, the greatest fixed point tends to `1` as `β → ∞`**,
covering in particular the boundary case `r(1/2) = ℓ_use`. -/
theorem stockOwnGreatest_tendsto_one_of_ref_one_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η 1) :
    Tendsto (fun β : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 1) := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hcont : ContinuousWithinAt (fun y => stockOwnRef γh ζ γr η y) (Set.Icc 0 1) 1 :=
    (stockOwnRef_continuousOn (ζ := ζ) (η := η) hγh.le hγr.le).continuousWithinAt
      (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (stockOwnRef γh ζ γr η 1 - stockUseAfter γr) (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hεhalf : ε ≤ 1 / 2
  · set m : ℝ := min (min ε δ) (1 / 2) with hm_def
    have hmpos : 0 < m := lt_min (lt_min hε hδpos) (by norm_num)
    set y : ℝ := 1 - m / 2 with hy_def
    have hy_lt_one : y < 1 := by rw [hy_def]; linarith
    have hy_ge_half : 1 / 2 ≤ y := by
      have hm : m ≤ 1 / 2 := min_le_right _ _
      rw [hy_def]; linarith
    have hyref : stockUseAfter γr < stockOwnRef γh ζ γr η y := by
      have hdist : dist y 1 < δ := by
        rw [Real.dist_eq]
        have hsub : y - 1 = -(m / 2) := by rw [hy_def]; ring
        rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
        have hmδ : m ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hy_lt_one.le⟩
      have hclose := hδ hyI hdist
      rw [Real.dist_eq] at hclose
      have := (abs_lt.mp hclose).1
      linarith
    have hev := eventually_le_stockOwnGreatest_of_ref_gt hγh hθ hγr hy_ge_half hy_lt_one hyref
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max B 0, fun β hβ => ?_⟩
    have hβ0 : 0 ≤ β := le_trans (le_max_right B 0) hβ
    have hBβ : B ≤ β := le_trans (le_max_left B 0) hβ
    have hy_le : y ≤ stockOwnGreatest γh ζ γr η β := hB β hBβ
    have hGle : stockOwnGreatest γh ζ γr η β ≤ 1 :=
      (stockOwnGreatest_mem hγh hθ hγr.le hβ0).2
    have hmy : m ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine ⟨0, fun β hβ => ?_⟩
    have hmem := stockOwnGreatest_mem hγh hθ hγr.le hβ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Boundary case `r(1/2) = ℓ_use`**: the greatest fixed point still tends to `1`
as `β → ∞` (the least fixed point is constantly `1/2`). -/
theorem stockOwnGreatest_tendsto_one_of_ref_half_eq
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockOwnRef γh ζ γr η (1 / 2) = stockUseAfter γr) :
    Tendsto (fun β : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 1) := by
  have hmono := SoftComparison.stockOwnRef_strictMonoOn hγh hθ hγr
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [href] at hmono
  exact stockOwnGreatest_tendsto_one_of_ref_one_gt hγh hθ hγr hmono

/-! ## At least two fixed points for large strength in the boundary regime -/

/-- If `r(1/2) ≤ ℓ_use` and `r(1) > ℓ_use`, then for all sufficiently large strengths
there are at least two distinct own-reference fixed points: `1/2` and the greatest
fixed point, which is above `3/4`. -/
theorem exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hhalf : stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr)
    (hone : stockUseAfter γr < stockOwnRef γh ζ γr η 1) :
    ∃ B : ℝ, ∀ β ≥ B, ∃ x y : ℝ, x ≠ y ∧
      stockOwnFixedPoint γh ζ γr η β x ∧ stockOwnFixedPoint γh ζ γr η β y := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
  obtain ⟨B0, hB0⟩ := Metric.tendsto_atTop.mp
    (stockOwnGreatest_tendsto_one_of_ref_one_gt hγh hθ hγr hone) (1 / 4) (by norm_num)
  refine ⟨max B0 0, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := le_trans (le_max_right B0 0) hβ
  have hBβ : B0 ≤ β := le_trans (le_max_left B0 0) hβ
  have hGgt : 3 / 4 < stockOwnGreatest γh ζ γr η β := by
    have hd := hB0 β hBβ
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  refine ⟨1 / 2, stockOwnGreatest γh ζ γr η β, ?_, ?_, ?_⟩
  · linarith
  · exact stockOwnFixedPoint_half hℓ hhalf
  · exact stockOwnGreatest_fixedPoint hγh hθ hγr.le hβ0

/-- In the boundary case `r(1/2) = ℓ_use`, for all sufficiently large strengths there
are at least two distinct own-reference fixed points. -/
theorem exists_two_stockOwnFixedPoint_of_ref_half_eq
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockOwnRef γh ζ γr η (1 / 2) = stockUseAfter γr) :
    ∃ B : ℝ, ∀ β ≥ B, ∃ x y : ℝ, x ≠ y ∧
      stockOwnFixedPoint γh ζ γr η β x ∧ stockOwnFixedPoint γh ζ γr η β y := by
  have hmono := SoftComparison.stockOwnRef_strictMonoOn hγh hθ hγr
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [href] at hmono
  exact exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt hγh hθ hγr href.le hmono

/-! ## Value and right-continuity at zero strength -/

/-- The least fixed point at zero strength is `1/2`. -/
theorem stockOwnLeast_zero (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    stockOwnLeast γh ζ γr η 0 = 1 / 2 :=
  (stockOwnFixedPoint_zero_beta_iff γh ζ γr η _).mp
    (stockOwnLeast_fixedPoint hγh hθ hγr le_rfl)

/-- The greatest fixed point at zero strength is `1/2`. -/
theorem stockOwnGreatest_zero (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    stockOwnGreatest γh ζ γr η 0 = 1 / 2 :=
  (stockOwnFixedPoint_zero_beta_iff γh ζ γr η _).mp
    (stockOwnGreatest_fixedPoint hγh hθ hγr le_rfl)

/-- Every selection of own-reference fixed points defined for `β ≥ 0` is
right-continuous at `β = 0`: the logistic bracket squeezes every fixed point to
`1/2` as `β ↓ 0`. -/
theorem continuousWithinAt_zero_of_fixedPoint_selection
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {f : ℝ → ℝ} (hf : ∀ β : ℝ, 0 ≤ β → stockOwnFixedPoint γh ζ γr η β (f β))
    (hf0 : f 0 = 1 / 2) :
    ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  have hcpos : 0 < stockHoldAfter γh ζ γr η - stockUseAfter γr :=
    sub_pos.mpr (stockHoldAfter_gt_stockUseAfter hγh hθ hγr)
  have hcont : Continuous (fun β : ℝ =>
      NoDiscount.stockLogistic (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) := by
    have hmul : Continuous (fun β : ℝ =>
        β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) :=
      continuous_id.mul continuous_const
    have hexp : Continuous (fun β : ℝ =>
        Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))) :=
      Real.continuous_exp.comp hmul.neg
    have hden : Continuous (fun β : ℝ =>
        1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)))) :=
      continuous_const.add hexp
    have hdiv : Continuous (fun β : ℝ =>
        (1 : ℝ) / (1 + Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))))) :=
      continuous_const.div hden (fun β =>
        ne_of_gt (add_pos zero_lt_one
          (Real.exp_pos (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))))))
    simpa only [NoDiscount.stockLogistic] using hdiv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  refine ⟨δ, hδpos, fun β hβ hdist => ?_⟩
  have hβ0 : 0 ≤ β := hβ
  have hfix := hf β hβ0
  have hge : 1 / 2 ≤ f β := stockOwnFixedPoint_ge_half hγh hθ hγr hβ0 hfix
  have hle : f β ≤ NoDiscount.stockLogistic
      (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) := by
    have h := stockOwnFixedPoint_le hℓ hβ0 hfix
    simpa only [NoDiscount.stockLogistic] using h
  have hzero0 : NoDiscount.stockLogistic ((0 : ℝ) *
      (stockHoldAfter γh ζ γr η - stockUseAfter γr)) = 1 / 2 := by
    rw [zero_mul]
    norm_num [NoDiscount.stockLogistic]
  have hzero : NoDiscount.stockLogistic 0 = 1 / 2 := by
    norm_num [NoDiscount.stockLogistic]
  have hlog_ge : 1 / 2 ≤ NoDiscount.stockLogistic
      (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) := by
    have harg : (0 : ℝ) ≤ β * (stockHoldAfter γh ζ γr η - stockUseAfter γr) :=
      mul_nonneg hβ0 hcpos.le
    have hm := NoDiscount.stockLogistic_mono harg
    rwa [hzero] at hm
  have hclose := hδ hdist
  rw [hzero0, Real.dist_eq] at hclose
  rw [hf0, Real.dist_eq]
  have h1 : 0 ≤ f β - 1 / 2 := by linarith
  have h3 : 0 ≤ NoDiscount.stockLogistic
      (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) - 1 / 2 := by linarith
  have habs : |f β - 1 / 2| ≤
      |NoDiscount.stockLogistic (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) - 1 / 2| := by
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    linarith
  exact lt_of_le_of_lt habs hclose

/-- The least fixed point is right-continuous at `β = 0`. -/
theorem continuousWithinAt_stockOwnLeast_zero
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    ContinuousWithinAt (fun β : ℝ => stockOwnLeast γh ζ γr η β) (Set.Ici (0 : ℝ)) 0 :=
  continuousWithinAt_zero_of_fixedPoint_selection hγh hθ hγr
    (fun _ hβ => stockOwnLeast_fixedPoint hγh hθ hγr hβ)
    (stockOwnLeast_zero hγh hθ hγr)

/-- The greatest fixed point is right-continuous at `β = 0`. -/
theorem continuousWithinAt_stockOwnGreatest_zero
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    ContinuousWithinAt (fun β : ℝ => stockOwnGreatest γh ζ γr η β) (Set.Ici (0 : ℝ)) 0 :=
  continuousWithinAt_zero_of_fixedPoint_selection hγh hθ hγr
    (fun _ hβ => stockOwnGreatest_fixedPoint hγh hθ hγr hβ)
    (stockOwnGreatest_zero hγh hθ hγr)

end SafeAgents.StockChain.OwnFixedPoint.BetaStatics
