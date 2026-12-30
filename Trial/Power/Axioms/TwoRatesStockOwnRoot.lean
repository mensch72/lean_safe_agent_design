import Trial.Power.Axioms.TwoRatesStockOwnLimit
import Trial.Power.Axioms.TwoRatesStockOwnOrder

/-!
# Reference roots and separation of own-reference fixed-point branches

This file studies the level set `stockOwnRef ... x = stockUseAfter γr` for
positive robot discounting.  The root is unique on the unit interval, and it
separates the fixed point `1/2` from all other fixed points.  Together with
the existing cluster-point theorem, this classifies limits of non-`1/2`
fixed-point sequences.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.RootAnalysis

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open Filter
open scoped Topology

variable {γh ζ γr η : ℝ}

/-- A strict reference inequality at two ordered points gives a root strictly
between them, by the intermediate value theorem. -/
theorem exists_stockOwnRef_eq_useAfter_of_lt_of_lt
    (hγh : 0 < γh) (hγr : 0 < γr)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ha_ref : stockOwnRef γh ζ γr η a < stockUseAfter γr)
    (hb_ref : stockUseAfter γr < stockOwnRef γh ζ γr η b) :
    ∃ x ∈ Set.Ioo a b, stockOwnRef γh ζ γr η x = stockUseAfter γr := by
  have hcont : ContinuousOn (stockOwnRef γh ζ γr η) (Set.Icc a b) :=
    (stockOwnRef_continuousOn (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      hγh.le hγr.le).mono (Set.Icc_subset_Icc ha hb)
  obtain ⟨x, hx, hxr⟩ :=
    intermediate_value_Ioo hab.le hcont ⟨ha_ref, hb_ref⟩
  exact ⟨x, hx, hxr⟩

/-- In the usual endpoint regime there is a reference root strictly between
`1/2` and `1`. -/
theorem exists_stockOwnRef_eq_useAfter_half_one
    (hγh : 0 < γh) (hγr : 0 < γr)
    (hhalf : stockOwnRef γh ζ γr η (1 / 2) < stockUseAfter γr)
    (hone : stockUseAfter γr < stockOwnRef γh ζ γr η 1) :
    ∃ x ∈ Set.Ioo (1 / 2) 1, stockOwnRef γh ζ γr η x = stockUseAfter γr := by
  exact exists_stockOwnRef_eq_useAfter_of_lt_of_lt hγh hγr
    (by norm_num) (by norm_num) (by norm_num) hhalf hone

/-- Strict monotonicity makes the reference root unique on the unit interval. -/
theorem stockOwnRef_eq_useAfter_unique_on_unit
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hxr : stockOwnRef γh ζ γr η x = stockUseAfter γr)
    (hyr : stockOwnRef γh ζ γr η y = stockUseAfter γr) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h := stockOwnRef_strictMonoOn_unit hγh hθ hγr hx hy hxy
    linarith
  · exact hxy
  · have h := stockOwnRef_strictMonoOn_unit hγh hθ hγr hy hx hxy
    linarith

/-- A root strictly above `1/2` is not itself a fixed point, for any real
strength: its clipped score gap is zero, so the map returns `1/2`. -/
theorem stockOwnFixedPoint_root_not_fixed_of_half_lt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x₀ : ℝ} (hx₀half : 1 / 2 < x₀)
    (hx₀r : stockOwnRef γh ζ γr η x₀ = stockUseAfter γr) (β : ℝ) :
    ¬ stockOwnFixedPoint γh ζ γr η β x₀ := by
  intro hfix
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
  have hΔ : stockOwnDelta γh ζ γr η x₀ = 0 :=
    stockOwnDelta_eq_zero_of_le hℓ hx₀r.le
  have h := hfix
  unfold stockOwnFixedPoint at h
  rw [stockOwnNext_eq_exp, hΔ, mul_zero, Real.exp_zero] at h
  norm_num at h
  linarith

/-- Every own-reference fixed point is either `1/2` or lies strictly above a
given reference root in the unit interval.  No sign condition on `β` is needed:
below the root the map is exactly `1/2`. -/
theorem stockOwnFixedPoint_eq_half_or_root_lt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {β x x₀ : ℝ} (hx₀mem : x₀ ∈ Set.Icc 0 1)
    (hx₀r : stockOwnRef γh ζ γr η x₀ = stockUseAfter γr)
    (hx : stockOwnFixedPoint γh ζ γr η β x) :
    x = 1 / 2 ∨ x₀ < x := by
  by_cases hxx₀ : x ≤ x₀
  · left
    have hb := stockOwnFixedPoint_bounds hx
    have hxmem : x ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
    have hr : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr := by
      have hm := stockOwnRef_monotoneOn_unit hγh hθ hγr.le hxmem hx₀mem hxx₀
      linarith [hx₀r]
    have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
    have hΔ : stockOwnDelta γh ζ γr η x = 0 :=
      stockOwnDelta_eq_zero_of_le hℓ hr
    have hnext : stockOwnNext γh ζ γr η β x = 1 / 2 := by
      rw [stockOwnNext_eq_exp, hΔ, mul_zero, Real.exp_zero]
      norm_num
    have hfix := hx
    unfold stockOwnFixedPoint at hfix
    exact hfix.trans hnext
  · exact Or.inr (lt_of_not_ge hxx₀)

/-- A cluster point other than `1` and `1/2` of fixed points with strengths
 tending to infinity must be the unique reference root. -/
theorem stockOwnFixedPoint_cluster_eq_root
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {βs xs : ℕ → ℝ} {x x₀ : ℝ}
    (hβ : Tendsto βs atTop atTop)
    (hfix : ∀ n, stockOwnFixedPoint γh ζ γr η (βs n) (xs n))
    (hx : Tendsto xs atTop (𝓝 x))
    (hx₀mem : x₀ ∈ Set.Icc 0 1)
    (hx₀r : stockOwnRef γh ζ γr η x₀ = stockUseAfter γr)
    (hxone : x ≠ 1) (hxhalf : x ≠ 1 / 2) : x = x₀ := by
  have hc := stockOwnFixedPoint_cluster hγh hθ hγr hβ hfix hx
  have hxmem : x ∈ Set.Icc 0 1 := ⟨by linarith [hc.1], hc.2.1⟩
  have hxr : stockOwnRef γh ζ γr η x = stockUseAfter γr :=
    hc.2.2.2 hxone hxhalf
  exact stockOwnRef_eq_useAfter_unique_on_unit hγh hθ hγr hxmem hx₀mem hxr hx₀r

/-- If every member of a convergent fixed-point sequence is different from
`1/2`, and the reference root is strictly above `1/2`, then its limit is either
that root or `1`. -/
theorem stockOwnFixedPoint_cluster_eq_root_or_one_of_ne_half
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {βs xs : ℕ → ℝ} {x x₀ : ℝ}
    (hβ : Tendsto βs atTop atTop)
    (hfix : ∀ n, stockOwnFixedPoint γh ζ γr η (βs n) (xs n))
    (hx : Tendsto xs atTop (𝓝 x))
    (hx₀mem : x₀ ∈ Set.Icc 0 1)
    (hx₀r : stockOwnRef γh ζ γr η x₀ = stockUseAfter γr)
    (hx₀half : 1 / 2 < x₀) (hxs : ∀ n, xs n ≠ 1 / 2) :
    x = x₀ ∨ x = 1 := by
  have hsep : ∀ n, x₀ < xs n := fun n =>
    (stockOwnFixedPoint_eq_half_or_root_lt hγh hθ hγr hx₀mem hx₀r (hfix n)).resolve_left
      (hxs n)
  have hx₀le : x₀ ≤ x :=
    ge_of_tendsto hx (Filter.Eventually.of_forall fun n => (hsep n).le)
  have hxhalf : x ≠ 1 / 2 := by
    intro hxhalf
    rw [hxhalf] at hx₀le
    linarith
  by_cases hxone : x = 1
  · exact Or.inr hxone
  · exact Or.inl (stockOwnFixedPoint_cluster_eq_root hγh hθ hγr hβ hfix hx
      hx₀mem hx₀r hxone hxhalf)

/-- An explicit rational-loss parameter set satisfying the root endpoint
inequalities, so the root-existence theorem is non-vacuous. -/
theorem explicit_reference_root_example :
    ∃ x ∈ Set.Ioo (1 / 2) 1,
      stockOwnRef 1 1 (3 / 2) 1 x = stockUseAfter (3 / 2) := by
  have hloss (x : ℝ) : stockOwnLoss 1 1 (3 / 2) 1 x = 17 / 4 - (15 / 8) * x := by
    norm_num [stockOwnLoss, stockHoldLoss, stockUseLoss, stockHoldTailLoss,
      stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
    ring
  have huse : stockUseTailLoss (3 / 2) = 5 / 2 := by
    norm_num [stockUseTailLoss]
  apply exists_stockOwnRef_eq_useAfter_half_one (by norm_num) (by norm_num)
  · have hL : 0 < stockOwnLoss 1 1 (3 / 2) 1 (1 / 2) :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) (by constructor <;> norm_num)
    have hU : 0 < stockUseTailLoss (3 / 2) := stockUseTailLoss_pos (by norm_num)
    unfold stockOwnRef stockUseAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hU hL]
    rw [hloss, huse]
    norm_num
  · have hL : 0 < stockOwnLoss 1 1 (3 / 2) 1 1 :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) (by constructor <;> norm_num)
    have hU : 0 < stockUseTailLoss (3 / 2) := stockUseTailLoss_pos (by norm_num)
    unfold stockOwnRef stockUseAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    rw [hloss, huse]
    norm_num

end SafeAgents.StockChain.OwnFixedPoint.RootAnalysis
