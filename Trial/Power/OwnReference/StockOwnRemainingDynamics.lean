import Trial.Power.OwnReference.StockOwnGlobalDynamics
import Trial.Power.OwnReference.StockOwnGammaR
import Trial.Power.OwnReference.StockOwnBetaStatics

/-!
# Basins outside the three-fixed-point regime

The order API already gives monotone convergence from every physical initial
point.  This file closes the exterior basin lemmas at the endpoints `1/2` and
`1`, identifies the limit in the unique-fixed-point regime from every real
start, and gives the zero-strength and zero-discount boundary corollaries.  For
exactly two fixed points it proves the gap-sign dichotomy, monotone gap
orbits, and exact basin equivalences in both possible sign regimes.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.RemainingDynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.DisplacementInterlacing
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy
open scoped Topology

/-- Every orbit started in the closed interval below the least fixed point is
nondecreasing. -/
theorem stockOwnIterFrom_monotone_of_mem_Icc_least
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) (stockOwnLeast γh ζ γr η β)) :
    Monotone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply stockOwnIterFrom_monotone hγh hθ hγr hβ hx₀.1
    (hx₀.2.trans (stockOwnLeast_mem hγh hθ hγr hβ).2)
  have h := zero_le_stockOwnNext_sub_self_of_le_least hγh hθ hγr hβ hx₀
  linarith

/-- Every orbit started in the closed interval above the greatest fixed point
is nonincreasing. -/
theorem stockOwnIterFrom_antitone_of_mem_Icc_greatest
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (stockOwnGreatest γh ζ γr η β) 1) :
    Antitone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply stockOwnIterFrom_antitone hγh hθ hγr hβ
    ((stockOwnGreatest_mem hγh hθ hγr hβ).1.trans hx₀.1) hx₀.2
  have h := stockOwnNext_sub_self_nonpos_of_ge_greatest hγh hθ hγr hβ hx₀
  linarith

/-- The closed exterior interval below the least fixed point is contained in
its basin, including the endpoint starts `1/2` and the least fixed point. -/
theorem stockOwnIterFrom_tendsto_least_of_mem_Icc
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) (stockOwnLeast γh ζ γr η β)) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnLeast γh ζ γr η β)) := by
  rcases eq_or_lt_of_le hx₀.2 with heq | hlt
  · rw [heq]
    exact tendsto_stockOwnIterFrom_fixedPoint
      (stockOwnLeast_fixedPoint hγh hθ hγr hβ)
  · rcases eq_or_lt_of_le hx₀.1 with hhalf | hhalf
    · rw [← hhalf, stockOwnIterFrom_half_eq]
      exact stockOwnIterHalf_tendsto hγh hθ hγr hβ
    · exact stockOwnIterFrom_tendsto_least_of_lt hγh hθ hγr hβ ⟨hhalf, hlt⟩

/-- The closed exterior interval above the greatest fixed point is contained in
its basin, including the greatest fixed point and the endpoint start `1`. -/
theorem stockOwnIterFrom_tendsto_greatest_of_mem_Icc
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (stockOwnGreatest γh ζ γr η β) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnGreatest γh ζ γr η β)) := by
  rcases eq_or_lt_of_le hx₀.1 with heq | hgt
  · rw [← heq]
    exact tendsto_stockOwnIterFrom_fixedPoint
      (stockOwnGreatest_fixedPoint hγh hθ hγr hβ)
  · rcases eq_or_lt_of_le hx₀.2 with hone | hone
    · rw [hone, stockOwnIterFrom_one_eq]
      exact stockOwnIterOne_tendsto hγh hθ hγr hβ
    · exact stockOwnIterFrom_tendsto_greatest_of_gt hγh hθ hγr hβ ⟨hgt, hone⟩

/-- With a unique fixed point, every physical initial point has an orbit
converging to that point. -/
theorem stockOwnIterFrom_tendsto_of_unique
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnLeast γh ζ γr η β)) := by
  have hLG := (stockOwnFixedPoint_unique_iff hγh hθ hγr hβ).1 hunique
  rcases le_total x₀ (stockOwnLeast γh ζ γr η β) with hle | hle
  · exact stockOwnIterFrom_tendsto_least_of_mem_Icc hγh hθ hγr hβ ⟨hx₀.1, hle⟩
  · have hge : stockOwnGreatest γh ζ γr η β ≤ x₀ := by
      rw [← hLG]
      exact hle
    have ht := stockOwnIterFrom_tendsto_greatest_of_mem_Icc
      hγh hθ hγr hβ ⟨hge, hx₀.2⟩
    rwa [← hLG] at ht

/-- Iteration from the image of `x₀` is the one-step tail of iteration from
`x₀`. -/
theorem stockOwnIterFrom_from_next (γh ζ γr η β x₀ : ℝ) :
    stockOwnIterFrom γh ζ γr η β (stockOwnNext γh ζ γr η β x₀) =
      fun n => stockOwnIterFrom γh ζ γr η β x₀ (n + 1) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [stockOwnIterFrom_succ, ih]

/-- Convergence of an iteration is equivalent to convergence of its one-step
tail. -/
theorem tendsto_stockOwnIterFrom_iff_succ (γh ζ γr η β x₀ L : ℝ) :
    Tendsto (fun n => stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) atTop (𝓝 L) ↔
      Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) := by
  exact Filter.tendsto_add_atTop_iff_nat 1

/-- With a unique fixed point, every real initial point whatsoever has an orbit
converging to that point: after one step the orbit lies in `[1/2,1]`. -/
theorem stockOwnIterFrom_tendsto_of_unique_of_arbitrary
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop
      (𝓝 (stockOwnLeast γh ζ γr η β)) := by
  apply (tendsto_stockOwnIterFrom_iff_succ γh ζ γr η β x₀
    (stockOwnLeast γh ζ γr η β)).1
  rw [← stockOwnIterFrom_from_next]
  apply stockOwnIterFrom_tendsto_of_unique hγh hθ hγr hβ _ hunique
  exact ⟨stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _,
    (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) _).le⟩

/-- In the unique-fixed-point regime, the only possible orbit limit from any
real start is the least (hence unique) fixed point. -/
theorem stockOwnIterFrom_tendsto_iff_of_unique_of_arbitrary
    {γh ζ γr η β x₀ L : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
      L = stockOwnLeast γh ζ γr η β := by
  constructor
  · intro ht
    exact tendsto_nhds_unique ht
      (stockOwnIterFrom_tendsto_of_unique_of_arbitrary hγh hθ hγr hβ hunique)
  · intro hL
    rw [hL]
    exact stockOwnIterFrom_tendsto_of_unique_of_arbitrary hγh hθ hγr hβ hunique

/-- **Zero-strength boundary:** from every real initial point, the orbit
converges to the unique fixed point `1/2`. -/
theorem stockOwnIterFrom_zero_beta_tendsto_half_of_arbitrary
    {γh ζ γr η x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Tendsto (stockOwnIterFrom γh ζ γr η 0 x₀) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η 0 x →
      stockOwnFixedPoint γh ζ γr η 0 y → x = y := by
    intro x y hx hy
    exact ((stockOwnFixedPoint_zero_beta_iff γh ζ γr η x).1 hx).trans
      ((stockOwnFixedPoint_zero_beta_iff γh ζ γr η y).1 hy).symm
  have ht := stockOwnIterFrom_tendsto_of_unique_of_arbitrary
    (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := 0) (x₀ := x₀)
    hγh hθ hγr le_rfl hunique
  have hhalf : stockOwnFixedPoint γh ζ γr η 0 (1 / 2 : ℝ) :=
    (stockOwnFixedPoint_zero_beta_iff γh ζ γr η (1 / 2 : ℝ)).2 rfl
  have hleast : stockOwnLeast γh ζ γr η 0 = 1 / 2 :=
    le_antisymm (stockOwnLeast_le_of_fixedPoint hγh hθ hγr le_rfl hhalf)
      (stockOwnLeast_mem hγh hθ hγr le_rfl).1
  rwa [hleast] at ht

/-- **Zero-discount boundary:** from every real initial point, the orbit
converges to the explicit logistic fixed point. -/
theorem stockOwnIterFrom_zero_discount_tendsto_logistic_of_arbitrary
    {γh ζ η β x₀ : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β) :
    Tendsto (stockOwnIterFrom γh ζ 0 η β x₀) atTop
      (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  have hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ 0 η β x →
      stockOwnFixedPoint γh ζ 0 η β y → x = y := by
    intro x y hx hy
    exact stockOwnFixedPoint_zero_discount_unique hγh hθ hx hy
  have ht := stockOwnIterFrom_tendsto_of_unique_of_arbitrary
    (γh := γh) (ζ := ζ) (γr := 0) (η := η) (β := β) (x₀ := x₀)
    hγh hθ le_rfl hβ hunique
  rwa [stockOwnLeast_zero_discount hγh hθ hβ] at ht

/-- If the fixed-point set is exactly `{x,z}` with `x < z`, those two points
are the least and greatest fixed points. -/
theorem stockOwnExtremes_eq_of_two_fixedPoints
    {γh ζ γr η β x z : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z)
    (hfixed : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = x ∨ y = z) :
    stockOwnLeast γh ζ γr η β = x ∧ stockOwnGreatest γh ζ γr η β = z := by
  have hx : stockOwnFixedPoint γh ζ γr η β x := (hfixed x).2 (Or.inl rfl)
  have hz : stockOwnFixedPoint γh ζ γr η β z := (hfixed z).2 (Or.inr rfl)
  constructor
  · refine le_antisymm (stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hx) ?_
    rcases (hfixed _).1 (stockOwnLeast_fixedPoint hγh hθ hγr hβ) with h | h
    · exact h.symm.le
    · have hle := stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ hx
      linarith
  · refine le_antisymm ?_ (le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hβ hz)
    rcases (hfixed _).1 (stockOwnGreatest_fixedPoint hγh hθ hγr hβ) with h | h
    · linarith
    · exact h.le

/-- Between exactly two ordered fixed points the displacement has one strict
sign throughout the open gap. -/
theorem stockOwnNext_sub_self_eq_neg_or_pos_of_two_fixedPoints
    {γh ζ γr η β x z : ℝ}
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (_hxz : x < z)
    (hfixed : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = x ∨ y = z) :
    (∀ t ∈ Ioo x z, stockOwnNext γh ζ γr η β t - t < 0) ∨
      (∀ t ∈ Ioo x z, 0 < stockOwnNext γh ζ γr η β t - t) := by
  have hx : stockOwnFixedPoint γh ζ γr η β x := (hfixed x).2 (Or.inl rfl)
  have hz : stockOwnFixedPoint γh ζ γr η β z := (hfixed z).2 (Or.inr rfl)
  apply stockOwnNext_sub_self_eq_neg_or_pos_of_no_fixedPoint_on_Ioo
    hγh.le hγr (a := x) (b := z)
  · exact ⟨(stockOwnFixedPoint_bounds hx).1.le, (stockOwnFixedPoint_bounds hx).2.le⟩
  · exact ⟨(stockOwnFixedPoint_bounds hz).1.le, (stockOwnFixedPoint_bounds hz).2.le⟩
  · intro t ht htfix
    rcases (hfixed t).1 htfix with h | h
    · linarith [ht.1]
    · linarith [ht.2]

/-- Negative displacement throughout a gap makes every orbit started there
converge down to its left endpoint. -/
theorem stockOwnIterFrom_tendsto_left_gap_of_neg_on_Ioo
    {γh ζ γr η β x z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z) (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hz : stockOwnFixedPoint γh ζ γr η β z) (hx₀ : x₀ ∈ Ioo x z)
    (hneg : ∀ t ∈ Ioo x z, stockOwnNext γh ζ γr η β t - t < 0) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) := by
  apply stockOwnIterFrom_tendsto_of_neg_on_right hγh hθ hγr hβ
    (a := x) (b := z) (x := x)
    (stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx)
    (stockOwnFixedPoint_bounds hz).2.le ⟨le_rfl, hxz.le⟩ hx hx₀
  intro t ht
  have h := hneg t ht
  linarith

/-- Positive displacement throughout a gap makes every orbit started there
converge up to its right endpoint. -/
theorem stockOwnIterFrom_tendsto_right_gap_of_pos_on_Ioo
    {γh ζ γr η β x z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z) (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hz : stockOwnFixedPoint γh ζ γr η β z) (hx₀ : x₀ ∈ Ioo x z)
    (hpos : ∀ t ∈ Ioo x z, 0 < stockOwnNext γh ζ γr η β t - t) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 z) := by
  apply stockOwnIterFrom_tendsto_of_pos_on_left hγh hθ hγr hβ
    (a := x) (b := z) (x := z)
    (stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx)
    (stockOwnFixedPoint_bounds hz).2.le ⟨hxz.le, le_rfl⟩ hz hx₀
  intro t ht
  have h := hpos t ht
  linarith

/-- An orbit started in a gap with negative displacement is nonincreasing. -/
theorem stockOwnIterFrom_antitone_of_neg_on_Ioo
    {γh ζ γr η β x z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hz : stockOwnFixedPoint γh ζ γr η β z) (hx₀ : x₀ ∈ Ioo x z)
    (hneg : ∀ t ∈ Ioo x z, stockOwnNext γh ζ γr η β t - t < 0) :
    Antitone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply stockOwnIterFrom_antitone hγh hθ hγr hβ
    ((stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx).trans hx₀.1.le)
    (hx₀.2.trans (stockOwnFixedPoint_bounds hz).2).le
  have h := hneg x₀ hx₀
  linarith

/-- An orbit started in a gap with positive displacement is nondecreasing. -/
theorem stockOwnIterFrom_monotone_of_pos_on_Ioo
    {γh ζ γr η β x z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hz : stockOwnFixedPoint γh ζ γr η β z) (hx₀ : x₀ ∈ Ioo x z)
    (hpos : ∀ t ∈ Ioo x z, 0 < stockOwnNext γh ζ γr η β t - t) :
    Monotone (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply stockOwnIterFrom_monotone hγh hθ hγr hβ
    ((stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx).trans hx₀.1.le)
    (hx₀.2.trans (stockOwnFixedPoint_bounds hz).2).le
  have h := hpos x₀ hx₀
  linarith

/-- **Exact basins for two fixed points with negative gap displacement.**
The left point attracts precisely the physical starts strictly below `z`; the
right point attracts precisely the starts at or above `z`. -/
theorem stockOwnIterFrom_tendsto_iff_of_two_fixedPoints_of_neg
    {γh ζ γr η β x z x₀ L : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z)
    (hfixed : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = x ∨ y = z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hneg : ∀ t ∈ Ioo x z, stockOwnNext γh ζ γr η β t - t < 0) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
      (x₀ < z ∧ L = x) ∨ (z ≤ x₀ ∧ L = z) := by
  have hx : stockOwnFixedPoint γh ζ γr η β x := (hfixed x).2 (Or.inl rfl)
  have hz : stockOwnFixedPoint γh ζ γr η β z := (hfixed z).2 (Or.inr rfl)
  have hext := stockOwnExtremes_eq_of_two_fixedPoints hγh hθ hγr hβ hxz hfixed
  have hleft : ∀ y : ℝ, y ∈ Icc (1 / 2 : ℝ) 1 → y < z →
      Tendsto (stockOwnIterFrom γh ζ γr η β y) atTop (𝓝 x) := by
    intro y hy hyz
    by_cases hyx : y ≤ x
    · have ht := stockOwnIterFrom_tendsto_least_of_mem_Icc hγh hθ hγr hβ
        (x₀ := y) ⟨hy.1, by rw [hext.1]; exact hyx⟩
      rwa [hext.1] at ht
    · exact stockOwnIterFrom_tendsto_left_gap_of_neg_on_Ioo
        hγh hθ hγr hβ hxz hx hz ⟨lt_of_not_ge hyx, hyz⟩ hneg
  have hright : ∀ y : ℝ, y ∈ Icc (1 / 2 : ℝ) 1 → z ≤ y →
      Tendsto (stockOwnIterFrom γh ζ γr η β y) atTop (𝓝 z) := by
    intro y hy hzy
    have ht := stockOwnIterFrom_tendsto_greatest_of_mem_Icc hγh hθ hγr hβ
      (x₀ := y) ⟨by rw [hext.2]; exact hzy, hy.2⟩
    rwa [hext.2] at ht
  constructor
  · intro ht
    rcases lt_trichotomy x₀ z with h | h | h
    · exact Or.inl ⟨h, tendsto_nhds_unique ht (hleft x₀ hx₀ h)⟩
    · exact Or.inr ⟨h.symm.le,
        tendsto_nhds_unique ht (hright x₀ hx₀ h.symm.le)⟩
    · exact Or.inr ⟨h.le, tendsto_nhds_unique ht (hright x₀ hx₀ h.le)⟩
  · rintro (h | h)
    · rw [h.2]
      exact hleft x₀ hx₀ h.1
    · rw [h.2]
      exact hright x₀ hx₀ h.1

/-- **Exact basins for two fixed points with positive gap displacement.**
The left point attracts precisely the physical starts at or below `x`; the
right point attracts precisely the starts strictly above `x`. -/
theorem stockOwnIterFrom_tendsto_iff_of_two_fixedPoints_of_pos
    {γh ζ γr η β x z x₀ L : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z)
    (hfixed : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = x ∨ y = z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hpos : ∀ t ∈ Ioo x z, 0 < stockOwnNext γh ζ γr η β t - t) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
      (x₀ ≤ x ∧ L = x) ∨ (x < x₀ ∧ L = z) := by
  have hx : stockOwnFixedPoint γh ζ γr η β x := (hfixed x).2 (Or.inl rfl)
  have hz : stockOwnFixedPoint γh ζ γr η β z := (hfixed z).2 (Or.inr rfl)
  have hext := stockOwnExtremes_eq_of_two_fixedPoints hγh hθ hγr hβ hxz hfixed
  have hleft : ∀ y : ℝ, y ∈ Icc (1 / 2 : ℝ) 1 → y ≤ x →
      Tendsto (stockOwnIterFrom γh ζ γr η β y) atTop (𝓝 x) := by
    intro y hy hyx
    have ht := stockOwnIterFrom_tendsto_least_of_mem_Icc hγh hθ hγr hβ
      (x₀ := y) ⟨hy.1, by rw [hext.1]; exact hyx⟩
    rwa [hext.1] at ht
  have hright : ∀ y : ℝ, y ∈ Icc (1 / 2 : ℝ) 1 → x < y →
      Tendsto (stockOwnIterFrom γh ζ γr η β y) atTop (𝓝 z) := by
    intro y hy hxy
    by_cases hzy : z ≤ y
    · have ht := stockOwnIterFrom_tendsto_greatest_of_mem_Icc hγh hθ hγr hβ
        (x₀ := y) ⟨by rw [hext.2]; exact hzy, hy.2⟩
      rwa [hext.2] at ht
    · exact stockOwnIterFrom_tendsto_right_gap_of_pos_on_Ioo
        hγh hθ hγr hβ hxz hx hz ⟨hxy, lt_of_not_ge hzy⟩ hpos
  constructor
  · intro ht
    rcases lt_trichotomy x₀ x with h | h | h
    · exact Or.inl ⟨h.le, tendsto_nhds_unique ht (hleft x₀ hx₀ h.le)⟩
    · exact Or.inl ⟨h.le, tendsto_nhds_unique ht (hleft x₀ hx₀ h.le)⟩
    · exact Or.inr ⟨h, tendsto_nhds_unique ht (hright x₀ hx₀ h)⟩
  · rintro (h | h)
    · rw [h.2]
      exact hleft x₀ hx₀ h.1
    · rw [h.2]
      exact hright x₀ hx₀ h.1

/-- **Complete two-fixed-point basin alternative.** Exactly one of the two
sign regimes occurs, and each displayed equivalence identifies all physical
initial points with a given orbit limit. -/
theorem stockOwnIterFrom_basins_of_two_fixedPoints
    {γh ζ γr η β x z x₀ L : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hxz : x < z)
    (hfixed : ∀ y : ℝ, stockOwnFixedPoint γh ζ γr η β y ↔ y = x ∨ y = z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) :
    ((∀ t ∈ Ioo x z, stockOwnNext γh ζ γr η β t - t < 0) ∧
        (Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
          (x₀ < z ∧ L = x) ∨ (z ≤ x₀ ∧ L = z))) ∨
      ((∀ t ∈ Ioo x z, 0 < stockOwnNext γh ζ γr η β t - t) ∧
        (Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
          (x₀ ≤ x ∧ L = x) ∨ (x < x₀ ∧ L = z))) := by
  rcases stockOwnNext_sub_self_eq_neg_or_pos_of_two_fixedPoints
    hγh hγr hxz hfixed with h | h
  · exact Or.inl ⟨h, stockOwnIterFrom_tendsto_iff_of_two_fixedPoints_of_neg
      hγh hθ hγr hβ hxz hfixed hx₀ h⟩
  · exact Or.inr ⟨h, stockOwnIterFrom_tendsto_iff_of_two_fixedPoints_of_pos
      hγh hθ hγr hβ hxz hfixed hx₀ h⟩

end SafeAgents.StockChain.OwnFixedPoint.RemainingDynamics
