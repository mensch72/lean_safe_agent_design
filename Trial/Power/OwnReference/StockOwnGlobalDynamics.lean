import Trial.Power.OwnReference.StockOwnDynamics

/-!
# Global basin and periodic-orbit consequences for the stock own-reference map

The existing order and displacement-sign results identify the limit on each
open interval between fixed points.  This file combines them into an exact
limit characterisation in the three-middle-fixed-point regime and proves that
no nonfixed periodic orbit exists.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open scoped Topology

/-- The orbit started at a fixed point is constant. -/
theorem stockOwnIterFrom_eq_const_of_fixedPoint
    {γh ζ γr η β x : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x) :
    stockOwnIterFrom γh ζ γr η β x = fun _ => x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterFrom_succ, ih]
      exact hx.symm

/-- The orbit started at a fixed point converges to that fixed point. -/
theorem tendsto_stockOwnIterFrom_fixedPoint
    {γh ζ γr η β x : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x) atTop (𝓝 x) := by
  rw [stockOwnIterFrom_eq_const_of_fixedPoint hx]
  exact tendsto_const_nhds

/-- The arbitrary-start iteration at `1/2` is the least-fixed-point iteration. -/
theorem stockOwnIterFrom_half_eq (γh ζ γr η β : ℝ) :
    stockOwnIterFrom γh ζ γr η β (1 / 2) = stockOwnIterHalf γh ζ γr η β := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterHalf_succ, ih]

/-- The arbitrary-start iteration at `1` is the greatest-fixed-point iteration. -/
theorem stockOwnIterFrom_one_eq (γh ζ γr η β : ℝ) :
    stockOwnIterFrom γh ζ γr η β 1 = stockOwnIterOne γh ζ γr η β := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterOne_succ, ih]

/-- A periodic orbit of a monotone self-map of a set is fixed.  No continuity
or compactness is needed: monotonicity alone collapses a return to the initial
point to equality of the first two iterates. -/
theorem eq_self_of_orbit_eq_self_of_pos
    {F : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ} {n : ℕ}
    (hmono : MonotoneOn F s) (hmaps : ∀ x ∈ s, F x ∈ s) (hx₀ : x₀ ∈ s)
    (hn : 0 < n) (hper : orbit F x₀ n = x₀) : F x₀ = x₀ := by
  rcases le_total x₀ (F x₀) with hle | hle
  · have hm := orbit_monotone_of_le hmono hmaps hx₀ hle
    have h₀₁ := hm (Nat.zero_le 1)
    have h₁n := hm hn
    rw [orbit_zero] at h₀₁
    rw [hper] at h₁n
    have heq : orbit F x₀ 1 = x₀ := le_antisymm h₁n h₀₁
    simpa only [orbit_succ, orbit_zero] using heq
  · have ha := orbit_antitone_of_le hmono hmaps hx₀ hle
    have h₀₁ := ha (Nat.zero_le 1)
    have h₁n := ha hn
    rw [orbit_zero] at h₀₁
    rw [hper] at h₁n
    have heq : x₀ = orbit F x₀ 1 := le_antisymm h₁n h₀₁
    simpa only [orbit_succ, orbit_zero] using heq.symm

/-- Every periodic orbit of the stock own-reference map is a fixed point, from
any real initial point; in particular there are no nonfixed cycles of any
period.  The return equation itself places the initial point in `[1/2,1]`. -/
theorem stockOwnFixedPoint_of_iterFrom_eq_self_of_pos
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hn : 0 < n) (hper : stockOwnIterFrom γh ζ γr η β x₀ n = x₀) :
    stockOwnFixedPoint γh ζ γr η β x₀ := by
  have hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    subst n
    rw [stockOwnIterFrom_succ] at hper
    constructor
    · rw [← hper]
      exact stockOwnNext_ge_half hβ
        (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _
    · rw [← hper]
      exact (stockOwnNext_lt_one
        (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) _).le
  rw [stockOwnFixedPoint]
  symm
  rw [stockOwnIterFrom_eq_orbit] at hper
  apply eq_self_of_orbit_eq_self_of_pos (s := Icc (1 / 2 : ℝ) 1) _ _ hx₀ hn hper
  · exact (stockOwnNext_monotoneOn_unit hγh hθ hγr hβ).mono
      (Icc_subset_Icc (by norm_num) (by norm_num))
  · intro t _
    exact ⟨stockOwnNext_ge_half hβ
      (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le t,
      (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) t).le⟩

/-- In the three-middle-fixed-point regime, every initial point below the
middle fixed point has orbit limit equal to the left fixed point. -/
theorem stockOwnIterFrom_tendsto_left_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hx₀y : x₀ < y) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) := by
  have hleast := (stockOwnExtremes_eq_of_three_ordered
    hγh hθ hγr.le hβ.le hxy hyz hx.1 hy.1 hz.1).1
  rcases lt_trichotomy x₀ x with hx₀x | hx₀x | hx₀x
  · rcases eq_or_lt_of_le hx₀.1 with hhalf | hhalf
    · subst x₀
      have ht := stockOwnIterHalf_tendsto
        (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh hθ hγr.le hβ.le
      rw [hleast] at ht
      rw [stockOwnIterFrom_half_eq]
      exact ht
    · have ht := stockOwnIterFrom_tendsto_least_of_lt
        (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) (x₀ := x₀)
        hγh hθ hγr.le hβ.le ⟨hhalf, by rw [hleast]; exact hx₀x⟩
      rwa [hleast] at ht
  · subst x₀
    exact tendsto_stockOwnIterFrom_fixedPoint hx.1
  · exact stockOwnIterFrom_tendsto_left_gap_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz ⟨hx₀x, hx₀y⟩

/-- In the three-middle-fixed-point regime, every initial point above the
middle fixed point has orbit limit equal to the right fixed point. -/
theorem stockOwnIterFrom_tendsto_right_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hyx₀ : y < x₀) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 z) := by
  have hgreatest := (stockOwnExtremes_eq_of_three_ordered
    hγh hθ hγr.le hβ.le hxy hyz hx.1 hy.1 hz.1).2
  rcases lt_trichotomy x₀ z with hx₀z | hx₀z | hx₀z
  · exact stockOwnIterFrom_tendsto_right_gap_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz ⟨hyx₀, hx₀z⟩
  · subst x₀
    exact tendsto_stockOwnIterFrom_fixedPoint hz.1
  · rcases eq_or_lt_of_le hx₀.2 with hone | hone
    · subst x₀
      have ht := stockOwnIterOne_tendsto
        (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β)
        hγh hθ hγr.le hβ.le
      rw [hgreatest] at ht
      rw [stockOwnIterFrom_one_eq]
      exact ht
    · have ht := stockOwnIterFrom_tendsto_greatest_of_gt
        (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) (x₀ := x₀)
        hγh hθ hγr.le hβ.le ⟨by rw [hgreatest]; exact hx₀z, hone⟩
      rwa [hgreatest] at ht

/-- Exact basin characterisation in the three-middle-fixed-point regime.
An orbit converges to `L` precisely in the three mutually exclusive cases:
below `y` with `L = x`, at `y` with `L = y`, or above `y` with `L = z`. -/
theorem stockOwnIterFrom_tendsto_iff_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ L : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L) ↔
      (x₀ < y ∧ L = x) ∨ (x₀ = y ∧ L = y) ∨ (y < x₀ ∧ L = z) := by
  constructor
  · intro ht
    rcases lt_trichotomy x₀ y with hx₀y | hx₀y | hyx₀
    · exact Or.inl ⟨hx₀y, tendsto_nhds_unique ht
        (stockOwnIterFrom_tendsto_left_of_three_ordered_middleFixedPoint
          hγh hθ hγr hβ hxy hyz hx hy hz hx₀ hx₀y)⟩
    · refine Or.inr (Or.inl ⟨hx₀y, ?_⟩)
      subst x₀
      exact tendsto_nhds_unique ht (tendsto_stockOwnIterFrom_fixedPoint hy.1)
    · exact Or.inr (Or.inr ⟨hyx₀, tendsto_nhds_unique ht
        (stockOwnIterFrom_tendsto_right_of_three_ordered_middleFixedPoint
          hγh hθ hγr hβ hxy hyz hx hy hz hx₀ hyx₀)⟩)
  · rintro (h | h | h)
    · rw [h.2]
      exact stockOwnIterFrom_tendsto_left_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz hx₀ h.1
    · rcases h with ⟨hx₀y, hLy⟩
      rw [hLy]
      subst x₀
      exact tendsto_stockOwnIterFrom_fixedPoint hy.1
    · rw [h.2]
      exact stockOwnIterFrom_tendsto_right_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz hx₀ h.1

/-- The left fixed point attracts exactly the initial points below `y`. -/
theorem stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 x) ↔ x₀ < y := by
  rw [stockOwnIterFrom_tendsto_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz hx₀]
  constructor
  · rintro (h | h | h)
    · exact h.1
    · exact (hxy.ne h.2).elim
    · exact ((hxy.trans hyz).ne h.2).elim
  · intro h
    exact Or.inl ⟨h, rfl⟩

/-- The middle fixed point is repelling in the strong sense that its basin is
exactly its singleton: no other initial point in `[1/2,1]` converges to it. -/
theorem stockOwnIterFrom_tendsto_middle_iff_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 y) ↔ x₀ = y := by
  rw [stockOwnIterFrom_tendsto_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz hx₀]
  constructor
  · rintro (h | h | h)
    · exact (hxy.ne h.2.symm).elim
    · exact h.1
    · exact (hyz.ne h.2).elim
  · intro h
    subst x₀
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The right fixed point attracts exactly the initial points above `y`. -/
theorem stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 z) ↔ y < x₀ := by
  rw [stockOwnIterFrom_tendsto_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz hx₀]
  constructor
  · rintro (h | h | h)
    · exact ((hxy.trans hyz).ne h.2.symm).elim
    · exact (hyz.ne h.2.symm).elim
    · exact h.1
  · intro h
    exact Or.inr (Or.inr ⟨h, rfl⟩)

end SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
