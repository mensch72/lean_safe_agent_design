import Trial.Power.OwnReference.StockOwnBasinComparativeStatics

/-!
# Exact own-reference basin boundaries across parameter tuples

In the three-middle-fixed-point regime, the physical basins are explicitly a
left-closed right-open interval, a singleton, and a left-open right-closed
interval. These formulas give basin comparisons for two completely independent
parameter tuples; no coordinatewise parameter order is needed once the two
middle boundaries are ordered.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BasinBoundaries

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.BasinComparativeStatics
open scoped Topology

/-- The left attractor's physical basin is exactly `[1/2, y)`. -/
theorem stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    stockOwnBasin γh ζ γr η β x = Ico (1 / 2 : ℝ) y := by
  ext x₀
  constructor
  · rintro ⟨hx₀, ht⟩
    exact ⟨hx₀.1,
      (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz hx₀).1 ht⟩
  · intro hx₀
    have hy1 : y ≤ 1 := (stockOwnFixedPoint_bounds hy.1).2.le
    have hx₀' : x₀ ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx₀.1, hx₀.2.le.trans hy1⟩
    refine ⟨hx₀', ?_⟩
    exact (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz hx₀').2 hx₀.2

/-- The middle fixed point is repelling: its physical basin is its singleton. -/
theorem stockOwnBasin_middle_eq_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    stockOwnBasin γh ζ γr η β y = {y} := by
  ext x₀
  constructor
  · rintro ⟨hx₀, ht⟩
    exact (stockOwnIterFrom_tendsto_middle_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz hx₀).1 ht
  · intro hx₀
    have hx₀y : x₀ = y := by simpa only [mem_singleton_iff] using hx₀
    subst x₀
    have hyphysical : y ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ.le hy.1,
        (stockOwnFixedPoint_bounds hy.1).2.le⟩
    refine ⟨hyphysical, ?_⟩
    exact (stockOwnIterFrom_tendsto_middle_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz hyphysical).2 rfl

/-- The right attractor's physical basin is exactly `(y, 1]`. -/
theorem stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z) :
    stockOwnBasin γh ζ γr η β z = Ioc y 1 := by
  ext x₀
  constructor
  · rintro ⟨hx₀, ht⟩
    exact ⟨(stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz hx₀).1 ht, hx₀.2⟩
  · intro hx₀
    have hyhalf : (1 / 2 : ℝ) ≤ y :=
      stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ.le hy.1
    have hx₀' : x₀ ∈ Icc (1 / 2 : ℝ) 1 := ⟨hyhalf.trans hx₀.1.le, hx₀.2⟩
    refine ⟨hx₀', ?_⟩
    exact (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ hxy hyz hx hy hz hx₀').2 hx₀.1

/-- If the middle boundary of tuple two lies below that of tuple one, its left
basin is contained in the old left basin. All parameters may differ. -/
theorem stockOwnBasin_subset_left_of_middle_ge
    {γh₁ ζ₁ γr₁ η₁ β₁ γh₂ ζ₂ γr₂ η₂ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 < γr₁) (hβ₁ : 0 < β₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 < γr₂) (hβ₂ : 0 < β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁) (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ z₂)
    (hy : y₂ ≤ y₁) :
    stockOwnBasin γh₂ ζ₂ γr₂ η₂ β₂ x₂ ⊆ stockOwnBasin γh₁ ζ₁ γr₁ η₁ β₁ x₁ := by
  rw [stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint
      hγh₁ hθ₁ hγr₁ hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁,
    stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint
      hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂]
  intro x₀ hx₀
  exact ⟨hx₀.1, hx₀.2.trans_le hy⟩

/-- If the middle boundary of tuple two lies below that of tuple one, the old
right basin is contained in the new right basin. All parameters may differ. -/
theorem stockOwnBasin_subset_right_of_middle_ge
    {γh₁ ζ₁ γr₁ η₁ β₁ γh₂ ζ₂ γr₂ η₂ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 < γr₁) (hβ₁ : 0 < β₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 < γr₂) (hβ₂ : 0 < β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁) (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ z₂)
    (hy : y₂ ≤ y₁) :
    stockOwnBasin γh₁ ζ₁ γr₁ η₁ β₁ z₁ ⊆ stockOwnBasin γh₂ ζ₂ γr₂ η₂ β₂ z₂ := by
  rw [stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint
      hγh₁ hθ₁ hγr₁ hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁,
    stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint
      hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂]
  intro x₀ hx₀
  exact ⟨hy.trans_lt hx₀.1, hx₀.2⟩

/-- A strict downward cross-tuple move of the middle boundary strictly shrinks
the left basin; the new boundary itself is a witness. -/
theorem stockOwnBasin_ssubset_left_of_middle_lt
    {γh₁ ζ₁ γr₁ η₁ β₁ γh₂ ζ₂ γr₂ η₂ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 < γr₁) (hβ₁ : 0 < β₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 < γr₂) (hβ₂ : 0 < β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁) (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ z₂)
    (hy : y₂ < y₁) :
    stockOwnBasin γh₂ ζ₂ γr₂ η₂ β₂ x₂ ⊂ stockOwnBasin γh₁ ζ₁ γr₁ η₁ β₁ x₁ := by
  have hsub := stockOwnBasin_subset_left_of_middle_ge
    hγh₁ hθ₁ hγr₁ hβ₁ hγh₂ hθ₂ hγr₂ hβ₂ hxy₁ hyz₁ hxy₂ hyz₂
    hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hy.le
  apply (Set.ssubset_iff_of_subset hsub).2
  have hy₂half : (1 / 2 : ℝ) ≤ y₂ :=
    stockOwnFixedPoint_ge_half hγh₂ hθ₂ hγr₂.le hβ₂.le hy₂.1
  refine ⟨y₂, ?_, ?_⟩
  · rw [stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint
      hγh₁ hθ₁ hγr₁ hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁]
    exact ⟨hy₂half, hy⟩
  · rw [stockOwnBasin_left_eq_of_three_ordered_middleFixedPoint
      hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂]
    intro h
    exact lt_irrefl y₂ h.2

/-- A strict downward cross-tuple move of the middle boundary strictly enlarges
the right basin; the old boundary itself is a witness. -/
theorem stockOwnBasin_ssubset_right_of_middle_lt
    {γh₁ ζ₁ γr₁ η₁ β₁ γh₂ ζ₂ γr₂ η₂ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 < γr₁) (hβ₁ : 0 < β₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 < γr₂) (hβ₂ : 0 < β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁) (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ z₂)
    (hy : y₂ < y₁) :
    stockOwnBasin γh₁ ζ₁ γr₁ η₁ β₁ z₁ ⊂ stockOwnBasin γh₂ ζ₂ γr₂ η₂ β₂ z₂ := by
  have hsub := stockOwnBasin_subset_right_of_middle_ge
    hγh₁ hθ₁ hγr₁ hβ₁ hγh₂ hθ₂ hγr₂ hβ₂ hxy₁ hyz₁ hxy₂ hyz₂
    hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hy.le
  apply (Set.ssubset_iff_of_subset hsub).2
  refine ⟨y₁, ?_, ?_⟩
  · rw [stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint
      hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂]
    exact ⟨hy, (stockOwnFixedPoint_bounds hy₁.1).2.le⟩
  · rw [stockOwnBasin_right_eq_of_three_ordered_middleFixedPoint
      hγh₁ hθ₁ hγr₁ hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁]
    intro h
    exact lt_irrefl y₁ h.1

/-- Between two ordered middle boundaries of independent parameter tuples, the
old orbit converges to the old left attractor, while the new orbit converges to
the new middle boundary at its endpoint and otherwise to the new right attractor. -/
theorem stockOwnIterFrom_tendsto_of_mem_middle_window_across
    {γh₁ ζ₁ γr₁ η₁ β₁ γh₂ ζ₂ γr₂ η₂ β₂ x₁ y₁ z₁ x₂ y₂ z₂ x₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 < γr₁) (hβ₁ : 0 < β₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 < γr₂) (hβ₂ : 0 < β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁) (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ z₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₂x₀ : y₂ ≤ x₀) (hx₀y₁ : x₀ < y₁) :
    Tendsto (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀) atTop (𝓝 x₁) ∧
      ((x₀ = y₂ ∧ Tendsto (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀) atTop (𝓝 y₂)) ∨
        (y₂ < x₀ ∧ Tendsto (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀) atTop (𝓝 z₂))) := by
  have hleft := (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    hγh₁ hθ₁ hγr₁ hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hx₀).2 hx₀y₁
  refine ⟨hleft, ?_⟩
  rcases eq_or_lt_of_le hy₂x₀ with heq | hlt
  · exact Or.inl ⟨heq.symm,
      (stockOwnIterFrom_tendsto_middle_iff_of_three_ordered_middleFixedPoint
        hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).2 heq.symm⟩
  · exact Or.inr ⟨hlt,
      (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
        hγh₂ hθ₂ hγr₂ hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).2 hlt⟩

end SafeAgents.StockChain.OwnFixedPoint.BasinBoundaries
