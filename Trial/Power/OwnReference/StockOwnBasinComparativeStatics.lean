import Trial.Power.OwnReference.StockOwnGlobalDynamics

/-!
# Comparative statics of own-reference basins

The exact three-fixed-point basin characterisation turns an order between two
middle fixed points into inclusions between the corresponding left and right
basins.  The basin is taken inside the physical initial interval `[1/2, 1]`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BasinComparativeStatics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open scoped Topology

/-- The physical initial points whose own-reference orbit converges to `L`. -/
def stockOwnBasin (γh ζ γr η β L : ℝ) : Set ℝ :=
  {x₀ | x₀ ∈ Icc (1 / 2 : ℝ) 1 ∧
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 L)}

/-- If the middle boundary moves left as strength increases, the new left
basin is contained in the old left basin. -/
theorem stockOwnBasin_subset_left_of_beta_le_of_middle_ge
    {γh ζ γr η β₁ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁)
    (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ z₂)
    (hy : y₂ ≤ y₁) :
    stockOwnBasin γh ζ γr η β₂ x₂ ⊆ stockOwnBasin γh ζ γr η β₁ x₁ := by
  rintro x₀ ⟨hx₀, ht₂⟩
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  refine ⟨hx₀, ?_⟩
  apply (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hx₀).2
  have hx₀y₂ := (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).1 ht₂
  exact hx₀y₂.trans_le hy

/-- If the middle boundary moves left as strength increases, the old right
basin is contained in the new right basin. -/
theorem stockOwnBasin_subset_right_of_beta_le_of_middle_ge
    {γh ζ γr η β₁ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁)
    (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ z₂)
    (hy : y₂ ≤ y₁) :
    stockOwnBasin γh ζ γr η β₁ z₁ ⊆ stockOwnBasin γh ζ γr η β₂ z₂ := by
  rintro x₀ ⟨hx₀, ht₁⟩
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  refine ⟨hx₀, ?_⟩
  apply (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).2
  have hy₁x₀ := (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hx₀).1 ht₁
  exact hy.trans_lt hy₁x₀

/-- A strict leftward move of the middle boundary strictly shrinks the left
basin; the old middle boundary is a witness in the difference. -/
theorem stockOwnBasin_ssubset_left_of_beta_le_of_middle_lt
    {γh ζ γr η β₁ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁)
    (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ z₂)
    (hy : y₂ < y₁) :
    stockOwnBasin γh ζ γr η β₂ x₂ ⊂ stockOwnBasin γh ζ γr η β₁ x₁ := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  have hsub := stockOwnBasin_subset_left_of_beta_le_of_middle_ge
    hγh hθ hγr hβ₁ hβ hxy₁ hyz₁ hxy₂ hyz₂ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hy.le
  apply (Set.ssubset_iff_of_subset hsub).2
  have hy₂physical : y₂ ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ₂.le hy₂.1,
      (stockOwnFixedPoint_bounds hy₂.1).2.le⟩
  have hy₂old : y₂ ∈ stockOwnBasin γh ζ γr η β₁ x₁ := by
    refine ⟨hy₂physical, ?_⟩
    exact (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hy₂physical).2 hy
  refine ⟨y₂, hy₂old, ?_⟩
  intro hy₂new
  have hfalse := (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hy₂physical).1 hy₂new.2
  exact lt_irrefl y₂ hfalse

/-- A strict leftward move of the middle boundary strictly enlarges the right
basin; the old middle boundary is a witness in the difference. -/
theorem stockOwnBasin_ssubset_right_of_beta_le_of_middle_lt
    {γh ζ γr η β₁ β₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁)
    (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ z₂)
    (hy : y₂ < y₁) :
    stockOwnBasin γh ζ γr η β₁ z₁ ⊂ stockOwnBasin γh ζ γr η β₂ z₂ := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  have hsub := stockOwnBasin_subset_right_of_beta_le_of_middle_ge
    hγh hθ hγr hβ₁ hβ hxy₁ hyz₁ hxy₂ hyz₂ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hy.le
  apply (Set.ssubset_iff_of_subset hsub).2
  have hy₁physical : y₁ ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ₁.le hy₁.1,
      (stockOwnFixedPoint_bounds hy₁.1).2.le⟩
  have hy₁new : y₁ ∈ stockOwnBasin γh ζ γr η β₂ z₂ := by
    refine ⟨hy₁physical, ?_⟩
    exact (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
      hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hy₁physical).2 hy
  refine ⟨y₁, hy₁new, ?_⟩
  intro hy₁old
  have hfalse := (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hy₁physical).1 hy₁old.2
  exact lt_irrefl y₁ hfalse

/-- In the window between two ordered middle boundaries, the old orbit tends
to the old left attractor, while the new orbit tends either to the new middle
boundary (at its endpoint) or to the new right attractor. -/
theorem stockOwnIterFrom_tendsto_of_mem_middle_window
    {γh ζ γr η β₁ β₂ x₁ y₁ z₁ x₂ y₂ z₂ x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hxy₁ : x₁ < y₁) (hyz₁ : y₁ < z₁)
    (hxy₂ : x₂ < y₂) (hyz₂ : y₂ < z₂)
    (hx₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ x₁)
    (hy₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ y₁)
    (hz₁ : stockOwnMiddleFixedPoint γh ζ γr η β₁ z₁)
    (hx₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ x₂)
    (hy₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ y₂)
    (hz₂ : stockOwnMiddleFixedPoint γh ζ γr η β₂ z₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₂x₀ : y₂ ≤ x₀) (hx₀y₁ : x₀ < y₁) :
    Tendsto (stockOwnIterFrom γh ζ γr η β₁ x₀) atTop (𝓝 x₁) ∧
      ((x₀ = y₂ ∧ Tendsto (stockOwnIterFrom γh ζ γr η β₂ x₀) atTop (𝓝 y₂)) ∨
        (y₂ < x₀ ∧ Tendsto (stockOwnIterFrom γh ζ γr η β₂ x₀) atTop (𝓝 z₂))) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  have hleft := (stockOwnIterFrom_tendsto_left_iff_of_three_ordered_middleFixedPoint
    hγh hθ hγr hβ₁ hxy₁ hyz₁ hx₁ hy₁ hz₁ hx₀).2 hx₀y₁
  refine ⟨hleft, ?_⟩
  rcases eq_or_lt_of_le hy₂x₀ with heq | hlt
  · exact Or.inl ⟨heq.symm,
      (stockOwnIterFrom_tendsto_middle_iff_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).2 heq.symm⟩
  · exact Or.inr ⟨hlt,
      (stockOwnIterFrom_tendsto_right_iff_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ₂ hxy₂ hyz₂ hx₂ hy₂ hz₂ hx₀).2 hlt⟩

end SafeAgents.StockChain.OwnFixedPoint.BasinComparativeStatics
