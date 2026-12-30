import Trial.Power.OwnReference.StockOwnRoot
import Trial.Power.OwnReference.StockOwnBoundarySelectionLimits

/-!
# Completion of the large-strength boundary selection statements

The existing quantitative lower bound applies to every fixed point, not just
the two extreme selections.  We record the resulting limit for an arbitrary
selection and a three-value classification of all sequential cluster points
when a reference root is given.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BetaBoundary

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.RootAnalysis

variable {γh ζ γr η β x : ℝ}

/-- **Every fixed-point selection tends to one** when the reference at `1 / 2`
is strictly above the use continuation power. -/
theorem tendsto_beta_atTop_one_of_fixedPoint_selection_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {f : ℝ → ℝ}
    (hf : ∀ β : ℝ, 0 ≤ β → stockOwnFixedPoint γh ζ γr η β (f β)) :
    Tendsto f atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ :=
    stockOwnFixedPoint_tendsto_one_of_ref_half_gt hγh hθ hγr href ε hε
  refine ⟨max B 0, fun β hβ => ?_⟩
  have hβ0 : 0 ≤ β := (le_max_right B 0).trans hβ
  have hBβ : B ≤ β := (le_max_left B 0).trans hβ
  have hfix := hf β hβ0
  have hgt := hB β hBβ (f β) hfix
  have hle := (stockOwnFixedPoint_bounds hfix).2.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every sequential cluster point of fixed points at large strength is
`1 / 2`, the supplied reference root, or `1`.  Unlike the earlier root-or-one
lemma, this does not require the sequence to avoid `1 / 2`. -/
theorem stockOwnFixedPoint_cluster_eq_half_or_root_or_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {βs xs : ℕ → ℝ} {x x₀ : ℝ}
    (hβ : Tendsto βs atTop atTop)
    (hfix : ∀ n, stockOwnFixedPoint γh ζ γr η (βs n) (xs n))
    (hx : Tendsto xs atTop (𝓝 x))
    (hx₀mem : x₀ ∈ Set.Icc 0 1)
    (hx₀r : stockOwnRef γh ζ γr η x₀ = stockUseAfter γr) :
    x = 1 / 2 ∨ x = x₀ ∨ x = 1 := by
  by_cases hxhalf : x = 1 / 2
  · exact Or.inl hxhalf
  by_cases hxone : x = 1
  · exact Or.inr (Or.inr hxone)
  exact Or.inr (Or.inl (stockOwnFixedPoint_cluster_eq_root
    hγh hθ hγr hβ hfix hx hx₀mem hx₀r hxone hxhalf))

/-- In the nondegenerate intermediate regime, the least selection is
Eventually `1 / 2` (hence converges to it), while the greatest selection
converges to `1`. -/
theorem tendsto_stockOwnExtremes_beta_atTop_of_ref_half_le_of_ref_one_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hhalf : stockOwnRef γh ζ γr η (1 / 2) ≤ stockUseAfter γr)
    (hone : stockUseAfter γr < stockOwnRef γh ζ γr η 1) :
    Tendsto (fun β : ℝ => stockOwnLeast γh ζ γr η β) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun β : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 1) := by
  constructor
  · have heq : (fun β : ℝ => stockOwnLeast γh ζ γr η β) =ᶠ[atTop]
        (fun _ : ℝ => (1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
      exact stockOwnLeast_eq_half_of_ref_half_le hγh hθ hγr.le hhalf hβ
    exact tendsto_const_nhds.congr' heq.symm
  · exact stockOwnGreatest_tendsto_one_of_ref_one_gt hγh hθ hγr hone

end SafeAgents.StockChain.OwnFixedPoint.BetaBoundary
