import Trial.Power.OwnReference.StockOwnCrossTupleEnvelope
import Trial.Power.OwnReference.StockOwnContraction

/-!
# Geometric rates for cross-tuple endpoint envelopes

The endpoint-orbit estimates for each tuple separately give a quantitative
two-sided bound on the width of a cross-tuple envelope.  The lower bound is the
gap between the lower tuple's least fixed point and the upper tuple's greatest
fixed point; the excess over that gap decays geometrically with the two explicit
contraction constants.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CrossTupleContraction

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleEnvelopeIntervals
open scoped Topology

/-- The least-to-greatest fixed-point gap is a lower bound for every finite-time
cross-tuple endpoint envelope width. -/
theorem gap_le_crossEndpointEnvelope_width
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ - stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁ ≤
      stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
        stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n := by
  have hL := fixedPoint_mem_crossEndpointEnvelope_left
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext
    (stockOwnLeast_fixedPoint hγh₁ hθ₁ hγr₁ hβ₁) n
  have hU := fixedPoint_mem_crossEndpointEnvelope_right
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext
    (stockOwnGreatest_fixedPoint hγh₂ hθ₂ hγr₂ hβ₂) n
  linarith [hL.1, hU.2]

/-- The excess of a cross-tuple envelope width over the limiting fixed-point gap
is at most the sum of the two endpoint orbit's geometric error bounds. -/
theorem crossEndpointEnvelope_width_le_gap_add_geometric
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (n : ℕ) :
    stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
        stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n ≤
      (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ - stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁) +
        (stockOwnContractionConstant γh₁ ζ₁ γr₁ η₁ β₁ ^ n +
          stockOwnContractionConstant γh₂ ζ₂ γr₂ η₂ β₂ ^ n) * (1 / 2) := by
  have hhalf := dist_stockOwnIterHalf_le_half_mul_pow
    hγh₁ hθ₁ hγr₁ hβ₁ n
  have hone := dist_stockOwnIterOne_le_half_mul_pow
    hγh₂ hθ₂ hγr₂ hβ₂ n
  rw [Real.dist_eq] at hhalf hone
  have hhalf' := abs_le.mp hhalf
  have hone' := abs_le.mp hone
  linarith [hhalf'.1, hone'.2]

/-- A two-sided geometric sandwich for the cross-tuple endpoint envelope width. -/
theorem crossEndpointEnvelope_width_geometric_sandwich
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ - stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁ ≤
        stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
          stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n ∧
      stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
          stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n ≤
        (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ - stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁) +
          (stockOwnContractionConstant γh₁ ζ₁ γr₁ η₁ β₁ ^ n +
            stockOwnContractionConstant γh₂ ζ₂ γr₂ η₂ β₂ ^ n) * (1 / 2) := by
  exact ⟨gap_le_crossEndpointEnvelope_width
      hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n,
    crossEndpointEnvelope_width_le_gap_add_geometric
      hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ n⟩

/-- Any two physical orbits, with different parameter tuples and independent
initial points, are separated by at most the limiting fixed-point gap plus the
sum of the two geometric endpoint errors. -/
theorem dist_stockOwnIterFrom_le_gap_add_geometric_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n)
        (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n) ≤
      (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ - stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁) +
        (stockOwnContractionConstant γh₁ ζ₁ γr₁ η₁ β₁ ^ n +
          stockOwnContractionConstant γh₂ ζ₂ γr₂ η₂ β₂ ^ n) * (1 / 2) := by
  exact (dist_stockOwnIterFrom_le_crossEndpointEnvelope_width_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext hx₀ hy₀ n).trans
      (crossEndpointEnvelope_width_le_gap_add_geometric
        hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ n)

end SafeAgents.StockChain.OwnFixedPoint.CrossTupleContraction
