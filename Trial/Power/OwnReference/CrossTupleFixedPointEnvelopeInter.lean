import Trial.Power.OwnReference.StockOwnCrossTupleEnvelope
import Trial.Power.OwnReference.StockOwnTrappingRefinements

/-!
# Refined cross-tuple trapping intervals

For two pointwise ordered stock own-reference maps, the common fixed-point box
from a fixed point of the lower map to a fixed point of the upper map and the
`n`th finite-time cross-tuple endpoint envelope have a positively invariant
intersection.  This is the cross-tuple analogue of the fixed-point/endpoint
intersection refinement for a single tuple.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CrossTupleTrappingRefinements

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.InvariantRegions
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleDynamics
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleEnvelopeIntervals
open scoped Topology

/-- The intersection of a common fixed-point box (lower fixed point of the
first tuple, upper fixed point of the second) with the `n`th cross-tuple
endpoint envelope is positively invariant under both maps. -/
theorem stockOwnNext_mapsTo_crossFixedPoint_endpointEnvelope_inter
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ a b : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ a)
    (hb : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ b)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    MapsTo (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁)
        (Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)))
        (Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n))) ∧
      MapsTo (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂)
        (Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)))
        (Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n))) := by
  have hbox := stockOwnNext_mapsTo_Icc_of_fixedPoints_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hab ha hb hnext
  have henv := stockOwnNext_mapsTo_crossEndpointEnvelope
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
  constructor
  · intro x hx
    have hxbox : x ∈ Icc a b :=
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hxenv : x ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
        (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) :=
      ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩
    have h₁ := hbox.1 hxbox
    have h₂ := henv.1 hxenv
    exact ⟨max_le h₁.1 h₂.1, le_min h₁.2 h₂.2⟩
  · intro x hx
    have hxbox : x ∈ Icc a b :=
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hxenv : x ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
        (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) :=
      ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩
    have h₁ := hbox.2 hxbox
    have h₂ := henv.2 hxenv
    exact ⟨max_le h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

/-- Two orbits, one under each ordered tuple, started in the refined interval
stay in that interval forever. -/
theorem stockOwnIterFrom_mem_crossFixedPoint_endpointEnvelope_inter
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ a b x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ a)
    (hb : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ b)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ)
    (hx₀ : x₀ ∈ Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
      (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)))
    (hy₀ : y₀ ∈ Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
      (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)))
    (m : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ m ∈
        Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ m ∈
        Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) := by
  have hm := stockOwnNext_mapsTo_crossFixedPoint_endpointEnvelope_inter
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hab ha hb hnext n
  constructor
  · induction m with
    | zero => exact hx₀
    | succ m ih =>
        rw [stockOwnIterFrom_succ]
        exact hm.1 ih
  · induction m with
    | zero => exact hy₀
    | succ m ih =>
        rw [stockOwnIterFrom_succ]
        exact hm.2 ih

/-- A physical orbit under each of two ordered tuples whose initial points lie
in the common fixed-point box enters the refined interval at time `n` and stays
there at every later time. -/
theorem stockOwnIterFrom_mem_crossFixedPoint_endpointEnvelope_inter_of_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ a b x₀ y₀ : ℝ} {n m : ℕ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ a)
    (hb : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ b)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hx₀ab : x₀ ∈ Icc a b) (hy₀ab : y₀ ∈ Icc a b) (hnm : n ≤ m) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ m ∈
        Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ m ∈
        Icc (max a (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n))
          (min b (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) := by
  have hkeepx := stockOwnIterFrom_mem_Icc_of_fixedPoints_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hab ha hb hnext (x₀ := x₀) hx₀ab m
  have hkeepy := stockOwnIterFrom_mem_Icc_of_fixedPoints_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hab ha hb hnext (x₀ := y₀) hy₀ab m
  have henv := stockOwnIterFrom_mem_crossEndpointEnvelope_of_le_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext hx₀ hy₀ hnm
  constructor
  · exact ⟨max_le hkeepx.1.1 henv.1.1, le_min hkeepx.1.2 henv.1.2⟩
  · exact ⟨max_le hkeepy.2.1 henv.2.1, le_min hkeepy.2.2 henv.2.2⟩

end SafeAgents.StockChain.OwnFixedPoint.CrossTupleTrappingRefinements
