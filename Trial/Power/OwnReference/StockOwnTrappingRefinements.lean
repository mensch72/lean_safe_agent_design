import Trial.Power.OwnReference.StockOwnUniformDynamics

/-!
# Refined trapping regions for the stock own-reference iteration

The intersection of a fixed-point interval with a finite-time endpoint
envelope is itself positively invariant.  These intervals can be strictly
smaller than either constituent.  In the unique-fixed-point regime, the
endpoint-envelope estimate also gives uniform collapse of every pair of
physical orbits.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TrappingRefinements

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.InvariantRegions
open SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals
open scoped Topology

/-- The intersection of an interval with fixed endpoints and a finite-time
endpoint envelope is positively invariant. -/
theorem stockOwnNext_mapsTo_fixedPoint_endpointEnvelope_inter
    {γh ζ γr η β a b : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b) (n : ℕ) :
    MapsTo (stockOwnNext γh ζ γr η β)
      (Icc (max a (stockOwnIterHalf γh ζ γr η β n))
        (min b (stockOwnIterOne γh ζ γr η β n)))
      (Icc (max a (stockOwnIterHalf γh ζ γr η β n))
        (min b (stockOwnIterOne γh ζ γr η β n))) := by
  intro x hx
  have hxfix : x ∈ Icc a b :=
    ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hxenv : x ∈ Icc (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnIterOne γh ζ γr η β n) :=
    ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩
  have hfix := stockOwnNext_mapsTo_Icc_of_fixedPoints
    hγh hθ hγr hβ hab ha hb hxfix
  have henv := stockOwnNext_mapsTo_endpointEnvelope hγh hθ hγr hβ n hxenv
  exact ⟨max_le hfix.1 henv.1, le_min hfix.2 henv.2⟩

/-- Every orbit started in the refined fixed-point/endpoint-envelope interval
stays in that interval. -/
theorem stockOwnIterFrom_mem_fixedPoint_endpointEnvelope_inter
    {γh ζ γr η β a b x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b) (n : ℕ)
    (hx₀ : x₀ ∈ Icc (max a (stockOwnIterHalf γh ζ γr η β n))
      (min b (stockOwnIterOne γh ζ γr η β n))) (m : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ m ∈
      Icc (max a (stockOwnIterHalf γh ζ γr η β n))
        (min b (stockOwnIterOne γh ζ γr η β n)) := by
  induction m with
  | zero => exact hx₀
  | succ m ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_mapsTo_fixedPoint_endpointEnvelope_inter
        hγh hθ hγr hβ hab ha hb n ih

/-- A physical orbit already in a fixed-point interval enters the refined
interval at time `n` and remains there at every later time. -/
theorem stockOwnIterFrom_mem_fixedPoint_endpointEnvelope_inter_of_le
    {γh ζ γr η β a b x₀ : ℝ} {n m : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hx₀ab : x₀ ∈ Icc a b) (hnm : n ≤ m) :
    stockOwnIterFrom γh ζ γr η β x₀ m ∈
      Icc (max a (stockOwnIterHalf γh ζ γr η β n))
        (min b (stockOwnIterOne γh ζ γr η β n)) := by
  have hfix := stockOwnIterFrom_mem_Icc_of_fixedPoints
    hγh hθ hγr hβ hab ha hb hx₀ab m
  have henv := stockOwnIterFrom_mem_endpointEnvelope_of_le
    hγh hθ hγr hβ hx₀ hnm
  exact ⟨max_le hfix.1 henv.1, le_min hfix.2 henv.2⟩

/-- In the unique-fixed-point regime, one time threshold makes every pair of
physical orbits closer than `ε`, uniformly in both initial points. -/
theorem exists_stockOwnIterFrom_pair_dist_lt_of_unique
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x₀ ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y₀ ∈ Icc (1 / 2 : ℝ) 1,
        dist (stockOwnIterFrom γh ζ γr η β x₀ n)
          (stockOwnIterFrom γh ζ γr η β y₀ n) < ε := by
  rcases Metric.tendsto_atTop.1
      (tendsto_endpointEnvelope_width_of_unique hγh hθ hγr hβ hunique) ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn x₀ hx₀ y₀ hy₀
  have hbound := dist_stockOwnIterFrom_le_endpointEnvelope_width
    hγh hθ hγr hβ hx₀ hy₀ n
  have hwidth := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
    (stockOwnIterHalf_le_stockOwnIterOne hγh hθ hγr hβ n))] at hwidth
  exact hbound.trans_lt hwidth

end SafeAgents.StockChain.OwnFixedPoint.TrappingRefinements
