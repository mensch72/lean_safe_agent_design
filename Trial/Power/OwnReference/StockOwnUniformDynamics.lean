import Trial.Power.OwnReference.StockOwnEnvelopeIntervals

/-!
# Uniform dynamics in the unique-fixed-point regime

The finite-time endpoint envelopes bound every physical orbit simultaneously.
When the fixed point is unique their width tends to zero, so the pointwise
convergence theorem upgrades to uniform convergence, with an explicit uniform
ε–N statement.  After one step this also applies to arbitrary real starts.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformDynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.RemainingDynamics
open SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals
open scoped Topology

/-- In the unique-fixed-point regime, one time threshold works for every
physical initial point.  The bound is obtained from the explicit endpoint
envelope width, rather than from a contraction hypothesis. -/
theorem exists_stockOwnIterFrom_dist_lt_of_unique
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x₀ ∈ Icc (1 / 2 : ℝ) 1,
      dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnLeast γh ζ γr η β) < ε := by
  rcases Metric.tendsto_atTop.1
      (tendsto_endpointEnvelope_width_of_unique hγh hθ hγr hβ hunique) ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn x₀ hx₀
  have hbound := dist_stockOwnIterFrom_fixedPoint_le_endpointEnvelope_width
    hγh hθ hγr hβ hx₀ (stockOwnLeast_fixedPoint hγh hθ hγr hβ) n
  have hwidth := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
    (stockOwnIterHalf_le_stockOwnIterOne hγh hθ hγr hβ n))] at hwidth
  exact hbound.trans_lt hwidth

/-- Unique-fixed-point convergence is uniform on the whole physical initial
interval. -/
theorem tendstoUniformlyOn_stockOwnIterFrom_of_unique
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    TendstoUniformlyOn
      (fun n x₀ => stockOwnIterFrom γh ζ γr η β x₀ n)
      (fun _ => stockOwnLeast γh ζ γr η β) atTop (Icc (1 / 2 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases exists_stockOwnIterFrom_dist_lt_of_unique
    hγh hθ hγr hβ hunique hε with ⟨N, hN⟩
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn x₀ hx₀
  rw [dist_comm]
  exact hN n hn x₀ hx₀

/-- After one step, convergence is uniform even over arbitrary real initial
points: the first iterate always lies in the physical interval. -/
theorem tendstoUniformly_stockOwnIterFrom_succ_of_unique
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    TendstoUniformly
      (fun n x₀ => stockOwnIterFrom γh ζ γr η β x₀ (n + 1))
      (fun _ => stockOwnLeast γh ζ γr η β) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  rcases exists_stockOwnIterFrom_dist_lt_of_unique
    hγh hθ hγr hβ hunique hε with ⟨N, hN⟩
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn x₀
  rw [dist_comm]
  have hnext : stockOwnNext γh ζ γr η β x₀ ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨stockOwnNext_ge_half hβ
        (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _,
      (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) _).le⟩
  have hiter := congrFun (stockOwnIterFrom_from_next γh ζ γr η β x₀) n
  rw [← hiter]
  exact hN n hn _ hnext

end SafeAgents.StockChain.OwnFixedPoint.UniformDynamics
