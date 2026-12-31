import Trial.Power.OwnReference.StockOwnInvariantTails

/-!
# Finite-time endpoint envelopes for the stock own-reference iteration

The iterations from `1/2` and `1` bracket every physical orbit at each finite
time.  Unlike intervals with fixed endpoints, these endpoint-envelope intervals
are explicitly computable at every finite time and are themselves positively
invariant.  They therefore give nested trapping regions and a uniform width
bound for all physical orbits.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open scoped Topology

/-- At every finite time, the iterations from the two physical endpoints bracket
the iteration from any physical initial point. -/
theorem stockOwnIterFrom_mem_endpointEnvelope
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc
      (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n) := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterHalf_succ, stockOwnIterOne_succ]
      have hH : stockOwnIterHalf γh ζ γr η β n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ n).1],
          (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le⟩
      have hX : stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(stockOwnIterFrom_mem hγh hθ hγr hβ hx₀.1 hx₀.2 n).1],
          (stockOwnIterFrom_mem hγh hθ hγr hβ hx₀.1 hx₀.2 n).2⟩
      have hO : stockOwnIterOne γh ζ γr η β n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ n).1],
          (stockOwnIterOne_mem hγh hθ hγr hβ n).2⟩
      exact ⟨stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hH hX ih.1,
        stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hX hO ih.2⟩

/-- The lower endpoint iteration never exceeds the upper endpoint iteration. -/
theorem stockOwnIterHalf_le_stockOwnIterOne
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (n : ℕ) :
    stockOwnIterHalf γh ζ γr η β n ≤ stockOwnIterOne γh ζ γr η β n := by
  have h := (stockOwnIterFrom_mem_endpointEnvelope hγh hθ hγr hβ
    (x₀ := (1 : ℝ)) ⟨by norm_num, le_rfl⟩ n).1
  rwa [stockOwnIterFrom_one_eq] at h

/-- Every finite-time endpoint-envelope interval is positively invariant.
The lower endpoint moves up and the upper endpoint moves down, so monotonicity
alone traps every point of the interval. -/
theorem stockOwnNext_mapsTo_endpointEnvelope
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (n : ℕ) :
    MapsTo (stockOwnNext γh ζ γr η β)
      (Icc (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n))
      (Icc (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n)) := by
  intro x hx
  have hH : stockOwnIterHalf γh ζ γr η β n ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(stockOwnIterHalf_mem hγh hθ hγr hβ n).1],
      (stockOwnIterHalf_mem hγh hθ hγr hβ n).2.le⟩
  have hO : stockOwnIterOne γh ζ γr η β n ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(stockOwnIterOne_mem hγh hθ hγr hβ n).1],
      (stockOwnIterOne_mem hγh hθ hγr hβ n).2⟩
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(by linarith [hH.1, hx.1]), hx.2.trans hO.2⟩
  constructor
  · calc
      stockOwnIterHalf γh ζ γr η β n ≤ stockOwnIterHalf γh ζ γr η β (n + 1) :=
        stockOwnIterHalf_monotone hγh hθ hγr hβ (Nat.le_succ n)
      _ = stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n) :=
        stockOwnIterHalf_succ n
      _ ≤ stockOwnNext γh ζ γr η β x :=
        stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hH hxunit hx.1
  · calc
      stockOwnNext γh ζ γr η β x ≤
          stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n) :=
        stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hxunit hO hx.2
      _ = stockOwnIterOne γh ζ γr η β (n + 1) := (stockOwnIterOne_succ n).symm
      _ ≤ stockOwnIterOne γh ζ γr η β n :=
        stockOwnIterOne_antitone hγh hθ hγr hβ (Nat.le_succ n)

/-- An orbit started in any finite-time endpoint-envelope interval remains in
that same interval forever. -/
theorem stockOwnIterFrom_mem_endpointEnvelope_of_mem
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) {n : ℕ}
    (hx₀ : x₀ ∈ Icc (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnIterOne γh ζ γr η β n)) (m : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ m ∈ Icc
      (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n) := by
  induction m with
  | zero => exact hx₀
  | succ m ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_mapsTo_endpointEnvelope hγh hθ hγr hβ n ih

/-- Every physical orbit enters the `n`th endpoint envelope at time `n` and is
trapped by that fixed interval at every later time. -/
theorem stockOwnIterFrom_mem_endpointEnvelope_of_le
    {γh ζ γr η β x₀ : ℝ} {n m : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hnm : n ≤ m) :
    stockOwnIterFrom γh ζ γr η β x₀ m ∈ Icc
      (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact stockOwnIterFrom_mem_endpointEnvelope hγh hθ hγr hβ hx₀ n
  | succ m hnm ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_mapsTo_endpointEnvelope hγh hθ hγr hβ n ih

/-- The explicit endpoint-envelope intervals are nested. -/
theorem endpointEnvelope_subset_of_le
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {m n : ℕ} (hmn : m ≤ n) :
    Icc (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n) ⊆
      Icc (stockOwnIterHalf γh ζ γr η β m) (stockOwnIterOne γh ζ γr η β m) := by
  intro x hx
  exact ⟨(stockOwnIterHalf_monotone hγh hθ hγr hβ hmn).trans hx.1,
    hx.2.trans (stockOwnIterOne_antitone hγh hθ hγr hβ hmn)⟩

/-- Every fixed point lies in every finite-time endpoint envelope. -/
theorem fixedPoint_mem_endpointEnvelope
    {γh ζ γr η β x : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x) (n : ℕ) :
    x ∈ Icc (stockOwnIterHalf γh ζ γr η β n) (stockOwnIterOne γh ζ γr η β n) :=
  ⟨stockOwnIterHalf_le_of_fixedPoint hγh hθ hγr hβ hx n,
    le_stockOwnIterOne_of_fixedPoint hγh hθ hγr hβ hx n⟩

/-- The endpoint-envelope width bounds the distance between any two physical
orbits at the same finite time, uniformly in their initial points. -/
theorem dist_stockOwnIterFrom_le_endpointEnvelope_width
    {γh ζ γr η β x₀ y₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n := by
  have hx := stockOwnIterFrom_mem_endpointEnvelope hγh hθ hγr hβ hx₀ n
  have hy := stockOwnIterFrom_mem_endpointEnvelope hγh hθ hγr hβ hy₀ n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The distance from any physical orbit to any fixed point is bounded by the
same explicit endpoint-envelope width. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_endpointEnvelope_width
    {γh ζ γr η β x₀ p : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hp : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n := by
  have hx := stockOwnIterFrom_mem_endpointEnvelope hγh hθ hγr hβ hx₀ n
  have hp' := fixedPoint_mem_endpointEnvelope hγh hθ hγr hβ hp n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hp'.1, hp'.2]

/-- The endpoint-envelope width converges to the gap between the greatest and
least fixed points. -/
theorem tendsto_endpointEnvelope_width
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    Tendsto (fun n => stockOwnIterOne γh ζ γr η β n -
      stockOwnIterHalf γh ζ γr η β n) atTop
      (𝓝 (stockOwnGreatest γh ζ γr η β - stockOwnLeast γh ζ γr η β)) := by
  exact (stockOwnIterOne_tendsto hγh hθ hγr hβ).sub
    (stockOwnIterHalf_tendsto hγh hθ hγr hβ)

/-- In the unique-fixed-point regime the explicit uniform orbit bound tends to
zero, without requiring a contraction hypothesis. -/
theorem tendsto_endpointEnvelope_width_of_unique
    {γh ζ γr η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hunique : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    Tendsto (fun n => stockOwnIterOne γh ζ γr η β n -
      stockOwnIterHalf γh ζ γr η β n) atTop (𝓝 0) := by
  have hLG := (stockOwnFixedPoint_unique_iff hγh hθ hγr hβ).1 hunique
  have ht := tendsto_endpointEnvelope_width hγh hθ hγr hβ
  rw [← hLG] at ht
  simpa using ht

end SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals
