import Trial.Power.OwnReference.StockOwnCrossTupleDynamics
import Trial.Power.OwnReference.StockOwnEnvelopeIntervals

/-!
# Finite-time cross-tuple endpoint envelopes

For two pointwise ordered stock own-reference maps, the lower tuple's iteration
from `1/2` and the upper tuple's iteration from `1` form a common trapping
envelope.  This refines the fixed-point cross-tuple box by explicit finite-time
intervals and compares the two endpoint orbits separately.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CrossTupleEnvelopeIntervals

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleDynamics
open scoped Topology

/-- The lower endpoint orbits of two pointwise ordered maps are ordered. -/
theorem stockOwnIterHalf_le_stockOwnIterHalf_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n ≤
      stockOwnIterHalf γh₂ ζ₂ γr₂ η₂ β₂ n := by
  have h := stockOwnIterFrom_le_of_next_le_of_start_le
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂
    (x₀ := (1 / 2 : ℝ)) (y₀ := (1 / 2 : ℝ))
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ le_rfl hnext n
  rwa [stockOwnIterFrom_half_eq, stockOwnIterFrom_half_eq] at h

/-- The upper endpoint orbits of two pointwise ordered maps are ordered. -/
theorem stockOwnIterOne_le_stockOwnIterOne_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnIterOne γh₁ ζ₁ γr₁ η₁ β₁ n ≤
      stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n := by
  have h := stockOwnIterFrom_le_of_next_le_of_start_le
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂
    (x₀ := (1 : ℝ)) (y₀ := (1 : ℝ))
    ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ le_rfl hnext n
  rwa [stockOwnIterFrom_one_eq, stockOwnIterFrom_one_eq] at h

/-- The finite-time interval from the lower tuple's lower endpoint orbit to the
upper tuple's upper endpoint orbit is positively invariant under both maps. -/
theorem stockOwnNext_mapsTo_crossEndpointEnvelope
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    MapsTo (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁)
        (Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n))
        (Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) ∧
      MapsTo (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂)
        (Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n))
        (Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) := by
  let L := stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n
  let U := stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n
  change MapsTo (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁) (Icc L U) (Icc L U) ∧
    MapsTo (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂) (Icc L U) (Icc L U)
  have hLunit : L ∈ Icc (0 : ℝ) 1 := by
    dsimp [L]
    exact ⟨by linarith [(stockOwnIterHalf_mem hγh₁ hθ₁ hγr₁ hβ₁ n).1],
      (stockOwnIterHalf_mem hγh₁ hθ₁ hγr₁ hβ₁ n).2.le⟩
  have hUunit : U ∈ Icc (0 : ℝ) 1 := by
    dsimp [U]
    exact ⟨by linarith [(stockOwnIterOne_mem hγh₂ hθ₂ hγr₂ hβ₂ n).1],
      (stockOwnIterOne_mem hγh₂ hθ₂ hγr₂ hβ₂ n).2⟩
  have hLU : L ≤ U := by
    dsimp [L, U]
    exact stockOwnIterHalf_le_stockOwnIterOne_across
      hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
  have hsub : Icc L U ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hLunit.1.trans hx.1, hx.2.trans hUunit.2⟩
  have hmono₁ : MonotoneOn (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁) (Icc L U) :=
    (stockOwnNext_monotoneOn_unit hγh₁ hθ₁ hγr₁ hβ₁).mono hsub
  have hmono₂ : MonotoneOn (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂) (Icc L U) :=
    (stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ₂).mono hsub
  have hLstep₁ : L ≤ stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ L := by
    calc
      L ≤ stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ (n + 1) := by
        dsimp [L]
        exact stockOwnIterHalf_monotone hγh₁ hθ₁ hγr₁ hβ₁ (Nat.le_succ n)
      _ = stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ L := by
        rw [stockOwnIterHalf_succ]
  have hUstep₁ : stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ U ≤ U := by
    calc
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ U ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ U :=
        hnext U hUunit
      _ = stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ (n + 1) := by
        rw [stockOwnIterOne_succ]
      _ ≤ U := by
        dsimp [U]
        exact stockOwnIterOne_antitone hγh₂ hθ₂ hγr₂ hβ₂ (Nat.le_succ n)
  have hLstep₂ : L ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ L :=
    hLstep₁.trans (hnext L hLunit)
  have hUstep₂ : stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ U ≤ U := by
    calc
      stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ U =
          stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ (n + 1) := by
        rw [stockOwnIterOne_succ]
      _ ≤ U := by
        dsimp [U]
        exact stockOwnIterOne_antitone hγh₂ hθ₂ hγr₂ hβ₂ (Nat.le_succ n)
  exact ⟨mapsTo_Icc_of_monotoneOn_inward_endpoints hLU hmono₁ hLstep₁ hUstep₁,
    mapsTo_Icc_of_monotoneOn_inward_endpoints hLU hmono₂ hLstep₂ hUstep₂⟩

/-- At time `n`, every pair of physical orbits lies in the `n`th cross-tuple
endpoint envelope, with independent initial points. -/
theorem stockOwnIterFrom_mem_crossEndpointEnvelope_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) := by
  have h₁ := stockOwnIterFrom_mem_endpointEnvelope hγh₁ hθ₁ hγr₁ hβ₁ hx₀ n
  have h₂ := stockOwnIterFrom_mem_endpointEnvelope hγh₂ hθ₂ hγr₂ hβ₂ hy₀ n
  have hL := stockOwnIterHalf_le_stockOwnIterHalf_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
  have hU := stockOwnIterOne_le_stockOwnIterOne_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
  exact ⟨⟨h₁.1, h₁.2.trans hU⟩, ⟨hL.trans h₂.1, h₂.2⟩⟩

/-- Both orbits started in a finite-time cross-tuple envelope remain in that
same interval forever. -/
theorem stockOwnIterFrom_mem_crossEndpointEnvelope_of_mem_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    {n : ℕ}
    (hx₀ : x₀ ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
      (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n))
    (hy₀ : y₀ ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
      (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n)) (m : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ m ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ m ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) := by
  have hm := stockOwnNext_mapsTo_crossEndpointEnvelope
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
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

/-- Every pair of physical orbits enters the `n`th cross-tuple envelope at time
`n` and stays in that fixed interval at every later time. -/
theorem stockOwnIterFrom_mem_crossEndpointEnvelope_of_le_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ} {n m : ℕ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hnm : n ≤ m) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ m ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ m ∈
        Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
          (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) := by
  induction m, hnm using Nat.le_induction with
  | base =>
      exact stockOwnIterFrom_mem_crossEndpointEnvelope_across
        hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext hx₀ hy₀ n
  | succ m hnm ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterFrom_succ]
      have hm := stockOwnNext_mapsTo_crossEndpointEnvelope
        hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n
      exact ⟨hm.1 ih.1, hm.2 ih.2⟩

/-- The finite-time cross-tuple endpoint envelopes are nested. -/
theorem crossEndpointEnvelope_subset_of_le_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {m n : ℕ} (hmn : m ≤ n) :
    Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
        (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) ⊆
      Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ m)
        (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ m) := by
  intro x hx
  exact ⟨(stockOwnIterHalf_monotone hγh₁ hθ₁ hγr₁ hβ₁ hmn).trans hx.1,
    hx.2.trans (stockOwnIterOne_antitone hγh₂ hθ₂ hγr₂ hβ₂ hmn)⟩

/-- Every fixed point of the lower tuple lies in every cross-tuple envelope. -/
theorem fixedPoint_mem_crossEndpointEnvelope_left
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ x) (n : ℕ) :
    x ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
      (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) := by
  have h := fixedPoint_mem_endpointEnvelope hγh₁ hθ₁ hγr₁ hβ₁ hx n
  exact ⟨h.1, h.2.trans (stockOwnIterOne_le_stockOwnIterOne_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n)⟩

/-- Every fixed point of the upper tuple lies in every cross-tuple envelope. -/
theorem fixedPoint_mem_crossEndpointEnvelope_right
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ x) (n : ℕ) :
    x ∈ Icc (stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n)
      (stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n) := by
  have h := fixedPoint_mem_endpointEnvelope hγh₂ hθ₂ hγr₂ hβ₂ hx n
  exact ⟨(stockOwnIterHalf_le_stockOwnIterHalf_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n).trans h.1, h.2⟩

/-- The cross-tuple envelope width bounds the distance between any two physical
orbits, even when their maps and initial points differ. -/
theorem dist_stockOwnIterFrom_le_crossEndpointEnvelope_width_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n)
        (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n) ≤
      stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
        stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n := by
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext hx₀ hy₀ n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

/-- The cross-tuple envelope width converges to the gap from the lower tuple's
least fixed point to the upper tuple's greatest fixed point. -/
theorem tendsto_crossEndpointEnvelope_width_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    Tendsto (fun n => stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n -
      stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n) atTop
      (𝓝 (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ -
        stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁)) := by
  exact (stockOwnIterOne_tendsto hγh₂ hθ₂ hγr₂ hβ₂).sub
    (stockOwnIterHalf_tendsto hγh₁ hθ₁ hγr₁ hβ₁)

end SafeAgents.StockChain.OwnFixedPoint.CrossTupleEnvelopeIntervals
