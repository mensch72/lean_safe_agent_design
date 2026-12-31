import Trial.Power.OwnReference.StockOwnInvariantRegions

/-!
# Cross-tuple invariant boxes and endpoint orbit comparisons

For two pointwise ordered stock own-reference maps, a fixed point of the lower
map and a fixed point of the upper map give a common inward-endpoint interval.
The interval between the least fixed point of the lower map and the greatest
fixed point of the upper map is therefore a common trapping region, even when
all parameters and strengths differ.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CrossTupleDynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.InvariantRegions
open scoped Topology

/-- A monotone map with inward endpoint displacements sends the closed interval
between those endpoints into itself.  The endpoints need not be fixed. -/
theorem mapsTo_Icc_of_monotoneOn_inward_endpoints
    {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn F (Icc a b)) (ha : a ≤ F a) (hb : F b ≤ b) :
    MapsTo F (Icc a b) (Icc a b) := by
  intro x hx
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  constructor
  · exact ha.trans (hmono ha_mem hx hx.1)
  · exact (hmono hx hb_mem hx.2).trans hb

/-- Arbitrary-start orbits compare when both the update maps and the initial
points are ordered.  The two parameter tuples and strengths may differ. -/
theorem stockOwnIterFrom_le_of_next_le_of_start_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ y₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hxy : x₀ ≤ y₀)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ≤
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterFrom_succ]
      have hm₁ := stockOwnIterFrom_mem hγh₁ hθ₁ hγr₁ hβ₁ hx₀.1 hx₀.2 n
      have hm₂ := stockOwnIterFrom_mem hγh₂ hθ₂ hγr₂ hβ₂ hy₀.1 hy₀.2 n
      have hm₁' : stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₁.1], hm₁.2⟩
      have hm₂' : stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₂.1], hm₂.2⟩
      calc
        stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n)
            ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂
                (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n) := hnext _ hm₁'
        _ ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂
                (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ y₀ n) :=
          stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ₂ hm₁' hm₂' ih

/-- The lower endpoint orbit of the first tuple stays below the upper endpoint
orbit of the second tuple when their maps are pointwise ordered. -/
theorem stockOwnIterHalf_le_stockOwnIterOne_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnIterHalf γh₁ ζ₁ γr₁ η₁ β₁ n ≤
      stockOwnIterOne γh₂ ζ₂ γr₂ η₂ β₂ n := by
  have h := stockOwnIterFrom_le_of_next_le_of_start_le
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂
    (x₀ := (1 / 2 : ℝ)) (y₀ := (1 : ℝ)) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, le_rfl⟩ (by norm_num) hnext n
  rwa [stockOwnIterFrom_half_eq, stockOwnIterFrom_one_eq] at h

/-- A fixed point of the lower map and a fixed point of the upper map give a
common positively invariant interval for both maps. -/
theorem stockOwnNext_mapsTo_Icc_of_fixedPoints_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ a b : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ a)
    (hb : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ b)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y) :
    MapsTo (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁) (Icc a b) (Icc a b) ∧
      MapsTo (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂) (Icc a b) (Icc a b) := by
  have ha' := stockOwnFixedPoint_bounds ha
  have hb' := stockOwnFixedPoint_bounds hb
  have haunit : a ∈ Icc (0 : ℝ) 1 := ⟨ha'.1.le, ha'.2.le⟩
  have hbunit : b ∈ Icc (0 : ℝ) 1 := ⟨hb'.1.le, hb'.2.le⟩
  have hmon₁ : MonotoneOn (stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁) (Icc a b) :=
    (stockOwnNext_monotoneOn_unit hγh₁ hθ₁ hγr₁ hβ₁).mono (fun x hx =>
      ⟨haunit.1.trans hx.1, hx.2.trans hbunit.2⟩)
  have hmon₂ : MonotoneOn (stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂) (Icc a b) :=
    (stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ₂).mono (fun x hx =>
      ⟨haunit.1.trans hx.1, hx.2.trans hbunit.2⟩)
  have h₁a : a ≤ stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ a := ha.le
  have h₁b : stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ b ≤ b :=
    (hnext b hbunit).trans hb.symm.le
  have h₂a : a ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ a :=
    ha.trans_le (hnext a haunit)
  have h₂b : stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ b ≤ b := hb.symm.le
  exact ⟨mapsTo_Icc_of_monotoneOn_inward_endpoints hab hmon₁ h₁a h₁b,
    mapsTo_Icc_of_monotoneOn_inward_endpoints hab hmon₂ h₂a h₂b⟩

/-- Every orbit started in the common fixed-point interval stays in it under
both parameter tuples. -/
theorem stockOwnIterFrom_mem_Icc_of_fixedPoints_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ a b x₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh₁ ζ₁ γr₁ η₁ β₁ a)
    (hb : stockOwnFixedPoint γh₂ ζ₂ γr₂ η₂ β₂ b)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc a b) (n : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ∈ Icc a b ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀ n ∈ Icc a b := by
  have hm := stockOwnNext_mapsTo_Icc_of_fixedPoints_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hab ha hb hnext
  constructor
  · induction n with
    | zero => exact hx₀
    | succ n ih =>
        rw [stockOwnIterFrom_succ]
        exact hm.1 ih
  · induction n with
    | zero => exact hx₀
    | succ n ih =>
        rw [stockOwnIterFrom_succ]
        exact hm.2 ih

/-- The least fixed point of the lower map is below the greatest fixed point of
the upper map, without any coordinatewise parameter order. -/
theorem stockOwnLeast_le_stockOwnGreatest_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y) :
    stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁ ≤ stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂ := by
  apply le_of_tendsto_of_tendsto'
    (stockOwnIterHalf_tendsto hγh₁ hθ₁ hγr₁ hβ₁)
    (stockOwnIterOne_tendsto hγh₂ hθ₂ hγr₂ hβ₂)
  intro n
  exact stockOwnIterHalf_le_stockOwnIterOne_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext n

/-- The interval from the lower tuple's least fixed point to the upper tuple's
greatest fixed point is an explicit common trapping box for both orbits. -/
theorem stockOwnIterFrom_mem_Icc_least_greatest_across
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (hx₀ : x₀ ∈ Icc (stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁)
      (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂)) (n : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ∈
        Icc (stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁)
          (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂) ∧
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀ n ∈
        Icc (stockOwnLeast γh₁ ζ₁ γr₁ η₁ β₁)
          (stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β₂) := by
  exact stockOwnIterFrom_mem_Icc_of_fixedPoints_across
    hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂
    (stockOwnLeast_le_stockOwnGreatest_across
      hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hnext)
    (stockOwnLeast_fixedPoint hγh₁ hθ₁ hγr₁ hβ₁)
    (stockOwnGreatest_fixedPoint hγh₂ hθ₂ hγr₂ hβ₂) hnext hx₀ n

end SafeAgents.StockChain.OwnFixedPoint.CrossTupleDynamics
