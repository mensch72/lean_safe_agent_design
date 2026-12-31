import Trial.Power.OwnReference.StockOwnRemainingDynamics
import Trial.Power.OwnReference.StockOwnComparativeStatics

/-!
# Invariant regions and orbit comparison for the stock own-reference map

Fixed endpoints make every closed interval between them positively invariant
for a monotone map.  For the stock map this applies to every pair of fixed
points, and displacement interlacing sharpens the two sides of a middle fixed
point to strictly invariant regions.  We also compare arbitrary-start orbits
(and their limits) when two parameter tuples give pointwise ordered maps.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.InvariantRegions

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Dynamics
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.RemainingDynamics
open SafeAgents.StockChain.OwnFixedPoint.DisplacementInterlacing
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open scoped Topology

/-- A monotone map with fixed endpoints sends the closed interval between
those endpoints into itself. -/
theorem mapsTo_Icc_of_monotoneOn_fixed_endpoints
    {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn F (Icc a b)) (ha : F a = a) (hb : F b = b) :
    MapsTo F (Icc a b) (Icc a b) := by
  intro x hx
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  constructor
  · simpa only [ha] using hmono ha_mem hx hx.1
  · simpa only [hb] using hmono hx hb_mem hx.2

/-- Every orbit starting between two fixed endpoints of a monotone map stays
in that closed interval. -/
theorem orbit_mem_Icc_of_monotoneOn_fixed_endpoints
    {F : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn F (Icc a b)) (ha : F a = a) (hb : F b = b)
    (hx₀ : x₀ ∈ Icc a b) (n : ℕ) :
    orbit F x₀ n ∈ Icc a b := by
  exact orbit_mem (mapsTo_Icc_of_monotoneOn_fixed_endpoints hab hmono ha hb) hx₀ n

/-- The closed interval between any two stock own-reference fixed points is
positively invariant. -/
theorem stockOwnNext_mapsTo_Icc_of_fixedPoints
    {γh ζ γr η β a b : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b) :
    MapsTo (stockOwnNext γh ζ γr η β) (Icc a b) (Icc a b) := by
  apply mapsTo_Icc_of_monotoneOn_fixed_endpoints hab _ ha.symm hb.symm
  apply (stockOwnNext_monotoneOn_unit hγh hθ hγr hβ).mono
  intro t ht
  exact ⟨(stockOwnFixedPoint_bounds ha).1.le.trans ht.1,
    ht.2.trans (stockOwnFixedPoint_bounds hb).2.le⟩

/-- Every stock orbit started between two fixed points remains between them
for all time, including the fixed endpoints themselves. -/
theorem stockOwnIterFrom_mem_Icc_of_fixedPoints
    {γh ζ γr η β a b x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b)
    (hx₀ : x₀ ∈ Icc a b) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc a b := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_mapsTo_Icc_of_fixedPoints hγh hθ hγr hβ hab ha hb ih

/-- The region below a fixed point is forward invariant for a physical stock
orbit: no iterate can cross from at most `x` to above `x`. -/
theorem stockOwnIterFrom_le_of_le_fixedPoint
    {γh ζ γr η β x x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hx₀x : x₀ ≤ x) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ≤ x := by
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hx).1.le, (stockOwnFixedPoint_bounds hx).2.le⟩
  have hfix : stockOwnNext γh ζ γr η β x = x := hx.symm
  induction n with
  | zero => exact hx₀x
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      have hm := stockOwnIterFrom_mem hγh hθ hγr hβ hx₀.1 hx₀.2 n
      have hmu : stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm.1], hm.2⟩
      have h := stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hmu hxunit ih
      rwa [hfix] at h

/-- The region above a fixed point is forward invariant for a physical stock
orbit: no iterate can cross from at least `x` to below `x`. -/
theorem fixedPoint_le_stockOwnIterFrom_of_le_fixedPoint
    {γh ζ γr η β x x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hxx₀ : x ≤ x₀) (n : ℕ) :
    x ≤ stockOwnIterFrom γh ζ γr η β x₀ n := by
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hx).1.le, (stockOwnFixedPoint_bounds hx).2.le⟩
  have hfix : stockOwnNext γh ζ γr η β x = x := hx.symm
  induction n with
  | zero => exact hxx₀
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      have hm := stockOwnIterFrom_mem hγh hθ hγr hβ hx₀.1 hx₀.2 n
      have hmu : stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm.1], hm.2⟩
      have h := stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hxunit hmu ih
      rwa [hfix] at h

/-- In the three-middle-fixed-point regime, one step starting strictly below
the middle fixed point remains strictly below it. -/
theorem stockOwnNext_lt_middle_of_lt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hx₀y : x₀ < y) :
    stockOwnNext γh ζ γr η β x₀ < y := by
  have hs := stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz
  have hx₀unit : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  have hxunit : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hx.1).1.le, (stockOwnFixedPoint_bounds hx.1).2.le⟩
  rcases lt_trichotomy x₀ x with hx₀x | hx₀x | hxx₀
  · have h := stockOwnNext_monotoneOn_unit hγh hθ hγr.le hβ.le
      hx₀unit hxunit hx₀x.le
    have hfix : stockOwnNext γh ζ γr η β x = x := hx.1.symm
    rw [hfix] at h
    exact h.trans_lt hxy
  · subst x₀
    rw [show stockOwnNext γh ζ γr η β x = x from hx.1.symm]
    exact hxy
  · have hneg := hs.1 x₀ ⟨hxx₀, hx₀y⟩
    linarith

/-- In the three-middle-fixed-point regime, one step starting strictly above
the middle fixed point remains strictly above it. -/
theorem stockOwnNext_gt_middle_of_gt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hyx₀ : y < x₀) :
    y < stockOwnNext γh ζ γr η β x₀ := by
  have hs := stockOwnNext_sub_self_interlaces_three_ordered_middleFixedPoint
    hγh hθ hγr hβ hxy hyz hx hy hz
  have hx₀unit : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  have hzunit : z ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hz.1).1.le, (stockOwnFixedPoint_bounds hz.1).2.le⟩
  rcases lt_trichotomy x₀ z with hx₀z | hx₀z | hzx₀
  · have hpos := hs.2 x₀ ⟨hyx₀, hx₀z⟩
    linarith
  · subst x₀
    rw [show stockOwnNext γh ζ γr η β z = z from hz.1.symm]
    exact hyz
  · have h := stockOwnNext_monotoneOn_unit hγh hθ hγr.le hβ.le
      hzunit hx₀unit hzx₀.le
    have hfix : stockOwnNext γh ζ γr η β z = z := hz.1.symm
    rw [hfix] at h
    exact hyz.trans_le h

/-- The strict left basin side of the middle fixed point is invariant under
every finite iterate; in particular no orbit can cross the basin boundary. -/
theorem stockOwnIterFrom_lt_middle_of_lt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hx₀y : x₀ < y) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n < y := by
  induction n with
  | zero => exact hx₀y
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_lt_middle_of_lt_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz
        (stockOwnIterFrom_mem hγh hθ hγr.le hβ.le hx₀.1 hx₀.2 n) ih

/-- The strict right basin side of the middle fixed point is invariant under
every finite iterate; in particular no orbit can cross the basin boundary. -/
theorem stockOwnIterFrom_gt_middle_of_gt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hyx₀ : y < x₀) (n : ℕ) :
    y < stockOwnIterFrom γh ζ γr η β x₀ n := by
  induction n with
  | zero => exact hyx₀
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_gt_middle_of_gt_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz
        (stockOwnIterFrom_mem hγh hθ hγr.le hβ.le hx₀.1 hx₀.2 n) ih

/-- Arbitrary-start stock orbits inherit a pointwise comparison of their two
update maps.  The initial point is shared and physical; the two parameter
tuples and strengths may otherwise be arbitrary. -/
theorem stockOwnIterFrom_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (n : ℕ) :
    stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ≤
      stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterFrom_succ]
      have hm₁ := stockOwnIterFrom_mem hγh₁ hθ₁ hγr₁ hβ₁ hx₀.1 hx₀.2 n
      have hm₂ := stockOwnIterFrom_mem hγh₂ hθ₂ hγr₂ hβ₂ hx₀.1 hx₀.2 n
      have hm₁' : stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₁.1], hm₁.2⟩
      have hm₂' : stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀ n ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hm₂.1], hm₂.2⟩
      calc
        stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n)
            ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂
                (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀ n) := hnext _ hm₁'
        _ ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂
                (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀ n) :=
          stockOwnNext_monotoneOn_unit hγh₂ hθ₂ hγr₂ hβ₂ hm₁' hm₂' ih

/-- Limits of arbitrary-start stock orbits inherit a pointwise comparison of
the two update maps. -/
theorem stockOwnOrbitLimit_le_of_next_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β₁ β₂ x₀ L₁ L₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β₁ y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β₂ y)
    (ht₁ : Tendsto (stockOwnIterFrom γh₁ ζ₁ γr₁ η₁ β₁ x₀) atTop (𝓝 L₁))
    (ht₂ : Tendsto (stockOwnIterFrom γh₂ ζ₂ γr₂ η₂ β₂ x₀) atTop (𝓝 L₂)) :
    L₁ ≤ L₂ := by
  exact le_of_tendsto_of_tendsto' ht₁ ht₂ (fun n =>
    stockOwnIterFrom_le_of_next_le hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ₁ hβ₂ hx₀ hnext n)

/-- Increasing the strength increases every arbitrary-start stock orbit. -/
theorem stockOwnIterFrom_le_of_beta_le
    {γh ζ γr η β₁ β₂ x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β₁ x₀ n ≤
      stockOwnIterFrom γh ζ γr η β₂ x₀ n := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  refine stockOwnIterFrom_le_of_next_le hγh hθ hγr hγh hθ hγr hβ₁ hβ₂ hx₀
    (fun y _ => ?_) n
  exact stockOwnNext_monotone_beta_stock hγh hθ hγr y hβ

/-- Increasing the strength cannot decrease the limit of a physical stock
orbit whenever both limits exist. -/
theorem stockOwnOrbitLimit_le_of_beta_le
    {γh ζ γr η β₁ β₂ x₀ L₁ L₂ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (ht₁ : Tendsto (stockOwnIterFrom γh ζ γr η β₁ x₀) atTop (𝓝 L₁))
    (ht₂ : Tendsto (stockOwnIterFrom γh ζ γr η β₂ x₀) atTop (𝓝 L₂)) :
    L₁ ≤ L₂ := by
  exact le_of_tendsto_of_tendsto' ht₁ ht₂ (fun n =>
    stockOwnIterFrom_le_of_beta_le hγh hθ hγr hβ₁ hβ hx₀ n)

end SafeAgents.StockChain.OwnFixedPoint.InvariantRegions
