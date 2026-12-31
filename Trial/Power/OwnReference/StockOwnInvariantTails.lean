import Trial.Power.OwnReference.StockOwnInvariantRegions

/-!
# Tail invariance for the stock own-reference iteration

The invariant-region theorems apply from time zero.  This file records the
iterate-addition identity and upgrades fixed-point intervals and the strict
sides of a middle fixed point to invariance after an arbitrary entrance time.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.InvariantTails

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.InvariantRegions

/-- Iterating for `m + n` steps is iterating the `m`-step iterate for `n`
further steps. -/
theorem stockOwnIterFrom_add (γh ζ γr η β x₀ : ℝ) (m n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ (m + n) =
      stockOwnIterFrom γh ζ γr η β
        (stockOwnIterFrom γh ζ γr η β x₀ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, stockOwnIterFrom_succ, stockOwnIterFrom_succ, ih]

/-- Once a stock orbit enters the closed interval between two fixed points,
every later iterate remains in that interval. -/
theorem stockOwnIterFrom_mem_Icc_of_le_of_mem_fixedPoints
    {γh ζ γr η β a b x₀ : ℝ} {n m : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hab : a ≤ b)
    (ha : stockOwnFixedPoint γh ζ γr η β a)
    (hb : stockOwnFixedPoint γh ζ γr η β b)
    (hn : stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc a b) (hnm : n ≤ m) :
    stockOwnIterFrom γh ζ γr η β x₀ m ∈ Icc a b := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m hnm ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_mapsTo_Icc_of_fixedPoints hγh hθ hγr hβ hab ha hb ih

/-- The interval bounded by the least and greatest own-reference fixed points
is an explicit trapping region for every orbit started in it. -/
theorem stockOwnIterFrom_mem_Icc_extremes
    {γh ζ γr η β x₀ : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (stockOwnLeast γh ζ γr η β)
      (stockOwnGreatest γh ζ γr η β)) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc
      (stockOwnLeast γh ζ γr η β) (stockOwnGreatest γh ζ γr η β) := by
  refine stockOwnIterFrom_mem_Icc_of_fixedPoints hγh hθ hγr hβ ?_
    (stockOwnLeast_fixedPoint hγh hθ hγr hβ)
    (stockOwnGreatest_fixedPoint hγh hθ hγr hβ) hx₀ n
  exact stockOwnLeast_le_of_fixedPoint hγh hθ hγr hβ
    (stockOwnGreatest_fixedPoint hγh hθ hγr hβ)

/-- After any entrance time, the strict left side of the middle fixed point
remains strictly invariant in the three-fixed-point regime. -/
theorem stockOwnIterFrom_lt_middle_of_le_of_lt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ} {n m : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hn : stockOwnIterFrom γh ζ γr η β x₀ n < y) (hnm : n ≤ m) :
    stockOwnIterFrom γh ζ γr η β x₀ m < y := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m hnm ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_lt_middle_of_lt_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz
        (stockOwnIterFrom_mem hγh hθ hγr.le hβ.le hx₀.1 hx₀.2 m) ih

/-- After any entrance time, the strict right side of the middle fixed point
remains strictly invariant in the three-fixed-point regime. -/
theorem stockOwnIterFrom_gt_middle_of_le_of_gt_of_three_ordered_middleFixedPoint
    {γh ζ γr η β x y z x₀ : ℝ} {n m : ℕ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (hβ : 0 < β)
    (hxy : x < y) (hyz : y < z)
    (hx : stockOwnMiddleFixedPoint γh ζ γr η β x)
    (hy : stockOwnMiddleFixedPoint γh ζ γr η β y)
    (hz : stockOwnMiddleFixedPoint γh ζ γr η β z)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hn : y < stockOwnIterFrom γh ζ γr η β x₀ n) (hnm : n ≤ m) :
    y < stockOwnIterFrom γh ζ γr η β x₀ m := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m hnm ih =>
      rw [stockOwnIterFrom_succ]
      exact stockOwnNext_gt_middle_of_gt_of_three_ordered_middleFixedPoint
        hγh hθ hγr hβ hxy hyz hx hy hz
        (stockOwnIterFrom_mem hγh hθ hγr.le hβ.le hx₀.1 hx₀.2 m) ih

end SafeAgents.StockChain.OwnFixedPoint.InvariantTails
