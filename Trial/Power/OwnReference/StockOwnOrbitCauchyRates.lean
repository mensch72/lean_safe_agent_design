import Trial.Power.OwnReference.StockOwnIterationRates

/-!
# Quantitative comparison of own-reference orbits

The iteration-rate library bounds the distance from an orbit to a fixed point.
This file instead compares two arbitrary orbits, bounds consecutive displacements,
and deduces that strict contraction makes every unit-interval orbit Cauchy.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Contraction

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open Filter Set
open scoped Topology NNReal

variable {γh ζ γr η β : ℝ}

/-- Two orbits starting in the unit interval separate at most geometrically. -/
theorem dist_stockOwnIterFrom_pair_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ y₀ : ℝ} (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ y₀ := by
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterFrom_succ]
      calc
        dist (stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n))
            (stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β y₀ n)) ≤
            stockOwnContractionConstant γh ζ γr η β *
              dist (stockOwnIterFrom γh ζ γr η β x₀ n)
                (stockOwnIterFrom γh ζ γr η β y₀ n) :=
          dist_stockOwnNext_le hγh hθ hγr hβ
            (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
              (β := β) hx₀ n)
            (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
              (β := β) hy₀ n)
        _ ≤ stockOwnContractionConstant γh ζ γr η β *
            (stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ y₀) :=
          mul_le_mul_of_nonneg_left ih hK
        _ = stockOwnContractionConstant γh ζ γr η β ^ (n + 1) * dist x₀ y₀ := by
          rw [pow_succ]
          ring

/-- The pairwise orbit bound with the initial distance replaced by its
parameter-free unit-interval maximum `1`. -/
theorem dist_stockOwnIterFrom_pair_le_pow
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ y₀ : ℝ} (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n := by
  have hinit : dist x₀ y₀ ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hy₀.1, hy₀.2]
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ y₀ :=
      dist_stockOwnIterFrom_pair_le hγh hθ hγr hβ hx₀ hy₀ n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * 1 :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK n)
    _ = stockOwnContractionConstant γh ζ γr η β ^ n := mul_one _

/-- Consecutive displacements along an orbit decay geometrically, with constant
given by the directly observable initial displacement. -/
theorem dist_stockOwnIterFrom_succ_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n *
        dist x₀ (stockOwnNext γh ζ γr η β x₀) := by
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterFrom_succ, stockOwnIterFrom_succ]
      calc
        dist (stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n))
            (stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ (n + 1))) ≤
            stockOwnContractionConstant γh ζ γr η β *
              dist (stockOwnIterFrom γh ζ γr η β x₀ n)
                (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) :=
          dist_stockOwnNext_le hγh hθ hγr hβ
            (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
              (β := β) hx₀ n)
            (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
              (β := β) hx₀ (n + 1))
        _ ≤ stockOwnContractionConstant γh ζ γr η β *
            (stockOwnContractionConstant γh ζ γr η β ^ n *
              dist x₀ (stockOwnNext γh ζ γr η β x₀)) :=
          mul_le_mul_of_nonneg_left ih hK
        _ = stockOwnContractionConstant γh ζ γr η β ^ (n + 1) *
              dist x₀ (stockOwnNext γh ζ γr η β x₀) := by
          rw [pow_succ]
          ring

/-- Strict contraction makes every orbit starting in the unit interval Cauchy,
without selecting a fixed point in advance. -/
theorem cauchySeq_stockOwnIterFrom_of_contraction_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    CauchySeq (stockOwnIterFrom γh ζ γr η β x₀) := by
  apply cauchySeq_of_le_geometric (stockOwnContractionConstant γh ζ γr η β)
    (dist x₀ (stockOwnNext γh ζ γr η β x₀)) hK
  intro n
  simpa [mul_comm] using
    (dist_stockOwnIterFrom_succ_le hγh hθ hγr hβ hx₀ n)

end SafeAgents.StockChain.OwnFixedPoint.Contraction
