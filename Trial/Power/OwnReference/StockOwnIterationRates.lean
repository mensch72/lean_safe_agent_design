import Trial.Power.OwnReference.StockOwnContraction

/-!
# Geometric iteration estimates from an arbitrary initial point

The contraction estimates in `StockOwnContraction` are specialised there to the
iterations from `1/2` and `1`.  This file extends them to every initial point of
`[0,1]`, and adds residual-based error bounds which do not require knowing the
fixed point in advance.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Contraction

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open Filter Set
open scoped Topology NNReal

variable {γh ζ γr η β : ℝ}

/-- Every orbit starting in the unit interval stays in the unit interval. -/
theorem stockOwnIterFrom_mem_unit {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simpa using hx₀
  | succ n _ =>
      rw [stockOwnIterFrom_succ]
      exact ⟨(stockOwnNext_pos _).le, (stockOwnNext_lt_one _).le⟩

/-- Geometric error bound for an arbitrary orbit and an arbitrary fixed point
in the unit interval. -/
theorem dist_stockOwnIterFrom_fixedPoint_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ p := by
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterFrom_succ]
      calc
        dist (stockOwnNext γh ζ γr η β (stockOwnIterFrom γh ζ γr η β x₀ n)) p ≤
            stockOwnContractionConstant γh ζ γr η β *
              dist (stockOwnIterFrom γh ζ γr η β x₀ n) p :=
          dist_stockOwnNext_fixedPoint_le hγh hθ hγr hβ
            (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
              (β := β) hx₀ n) hp hfix
        _ ≤ stockOwnContractionConstant γh ζ γr η β *
            (stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ p) :=
          mul_le_mul_of_nonneg_left ih hK
        _ = stockOwnContractionConstant γh ζ γr η β ^ (n + 1) * dist x₀ p := by
          rw [pow_succ]
          ring

/-- An a posteriori error bound: the distance to a fixed point is controlled by
the current one-step residual, with no knowledge of that fixed point needed on
the right-hand side. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_step_div
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) /
        (1 - stockOwnContractionConstant γh ζ γr η β) := by
  have hone := dist_stockOwnNext_fixedPoint_le hγh hθ hγr hβ
    (stockOwnIterFrom_mem_unit (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) hx₀ n) hp hfix
  rw [← stockOwnIterFrom_succ] at hone
  rw [le_div_iff₀ (sub_pos.mpr hK)]
  have htri := dist_triangle (stockOwnIterFrom γh ζ γr η β x₀ n)
    (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) p
  nlinarith

/-- A completely observable a priori bound in terms of the initial one-step
residual rather than the unknown initial distance to the fixed point. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_pow_mul_initial_step_div
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      stockOwnContractionConstant γh ζ γr η β ^ n *
        (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
          (1 - stockOwnContractionConstant γh ζ γr η β)) := by
  have hinit : dist x₀ p ≤
      dist x₀ (stockOwnNext γh ζ γr η β x₀) /
        (1 - stockOwnContractionConstant γh ζ γr η β) := by
    have h := dist_stockOwnIterFrom_fixedPoint_le_step_div hγh hθ hγr hβ hK
      hx₀ hp hfix 0
    simpa using h
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ p :=
      dist_stockOwnIterFrom_fixedPoint_le hγh hθ hγr hβ hx₀ hp hfix n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n *
        (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
          (1 - stockOwnContractionConstant γh ζ γr η β)) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)

/-- Under strict contraction every orbit starting in `[0,1]` converges
geometrically to every fixed point in that interval. -/
theorem tendsto_stockOwnIterFrom_fixedPoint_of_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    Tendsto (stockOwnIterFrom γh ζ γr η β x₀) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_stockOwnIterFrom_fixedPoint_le hγh hθ hγr hβ hx₀ hp hfix n) ?_
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK
  simpa using hpow.mul_const (dist x₀ p)

/-- Strict contraction forces any two own-reference fixed points to coincide. -/
theorem stockOwnFixedPoint_eq_of_contraction_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x y : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) : x = y := by
  have hxmem : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hx).1.le, (stockOwnFixedPoint_bounds hx).2.le⟩
  have hymem : y ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hy).1.le, (stockOwnFixedPoint_bounds hy).2.le⟩
  have h := dist_stockOwnNext_fixedPoint_le hγh hθ hγr hβ hxmem hymem hy
  have hx' : x = stockOwnNext γh ζ γr η β x := hx
  rw [← hx'] at h
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  have hprod : 0 ≤ (1 - stockOwnContractionConstant γh ζ γr η β) * dist x y :=
    mul_nonneg (by linarith) dist_nonneg
  have hzero : dist x y = 0 := by nlinarith
  exact dist_eq_zero.mp hzero

/-- Under strict contraction the least and greatest fixed points coincide. -/
theorem stockOwnExtremes_eq_of_contraction_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1) :
    stockOwnLeast γh ζ γr η β = stockOwnGreatest γh ζ γr η β :=
  stockOwnFixedPoint_eq_of_contraction_lt_one hγh hθ hγr hβ hK
    (stockOwnLeast_fixedPoint hγh hθ hγr hβ)
    (stockOwnGreatest_fixedPoint hγh hθ hγr hβ)

/-- Existence and uniqueness under the explicit strict-contraction criterion. -/
theorem existsUnique_stockOwnFixedPoint_of_contraction_lt_one
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  obtain ⟨x, hx, _, _⟩ := exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
  refine ⟨x, hx, fun y hy => ?_⟩
  exact stockOwnFixedPoint_eq_of_contraction_lt_one hγh hθ hγr hβ hK hy hx

/-- The arbitrary-start geometric bound with the initial distance replaced by
its parameter-free unit-interval maximum `1`. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_pow
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p : ℝ} (hβ : 0 ≤ β) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      stockOwnContractionConstant γh ζ γr η β ^ n := by
  have hinit : dist x₀ p ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hp.1, hp.2]
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ p :=
      dist_stockOwnIterFrom_fixedPoint_le hγh hθ hγr hβ hx₀ hp hfix n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * 1 :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)
    _ = stockOwnContractionConstant γh ζ γr η β ^ n := mul_one _

/-- A rigorous stopping certificate: if the current one-step residual is less
than `ε * (1 - q)`, then the current iterate is within `ε` of the fixed point. -/
theorem dist_stockOwnIterFrom_fixedPoint_lt_of_step_lt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x₀ p ε : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ)
    (hstep : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) <
        ε * (1 - stockOwnContractionConstant γh ζ γr η β)) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  apply (dist_stockOwnIterFrom_fixedPoint_le_step_div hγh hθ hγr hβ hK
    hx₀ hp hfix n).trans_lt
  exact (div_lt_iff₀ (sub_pos.mpr hK)).2 hstep

/-- One stopping time works uniformly for every initial point and every fixed
point in the unit interval. -/
theorem exists_stockOwnIterFrom_dist_lt_of_contraction_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β ε : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x₀ p : ℝ, x₀ ∈ Icc (0 : ℝ) 1 → p ∈ Icc (0 : ℝ) 1 →
      stockOwnFixedPoint γh ζ γr η β p →
      dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hK
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  refine ⟨N, fun n hn x₀ p hx₀ hp hfix => ?_⟩
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n :=
      dist_stockOwnIterFrom_fixedPoint_le_pow hγh hθ hγr hβ hx₀ hp hfix n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ N :=
      pow_le_pow_of_le_one hK0 hK.le hn
    _ < ε := hN

end SafeAgents.StockChain.OwnFixedPoint.Contraction
