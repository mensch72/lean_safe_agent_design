import Trial.Power.OwnReference.StockOwnUniformContractionBox
import Trial.Power.OwnReference.StockOwnOrbitCauchyRates
import Trial.Power.OwnReference.StockOwnEnvelopeIntervals

/-!
# Uniform finite-time dynamics on the own-reference parameter box

`StockOwnUniformContractionBox` bounds the pointwise contraction constant on a
box by the parameter-free factor
`uniformBoxContractionFactor B ρ Θ = B * ρ * 2^Θ / (4 log 2)`.
This file iterates that single constant to obtain finite-time bounds that hold
simultaneously for every tuple in the box and every initial point in `[0,1]`:
one-step contraction, pairwise orbit separation, distance to any fixed point,
consecutive displacements, uniform stopping times, uniform Cauchy tails, shrinking
endpoint envelopes, and residual stopping certificates.  Explicit rational-box
and half-discount stopping corollaries are included.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.EnvelopeIntervals
open scoped Topology NNReal

variable {B ρ Θ γh ζ γr η β : ℝ}

/-- The box contraction factor is nonnegative for every parameter tuple in the box. -/
theorem uniformBoxContractionFactor_nonneg_of_box
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) :
    0 ≤ uniformBoxContractionFactor B ρ Θ :=
  uniformBoxContractionFactor_nonneg
    (hbox.hβ_nonneg.trans hbox.hβ_le)
    (hbox.hγr_nonneg.trans hbox.hγr_le)

/-- On the box, the pointwise contraction constant is nonnegative. -/
theorem stockOwnContractionConstant_nonneg_of_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) :
    0 ≤ stockOwnContractionConstant γh ζ γr η β :=
  stockOwnContractionConstant_nonneg hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg

/-- If the box factor is below one, the pointwise contraction constant is below one
for every tuple in the box. -/
theorem stockOwnContractionConstant_lt_one_of_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) :
    stockOwnContractionConstant γh ζ γr η β < 1 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt hq

/-- One-step distance contraction with the parameter-free box factor. -/
theorem dist_stockOwnNext_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β y) ≤
      uniformBoxContractionFactor B ρ Θ * dist x y := by
  have hKle : stockOwnContractionConstant γh ζ γr η β ≤
      uniformBoxContractionFactor B ρ Θ :=
    stockOwnContractionConstant_le_uniform_box hbox
  calc
    dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β y) ≤
        stockOwnContractionConstant γh ζ γr η β * dist x y :=
      dist_stockOwnNext_le hbox.hγh_pos hbox.hθ_pos hbox.hγr_nonneg
        hbox.hβ_nonneg hx hy
    _ ≤ uniformBoxContractionFactor B ρ Θ * dist x y :=
      mul_le_mul_of_nonneg_right hKle dist_nonneg

/-- Every two unit-interval orbits separate at most by the box factor to the `n`-th
power, uniformly over the box. -/
theorem dist_stockOwnIterFrom_pair_le_uniformBox_boxPow
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n :=
      dist_stockOwnIterFrom_pair_le_pow hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀ hy₀ n
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n :=
      pow_le_pow_left₀ hK0 hKle n

/-- The pairwise bound for two physical initial points in `[1/2,1]` improves the
initial separation from `1` to `1/2`. -/
theorem dist_stockOwnIterFrom_pair_physical_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      uniformBoxContractionFactor B ρ Θ ^ n / 2 := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  have hy₀' : y₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy₀.1], hy₀.2⟩
  have hinit : dist x₀ y₀ ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hy₀.1, hy₀.2]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ y₀ :=
      dist_stockOwnIterFrom_pair_le hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀' hy₀' n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
    _ = uniformBoxContractionFactor B ρ Θ ^ n / 2 := by ring

/-- Distance from any unit-interval orbit to any fixed point in the unit interval is
bounded by the box factor to the `n`-th power. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
  have hp := stockOwnFixedPoint_bounds hfix
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n :=
      dist_stockOwnIterFrom_fixedPoint_le_pow hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀ hp01 hfix n
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n :=
      pow_le_pow_left₀ hK0 hKle n

/-- For a physical initial point in `[1/2,1]`, the distance to any own-reference
fixed point is at most half the box power. -/
theorem dist_stockOwnIterFrom_fixedPoint_physical_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      uniformBoxContractionFactor B ρ Θ ^ n / 2 := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hp_half := stockOwnFixedPoint_ge_half hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg hfix
  have hp_upper := (stockOwnFixedPoint_bounds hfix).2
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hp_upper.le⟩
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  have hinit : dist x₀ p ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hp_half, hp_upper]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n * dist x₀ p :=
      dist_stockOwnIterFrom_fixedPoint_le hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀' hp01 hfix n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
    _ = uniformBoxContractionFactor B ρ Θ ^ n / 2 := by ring

/-- Consecutive displacements along any unit-interval orbit decay uniformly with the
box factor. -/
theorem dist_stockOwnIterFrom_succ_le_uniformBox_boxPow
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hnext0 : 0 ≤ stockOwnNext γh ζ γr η β x₀ :=
    (stockOwnNext_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) x₀).le
  have hnext1 : stockOwnNext γh ζ γr η β x₀ ≤ 1 :=
    (stockOwnNext_lt_one (γh := γh) (ζ := ζ) (γr := γr) (η := η) (β := β) x₀).le
  have hinit : dist x₀ (stockOwnNext γh ζ γr η β x₀) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hnext0, hnext1]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          dist x₀ (stockOwnNext γh ζ γr η β x₀) :=
      dist_stockOwnIterFrom_succ_le hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀ n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * 1 :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * 1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
    _ = uniformBoxContractionFactor B ρ Θ ^ n := mul_one _

/-- Consecutive displacements from a physical initial point in `[1/2,1]` are bounded
by half the box power. -/
theorem dist_stockOwnIterFrom_succ_physical_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
      uniformBoxContractionFactor B ρ Θ ^ n / 2 := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  have hnext_half : 1 / 2 ≤ stockOwnNext γh ζ γr η β x₀ := by
    simpa [stockOwnIterFrom_succ, stockOwnIterFrom_zero] using
      (stockOwnIterFrom_mem hbox.hγh_pos hbox.hθ_pos hbox.hγr_nonneg
        hbox.hβ_nonneg (x₀ := x₀) hx₀.1 hx₀.2 1).1
  have hnext_upper : stockOwnNext γh ζ γr η β x₀ ≤ 1 :=
    (stockOwnIterFrom_mem hbox.hγh_pos hbox.hθ_pos hbox.hγr_nonneg
      hbox.hβ_nonneg (x₀ := x₀) hx₀.1 hx₀.2 1).2
  have hinit : dist x₀ (stockOwnNext γh ζ γr η β x₀) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hnext_half, hnext_upper]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          dist x₀ (stockOwnNext γh ζ γr η β x₀) :=
      dist_stockOwnIterFrom_succ_le hbox.hγh_pos hbox.hθ_pos
        hbox.hγr_nonneg hbox.hβ_nonneg hx₀' n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n)
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
    _ = uniformBoxContractionFactor B ρ Θ ^ n / 2 := by ring

/-- A parameter-free residual bound: the distance to any fixed point is controlled by
the current one-step residual divided by `1 - q`. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_step_div_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) /
        (1 - uniformBoxContractionFactor B ρ Θ) := by
  have hKlt := stockOwnContractionConstant_lt_one_of_uniformBox hbox hq
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hp := stockOwnFixedPoint_bounds hfix
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_step_div
    hbox.hγh_pos hbox.hθ_pos hbox.hγr_nonneg hbox.hβ_nonneg hKlt
    hx₀ hp01 hfix n
  exact hbase.trans (div_le_div_of_nonneg_left dist_nonneg
    (sub_pos.mpr hq) (by linarith [hKle]))

/-- A box-uniform stopping certificate from an observable one-step residual: if the
residual is below `ε * (1 - q)`, the iterate is within `ε` of every fixed point. -/
theorem dist_stockOwnIterFrom_fixedPoint_lt_of_step_lt_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {x₀ p ε : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ)
    (hstep : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) <
      ε * (1 - uniformBoxContractionFactor B ρ Θ)) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_step_div_uniformBox
    hbox hq hx₀ hfix n
  have hquot : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) /
        (1 - uniformBoxContractionFactor B ρ Θ) < ε := by
    rw [div_lt_iff₀ (sub_pos.mpr hq)]
    exact hstep
  exact hbase.trans_lt hquot

/-- Under the box contraction hypothesis the fixed point is unique. -/
theorem stockOwnFixedPoint_eq_of_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {x y : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hy : stockOwnFixedPoint γh ζ γr η β y) : x = y :=
  stockOwnFixedPoint_eq_of_contraction_lt_one hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg
    (stockOwnContractionConstant_lt_one_of_uniformBox hbox hq) hx hy

/-- Under the box contraction hypothesis there exists a unique own-reference fixed
point. -/
theorem existsUnique_stockOwnFixedPoint_of_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x :=
  existsUnique_stockOwnFixedPoint_of_contraction_lt_one hbox.hγh_pos
    hbox.hζ_pos hbox.hθ_pos hbox.hγr_nonneg hbox.hβ_nonneg
    (stockOwnContractionConstant_lt_one_of_uniformBox hbox hq)

/-- Under the box contraction hypothesis the least and greatest fixed points agree. -/
theorem stockOwnExtremes_eq_of_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) :
    stockOwnLeast γh ζ γr η β = stockOwnGreatest γh ζ γr η β :=
  stockOwnExtremes_eq_of_contraction_lt_one hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg
    (stockOwnContractionConstant_lt_one_of_uniformBox hbox hq)

/-- The width of the finite-time endpoint envelope is bounded by the box factor to
the `n`-th power. -/
theorem stockOwnIterOne_sub_half_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) (n : ℕ) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hLG := stockOwnExtremes_eq_of_uniformBox hbox hq
  have hhalfK := dist_stockOwnIterHalf_le_half_mul_pow hbox.hγh_pos
    hbox.hθ_pos hbox.hγr_nonneg hbox.hβ_nonneg n
  have honeK := dist_stockOwnIterOne_le_half_mul_pow hbox.hγh_pos
    hbox.hθ_pos hbox.hγr_nonneg hbox.hβ_nonneg n
  have hhalf : dist (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnLeast γh ζ γr η β) ≤
      uniformBoxContractionFactor B ρ Θ ^ n / 2 := by
    calc
      dist (stockOwnIterHalf γh ζ γr η β n)
          (stockOwnLeast γh ζ γr η β) ≤
          stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) := hhalfK
      _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * (1 / 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
      _ = uniformBoxContractionFactor B ρ Θ ^ n / 2 := by ring
  have hone : dist (stockOwnIterOne γh ζ γr η β n)
      (stockOwnLeast γh ζ γr η β) ≤
      uniformBoxContractionFactor B ρ Θ ^ n / 2 := by
    rw [hLG]
    calc
      dist (stockOwnIterOne γh ζ γr η β n)
          (stockOwnGreatest γh ζ γr η β) ≤
          stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) := honeK
      _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * (1 / 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hKle n) (by norm_num)
      _ = uniformBoxContractionFactor B ρ Θ ^ n / 2 := by ring
  have hord := stockOwnIterHalf_le_stockOwnIterOne hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg n
  have htri := dist_triangle (stockOwnIterHalf γh ζ γr η β n)
    (stockOwnLeast γh ζ γr η β) (stockOwnIterOne γh ζ γr η β n)
  have hpair : dist (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnIterOne γh ζ γr η β n) ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
    calc
      dist (stockOwnIterHalf γh ζ γr η β n)
          (stockOwnIterOne γh ζ γr η β n) ≤
          dist (stockOwnIterHalf γh ζ γr η β n)
            (stockOwnLeast γh ζ γr η β) +
          dist (stockOwnLeast γh ζ γr η β)
            (stockOwnIterOne γh ζ γr η β n) := htri
      _ = dist (stockOwnIterHalf γh ζ γr η β n)
            (stockOwnLeast γh ζ γr η β) +
          dist (stockOwnIterOne γh ζ γr η β n)
            (stockOwnLeast γh ζ γr η β) := by
        rw [dist_comm (stockOwnLeast γh ζ γr η β)
          (stockOwnIterOne γh ζ γr η β n)]
      _ ≤ uniformBoxContractionFactor B ρ Θ ^ n / 2 +
          uniformBoxContractionFactor B ρ Θ ^ n / 2 := add_le_add hhalf hone
      _ = uniformBoxContractionFactor B ρ Θ ^ n := by ring
  have hdist_eq : dist (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnIterOne γh ζ γr η β n) =
      stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hord)]
    ring
  rwa [hdist_eq] at hpair

/-- Every physical orbit lies in the finite-time endpoint envelope, whose width is
uniformly bounded by the box factor to the `n`-th power. -/
theorem stockOwnIterFrom_mem_uniformBox_shrinkingEnvelope
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom γh ζ γr η β x₀ n ∈ Icc
        (stockOwnIterHalf γh ζ γr η β n)
        (stockOwnIterOne γh ζ γr η β n) ∧
      stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n ≤
        uniformBoxContractionFactor B ρ Θ ^ n :=
  ⟨stockOwnIterFrom_mem_endpointEnvelope hbox.hγh_pos hbox.hθ_pos
      hbox.hγr_nonneg hbox.hβ_nonneg hx₀ n,
    stockOwnIterOne_sub_half_le_uniformBox hbox hq n⟩

/-- **One stopping time works for every parameter tuple in the box, every initial
point in `[0,1]` and every fixed point.** -/
theorem exists_uniformBox_stopping_time
    {B ρ Θ : ℝ} (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (γh ζ γr η β : ℝ)
      (_hbox : UniformContractionBox B ρ Θ γh ζ γr η β),
      ∀ n ≥ N, ∀ x₀ p : ℝ, x₀ ∈ Icc (0 : ℝ) 1 →
        stockOwnFixedPoint γh ζ γr η β p →
        dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq
  refine ⟨N, ?_⟩
  intro γh ζ γr η β hbox n hn x₀ p hx₀ hfix
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hpowle : uniformBoxContractionFactor B ρ Θ ^ n ≤
      uniformBoxContractionFactor B ρ Θ ^ N :=
    pow_le_pow_of_le_one hq0 hq.le hn
  exact (dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n).trans_lt
    (lt_of_le_of_lt hpowle hN)

/-- The uniform stopping theorem in terms of the explicit box inequality
`B * ρ * 2^Θ < 4 log 2`. -/
theorem exists_uniformBox_stopping_time_of_factor_mul
    {B ρ Θ : ℝ}
    (hnum : B * ρ * (2 : ℝ) ^ Θ < 4 * Real.log 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (γh ζ γr η β : ℝ)
      (_hbox : UniformContractionBox B ρ Θ γh ζ γr η β),
      ∀ n ≥ N, ∀ x₀ p : ℝ, x₀ ∈ Icc (0 : ℝ) 1 →
        stockOwnFixedPoint γh ζ γr η β p →
        dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε :=
  exists_uniformBox_stopping_time (uniformBoxContractionFactor_lt_one hnum) hε

/-- One stopping time controls the distance to the canonical least fixed point
simultaneously over the box. -/
theorem exists_uniformBox_dist_least_lt
    {B ρ Θ : ℝ} (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (γh ζ γr η β : ℝ)
      (_hbox : UniformContractionBox B ρ Θ γh ζ γr η β),
      ∀ n ≥ N, ∀ x₀ : ℝ, x₀ ∈ Icc (0 : ℝ) 1 →
        dist (stockOwnIterFrom γh ζ γr η β x₀ n)
          (stockOwnLeast γh ζ γr η β) < ε := by
  obtain ⟨N, hN⟩ := exists_uniformBox_stopping_time hq hε
  refine ⟨N, ?_⟩
  intro γh ζ γr η β hbox n hn x₀ hx₀
  exact hN γh ζ γr η β hbox n hn x₀ _ hx₀
    (stockOwnLeast_fixedPoint hbox.hγh_pos hbox.hθ_pos
      hbox.hγr_nonneg hbox.hβ_nonneg)

/-- **A uniform Cauchy tail:** one threshold works for every orbit and every
parameter tuple in the box. -/
theorem exists_uniformBox_cauchy_tail
    {B ρ Θ : ℝ} (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (γh ζ γr η β : ℝ)
      (_hbox : UniformContractionBox B ρ Θ γh ζ γr η β),
      ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ x₀ : ℝ,
        x₀ ∈ Icc (0 : ℝ) 1 →
        dist (stockOwnIterFrom γh ζ γr η β x₀ n)
          (stockOwnIterFrom γh ζ γr η β x₀ m) < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2) hq
  refine ⟨N, ?_⟩
  intro γh ζ γr η β hbox n m hn hm x₀ hx₀
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hpfix := stockOwnLeast_fixedPoint hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg
  have hdn := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hpfix n
  have hdm := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hpfix m
  have hpn : uniformBoxContractionFactor B ρ Θ ^ n ≤
      uniformBoxContractionFactor B ρ Θ ^ N :=
    pow_le_pow_of_le_one hq0 hq.le hn
  have hpm : uniformBoxContractionFactor B ρ Θ ^ m ≤
      uniformBoxContractionFactor B ρ Θ ^ N :=
    pow_le_pow_of_le_one hq0 hq.le hm
  have htri := dist_triangle (stockOwnIterFrom γh ζ γr η β x₀ n)
    (stockOwnLeast γh ζ γr η β) (stockOwnIterFrom γh ζ γr η β x₀ m)
  have hpair : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ m) < ε := by
    calc
      dist (stockOwnIterFrom γh ζ γr η β x₀ n)
          (stockOwnIterFrom γh ζ γr η β x₀ m) ≤
          dist (stockOwnIterFrom γh ζ γr η β x₀ n)
            (stockOwnLeast γh ζ γr η β) +
          dist (stockOwnLeast γh ζ γr η β)
            (stockOwnIterFrom γh ζ γr η β x₀ m) := htri
      _ = dist (stockOwnIterFrom γh ζ γr η β x₀ n)
            (stockOwnLeast γh ζ γr η β) +
          dist (stockOwnIterFrom γh ζ γr η β x₀ m)
            (stockOwnLeast γh ζ γr η β) := by
        rw [dist_comm (stockOwnLeast γh ζ γr η β)
          (stockOwnIterFrom γh ζ γr η β x₀ m)]
      _ < ε := by
        have hnlt : uniformBoxContractionFactor B ρ Θ ^ n < ε / 2 :=
          lt_of_le_of_lt hpn hN
        have hmlt : uniformBoxContractionFactor B ρ Θ ^ m < ε / 2 :=
          lt_of_le_of_lt hpm hN
        linarith
  exact hpair

/-- An observable a priori error bound using only the first one-step residual:
the distance to any fixed point is at most `q^n` times the initial residual
divided by `1 - q`. -/
theorem dist_stockOwnIterFrom_fixedPoint_le_uniformBox_initialStepDiv
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
      uniformBoxContractionFactor B ρ Θ ^ n *
        (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
          (1 - uniformBoxContractionFactor B ρ Θ)) := by
  have hK0 := stockOwnContractionConstant_nonneg_of_uniformBox hbox
  have hKle := stockOwnContractionConstant_le_uniform_box hbox
  have hKlt := stockOwnContractionConstant_lt_one_of_uniformBox hbox hq
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hp := stockOwnFixedPoint_bounds hfix
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow_mul_initial_step_div
    hbox.hγh_pos hbox.hθ_pos hbox.hγr_nonneg hbox.hβ_nonneg hKlt
    hx₀ hp01 hfix n
  have hres0 : 0 ≤ dist x₀ (stockOwnNext γh ζ γr η β x₀) := dist_nonneg
  have hdiv : dist x₀ (stockOwnNext γh ζ γr η β x₀) /
        (1 - stockOwnContractionConstant γh ζ γr η β) ≤
      dist x₀ (stockOwnNext γh ζ γr η β x₀) /
        (1 - uniformBoxContractionFactor B ρ Θ) :=
    div_le_div_of_nonneg_left hres0 (sub_pos.mpr hq) (by linarith [hKle])
  have hpow := pow_le_pow_left₀ hK0 hKle n
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
            (1 - stockOwnContractionConstant γh ζ γr η β)) := hbase
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n *
          (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
            (1 - stockOwnContractionConstant γh ζ γr η β)) :=
      mul_le_mul_of_nonneg_right hpow
        (div_nonneg hres0 (by linarith [hKlt]))
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n *
          (dist x₀ (stockOwnNext γh ζ γr η β x₀) /
            (1 - uniformBoxContractionFactor B ρ Θ)) :=
      mul_le_mul_of_nonneg_left hdiv (pow_nonneg hq0 n)

/-- Two times of the same orbit are separated by at most `q^m + q^n`, uniformly
over the parameter box. -/
theorem dist_stockOwnIterFrom_pair_times_le_uniformBox
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (m n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ m)
        (stockOwnIterFrom γh ζ γr η β x₀ n) ≤
      uniformBoxContractionFactor B ρ Θ ^ m +
        uniformBoxContractionFactor B ρ Θ ^ n := by
  have hpfix := stockOwnLeast_fixedPoint hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg
  have hm := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hpfix m
  have hn := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hpfix n
  have htri := dist_triangle (stockOwnIterFrom γh ζ γr η β x₀ m)
    (stockOwnLeast γh ζ γr η β) (stockOwnIterFrom γh ζ γr η β x₀ n)
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ m)
        (stockOwnIterFrom γh ζ γr η β x₀ n) ≤
        dist (stockOwnIterFrom γh ζ γr η β x₀ m)
          (stockOwnLeast γh ζ γr η β) +
        dist (stockOwnLeast γh ζ γr η β)
          (stockOwnIterFrom γh ζ γr η β x₀ n) := htri
    _ = dist (stockOwnIterFrom γh ζ γr η β x₀ m)
          (stockOwnLeast γh ζ γr η β) +
        dist (stockOwnIterFrom γh ζ γr η β x₀ n)
          (stockOwnLeast γh ζ γr η β) := by
      rw [dist_comm (stockOwnLeast γh ζ γr η β)
        (stockOwnIterFrom γh ζ γr η β x₀ n)]
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ m +
        uniformBoxContractionFactor B ρ Θ ^ n := add_le_add hm hn

/-- **Physical stopping time:** one threshold works for every parameter tuple in
the box and every physical initial point in `[1/2,1]`, with the sharper half
factor. -/
theorem exists_uniformBox_physical_stopping_time
    {B ρ Θ : ℝ} (hq : uniformBoxContractionFactor B ρ Θ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (γh ζ γr η β : ℝ)
      (_hbox : UniformContractionBox B ρ Θ γh ζ γr η β),
      ∀ n ≥ N, ∀ x₀ p : ℝ, x₀ ∈ Icc (1 / 2 : ℝ) 1 →
        stockOwnFixedPoint γh ζ γr η β p →
        dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 2 * ε) hq
  refine ⟨N, ?_⟩
  intro γh ζ γr η β hbox n hn x₀ p hx₀ hfix
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hpowle : uniformBoxContractionFactor B ρ Θ ^ n ≤
      uniformBoxContractionFactor B ρ Θ ^ N :=
    pow_le_pow_of_le_one hq0 hq.le hn
  have hbound := dist_stockOwnIterFrom_fixedPoint_physical_le_uniformBox
    hbox hx₀ hfix n
  have hhalfle : uniformBoxContractionFactor B ρ Θ ^ n / 2 ≤
      uniformBoxContractionFactor B ρ Θ ^ N / 2 := by linarith
  exact hbound.trans_lt (lt_of_le_of_lt hhalfle (by linarith [hN]))

/-! ## Explicit half-discount box -/

/-- The explicit box `B = 2`, `ρ = 1/4`, `Θ = 1` has factor below `1/2`. -/
theorem uniformBoxContractionFactor_two_quarter_one_lt_half :
    uniformBoxContractionFactor 2 (1 / 4) 1 < (1 / 2 : ℝ) := by
  unfold uniformBoxContractionFactor
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hnum : (2 : ℝ) * (1 / 4) * (2 : ℝ) ^ (1 : ℝ) = 1 := by
    rw [Real.rpow_one]
    norm_num
  rw [hnum, div_lt_iff₀ hden]
  linarith

/-- For the explicit box `β ∈ [0,2]`, `γr ∈ [0,1/4]`, `η/ζ ∈ (0,1]`, the
pointwise contraction constant is strictly below `1/2`. -/
theorem stockOwnContractionConstant_lt_half_of_explicitBox
    (hbox : UniformContractionBox 2 (1 / 4) 1 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < (1 / 2 : ℝ) :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_two_quarter_one_lt_half

/-- Explicit finite-time certificate on the `B = 2`, `ρ = 1/4`, `Θ = 1` box:
after ten steps every unit-interval orbit is within `1/1000` of every fixed point. -/
theorem explicitBox_dist_lt_thousandth_of_ten
    {γh ζ γr η β x₀ p : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ 10) p < 1 / 1000 := by
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hqlt := uniformBoxContractionFactor_two_quarter_one_lt_half
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix 10
  have hpow : uniformBoxContractionFactor 2 (1 / 4) 1 ^ 10 ≤
      ((1 / 2 : ℝ) ^ 10) := pow_le_pow_left₀ hq0 hqlt.le 10
  have hone : ((1 / 2 : ℝ) ^ 10) < 1 / 1000 := by norm_num
  exact lt_of_le_of_lt (hbase.trans hpow) hone

/-- Explicit finite-time certificate on the same box: after twenty steps every
unit-interval orbit is within `1/1000000` of every fixed point. -/
theorem explicitBox_dist_lt_millionth_of_twenty
    {γh ζ γr η β x₀ p : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ 20) p < 1 / 1000000 := by
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hqlt := uniformBoxContractionFactor_two_quarter_one_lt_half
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix 20
  have hpow : uniformBoxContractionFactor 2 (1 / 4) 1 ^ 20 ≤
      ((1 / 2 : ℝ) ^ 20) := pow_le_pow_left₀ hq0 hqlt.le 20
  have hone : ((1 / 2 : ℝ) ^ 20) < 1 / 1000000 := by norm_num
  exact lt_of_le_of_lt (hbase.trans hpow) hone

/-- A concrete residual stopping certificate on the explicit box: a one-step
residual below `ε/2` certifies distance below `ε` to every fixed point. -/
theorem explicitBox_dist_lt_of_step_lt_half
    {γh ζ γr η β x₀ p ε : ℝ}
    (hbox : UniformContractionBox 2 (1 / 4) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ) (hε : 0 < ε)
    (hstep : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < ε / 2) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  have hqlt := uniformBoxContractionFactor_two_quarter_one_lt_half
  have hq1 : uniformBoxContractionFactor 2 (1 / 4) 1 < 1 :=
    hqlt.trans (by norm_num)
  apply dist_stockOwnIterFrom_fixedPoint_lt_of_step_lt_uniformBox hbox hq1
    hx₀ hfix n
  have hgap : (1 / 2 : ℝ) <
      1 - uniformBoxContractionFactor 2 (1 / 4) 1 := by linarith
  have hεhalf : ε / 2 <
      ε * (1 - uniformBoxContractionFactor 2 (1 / 4) 1) := by
    calc
      ε / 2 = ε * (1 / 2) := by ring
      _ < ε * (1 - uniformBoxContractionFactor 2 (1 / 4) 1) :=
        mul_lt_mul_of_pos_left hgap hε
  exact hstep.trans hεhalf


/-- The explicit box `B = 1`, `ρ = 1/8`, `Θ = 1` has factor below `1/8`. -/
theorem uniformBoxContractionFactor_one_eighth_one_lt_eighth :
    uniformBoxContractionFactor 1 (1 / 8) 1 < (1 / 8 : ℝ) := by
  unfold uniformBoxContractionFactor
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hnum : (1 : ℝ) * (1 / 8) * (2 : ℝ) ^ (1 : ℝ) = 1 / 4 := by
    rw [Real.rpow_one]
    norm_num
  rw [hnum, div_lt_iff₀ hden]
  linarith

/-- On the explicit box `B = 1`, `ρ = 1/8`, `Θ = 1`, seven steps put every
unit-interval orbit within one millionth of every fixed point. -/
theorem explicitEighthBox_dist_lt_millionth_of_seven
    {γh ζ γr η β x₀ p : ℝ}
    (hbox : UniformContractionBox 1 (1 / 8 : ℝ) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ 7) p < 1 / 1000000 := by
  have hq0 := uniformBoxContractionFactor_nonneg_of_box hbox
  have hqlt := uniformBoxContractionFactor_one_eighth_one_lt_eighth
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix 7
  have hpow : uniformBoxContractionFactor 1 (1 / 8 : ℝ) 1 ^ 7 ≤
      ((1 / 8 : ℝ) ^ 7) := pow_le_pow_left₀ hq0 hqlt.le 7
  have hone : ((1 / 8 : ℝ) ^ 7) < 1 / 1000000 := by norm_num
  exact lt_of_le_of_lt (hbase.trans hpow) hone

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
