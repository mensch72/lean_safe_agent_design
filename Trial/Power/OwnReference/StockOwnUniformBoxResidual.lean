import Trial.Power.OwnReference.StockOwnUniformContractionBox
import Trial.Power.OwnReference.StockOwnOrbitCauchyRates

/-!
# Uniform observable residual bounds on a contraction box

The pointwise orbit estimates are lifted to the single factor supplied by
`StockOwnUniformContractionBox`.  The main stopping theorem bounds consecutive
iterates without selecting a fixed point, uniformly over all parameters in the
box and all initial points in the unit interval.  A complementary a posteriori
certificate turns a sufficiently small observed residual into a fixed-point
error bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open Filter Set
open scoped Topology NNReal

/-- Two orbits separate at most with the single geometric factor for the whole
parameter box, rather than with their pointwise contraction constants. -/
theorem dist_stockOwnIterFrom_pair_le_uniformBox
    {B ρ Θ γh ζ γr η β x₀ y₀ : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β y₀ n) ≤
      uniformBoxContractionFactor B ρ Θ ^ n * dist x₀ y₀ := by
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hbox.hγh_pos hbox.hθ_pos
      hbox.hγr_nonneg hbox.hβ_nonneg
  have hpow : stockOwnContractionConstant γh ζ γr η β ^ n ≤
      uniformBoxContractionFactor B ρ Θ ^ n :=
    pow_le_pow_left₀ hK0 (stockOwnContractionConstant_le_uniform_box hbox) n
  exact (dist_stockOwnIterFrom_pair_le hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg hx₀ hy₀ n).trans
      (mul_le_mul_of_nonneg_right hpow dist_nonneg)

/-- The directly observable consecutive displacement is bounded by the uniform
box factor times the initial displacement. -/
theorem dist_stockOwnIterFrom_succ_le_uniformBox
    {B ρ Θ γh ζ γr η β x₀ : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
      uniformBoxContractionFactor B ρ Θ ^ n *
        dist x₀ (stockOwnNext γh ζ γr η β x₀) := by
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hbox.hγh_pos hbox.hθ_pos
      hbox.hγr_nonneg hbox.hβ_nonneg
  have hpow : stockOwnContractionConstant γh ζ γr η β ^ n ≤
      uniformBoxContractionFactor B ρ Θ ^ n :=
    pow_le_pow_left₀ hK0 (stockOwnContractionConstant_le_uniform_box hbox) n
  exact (dist_stockOwnIterFrom_succ_le hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg hx₀ n).trans
      (mul_le_mul_of_nonneg_right hpow dist_nonneg)

/-- A parameter-free residual majorant: every initial displacement in the unit
interval has length at most one, so the `n`-th residual is at most `q ^ n`. -/
theorem dist_stockOwnIterFrom_succ_le_uniformBox_pow
    {B ρ Θ γh ζ γr η β x₀ : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
      uniformBoxContractionFactor B ρ Θ ^ n := by
  have hB : 0 ≤ B := hbox.hβ_nonneg.trans hbox.hβ_le
  have hρ : 0 ≤ ρ := hbox.hγr_nonneg.trans hbox.hγr_le
  have hq0 : 0 ≤ uniformBoxContractionFactor B ρ Θ :=
    uniformBoxContractionFactor_nonneg hB hρ
  have hnext : stockOwnNext γh ζ γr η β x₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnNext_pos _).le, (stockOwnNext_lt_one _).le⟩
  have hinit : dist x₀ (stockOwnNext γh ζ γr η β x₀) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hnext.1, hnext.2]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
        uniformBoxContractionFactor B ρ Θ ^ n *
          dist x₀ (stockOwnNext γh ζ γr η β x₀) :=
      dist_stockOwnIterFrom_succ_le_uniformBox hbox hx₀ n
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ n * 1 :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hq0 n)
    _ = uniformBoxContractionFactor B ρ Θ ^ n := mul_one _

/-- An observable uniform-box residual certificate for the distance to any
fixed point in the unit interval. -/
theorem dist_stockOwnIterFrom_fixedPoint_lt_of_uniformBox_step_lt
    {B ρ Θ γh ζ γr η β x₀ p ε : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) (hε : 0 < ε)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (n : ℕ)
    (hstep : dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) <
        ε * (1 - uniformBoxContractionFactor B ρ Θ)) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < ε := by
  have hKle : stockOwnContractionConstant γh ζ γr η β ≤
      uniformBoxContractionFactor B ρ Θ :=
    stockOwnContractionConstant_le_uniform_box hbox
  have hK : stockOwnContractionConstant γh ζ γr η β < 1 := hKle.trans_lt hq
  apply dist_stockOwnIterFrom_fixedPoint_lt_of_step_lt hbox.hγh_pos hbox.hθ_pos
    hbox.hγr_nonneg hbox.hβ_nonneg hK hx₀ hp hfix n
  exact hstep.trans_le (mul_le_mul_of_nonneg_left (by linarith) hε.le)

/-- One finite time threshold works for the observable residual simultaneously
for every parameter tuple in the box and every unit-interval initial point. -/
theorem exists_uniformBox_stockOwnIterFrom_succ_lt
    {B ρ Θ ε : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hq : uniformBoxContractionFactor B ρ Θ < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ γh ζ γr η β x₀ : ℝ,
      UniformContractionBox B ρ Θ γh ζ γr η β → x₀ ∈ Icc (0 : ℝ) 1 →
      dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq
  have hq0 : 0 ≤ uniformBoxContractionFactor B ρ Θ :=
    uniformBoxContractionFactor_nonneg hB hρ
  refine ⟨N, ?_⟩
  intro n hn γh ζ γr η β x₀ hbox hx₀
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
        uniformBoxContractionFactor B ρ Θ ^ n :=
      dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
    _ ≤ uniformBoxContractionFactor B ρ Θ ^ N :=
      pow_le_pow_of_le_one hq0 hq.le hn
    _ < ε := hN

/-- On the explicit box `B = 1`, `ρ = 1/8`, `Θ = 1`, seven iterations give a
uniform residual below one millionth. -/
theorem dist_stockOwnIterFrom_succ_lt_millionth_of_seven_le_uniformBox
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 8 : ℝ) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 7 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 8 : ℝ) 1 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq : uniformBoxContractionFactor 1 (1 / 8 : ℝ) 1 ≤ 1 / 8 := by
    unfold uniformBoxContractionFactor
    rw [Real.rpow_one]
    have hlog : 0 < 4 * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    rw [div_le_iff₀ hlog]
    nlinarith [Real.log_two_gt_d9]
  calc
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
        (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) ≤
        uniformBoxContractionFactor 1 (1 / 8 : ℝ) 1 ^ n :=
      dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
    _ ≤ uniformBoxContractionFactor 1 (1 / 8 : ℝ) 1 ^ 7 :=
      pow_le_pow_of_le_one hq0 (hq.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hn
    _ ≤ (1 / 8 : ℝ) ^ 7 := pow_le_pow_left₀ hq0 hq 7
    _ < 1 / 1000000 := by norm_num

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
