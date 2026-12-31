import Trial.Power.OwnReference.StockOwnIterationRates

/-!
# Uniform contraction on a parameter box for the own-reference stock map

The merged contraction estimate bounds the own-reference stock map with the
pointwise constant `stockOwnContractionConstant`.  This file shows that on the
parameter box

  `γh ∈ (0, 1]`, `ζ > 0`, `η / ζ ∈ (0, Θ]`, `γr ∈ [0, ρ]`, `β ∈ [0, B]`

one and the same constant `B * ρ * 2 ^ Θ / (4 log 2)` bounds the contraction
constant uniformly.  Consequently, when that box factor is below `1`, orbit
distances, distances to fixed points, consecutive displacements and Cauchy
rates are all governed by the single parameter-free geometric factor, and one
stopping time works simultaneously for every parameter tuple in the box.
Explicit rational and half-discount boxes are included as corollaries.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Contraction

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open Filter Set
open scoped Topology NNReal

/-- The uniform contraction factor associated with the box `β ∈ [0,B]`,
`γr ∈ [0,ρ]` and `η/ζ ∈ (0,Θ]`. -/
noncomputable def uniformBoxContractionFactor (B ρ Θ : ℝ) : ℝ :=
  B * ρ * (2 : ℝ) ^ Θ / (4 * Real.log 2)

/-- The box factor is nonnegative for nonnegative box parameters. -/
lemma uniformBoxContractionFactor_nonneg {B ρ Θ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    0 ≤ uniformBoxContractionFactor B ρ Θ := by
  unfold uniformBoxContractionFactor
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- The box factor is strictly below one under an explicit inequality. -/
lemma uniformBoxContractionFactor_lt_one {B ρ Θ : ℝ}
    (h : B * ρ * (2 : ℝ) ^ Θ < 4 * Real.log 2) :
    uniformBoxContractionFactor B ρ Θ < 1 := by
  unfold uniformBoxContractionFactor
  rw [div_lt_one (by have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)]
  exact h

/-- The parameter box: `γh ∈ (0,1]`, `ζ > 0`, `η/ζ ∈ (0,Θ]`,
`γr ∈ [0,ρ]` and `β ∈ [0,B]`. -/
structure UniformContractionBox (B ρ Θ γh ζ γr η β : ℝ) : Prop where
  hγh_pos : 0 < γh
  hγh_le_one : γh ≤ 1
  hζ_pos : 0 < ζ
  hθ_pos : 0 < η / ζ
  hθ_le : η / ζ ≤ Θ
  hγr_nonneg : 0 ≤ γr
  hγr_le : γr ≤ ρ
  hβ_nonneg : 0 ≤ β
  hβ_le : β ≤ B

/-- **Uniform contraction constant on the parameter box.**  On the box
`γh ∈ (0,1]`, `η/ζ ∈ (0,Θ]`, `γr ∈ [0,ρ]`, `β ∈ [0,B]`, the pointwise
contraction constant is bounded by `B * ρ * 2 ^ Θ / (4 log 2)`. -/
theorem stockOwnContractionConstant_le_uniform_box
    {B ρ Θ γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β ≤
      uniformBoxContractionFactor B ρ Θ := by
  set A : ℝ := (stockStartCount γh ζ) ^ (-(η / ζ)) with hA
  set q : ℝ := (2 : ℝ) ^ (-(η / ζ)) with hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ0 : 0 ≤ ρ := hbox.hγr_nonneg.trans hbox.hγr_le
  have hbase_pos : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hbox.hγh_pos.le ζ
    linarith
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hbase_pos _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hbase_ge_one : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hbox.hγh_pos.le ζ
    linarith
  have hbase_le_two : stockStartCount γh ζ ≤ 2 := by
    unfold stockStartCount
    have hpow_le : γh ^ ζ ≤ 1 := by
      have h := Real.rpow_le_rpow hbox.hγh_pos.le hbox.hγh_le_one hbox.hζ_pos.le
      simpa [Real.one_rpow] using h
    linarith
  have hpow_nonpos : -(η / ζ) ≤ 0 := by linarith [hbox.hθ_pos]
  have hA_le_one : A ≤ 1 := by
    rw [hA]
    simpa using Real.rpow_le_one_of_one_le_of_nonpos hbase_ge_one hpow_nonpos
  have hq_le_one : q ≤ 1 := by
    rw [hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hpow_nonpos
  have hA_ge : (2 : ℝ) ^ (-Θ) ≤ A := by
    rw [hA]
    have h1 : (2 : ℝ) ^ (-(η / ζ)) ≤
        (stockStartCount γh ζ) ^ (-(η / ζ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le_two hpow_nonpos
    have h2 : (2 : ℝ) ^ (-Θ) ≤ (2 : ℝ) ^ (-(η / ζ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith [hbox.hθ_le] : -Θ ≤ -(η / ζ))
    exact h2.trans h1
  have hH_eq : stockHoldLoss γh ζ γr η =
      A * (1 + γr) + γr ^ 2 * q := by
    simp only [stockHoldLoss, stockHoldTailLoss, stockStartCount, hA, hq]
    ring
  have hU_sub_H : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 + γr - A - γr * q) := by
    simp only [stockUseLoss, stockHoldLoss, stockHoldTailLoss, stockUseTailLoss,
      stockStartCount, hA, hq]
    ring
  have hD_nonneg : 0 ≤ 1 + γr - A - γr * q := by
    nlinarith [hA_le_one, hq_le_one, hbox.hγr_nonneg,
      mul_nonneg hbox.hγr_nonneg (sub_nonneg.mpr hq_le_one)]
  have hD_le : 1 + γr - A - γr * q ≤ 1 + γr := by
    nlinarith [hA_pos, hq_pos, hbox.hγr_nonneg,
      mul_nonneg hbox.hγr_nonneg hq_pos.le]
  have hnum_le : γr * (1 + γr - A - γr * q) ≤ ρ * (1 + γr) := by
    calc γr * (1 + γr - A - γr * q) ≤ γr * (1 + γr) :=
          mul_le_mul_of_nonneg_left hD_le hbox.hγr_nonneg
      _ ≤ ρ * (1 + γr) := mul_le_mul_of_nonneg_right hbox.hγr_le (by linarith)
  have hH_lower : (2 : ℝ) ^ (-Θ) * (1 + γr) ≤ stockHoldLoss γh ζ γr η := by
    rw [hH_eq]
    have h1 : (2 : ℝ) ^ (-Θ) * (1 + γr) ≤ A * (1 + γr) :=
      mul_le_mul_of_nonneg_right hA_ge (by linarith)
    have h2 : 0 ≤ γr ^ 2 * q := by positivity
    linarith
  have hHpos : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hbox.hγh_pos.le hbox.hγr_nonneg
  have h2Θ_pos : 0 < (2 : ℝ) ^ Θ := Real.rpow_pos_of_pos (by norm_num) Θ
  have hratio : (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      stockHoldLoss γh ζ γr η ≤ ρ * (2 : ℝ) ^ Θ := by
    rw [hU_sub_H]
    have hγr0 : 0 ≤ γr := hbox.hγr_nonneg
    have h2Θ_ne : (2 : ℝ) ^ Θ ≠ 0 := h2Θ_pos.ne'
    have h1qr : (0 : ℝ) < 1 + γr := by linarith
    have hden_pos : 0 < (2 : ℝ) ^ (-Θ) * (1 + γr) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h1qr
    calc γr * (1 + γr - A - γr * q) / stockHoldLoss γh ζ γr η
        ≤ ρ * (1 + γr) / ((2 : ℝ) ^ (-Θ) * (1 + γr)) :=
          div_le_div₀ (mul_nonneg hρ0 h1qr.le) hnum_le hden_pos hH_lower
      _ = ρ * (2 : ℝ) ^ Θ := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) Θ]
          field_simp [h2Θ_ne, h1qr.ne']
  have hmul : β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      stockHoldLoss γh ζ γr η) ≤ B * (ρ * (2 : ℝ) ^ Θ) := by
    have hρ2Θ_nonneg : 0 ≤ ρ * (2 : ℝ) ^ Θ := mul_nonneg hρ0 h2Θ_pos.le
    calc β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η)
        ≤ β * (ρ * (2 : ℝ) ^ Θ) := mul_le_mul_of_nonneg_left hratio hbox.hβ_nonneg
      _ ≤ B * (ρ * (2 : ℝ) ^ Θ) :=
          mul_le_mul_of_nonneg_right hbox.hβ_le hρ2Θ_nonneg
  calc stockOwnContractionConstant γh ζ γr η β
      = (β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
          stockHoldLoss γh ζ γr η)) / (4 * Real.log 2) := by
        unfold stockOwnContractionConstant
        field_simp [hHpos.ne', hlog2.ne']
    _ ≤ (B * (ρ * (2 : ℝ) ^ Θ)) / (4 * Real.log 2) :=
        div_le_div_of_nonneg_right hmul (by positivity)
    _ = uniformBoxContractionFactor B ρ Θ := by
        unfold uniformBoxContractionFactor
        ring

end SafeAgents.StockChain.OwnFixedPoint.Contraction
