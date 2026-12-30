import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The large-`ζ` boundary of the stock own-reference map

For `0 < γh < 1`, the power `γh ^ ζ` tends to zero, so the limiting
negative power is `1`, not `γh ^ (-η)`. The uniform formula uses
`max 1 γh`; for `γh ≥ 1` it reduces to the expected `γh ^ (-η)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η β x : ℝ}

/-- The limiting first negative power as `ζ → ∞`. -/
noncomputable def stockZetaInfPower (γh η : ℝ) : ℝ :=
  (max 1 γh) ^ (-η)

/-- A constant divided by `ζ` tends to zero at infinity. -/
theorem tendsto_const_div_zeta_atTop (c : ℝ) :
    Tendsto (fun ζ : ℝ => c / ζ) atTop (𝓝 0) :=
  tendsto_id.const_div_atTop c

/-- The negative exponent ratio tends to zero at infinity. -/
theorem tendsto_neg_const_div_zeta_atTop (c : ℝ) :
    Tendsto (fun ζ : ℝ => -(c / ζ)) atTop (𝓝 0) := by
  simpa using (tendsto_const_div_zeta_atTop c).neg

/-- If a positive base converges and the exponent tends to zero, the real
power tends to one. -/
theorem tendsto_rpow_of_base_tendsto_of_exponent_tendsto_zero
    {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (ha : 0 < a) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => f x ^ g x) l (𝓝 1) := by
  have hlog : Tendsto (fun x => Real.log (f x)) l (𝓝 (Real.log a)) :=
    hf.log ha.ne'
  have hmul : Tendsto (fun x => Real.log (f x) * g x) l (𝓝 0) := by
    simpa using hlog.mul hg
  have hexp : Tendsto (fun x => Real.exp (Real.log (f x) * g x)) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.tendsto_exp_nhds_zero_nhds_one.comp hmul
  refine Tendsto.congr' (f₁ := fun x => Real.exp (Real.log (f x) * g x)) ?_ hexp
  filter_upwards [(tendsto_order.1 hf).1 0 ha] with x hx
  rw [Real.rpow_def_of_pos hx]

/-- The second negative power tends to one as `ζ → ∞`. -/
theorem tendsto_two_rpow_neg_eta_div_atTop (η : ℝ) :
    Tendsto (fun ζ : ℝ => (2 : ℝ) ^ (-(η / ζ))) atTop (𝓝 1) := by
  simpa using tendsto_rpow_of_base_tendsto_of_exponent_tendsto_zero
    (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop (α := ℝ)))
    (by norm_num : (0 : ℝ) < 2) (tendsto_neg_const_div_zeta_atTop η)

/-- The first negative power has the explicit limit `(max 1 γh) ^ (-η)`. -/
theorem tendsto_stockStartCount_rpow_neg_eta_div_atTop
    (hγh : 0 < γh) (η : ℝ) :
    Tendsto (fun ζ : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ)))
      atTop (𝓝 (stockZetaInfPower γh η)) := by
  rcases lt_trichotomy γh 1 with hlt | heq | hgt
  · rw [stockZetaInfPower, max_eq_left hlt.le, Real.one_rpow]
    have hpow : Tendsto (fun ζ : ℝ => γh ^ ζ) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one γh (by linarith) hlt
    have hbase : Tendsto (fun ζ : ℝ => stockStartCount γh ζ) atTop (𝓝 1) := by
      simpa [stockStartCount] using
        (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))).add hpow
    exact tendsto_rpow_of_base_tendsto_of_exponent_tendsto_zero
      hbase zero_lt_one (tendsto_neg_const_div_zeta_atTop η)
  · subst γh
    convert tendsto_two_rpow_neg_eta_div_atTop η using 1 <;>
      norm_num [stockZetaInfPower, stockStartCount]
  · rw [stockZetaInfPower, max_eq_right hgt.le]
    have hA : Tendsto (fun ζ : ℝ => γh ^ ζ) atTop atTop :=
      tendsto_rpow_atTop_of_base_gt_one γh hgt
    have hinv : Tendsto (fun ζ : ℝ => (γh ^ ζ)⁻¹) atTop (𝓝 0) := by
      refine hA.inv_tendsto_atTop.congr' (Eventually.of_forall fun ζ => ?_)
      rfl
    have hbase : Tendsto (fun ζ : ℝ => 1 + (γh ^ ζ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))).add hinv
    have hfactor := tendsto_rpow_of_base_tendsto_of_exponent_tendsto_zero
      hbase zero_lt_one (tendsto_neg_const_div_zeta_atTop η)
    have hconst := (tendsto_const_nhds (x := γh ^ (-η))
      (f := atTop (α := ℝ))).mul hfactor
    have heq : (fun ζ : ℝ => γh ^ (-η) *
        (1 + (γh ^ ζ)⁻¹) ^ (-(η / ζ))) =ᶠ[atTop]
        (fun ζ : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
      have hζ0 : ζ ≠ 0 := ne_of_gt hζ
      have hpos : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
      have hfactorbase : 1 + γh ^ ζ = γh ^ ζ * (1 + (γh ^ ζ)⁻¹) := by
        field_simp [hpos.ne'] <;> ring
      have hpow : (γh ^ ζ) ^ (-(η / ζ)) = γh ^ (-η) := by
        rw [← Real.rpow_mul hγh.le]
        congr 1
        field_simp [hζ0]
      rw [stockStartCount, hfactorbase,
        Real.mul_rpow hpos.le (by positivity), hpow]
    simpa using Tendsto.congr' heq hconst

/-- For `γh ≥ 1`, the limiting first negative power is `γh ^ (-η)`. -/
theorem tendsto_stockStartCount_rpow_neg_eta_div_atTop_of_one_le
    (hγh : 0 < γh) (hγh1 : 1 ≤ γh) (η : ℝ) :
    Tendsto (fun ζ : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ)))
      atTop (𝓝 (γh ^ (-η))) := by
  simpa [stockZetaInfPower, max_eq_right hγh1] using
    tendsto_stockStartCount_rpow_neg_eta_div_atTop hγh η

end SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity
