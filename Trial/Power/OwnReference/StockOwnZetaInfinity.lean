import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnSoftComparison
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
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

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

/-- The limiting hold-tail loss. -/
noncomputable def stockZetaInfHoldTailLoss (γh γr η : ℝ) : ℝ :=
  stockZetaInfPower γh η + γr

/-- The limiting full hold loss, expanded as a polynomial in `γr`. -/
noncomputable def stockZetaInfHoldLoss (γh γr η : ℝ) : ℝ :=
  stockZetaInfPower γh η * (1 + γr) + γr ^ 2

/-- The limiting full use loss. -/
noncomputable def stockZetaInfUseLoss (γh γr η : ℝ) : ℝ :=
  stockZetaInfPower γh η + γr + γr ^ 2

/-- The limiting own loss at hold probability `x`. -/
noncomputable def stockZetaInfOwnLoss (γh γr η x : ℝ) : ℝ :=
  x * stockZetaInfHoldLoss γh γr η + (1 - x) * stockZetaInfUseLoss γh γr η

/-- The limiting own reference. -/
noncomputable def stockZetaInfOwnRef (γh γr η x : ℝ) : ℝ :=
  -Real.logb 2 (stockZetaInfOwnLoss γh γr η x)

/-- The limiting hold continuation power. -/
noncomputable def stockZetaInfHoldAfter (γh γr η : ℝ) : ℝ :=
  -Real.logb 2 (stockZetaInfHoldTailLoss γh γr η)

/-- The limiting own-reference map in logistic-gap form. -/
noncomputable def stockZetaInfNext (γh γr η β x : ℝ) : ℝ :=
  stockLogistic (β * stockRefGap (stockZetaInfOwnRef γh γr η x)
    (stockZetaInfHoldAfter γh γr η) (stockUseAfter γr))

/-- The limiting scalar fixed-point equation. -/
def stockZetaInfFixedPoint (γh γr η β x : ℝ) : Prop :=
  x = stockZetaInfNext γh γr η β x

/-- The limiting first negative power is strictly positive. -/
theorem stockZetaInfPower_pos (γh η : ℝ) : 0 < stockZetaInfPower γh η := by
  apply Real.rpow_pos_of_pos
  exact zero_lt_one.trans_le (le_max_left _ _)

/-- The limiting hold-tail loss is positive for nonnegative discounting. -/
theorem stockZetaInfHoldTailLoss_pos (γh η : ℝ) (hγr : 0 ≤ γr) :
    0 < stockZetaInfHoldTailLoss γh γr η := by
  exact add_pos_of_pos_of_nonneg (stockZetaInfPower_pos γh η) hγr

/-- The limiting full hold loss is positive for nonnegative discounting. -/
theorem stockZetaInfHoldLoss_pos (γh η : ℝ) (hγr : 0 ≤ γr) :
    0 < stockZetaInfHoldLoss γh γr η := by
  unfold stockZetaInfHoldLoss
  exact add_pos_of_pos_of_nonneg
    (mul_pos (stockZetaInfPower_pos γh η) (by linarith)) (sq_nonneg γr)

/-- The limiting full use loss is positive for nonnegative discounting. -/
theorem stockZetaInfUseLoss_pos (γh η : ℝ) (hγr : 0 ≤ γr) :
    0 < stockZetaInfUseLoss γh γr η := by
  unfold stockZetaInfUseLoss
  have hs := stockZetaInfPower_pos γh η
  nlinarith [sq_nonneg γr]

/-- The limiting own loss is positive on the closed unit interval. -/
theorem stockZetaInfOwnLoss_pos (γh η : ℝ) (hγr : 0 ≤ γr)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < stockZetaInfOwnLoss γh γr η x := by
  unfold stockZetaInfOwnLoss
  rcases hx.1.eq_or_lt with hx0 | hxpos
  · subst x
    simpa using stockZetaInfUseLoss_pos γh η hγr
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hxpos (stockZetaInfHoldLoss_pos γh η hγr))
      (mul_nonneg (sub_nonneg.mpr hx.2) (stockZetaInfUseLoss_pos γh η hγr).le)

/-- The hold-tail loss tends to `s + γr`. -/
theorem tendsto_stockHoldTailLoss_atTop (hγh : 0 < γh) (η γr : ℝ) :
    Tendsto (fun ζ : ℝ => stockHoldTailLoss γh ζ γr η) atTop
      (𝓝 (stockZetaInfHoldTailLoss γh γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_atTop hγh η
  have hC := tendsto_two_rpow_neg_eta_div_atTop η
  have h := hS.add (Filter.Tendsto.const_mul γr hC)
  simpa only [stockHoldTailLoss, stockZetaInfHoldTailLoss, mul_one] using h

/-- The full hold loss tends to `s * (1 + γr) + γr²`. -/
theorem tendsto_stockHoldLoss_atTop (hγh : 0 < γh) (η γr : ℝ) :
    Tendsto (fun ζ : ℝ => stockHoldLoss γh ζ γr η) atTop
      (𝓝 (stockZetaInfHoldLoss γh γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_atTop hγh η
  have hC := tendsto_two_rpow_neg_eta_div_atTop η
  have htail := hS.add (Filter.Tendsto.const_mul γr hC)
  have h := hS.add (Filter.Tendsto.const_mul γr htail)
  convert h using 1 <;> simp [stockHoldLoss, stockHoldTailLoss,
    stockZetaInfHoldLoss, stockZetaInfHoldTailLoss] <;> ring

/-- The full use loss tends to `s + γr + γr²`. -/
theorem tendsto_stockUseLoss_atTop (hγh : 0 < γh) (η γr : ℝ) :
    Tendsto (fun ζ : ℝ => stockUseLoss γh ζ γr η) atTop
      (𝓝 (stockZetaInfUseLoss γh γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_atTop hγh η
  have h := hS.add (tendsto_const_nhds (x := γr * (1 + γr)))
  convert h using 1 <;> simp [stockUseLoss, stockUseTailLoss,
    stockZetaInfUseLoss] <;> ring

/-- The mixed own loss tends to the corresponding convex combination. -/
theorem tendsto_stockOwnLoss_atTop (hγh : 0 < γh) (η γr x : ℝ) :
    Tendsto (fun ζ : ℝ => stockOwnLoss γh ζ γr η x) atTop
      (𝓝 (stockZetaInfOwnLoss γh γr η x)) := by
  have hH := tendsto_stockHoldLoss_atTop hγh η γr
  have hU := tendsto_stockUseLoss_atTop hγh η γr
  have h := (Filter.Tendsto.const_mul x hH).add
    (Filter.Tendsto.const_mul (1 - x) hU)
  simpa only [stockOwnLoss, stockZetaInfOwnLoss] using h

/-- The hold continuation power converges to its explicit logarithmic limit. -/
theorem tendsto_stockHoldAfter_atTop (hγh : 0 < γh) (hγr : 0 ≤ γr) (η : ℝ) :
    Tendsto (fun ζ : ℝ => stockHoldAfter γh ζ γr η) atTop
      (𝓝 (stockZetaInfHoldAfter γh γr η)) := by
  have h := (tendsto_stockHoldTailLoss_atTop hγh η γr).logb (b := 2)
    (stockZetaInfHoldTailLoss_pos γh η hγr).ne'
  simpa only [stockHoldAfter, stockZetaInfHoldAfter] using h.neg

/-- On the unit interval, the own reference converges to its explicit limit. -/
theorem tendsto_stockOwnRef_atTop (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (η : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun ζ : ℝ => stockOwnRef γh ζ γr η x) atTop
      (𝓝 (stockZetaInfOwnRef γh γr η x)) := by
  have h := (tendsto_stockOwnLoss_atTop hγh η γr x).logb (b := 2)
    (stockZetaInfOwnLoss_pos γh η hγr hx).ne'
  simpa only [stockOwnRef, stockZetaInfOwnRef] using h.neg

/-- Continuity of the logistic probability, proved directly from its formula. -/
theorem continuous_stockLogistic_aux : Continuous stockLogistic := by
  unfold stockLogistic
  exact continuous_const.div
    (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun x => by
      change 1 + Real.exp (-x) ≠ 0
      positivity)

/-- Pointwise convergence of the own-reference map on the unit interval. -/
theorem tendsto_stockOwnNext_atTop (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (η β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun ζ : ℝ => stockOwnNext γh ζ γr η β x) atTop
      (𝓝 (stockZetaInfNext γh γr η β x)) := by
  have href := tendsto_stockOwnRef_atTop hγh hγr η hx
  have hhold := tendsto_stockHoldAfter_atTop hγh hγr η
  have hgap : Tendsto
      (fun ζ : ℝ => stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) atTop
      (𝓝 (stockRefGap (stockZetaInfOwnRef γh γr η x)
        (stockZetaInfHoldAfter γh γr η) (stockUseAfter γr))) := by
    unfold stockRefGap
    exact (tendsto_const_nhds.max (href.sub tendsto_const_nhds)).sub
      (tendsto_const_nhds.max (href.sub hhold))
  have harg := Filter.Tendsto.const_mul β hgap
  have hlog : Tendsto
      (fun ζ : ℝ => stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr))) atTop
      (𝓝 (stockZetaInfNext γh γr η β x)) := by
    exact (continuous_stockLogistic_aux.tendsto _).comp harg
  simpa only [stockOwnNext_eq_stockLogistic_gap] using hlog

/-- The fixed-point residual converges to the limiting residual. -/
theorem tendsto_stockOwnNext_sub_self_atTop (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (η β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun ζ : ℝ => stockOwnNext γh ζ γr η β x - x) atTop
      (𝓝 (stockZetaInfNext γh γr η β x - x)) :=
  (tendsto_stockOwnNext_atTop hγh hγr η β hx).sub tendsto_const_nhds

end SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity
