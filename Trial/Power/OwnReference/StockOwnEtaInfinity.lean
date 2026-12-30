import Trial.Power.OwnReference.StockOwnZetaInfinity

/-!
# The large-`η` boundary of the stock own-reference map

For fixed `γh > 0` and `ζ > 0`, both negative powers tend to zero as
`η → ∞`.  Away from the pure-hold endpoint `x = 1`, the own loss has a
positive finite limit and the hold continuation power tends to `+∞`.
Consequently the clipped reference gap has an explicit finite limit.  The
main cluster theorem allows both the parameter and the fixed point to vary:
every limit `x < 1` of fixed points satisfies the limiting logistic equation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EtaInfinity

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

variable {γh ζ γr η β x : ℝ}

/-- The limiting mixed own loss when `η → ∞`. -/
noncomputable def stockEtaInfOwnLoss (γr x : ℝ) : ℝ :=
  (1 - x) * (γr + γr ^ 2)

/-- The limiting own reference away from the pure-hold endpoint. -/
noncomputable def stockEtaInfOwnRef (γr x : ℝ) : ℝ :=
  -Real.logb 2 (stockEtaInfOwnLoss γr x)

/-- The limiting clipped reference gap.  The hold continuation power has
tended to infinity, so only the shortfall below the use power remains. -/
noncomputable def stockEtaInfRefGap (γr x : ℝ) : ℝ :=
  max 0 (stockEtaInfOwnRef γr x - stockUseAfter γr)

/-- The limiting own-reference map away from `x = 1`. -/
noncomputable def stockEtaInfNext (γr β x : ℝ) : ℝ :=
  stockLogistic (β * stockEtaInfRefGap γr x)

/-- The explicit limiting scalar fixed-point equation. -/
def stockEtaInfFixedPoint (γr β x : ℝ) : Prop :=
  x = stockEtaInfNext γr β x

/-- The exponent ratio tends to infinity when `η → ∞`. -/
theorem tendsto_eta_div_const_atTop (hζ : 0 < ζ) :
    Tendsto (fun η : ℝ => η / ζ) atTop atTop := by
  simpa only [id_eq] using
    (Filter.Tendsto.atTop_div_const hζ (tendsto_id (x := atTop (α := ℝ))))

/-- The negative exponent ratio tends to minus infinity when `η → ∞`. -/
theorem tendsto_neg_eta_div_const_atTop (hζ : 0 < ζ) :
    Tendsto (fun η : ℝ => -(η / ζ)) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_eta_div_const_atTop hζ)

/-- The second negative power tends to zero when `η → ∞`. -/
theorem tendsto_two_rpow_neg_eta_div_const_atTop (hζ : 0 < ζ) :
    Tendsto (fun η : ℝ => (2 : ℝ) ^ (-(η / ζ))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun η : ℝ => Real.log 2 * (-(η / ζ))) atTop atBot :=
    Filter.Tendsto.pos_mul_atBot (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      tendsto_const_nhds (tendsto_neg_eta_div_const_atTop hζ)
  have hexp := Real.tendsto_exp_atBot.comp hmul
  simpa only [Function.comp_def,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] using hexp

/-- The varying-base negative power tends to zero when `η → ∞`. -/
theorem tendsto_stockStartCount_rpow_neg_eta_div_const_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) :
    Tendsto (fun η : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) atTop (𝓝 0) := by
  have hbase : 1 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
    linarith
  have hmul : Tendsto
      (fun η : ℝ => Real.log (stockStartCount γh ζ) * (-(η / ζ))) atTop atBot :=
    Filter.Tendsto.pos_mul_atBot (Real.log_pos hbase)
      tendsto_const_nhds (tendsto_neg_eta_div_const_atTop hζ)
  have hexp := Real.tendsto_exp_atBot.comp hmul
  simpa only [Function.comp_def,
    Real.rpow_def_of_pos (stockStartCount_pos hγh.le)] using hexp

/-- The hold-tail loss tends to zero when `η → ∞`. -/
theorem tendsto_stockHoldTailLoss_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (γr : ℝ) :
    Tendsto (fun η : ℝ => stockHoldTailLoss γh ζ γr η) atTop (𝓝 0) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_const_atTop hγh hζ
  have h₂ := tendsto_two_rpow_neg_eta_div_const_atTop (ζ := ζ) hζ
  simpa [stockHoldTailLoss] using h₁.add (Filter.Tendsto.const_mul γr h₂)

/-- The full hold loss tends to zero when `η → ∞`. -/
theorem tendsto_stockHoldLoss_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (γr : ℝ) :
    Tendsto (fun η : ℝ => stockHoldLoss γh ζ γr η) atTop (𝓝 0) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_const_atTop hγh hζ
  have htail := tendsto_stockHoldTailLoss_eta_atTop hγh hζ γr
  simpa [stockHoldLoss] using h₁.add (Filter.Tendsto.const_mul γr htail)

/-- The full hold loss is at most `1 + γr` times the hold-tail loss.
This uniform ratio bound is what controls the reference gap at `x = 1`. -/
theorem stockHoldLoss_le_one_add_gammar_mul_holdTailLoss (hγr : 0 ≤ γr) :
    stockHoldLoss γh ζ γr η ≤
      (1 + γr) * stockHoldTailLoss γh ζ γr η := by
  unfold stockHoldLoss stockHoldTailLoss
  have hc : 0 ≤ γr * (2 : ℝ) ^ (-(η / ζ)) :=
    mul_nonneg hγr (Real.rpow_nonneg (by norm_num) _)
  nlinarith

/-- The full use loss tends to `γr + γr²` when `η → ∞`. -/
theorem tendsto_stockUseLoss_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (γr : ℝ) :
    Tendsto (fun η : ℝ => stockUseLoss γh ζ γr η) atTop (𝓝 (γr + γr ^ 2)) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_const_atTop hγh hζ
  have h := h₁.add (tendsto_const_nhds (x := γr * (1 + γr)))
  convert h using 1 <;> simp [stockUseLoss, stockUseTailLoss] <;> ring

/-- The mixed own loss has the explicit limit `(1 - x) * (γr + γr²)`. -/
theorem tendsto_stockOwnLoss_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (γr x : ℝ) :
    Tendsto (fun η : ℝ => stockOwnLoss γh ζ γr η x) atTop
      (𝓝 (stockEtaInfOwnLoss γr x)) := by
  have hH := tendsto_stockHoldLoss_eta_atTop hγh hζ γr
  have hU := tendsto_stockUseLoss_eta_atTop hγh hζ γr
  have h := (Filter.Tendsto.const_mul x hH).add
    (Filter.Tendsto.const_mul (1 - x) hU)
  simpa only [stockOwnLoss, stockEtaInfOwnLoss, mul_zero, zero_add] using h

/-- The hold continuation power tends to `+∞` when `η → ∞`. -/
theorem tendsto_stockHoldAfter_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 ≤ γr) :
    Tendsto (fun η : ℝ => stockHoldAfter γh ζ γr η) atTop atTop := by
  have hzero := tendsto_stockHoldTailLoss_eta_atTop hγh hζ γr
  have hpos : ∀ᶠ η : ℝ in atTop, 0 < stockHoldTailLoss γh ζ γr η :=
    Filter.Eventually.of_forall fun _ => stockHoldTailLoss_pos hγh.le hγr
  have htail : Tendsto (fun η : ℝ => stockHoldTailLoss γh ζ γr η) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hlog := (Real.tendsto_logb_nhdsGT_zero (b := 2) (by norm_num)).comp htail
  have hneg := tendsto_neg_atBot_atTop.comp hlog
  simpa only [stockHoldAfter, Function.comp_def] using hneg

/-- The limiting own loss is positive below the pure-hold endpoint. -/
theorem stockEtaInfOwnLoss_pos (hγr : 0 < γr) {x : ℝ} (hx : x < 1) :
    0 < stockEtaInfOwnLoss γr x := by
  unfold stockEtaInfOwnLoss
  exact mul_pos (sub_pos.mpr hx) (by nlinarith [sq_nonneg γr])

/-- Away from `x = 1`, the own reference converges to its explicit finite limit. -/
theorem tendsto_stockOwnRef_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 < γr) {x : ℝ} (hx : x < 1) :
    Tendsto (fun η : ℝ => stockOwnRef γh ζ γr η x) atTop
      (𝓝 (stockEtaInfOwnRef γr x)) := by
  have hL := tendsto_stockOwnLoss_eta_atTop hγh hζ γr x
  have h := hL.logb (b := 2) (stockEtaInfOwnLoss_pos hγr hx).ne'
  simpa only [stockOwnRef, stockEtaInfOwnRef] using h.neg

/-- The limiting reference shortfall simplifies to a single logarithm. -/
theorem stockEtaInfOwnRef_sub_useAfter (hγr : 0 < γr) {x : ℝ} (hx : x < 1) :
    stockEtaInfOwnRef γr x - stockUseAfter γr =
      -Real.logb 2 ((1 - x) * γr) := by
  have hA : (1 - x) * γr ≠ 0 := (mul_pos (sub_pos.mpr hx) hγr).ne'
  have hV : 1 + γr ≠ 0 := by linarith
  simp only [stockEtaInfOwnRef, stockEtaInfOwnLoss, stockUseAfter, stockUseTailLoss]
  rw [show (1 - x) * (γr + γr ^ 2) = ((1 - x) * γr) * (1 + γr) by ring]
  rw [Real.logb_mul hA hV]
  ring

/-- The limiting clipped gap in fully explicit logarithmic form. -/
theorem stockEtaInfRefGap_eq (hγr : 0 < γr) {x : ℝ} (hx : x < 1) :
    stockEtaInfRefGap γr x = max 0 (-Real.logb 2 ((1 - x) * γr)) := by
  unfold stockEtaInfRefGap
  rw [stockEtaInfOwnRef_sub_useAfter hγr hx]

/-- Joint asymptotic convergence of the own-reference map along varying
parameters and varying points, provided the limiting point is below `1`. -/
theorem tendsto_stockOwnNext_eta_atTop_of_tendsto
    {ι : Type*} {l : Filter ι} {ηs xs : ι → ℝ} {x : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr)
    (hη : Tendsto ηs l atTop) (hxs : Tendsto xs l (𝓝 x)) (hx : x < 1) (β : ℝ) :
    Tendsto (fun i => stockOwnNext γh ζ γr (ηs i) β (xs i)) l
      (𝓝 (stockEtaInfNext γr β x)) := by
  have hH := (tendsto_stockHoldLoss_eta_atTop hγh hζ γr).comp hη
  have hU := (tendsto_stockUseLoss_eta_atTop hγh hζ γr).comp hη
  have hL : Tendsto (fun i => stockOwnLoss γh ζ γr (ηs i) (xs i)) l
      (𝓝 (stockEtaInfOwnLoss γr x)) := by
    have h₁ := hxs.mul hH
    have h₂ := ((tendsto_const_nhds (x := (1 : ℝ)) (f := l)).sub hxs).mul hU
    simpa only [stockOwnLoss, stockEtaInfOwnLoss, Function.comp_def,
      mul_zero, zero_add] using h₁.add h₂
  have hR : Tendsto (fun i => stockOwnRef γh ζ γr (ηs i) (xs i)) l
      (𝓝 (stockEtaInfOwnRef γr x)) := by
    have h := hL.logb (b := 2) (stockEtaInfOwnLoss_pos hγr hx).ne'
    simpa only [stockOwnRef, stockEtaInfOwnRef, Function.comp_def] using h.neg
  have hhold := (tendsto_stockHoldAfter_eta_atTop hγh hζ hγr.le).comp hη
  have hevR : ∀ᶠ i in l, stockOwnRef γh ζ γr (ηs i) (xs i) <
      stockEtaInfOwnRef γr x + 1 :=
    hR.eventually (Iio_mem_nhds (by linarith))
  have hevH : ∀ᶠ i in l, stockEtaInfOwnRef γr x + 1 ≤
      stockHoldAfter γh ζ γr (ηs i) :=
    hhold.eventually (eventually_ge_atTop _)
  have heq : (fun i => stockRefGap (stockOwnRef γh ζ γr (ηs i) (xs i))
      (stockHoldAfter γh ζ γr (ηs i)) (stockUseAfter γr)) =ᶠ[l]
      (fun i => max 0 (stockOwnRef γh ζ γr (ηs i) (xs i) - stockUseAfter γr)) := by
    filter_upwards [hevR, hevH] with i hRi hHi
    simp only [stockRefGap]
    rw [max_eq_left (sub_nonpos.mpr (hRi.le.trans hHi))]
    ring
  have hgap₀ : Tendsto
      (fun i => max 0 (stockOwnRef γh ζ γr (ηs i) (xs i) - stockUseAfter γr)) l
      (𝓝 (stockEtaInfRefGap γr x)) := by
    exact tendsto_const_nhds.max (hR.sub tendsto_const_nhds)
  have hgap := hgap₀.congr' heq.symm
  have harg := Filter.Tendsto.const_mul β hgap
  have hlog := (ZetaInfinity.continuous_stockLogistic_aux.tendsto _).comp harg
  simpa only [stockOwnNext_eq_stockLogistic_gap, stockEtaInfNext,
    stockEtaInfRefGap, Function.comp_def] using hlog

/-- Pointwise convergence of the own-reference map below `x = 1`. -/
theorem tendsto_stockOwnNext_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 < γr) (β : ℝ) {x : ℝ} (hx : x < 1) :
    Tendsto (fun η : ℝ => stockOwnNext γh ζ γr η β x) atTop
      (𝓝 (stockEtaInfNext γr β x)) := by
  simpa only [id_eq] using
    (tendsto_stockOwnNext_eta_atTop_of_tendsto (l := atTop (α := ℝ))
      (ηs := id) (xs := fun _ => x) hγh hζ hγr tendsto_id tendsto_const_nhds hx β)

/-- The fixed-point residual converges to the limiting residual below `x = 1`. -/
theorem tendsto_stockOwnNext_sub_self_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ)
    (hγr : 0 < γr) (β : ℝ) {x : ℝ} (hx : x < 1) :
    Tendsto (fun η : ℝ => stockOwnNext γh ζ γr η β x - x) atTop
      (𝓝 (stockEtaInfNext γr β x - x)) :=
  (tendsto_stockOwnNext_eta_atTop hγh hζ hγr β hx).sub tendsto_const_nhds

/-- **Large-`η` cluster equation.**  Along any nontrivial filter, if the
parameters tend to infinity and fixed points converge to `x < 1`, then `x`
satisfies the explicit limiting logistic fixed-point equation.  Both the
parameters and the points may vary; no uniform convergence is assumed. -/
theorem stockOwnFixedPoint_cluster_eta_atTop
    {ι : Type*} {l : Filter ι} [NeBot l] {ηs xs : ι → ℝ} {x : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) {β : ℝ}
    (hη : Tendsto ηs l atTop)
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh ζ γr (ηs i) β (xs i))
    (hxs : Tendsto xs l (𝓝 x)) (hx : x < 1) :
    stockEtaInfFixedPoint γr β x := by
  have hmap := tendsto_stockOwnNext_eta_atTop_of_tendsto
    hγh hζ hγr hη hxs hx β
  have hxsmap : Tendsto (fun i => stockOwnNext γh ζ γr (ηs i) β (xs i)) l (𝓝 x) :=
    hxs.congr' hfix
  exact tendsto_nhds_unique hxsmap hmap

/-- A convergent fixed-point selection on the physical positive-`η` domain
satisfies the limiting equation whenever its limit is below `1`. -/
theorem stockOwnFixedPoint_tendsto_eta_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) {β x : ℝ} {f : ℝ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → stockOwnFixedPoint γh ζ γr η β (f η))
    (hfx : Tendsto f atTop (𝓝 x)) (hx : x < 1) :
    stockEtaInfFixedPoint γr β x := by
  apply stockOwnFixedPoint_cluster_eta_atTop (l := atTop (α := ℝ))
    (ηs := id) (xs := f) hγh hζ hγr (β := β) (x := x) tendsto_id ?_ hfx hx
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
  exact hf η hη

/-- At zero strength every fixed-point selection is constantly `1 / 2`,
in particular as `η → ∞`. -/
theorem tendsto_eta_atTop_half_of_fixedPoint_selection_zero_beta
    {f : ℝ → ℝ} (hf : ∀ η : ℝ, stockOwnFixedPoint γh ζ γr η 0 (f η)) :
    Tendsto f atTop (𝓝 (1 / 2)) := by
  have heq : (fun _ : ℝ => (1 / 2 : ℝ)) =ᶠ[atTop] f :=
    Filter.Eventually.of_forall fun η => by
      have h := hf η
      unfold stockOwnFixedPoint at h
      rw [show stockOwnNext γh ζ γr η 0 (f η) = 1 / 2 by
        norm_num [stockOwnNext, stockPowerScore]] at h
      exact h.symm
  exact tendsto_const_nhds.congr' heq

/-- With no robot discounting and positive strength, every fixed-point
selection tends to `1` as `η → ∞`. -/
theorem tendsto_eta_atTop_one_of_fixedPoint_selection_zero_discount
    (hγh : 0 < γh) (hζ : 0 < ζ) {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → stockOwnFixedPoint γh ζ 0 η β (f η)) :
    Tendsto f atTop (𝓝 1) := by
  have hhold := tendsto_stockHoldAfter_eta_atTop hγh hζ (γr := 0) (by norm_num)
  have harg : Tendsto (fun η : ℝ => β * stockHoldAfter γh ζ 0 η) atTop atTop :=
    hhold.const_mul_atTop hβ
  have hlog := stockLogistic_tendsto_atTop.comp harg
  have heq : (fun η : ℝ => stockLogistic (β * stockHoldAfter γh ζ 0 η)) =ᶠ[atTop] f := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    exact ((stockOwnFixedPoint_zero_discount_iff hγh (div_pos hη hζ)).mp (hf η hη)).symm
  exact hlog.congr' heq

end SafeAgents.StockChain.OwnFixedPoint.EtaInfinity
