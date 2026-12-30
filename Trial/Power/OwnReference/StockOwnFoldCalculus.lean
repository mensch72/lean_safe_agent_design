import Trial.Power.OwnReference.GeneralContinuation
import Trial.Power.OwnReference.StockOwnSaddleNode

/-!
# Local fold calculus for the stock own-reference equation

This file upgrades the scalar continuation theorem to a differentiable branch with
the implicit-function slope, and records transversality and fold calculations in
the three clipping regimes.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldCalculus

open Filter Function
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Continuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- The inverse of multiplication by a nonzero real, as a continuous linear map. -/
lemma inverse_toSpanSingleton_real {c : ℝ} (hc : c ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ c).inverse =
      ContinuousLinearMap.toSpanSingleton ℝ c⁻¹ := by
  apply ContinuousLinearMap.inverse_eq
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, hc]
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, hc]

/-- **Scalar local continuation with the implicit slope.** Under the same hypotheses
as `exists_local_continuous_branch_of_hasDerivAt`, the local branch is differentiable
at the base point and its derivative is `-a / b`. -/
theorem exists_local_differentiable_branch_of_hasDerivAt
    {F a b : ℝ → ℝ → ℝ} {β₀ x₀ : ℝ}
    (hzero : F β₀ x₀ = 0)
    (ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => F β v.2) (a v.1 v.2) v.1)
    (hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => F v.1 x) (b v.1 v.2) v.2)
    (hca : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) (β₀, x₀))
    (hcb : ContinuousAt (fun v : ℝ × ℝ => b v.1 v.2) (β₀, x₀))
    (hb0 : b β₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧
      HasDerivAt ψ (-a β₀ x₀ / b β₀ x₀) β₀ ∧ ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, F β (ψ β) = 0) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀), F v.1 v.2 = 0 → v.2 = ψ v.1) := by
  let A : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun β x =>
    ContinuousLinearMap.toSpanSingleton ℝ (a β x)
  let B : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun β x =>
    ContinuousLinearMap.toSpanSingleton ℝ (b β x)
  have hdA : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasFDerivAt (fun β => F β v.2) (A v.1 v.2) v.1 := by
    filter_upwards [ha] with v hv
    exact hv.hasFDerivAt
  have hdB : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasFDerivAt (fun x => F v.1 x) (B v.1 v.2) v.2 := by
    filter_upwards [hb] with v hv
    exact hv.hasFDerivAt
  have hcA : ContinuousAt (uncurry A) (β₀, x₀) :=
    continuousAt_toSpanSingleton_real hca
  have hcB : ContinuousAt (uncurry B) (β₀, x₀) :=
    continuousAt_toSpanSingleton_real hcb
  have hB0 : (B β₀ x₀).IsInvertible :=
    isInvertible_toSpanSingleton_real hb0
  let ψ : ℝ → ℝ := implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hψ0 : ψ β₀ = x₀ := by
    have h := (eventually_apply_eq_iff_implicitFunctionOfBivariate
      hdA hdB hcA hcB hB0).self_of_nhds
    exact h.mp rfl
  have hψstrict : HasStrictFDerivAt ψ
      (-(B β₀ x₀).inverse ∘L A β₀ x₀) β₀ :=
    hasStrictFDerivAt_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hψderiv : HasDerivAt ψ (-a β₀ x₀ / b β₀ x₀) β₀ := by
    have h := (hasStrictFDerivAt_iff_hasStrictDerivAt.mp hψstrict).hasDerivAt
    convert h using 1
    dsimp [A, B]
    rw [inverse_toSpanSingleton_real hb0]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hbranch : ∀ᶠ β in 𝓝 β₀, F β (ψ β) = 0 := by
    have h := eventually_apply_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
    filter_upwards [h] with β hβ
    rw [hβ, hzero]
  have hunique : ∀ᶠ v in 𝓝 (β₀, x₀), F v.1 v.2 = 0 → v.2 = ψ v.1 := by
    have h := eventually_apply_eq_iff_implicitFunctionOfBivariate
      hdA hdB hcA hcB hB0
    filter_upwards [h] with v hv
    intro hFv
    have hψv : ψ v.1 = v.2 := hv.mp (by rw [hFv, hzero])
    exact hψv.symm
  exact ⟨ψ, hψ0, hψderiv, hψderiv.continuousAt, hbranch, hunique⟩

/-- A differentiable local fixed-point branch in strength, with slope `-a / b`,
whenever the two partial derivatives of `stockOwnPhi` satisfy the scalar
implicit-function hypotheses. -/
theorem exists_local_stockOwnFixedPoint_branch_beta_of_hasDerivAt
    {γh ζ γr η β₀ x₀ : ℝ} {a b : ℝ → ℝ → ℝ}
    (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β₀ x₀)
    (ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => stockOwnPhi γh ζ γr η β v.2) (a v.1 v.2) v.1)
    (hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => stockOwnPhi γh ζ γr η v.1 x) (b v.1 v.2) v.2)
    (hca : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) (β₀, x₀))
    (hcb : ContinuousAt (fun v : ℝ × ℝ => b v.1 v.2) (β₀, x₀))
    (hb0 : b β₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧
      HasDerivAt ψ (-a β₀ x₀ / b β₀ x₀) β₀ ∧ ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ γr η β (ψ β)) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀),
        stockOwnFixedPoint γh ζ γr η v.1 v.2 → v.2 = ψ v.1) := by
  have hzero : stockOwnPhi γh ζ γr η β₀ x₀ = 0 :=
    (stockOwnFixedPoint_iff_phi hx0 hx1).1 hfix
  obtain ⟨ψ, hψ0, hψderiv, hcont, hbranch, hunique⟩ :=
    exists_local_differentiable_branch_of_hasDerivAt hzero ha hb hca hcb hb0
  have htend : Tendsto ψ (𝓝 β₀) (𝓝 x₀) := by
    rw [← hψ0]
    exact hcont
  have hψmem : ∀ᶠ β in 𝓝 β₀, ψ β ∈ Set.Ioo 0 1 :=
    htend.eventually (Ioo_mem_nhds hx0 hx1)
  have hfixbranch : ∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ γr η β (ψ β) := by
    filter_upwards [hbranch, hψmem] with β hβ hβmem
    exact (stockOwnFixedPoint_iff_phi hβmem.1 hβmem.2).2 hβ
  have hfixunique : ∀ᶠ v in 𝓝 (β₀, x₀),
      stockOwnFixedPoint γh ζ γr η v.1 v.2 → v.2 = ψ v.1 := by
    filter_upwards [hunique] with v hv
    intro hfixv
    have hbv := stockOwnFixedPoint_bounds hfixv
    exact hv ((stockOwnFixedPoint_iff_phi hbv.1 hbv.2).1 hfixv)
  exact ⟨ψ, hψ0, hψderiv, hcont, hfixbranch, hfixunique⟩

/-- The derivative of `-log ((1-x)/x)`, written as a positive denominator. -/
noncomputable def stockLogOddsDeriv (x : ℝ) : ℝ := 1 / (1 - x) + 1 / x

lemma stockLogOddsDeriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stockLogOddsDeriv x := by
  unfold stockLogOddsDeriv
  positivity

/-- The explicit `x`-derivative of `stockOwnPhi` in the middle clipping regime. -/
noncomputable def stockOwnMiddlePhiDeriv (γh ζ γr η β x : ℝ) : ℝ :=
  -(β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
    (Real.log 2 * stockOwnLoss γh ζ γr η x))) + stockLogOddsDeriv x

lemma hasDerivAt_stockOwnPhi_x_of_ref_lt_use' :
    (hγh : 0 ≤ γh) → (hγr : 0 ≤ γr) →
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) →
    {x : ℝ} → (hx0 : 0 < x) → (hx1 : x < 1) →
    (hr : stockOwnRef γh ζ γr η x < stockUseAfter γr) →
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y) (stockLogOddsDeriv x) x := by
  intro hγh hγr hℓ x hx0 hx1 hr
  simpa only [stockLogOddsDeriv] using
    (hasDerivAt_stockOwnPhi_x_of_ref_lt_use (β := β) hγh hγr hℓ hx0 hx1 hr)

lemma hasDerivAt_stockOwnPhi_x_of_hold_lt_ref' :
    (hγh : 0 ≤ γh) → (hγr : 0 ≤ γr) →
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) →
    {x : ℝ} → (hx0 : 0 < x) → (hx1 : x < 1) →
    (hr : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x) →
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y) (stockLogOddsDeriv x) x := by
  intro hγh hγr hℓ x hx0 hx1 hr
  simpa only [stockLogOddsDeriv] using
    (hasDerivAt_stockOwnPhi_x_of_hold_lt_ref (β := β) hγh hγr hℓ hx0 hx1 hr)

lemma hasDerivAt_stockOwnPhi_x_of_between' :
    (hγh : 0 ≤ γh) → (hγr : 0 ≤ γr) →
    {x : ℝ} → (hx0 : 0 < x) → (hx1 : x < 1) →
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x) →
    (h₂ : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η) →
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y)
      (stockOwnMiddlePhiDeriv γh ζ γr η β x) x := by
  intro hγh hγr x hx0 hx1 h₁ h₂
  simpa only [stockOwnMiddlePhiDeriv, stockLogOddsDeriv] using
    (hasDerivAt_stockOwnPhi_x_of_between (β := β) hγh hγr hx0 hx1 h₁ h₂)

lemma continuousAt_stockOwnDelta_x (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (fun y => stockOwnDelta γh ζ γr η y) x := by
  have hr : ContinuousAt (fun y => stockOwnRef γh ζ γr η y) x :=
    continuousAt_stockOwnRef_x hγh hγr hx0 hx1
  unfold stockOwnDelta
  exact (continuousAt_const.max (hr.sub continuousAt_const)).sub
    (continuousAt_const.max (hr.sub continuousAt_const))

lemma stockOwnDelta_neg_of_between
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x)
    (h₂ : stockOwnRef γh ζ γr η x ≤ stockHoldAfter γh ζ γr η) :
    stockOwnDelta γh ζ γr η x < 0 := by
  rw [stockOwnDelta_eq_of_between h₁.le h₂]
  linarith

lemma stockOwnDelta_neg_of_hold_lt_ref
    (hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η)
    (hr : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x) :
    stockOwnDelta γh ζ γr η x < 0 := by
  rw [stockOwnDelta_eq_of_ge hℓ.le hr.le]
  linarith

open SafeAgents.StockChain.OwnFixedPoint.SaddleNode

/-- The separate high root of the exact saddle-node example is transversal;
its middle-regime derivative is `289 / 14400`. -/
theorem hasDerivAt_stockOwnPhi_saddle_high_root :
    HasDerivAt (fun y => stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta y)
      (289 / 14400) (225 / 289) := by
  have hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta (225 / 289) ∧
    stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta (225 / 289) <
      stockUseTailLoss (17 / 10) := by
    rw [saddle_holdTailLoss, saddle_ownLoss, saddle_useTailLoss]
    constructor <;> norm_num
  have hb := saddle_ref_bounds_of_middle hm
  have h := hasDerivAt_stockOwnPhi_x_of_between'
    (γh := saddleGammaH) (ζ := 1) (γr := 17 / 10) (η := saddleTheta)
    (β := saddleBeta) saddleGammaH_pos.le (by norm_num)
    (by norm_num) (by norm_num) hb.1 hb.2
  convert h using 1
  rw [show stockOwnMiddlePhiDeriv saddleGammaH 1 (17 / 10) saddleTheta saddleBeta
    (225 / 289) = 289 / 14400 by
      unfold stockOwnMiddlePhiDeriv stockLogOddsDeriv
      rw [saddle_holdLoss, saddle_useLoss, saddle_ownLoss]
      unfold saddleBeta
      have hlog2 : Real.log 2 ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
      field_simp [hlog2]
      ring]

/-- The double root of the exact saddle-node example is a genuine fold:
`stockOwnPhi` and its `x`-derivative both vanish there. -/
theorem saddle_double_root_phi_and_deriv_zero :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (25 / 34) = 0 ∧
      HasDerivAt (fun y => stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta y)
        0 (25 / 34) := by
  constructor
  · exact (stockOwnFixedPoint_iff_phi (by norm_num) (by norm_num)).1
      saddle_fixed_double_root
  · have hm := saddle_middle_of_mem (x := (25 / 34 : ℝ)) (by constructor <;> norm_num)
    have hb := saddle_ref_bounds_of_middle hm
    have h := hasDerivAt_stockOwnPhi_x_of_between'
      (γh := saddleGammaH) (ζ := 1) (γr := 17 / 10) (η := saddleTheta)
      (β := saddleBeta) saddleGammaH_pos.le (by norm_num)
      (by norm_num) (by norm_num) hb.1 hb.2
    convert h using 1
    rw [show stockOwnMiddlePhiDeriv saddleGammaH 1 (17 / 10) saddleTheta saddleBeta
      (25 / 34) = 0 by
        unfold stockOwnMiddlePhiDeriv stockLogOddsDeriv
        rw [saddle_holdLoss, saddle_useLoss, saddle_ownLoss]
        unfold saddleBeta
        have hlog2 : Real.log 2 ≠ 0 :=
          Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
        field_simp [hlog2]
        ring]

lemma continuousAt_stockOwnDelta_pair (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ContinuousAt (fun v : ℝ × ℝ => stockOwnDelta γh ζ γr η v.2) (β₀, x₀) := by
  have h := continuousAt_stockOwnDelta_x (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh hγr hx0 hx1
  exact ContinuousAt.comp (f := Prod.snd) (g := fun y => stockOwnDelta γh ζ γr η y)
    (x := (β₀, x₀)) h continuousAt_snd

lemma continuousAt_stockLogOddsDeriv_pair {β₀ x₀ : ℝ}
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ContinuousAt (fun v : ℝ × ℝ => stockLogOddsDeriv v.2) (β₀, x₀) := by
  have h : ContinuousAt stockLogOddsDeriv x₀ := by
    unfold stockLogOddsDeriv
    have hx1' : 1 - x₀ ≠ 0 := sub_ne_zero.mpr hx1.ne'
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hx1').add
      (continuousAt_const.div continuousAt_id hx0.ne')
  exact ContinuousAt.comp (f := Prod.snd) (g := stockLogOddsDeriv) (x := (β₀, x₀))
    h continuousAt_snd

lemma continuousAt_stockOwnMiddlePhiDeriv_pair (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ContinuousAt (fun v : ℝ × ℝ =>
      stockOwnMiddlePhiDeriv γh ζ γr η v.1 v.2) (β₀, x₀) := by
  have hL : ContinuousAt (fun v : ℝ × ℝ => stockOwnLoss γh ζ γr η v.2) (β₀, x₀) := by
    unfold stockOwnLoss
    fun_prop
  have hLne : stockOwnLoss γh ζ γr η x₀ ≠ 0 :=
    (stockOwnLoss_pos_on hγh hγr hx0.le hx1.le).ne'
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hden : ContinuousAt (fun v : ℝ × ℝ =>
      Real.log 2 * stockOwnLoss γh ζ γr η v.2) (β₀, x₀) :=
    continuousAt_const.mul hL
  have hratio : ContinuousAt (fun v : ℝ × ℝ =>
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η v.2)) (β₀, x₀) :=
    continuousAt_const.div hden (mul_ne_zero hlog2 hLne)
  unfold stockOwnMiddlePhiDeriv
  exact (continuousAt_fst.mul hratio).neg.add
    (continuousAt_stockLogOddsDeriv_pair hx0 hx1)

lemma eventually_snd_mem_Ioo {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ∀ᶠ v in 𝓝 (β₀, x₀), v.2 ∈ Set.Ioo 0 1 := by
  have hsnd : Tendsto (fun v : ℝ × ℝ => v.2) (𝓝 (β₀, x₀)) (𝓝 x₀) :=
    continuousAt_snd
  exact hsnd.eventually (Ioo_mem_nhds hx0 hx1)

lemma eventually_stockOwnRef_lt_use (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hr : stockOwnRef γh ζ γr η x₀ < stockUseAfter γr) :
    ∀ᶠ v in 𝓝 (β₀, x₀), stockOwnRef γh ζ γr η v.2 < stockUseAfter γr := by
  have h : ContinuousAt (fun v : ℝ × ℝ => stockOwnRef γh ζ γr η v.2) (β₀, x₀) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun y => stockOwnRef γh ζ γr η y)
      (x := (β₀, x₀)) (continuousAt_stockOwnRef_x hγh hγr hx0 hx1) continuousAt_snd
  exact h.eventually (Iio_mem_nhds hr)

lemma eventually_stockHold_lt_stockOwnRef (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hr : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x₀) :
    ∀ᶠ v in 𝓝 (β₀, x₀), stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η v.2 := by
  have h : ContinuousAt (fun v : ℝ × ℝ => stockOwnRef γh ζ γr η v.2) (β₀, x₀) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun y => stockOwnRef γh ζ γr η y)
      (x := (β₀, x₀)) (continuousAt_stockOwnRef_x hγh hγr hx0 hx1) continuousAt_snd
  exact h.eventually (Ioi_mem_nhds hr)

lemma eventually_stockOwnRef_between (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x₀)
    (h₂ : stockOwnRef γh ζ γr η x₀ < stockHoldAfter γh ζ γr η) :
    ∀ᶠ v in 𝓝 (β₀, x₀), stockUseAfter γr < stockOwnRef γh ζ γr η v.2 ∧
      stockOwnRef γh ζ γr η v.2 < stockHoldAfter γh ζ γr η := by
  have h : ContinuousAt (fun v : ℝ × ℝ => stockOwnRef γh ζ γr η v.2) (β₀, x₀) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun y => stockOwnRef γh ζ γr η y)
      (x := (β₀, x₀)) (continuousAt_stockOwnRef_x hγh hγr hx0 hx1) continuousAt_snd
  filter_upwards [h.eventually (Ioi_mem_nhds h₁), h.eventually (Iio_mem_nhds h₂)]
    with v hv₁ hv₂
  exact ⟨hv₁, hv₂⟩

end SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
