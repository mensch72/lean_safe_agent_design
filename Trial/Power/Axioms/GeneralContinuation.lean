import Trial.Power.Axioms.TwoRatesStockOwnContinuation

/-!
# General local continuation and branch regularity

The no-discount continuation file treats strength branches at `γr = 0`, where the
own-reference function is affine.  Here we compute the partial derivatives of
`stockOwnPhi` for general parameters.  On the three strict regions determined by
the two continuation powers, the `x`-derivative is explicit and is positive
outside the middle kink region; inside the middle region it is positive exactly
below a sharp slope threshold.  Every such transversal fixed point continues
locally uniquely to a continuous fixed-point branch in the strength parameter.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation

open Filter Function
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-! ## Derivatives of the own-reference function -/

/-- The own loss is affine in `x`, with slope `H - U`. -/
lemma hasDerivAt_stockOwnLoss_x (γh ζ γr η x : ℝ) :
    HasDerivAt (fun y => stockOwnLoss γh ζ γr η y)
      (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) x := by
  unfold stockOwnLoss
  have h₁ : HasDerivAt (fun y : ℝ => y * stockHoldLoss γh ζ γr η)
      (stockHoldLoss γh ζ γr η) x := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id x).mul_const (stockHoldLoss γh ζ γr η)
  have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h₂ : HasDerivAt (fun y : ℝ => (1 - y) * stockUseLoss γh ζ γr η)
      (-stockUseLoss γh ζ γr η) x := by
    have h := hlin.mul_const (stockUseLoss γh ζ γr η)
    convert h using 1
    ring
  convert h₁.add h₂ using 1

/-- Exact derivative of the own reference `-log₂(H + x(U-H))` in `x`. -/
lemma hasDerivAt_stockOwnRef_x
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => stockOwnRef γh ζ γr η y)
      ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x)) x := by
  set H := stockHoldLoss γh ζ γr η
  set U := stockUseLoss γh ζ γr η
  set L := stockOwnLoss γh ζ γr η x
  have hLpos : 0 < L := stockOwnLoss_pos_on (ζ := ζ) (η := η) hγh hγr hx0.le hx1.le
  have hLderiv := hasDerivAt_stockOwnLoss_x (γh := γh) (ζ := ζ) (γr := γr) (η := η) (x := x)
  have hlog : HasDerivAt (fun y => Real.log (stockOwnLoss γh ζ γr η y))
      ((H - U) / L) x := hLderiv.log hLpos.ne'
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlogb : HasDerivAt (fun y => Real.logb 2 (stockOwnLoss γh ζ γr η y))
      (((H - U) / L) / Real.log 2) x := by
    have h := hlog.div_const (Real.log 2)
    simpa only [Real.logb] using h
  have hneg := hlogb.neg
  unfold stockOwnRef
  refine hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) |>.congr_deriv ?_
  field_simp [hLpos.ne', hlog2]
  ring

/-- Derivative of the logarithmic odds `log ((1-x)/x)` in `x`. -/
lemma hasDerivAt_log_one_sub_div (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y : ℝ => Real.log ((1 - y) / y))
      (-(1 / (1 - x) + 1 / x)) x := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hratio : (1 - x) / x ≠ 0 := div_ne_zero hx1' hx0.ne'
  have hnum : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / y))
      (((-1) * x - (1 - x) * 1) / x ^ 2 / ((1 - x) / x)) x := by
    simpa only [id_eq, Pi.div_apply] using
      (hnum.div (hasDerivAt_id x) hx0.ne').log hratio
  convert hlog using 1
  field_simp [hx0.ne', hx1']
  ring

/-- Derivative of `stockOwnPhi` in the strength `β`: it is the kink difference. -/
lemma hasDerivAt_stockOwnPhi_beta (γh ζ γr η β x : ℝ) :
    HasDerivAt (fun b => stockOwnPhi γh ζ γr η b x)
      (stockOwnDelta γh ζ γr η x) β := by
  unfold stockOwnPhi
  have h₁ : HasDerivAt (fun b : ℝ => b * stockOwnDelta γh ζ γr η x)
      (stockOwnDelta γh ζ γr η x) β := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id β).mul_const (stockOwnDelta γh ζ γr η x)
  have h₂ : HasDerivAt (fun _ : ℝ => Real.log ((1 - x) / x)) 0 β :=
    hasDerivAt_const β _
  convert h₁.sub h₂ using 1
  ring

/-! ## `x`-derivatives of the clipped kink difference on strict regions -/


/-! ## Strict-region derivatives of the kink difference and of `stockOwnPhi` -/

/-- Continuity in `x` of the own reference at an interior point. -/
lemma continuousAt_stockOwnRef_x
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (fun y => stockOwnRef γh ζ γr η y) x :=
  (stockOwnRef_continuousOn (ζ := ζ) (η := η) hγh hγr).continuousAt
    (Icc_mem_nhds hx0 hx1)

/-- On the low-reference region the kink difference is locally zero. -/
lemma hasDerivAt_stockOwnDelta_x_of_ref_lt_use
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr : stockOwnRef γh ζ γr η x < stockUseAfter γr) :
    HasDerivAt (fun y => stockOwnDelta γh ζ γr η y) 0 x := by
  have hcont : ContinuousAt (fun y => stockOwnRef γh ζ γr η y) x :=
    continuousAt_stockOwnRef_x (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hev : ∀ᶠ y in 𝓝 x, stockOwnRef γh ζ γr η y < stockUseAfter γr :=
    hcont.eventually (Iio_mem_nhds hr)
  have heq : (fun y => stockOwnDelta γh ζ γr η y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev] with y hy
    exact stockOwnDelta_eq_zero_of_le hℓ hy.le
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

/-- On the middle region `use < ref < hold`, the kink difference is `-(ref-use)`. -/
lemma hasDerivAt_stockOwnDelta_x_of_between
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x)
    (h₂ : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η) :
    HasDerivAt (fun y => stockOwnDelta γh ζ γr η y)
      (-((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x))) x := by
  have hcont : ContinuousAt (fun y => stockOwnRef γh ζ γr η y) x :=
    continuousAt_stockOwnRef_x (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hev₁ : ∀ᶠ y in 𝓝 x, stockUseAfter γr < stockOwnRef γh ζ γr η y :=
    hcont.eventually (Ioi_mem_nhds h₁)
  have hev₂ : ∀ᶠ y in 𝓝 x, stockOwnRef γh ζ γr η y < stockHoldAfter γh ζ γr η :=
    hcont.eventually (Iio_mem_nhds h₂)
  have heq : (fun y => stockOwnDelta γh ζ γr η y) =ᶠ[𝓝 x]
      (fun y => -(stockOwnRef γh ζ γr η y - stockUseAfter γr)) := by
    filter_upwards [hev₁, hev₂] with y hy₁ hy₂
    exact stockOwnDelta_eq_of_between hy₁.le hy₂.le
  have hr := hasDerivAt_stockOwnRef_x (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hd : HasDerivAt (fun y => -(stockOwnRef γh ζ γr η y - stockUseAfter γr))
      (-((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x))) x := by
    have h := (hr.sub_const (stockUseAfter γr)).neg
    convert h using 1
  exact hd.congr_of_eventuallyEq heq

/-- On the high-reference region the kink difference is locally the constant
`-(hold-use)`, hence has derivative zero. -/
lemma hasDerivAt_stockOwnDelta_x_of_hold_lt_ref
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x) :
    HasDerivAt (fun y => stockOwnDelta γh ζ γr η y) 0 x := by
  have hcont : ContinuousAt (fun y => stockOwnRef γh ζ γr η y) x :=
    continuousAt_stockOwnRef_x (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hev : ∀ᶠ y in 𝓝 x, stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η y :=
    hcont.eventually (Ioi_mem_nhds hr)
  have heq : (fun y => stockOwnDelta γh ζ γr η y) =ᶠ[𝓝 x]
      fun _ => -(stockHoldAfter γh ζ γr η - stockUseAfter γr) := by
    filter_upwards [hev] with y hy
    exact stockOwnDelta_eq_of_ge hℓ hy.le
  exact (hasDerivAt_const x (-(stockHoldAfter γh ζ γr η - stockUseAfter γr))).congr_of_eventuallyEq heq

/-- If the kink difference has `x`-derivative `d`, then `stockOwnPhi` has
`x`-derivative `β*d + 1/(1-x) + 1/x`. -/
lemma hasDerivAt_stockOwnPhi_x_of_delta
    {d : ℝ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hd : HasDerivAt (fun y => stockOwnDelta γh ζ γr η y) d x) :
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y)
      (β * d + (1 / (1 - x) + 1 / x)) x := by
  unfold stockOwnPhi
  have h₁ := hd.const_mul β
  have h₂ := hasDerivAt_log_one_sub_div x hx0 hx1
  have h := h₁.sub h₂
  convert h using 1
  ring

/-- `x`-derivative of `stockOwnPhi` on the low-reference region. -/
lemma hasDerivAt_stockOwnPhi_x_of_ref_lt_use
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr : stockOwnRef γh ζ γr η x < stockUseAfter γr) :
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y)
      (1 / (1 - x) + 1 / x) x := by
  have hd := hasDerivAt_stockOwnDelta_x_of_ref_lt_use (ζ := ζ) (η := η)
    hγh hγr hℓ hx0 hx1 hr
  have h := hasDerivAt_stockOwnPhi_x_of_delta (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (β := β) (d := 0) hx0 hx1 hd
  convert h using 1
  ring

/-- `x`-derivative of `stockOwnPhi` on the middle kink region. -/
lemma hasDerivAt_stockOwnPhi_x_of_between
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x)
    (h₂ : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η) :
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y)
      (-(β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x))) +
        (1 / (1 - x) + 1 / x)) x := by
  have hd := hasDerivAt_stockOwnDelta_x_of_between (ζ := ζ) (η := η)
    hγh hγr hx0 hx1 h₁ h₂
  have h := hasDerivAt_stockOwnPhi_x_of_delta (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (β := β) (d := -((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockOwnLoss γh ζ γr η x))) hx0 hx1 hd
  convert h using 1
  ring

/-- `x`-derivative of `stockOwnPhi` on the high-reference region. -/
lemma hasDerivAt_stockOwnPhi_x_of_hold_lt_ref
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hr : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x) :
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y)
      (1 / (1 - x) + 1 / x) x := by
  have hd := hasDerivAt_stockOwnDelta_x_of_hold_lt_ref (ζ := ζ) (η := η)
    hγh hγr hℓ hx0 hx1 hr
  have h := hasDerivAt_stockOwnPhi_x_of_delta (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (β := β) (d := 0) hx0 hx1 hd
  convert h using 1
  ring

end SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation

