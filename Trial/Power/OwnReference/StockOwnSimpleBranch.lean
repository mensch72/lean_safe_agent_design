import Trial.Power.OwnReference.StockOwnFoldCalculus
import Trial.Power.OwnReference.StockOwnFoldCharacterisation
import Trial.Power.OwnReference.StockOwnFoldQuadratic

/-!
# Simple fixed points and local continuation of the own-reference equation in strength

An own-reference fixed point is `simple` (transversal) when the `x`-derivative of
`stockOwnPhi` is nonzero there.  In the two strict outer reference regimes the derivative
is `stockLogOddsDeriv x > 0` automatically; in the strict middle regime it vanishes exactly
at the roots of `stockOwnFoldQuad`.  Every transversal fixed point therefore lies on a
locally unique differentiable fixed-point branch in the strength `β`, with the implicit
slope `-∂β φ / ∂x φ`.  The three regimes give explicit formulas for the slope.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SimpleBranch

open Filter Function
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-! ## The three strict-regime branches in strength -/

/-- **Local continuation in `β` on the strict low-reference regime.**  A fixed point whose
own reference is strictly below the use continuation power is locally uniquely continued in
the strength, and the branch is differentiable with slope `-Δ / (1/(1-x) + 1/x)`. -/
theorem exists_local_stockOwnFixedPoint_branch_beta_of_low
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β₀ x₀)
    (hreg : stockOwnRef γh ζ γr η x₀ < stockUseAfter γr) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧
      HasDerivAt ψ (-(stockOwnDelta γh ζ γr η x₀) / stockLogOddsDeriv x₀) β₀ ∧
      ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ γr η β (ψ β)) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀),
        stockOwnFixedPoint γh ζ γr η v.1 v.2 → v.2 = ψ v.1) := by
  have ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => stockOwnPhi γh ζ γr η β v.2)
        (stockOwnDelta γh ζ γr η v.2) v.1 :=
    Filter.Eventually.of_forall fun v => hasDerivAt_stockOwnPhi_beta γh ζ γr η v.1 v.2
  have hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => stockOwnPhi γh ζ γr η v.1 x) (stockLogOddsDeriv v.2) v.2 := by
    filter_upwards [eventually_snd_mem_Ioo hx0 hx1,
      eventually_stockOwnRef_lt_use (ζ := ζ) (η := η) hγh hγr hx0 hx1 hreg] with v hv hlt
    exact hasDerivAt_stockOwnPhi_x_of_ref_lt_use' (ζ := ζ) (η := η) (β := v.1)
      hγh hγr hℓ hv.1 hv.2 hlt
  have hca : ContinuousAt (fun v : ℝ × ℝ => stockOwnDelta γh ζ γr η v.2) (β₀, x₀) :=
    continuousAt_stockOwnDelta_pair (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hcb : ContinuousAt (fun v : ℝ × ℝ => stockLogOddsDeriv v.2) (β₀, x₀) :=
    continuousAt_stockLogOddsDeriv_pair hx0 hx1
  have hb0 : stockLogOddsDeriv x₀ ≠ 0 := (stockLogOddsDeriv_pos hx0 hx1).ne'
  exact exists_local_stockOwnFixedPoint_branch_beta_of_hasDerivAt
    (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (a := fun _ y => stockOwnDelta γh ζ γr η y)
    (b := fun _ y => stockLogOddsDeriv y)
    hx0 hx1 hfix ha hb hca hcb hb0

/-- **Local continuation in `β` on the strict high-reference regime.** -/
theorem exists_local_stockOwnFixedPoint_branch_beta_of_high
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β₀ x₀)
    (hreg : stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x₀) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧
      HasDerivAt ψ (-(stockOwnDelta γh ζ γr η x₀) / stockLogOddsDeriv x₀) β₀ ∧
      ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ γr η β (ψ β)) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀),
        stockOwnFixedPoint γh ζ γr η v.1 v.2 → v.2 = ψ v.1) := by
  have ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => stockOwnPhi γh ζ γr η β v.2)
        (stockOwnDelta γh ζ γr η v.2) v.1 :=
    Filter.Eventually.of_forall fun v => hasDerivAt_stockOwnPhi_beta γh ζ γr η v.1 v.2
  have hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => stockOwnPhi γh ζ γr η v.1 x) (stockLogOddsDeriv v.2) v.2 := by
    filter_upwards [eventually_snd_mem_Ioo hx0 hx1,
      eventually_stockHold_lt_stockOwnRef (ζ := ζ) (η := η) hγh hγr hx0 hx1 hreg]
      with v hv hlt
    exact hasDerivAt_stockOwnPhi_x_of_hold_lt_ref' (ζ := ζ) (η := η) (β := v.1)
      hγh hγr hℓ hv.1 hv.2 hlt
  have hca : ContinuousAt (fun v : ℝ × ℝ => stockOwnDelta γh ζ γr η v.2) (β₀, x₀) :=
    continuousAt_stockOwnDelta_pair (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hcb : ContinuousAt (fun v : ℝ × ℝ => stockLogOddsDeriv v.2) (β₀, x₀) :=
    continuousAt_stockLogOddsDeriv_pair hx0 hx1
  have hb0 : stockLogOddsDeriv x₀ ≠ 0 := (stockLogOddsDeriv_pos hx0 hx1).ne'
  exact exists_local_stockOwnFixedPoint_branch_beta_of_hasDerivAt
    (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (a := fun _ y => stockOwnDelta γh ζ γr η y)
    (b := fun _ y => stockLogOddsDeriv y)
    hx0 hx1 hfix ha hb hca hcb hb0

/-- **Local continuation in `β` on the strict middle-reference regime.**  The `x`-derivative
is `stockOwnMiddlePhiDeriv`; when it is nonzero the branch is locally unique and has slope
`-Δ / stockOwnMiddlePhiDeriv`. -/
theorem exists_local_stockOwnFixedPoint_branch_beta_of_between
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {β₀ x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β₀ x₀)
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x₀)
    (h₂ : stockOwnRef γh ζ γr η x₀ < stockHoldAfter γh ζ γr η)
    (hderiv : stockOwnMiddlePhiDeriv γh ζ γr η β₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧
      HasDerivAt ψ
        (-(stockOwnDelta γh ζ γr η x₀) /
          stockOwnMiddlePhiDeriv γh ζ γr η β₀ x₀) β₀ ∧
      ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ γr η β (ψ β)) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀),
        stockOwnFixedPoint γh ζ γr η v.1 v.2 → v.2 = ψ v.1) := by
  have ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => stockOwnPhi γh ζ γr η β v.2)
        (stockOwnDelta γh ζ γr η v.2) v.1 :=
    Filter.Eventually.of_forall fun v => hasDerivAt_stockOwnPhi_beta γh ζ γr η v.1 v.2
  have hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => stockOwnPhi γh ζ γr η v.1 x)
        (stockOwnMiddlePhiDeriv γh ζ γr η v.1 v.2) v.2 := by
    filter_upwards [eventually_snd_mem_Ioo hx0 hx1,
      eventually_stockOwnRef_between (ζ := ζ) (η := η) hγh hγr hx0 hx1 h₁ h₂]
      with v hv hmid
    exact hasDerivAt_stockOwnPhi_x_of_between' (ζ := ζ) (η := η) (β := v.1)
      hγh hγr hv.1 hv.2 hmid.1 hmid.2
  have hca : ContinuousAt (fun v : ℝ × ℝ => stockOwnDelta γh ζ γr η v.2) (β₀, x₀) :=
    continuousAt_stockOwnDelta_pair (ζ := ζ) (η := η) hγh hγr hx0 hx1
  have hcb : ContinuousAt (fun v : ℝ × ℝ =>
      stockOwnMiddlePhiDeriv γh ζ γr η v.1 v.2) (β₀, x₀) :=
    continuousAt_stockOwnMiddlePhiDeriv_pair (ζ := ζ) (η := η) hγh hγr hx0 hx1
  exact exists_local_stockOwnFixedPoint_branch_beta_of_hasDerivAt
    (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    (a := fun _ y => stockOwnDelta γh ζ γr η y)
    (b := fun b y => stockOwnMiddlePhiDeriv γh ζ γr η b y)
    hx0 hx1 hfix ha hb hca hcb hderiv

/-! ## The middle derivative and the fold quadratic -/

/-- In the strict middle regime, vanishing of the `x`-derivative is equivalent to vanishing
of the fold quadratic. -/
lemma stockOwnMiddlePhiDeriv_ne_zero_iff_foldQuad_ne_zero
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockOwnMiddlePhiDeriv γh ζ γr η β x ≠ 0 ↔
      stockOwnFoldQuad γh ζ γr η β x ≠ 0 := by
  have hD := stockOwnFoldQuadDen_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh hγr hx0 hx1
  rw [stockOwnFoldQuad_eq_den_mul_deriv (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) (β := β) hγh hγr hx0 hx1]
  constructor
  · intro hd hzero
    exact hd ((mul_eq_zero.mp hzero).resolve_left hD.ne')
  · intro h hd
    exact h (by rw [hd, mul_zero])

end SafeAgents.StockChain.OwnFixedPoint.SimpleBranch
