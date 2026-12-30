import Trial.Power.Axioms.TwoRatesStockOwnLimit
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Local continuation of own-reference fixed points

This file packages the scalar implicit function theorem in derivative notation and
then applies it to the explicit no-discount own-reference equation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Continuation

open Filter Function
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open scoped Topology

/-- Multiplication by a nonzero real scalar is an invertible continuous linear map. -/
lemma isInvertible_toSpanSingleton_real {c : ℝ} (hc : c ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ c).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, hc]
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, hc]

/-- Continuity of a scalar function gives continuity of its associated
one-dimensional continuous linear maps. -/
lemma continuousAt_toSpanSingleton_real {a : ℝ → ℝ → ℝ} {u : ℝ × ℝ}
    (ha : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) u) :
    ContinuousAt (fun v : ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (a v.1 v.2)) u := by
  have h := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp ha
  convert h using 1
  funext v
  rfl

/-- **Scalar local continuation.** If `F β₀ x₀ = 0`, both partial derivatives
exist near `(β₀, x₀)` and are continuous there, and the partial derivative in
`x` is nonzero, then zeros of `F` locally form a continuous branch through
`(β₀, x₀)`. The last conclusion also gives local uniqueness of the branch. -/
theorem exists_local_continuous_branch_of_hasDerivAt
    {F a b : ℝ → ℝ → ℝ} {β₀ x₀ : ℝ}
    (hzero : F β₀ x₀ = 0)
    (ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => F β v.2) (a v.1 v.2) v.1)
    (hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => F v.1 x) (b v.1 v.2) v.2)
    (hca : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) (β₀, x₀))
    (hcb : ContinuousAt (fun v : ℝ × ℝ => b v.1 v.2) (β₀, x₀))
    (hb0 : b β₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧ ContinuousAt ψ β₀ ∧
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
  have hcA : ContinuousAt (uncurry A) (β₀, x₀) := by
    exact continuousAt_toSpanSingleton_real hca
  have hcB : ContinuousAt (uncurry B) (β₀, x₀) := by
    exact continuousAt_toSpanSingleton_real hcb
  have hB0 : (B β₀ x₀).IsInvertible :=
    isInvertible_toSpanSingleton_real hb0
  let ψ : ℝ → ℝ := implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hψ0 : ψ β₀ = x₀ := by
    have h := (eventually_apply_eq_iff_implicitFunctionOfBivariate
      hdA hdB hcA hcB hB0).self_of_nhds
    exact h.mp rfl
  have hcont : ContinuousAt ψ β₀ := by
    rw [ContinuousAt, hψ0]
    exact tendsto_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hbranch : ∀ᶠ β in 𝓝 β₀, F β (ψ β) = 0 := by
    have h := eventually_apply_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
    filter_upwards [h] with β hβ
    rw [hβ, hzero]
  have hunique : ∀ᶠ v in 𝓝 (β₀, x₀), F v.1 v.2 = 0 → v.2 = ψ v.1 := by
    have h := eventually_apply_eq_iff_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
    filter_upwards [h] with v hv
    intro hFv
    have hψv : ψ v.1 = v.2 := hv.mp (by rw [hFv, hzero])
    exact hψv.symm
  exact ⟨ψ, hψ0, hcont, hbranch, hunique⟩

/-- In the no-discount regime the kink difference is the constant negative hold power. -/
lemma stockOwnDelta_zero_discount {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (x : ℝ) :
    stockOwnDelta γh ζ 0 η x = -stockHoldAfter γh ζ 0 η := by
  have hpos : 0 < stockHoldAfter γh ζ 0 η :=
    NoDiscount.stockHoldAfter_zero_discount_pos hγh hθ
  unfold stockOwnDelta
  rw [NoDiscount.stockOwnRef_zero_discount, NoDiscount.stockUseAfter_zero]
  rw [max_eq_left (by simp : stockHoldAfter γh ζ 0 η - stockHoldAfter γh ζ 0 η ≤ 0),
    max_eq_right (by linarith : 0 ≤ stockHoldAfter γh ζ 0 η - 0)]
  ring

/-- The no-discount fixed-point function is affine in `β` and its only
`x`-dependence is the log-odds term. -/
lemma stockOwnPhi_zero_discount {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (β x : ℝ) :
    stockOwnPhi γh ζ 0 η β x =
      -(β * stockHoldAfter γh ζ 0 η) - Real.log ((1 - x) / x) := by
  unfold stockOwnPhi
  rw [stockOwnDelta_zero_discount hγh hθ]
  ring

/-- Partial derivative of the no-discount fixed-point function in `β`. -/
lemma hasDerivAt_stockOwnPhi_zero_discount_beta {γh ζ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (β x : ℝ) :
    HasDerivAt (fun b => stockOwnPhi γh ζ 0 η b x)
      (-stockHoldAfter γh ζ 0 η) β := by
  simp_rw [stockOwnPhi_zero_discount hγh hθ]
  convert ((hasDerivAt_id β).mul_const (stockHoldAfter γh ζ 0 η)).neg.sub_const
    (Real.log ((1 - x) / x)) using 1 <;> simp

/-- Partial derivative of the no-discount fixed-point function in `x`.
The derivative is strictly positive throughout `(0, 1)`. -/
lemma hasDerivAt_stockOwnPhi_zero_discount_x {γh ζ η β : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y => stockOwnPhi γh ζ 0 η β y)
      (1 / (1 - x) + 1 / x) x := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hratio : (1 - x) / x ≠ 0 := div_ne_zero hx1' hx0.ne'
  have hnum : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / y))
      (((-1) * x - (1 - x) * 1) / x ^ 2 / ((1 - x) / x)) x := by
    simpa only [id_eq, Pi.div_apply] using
      (hnum.div (hasDerivAt_id x) hx0.ne').log hratio
  simp_rw [stockOwnPhi_zero_discount hγh hθ]
  convert (hasDerivAt_const x (-(β * stockHoldAfter γh ζ 0 η))).sub hlog using 1
  field_simp [hx0.ne', hx1']
  ring

/-- **Local continuation in the no-discount regime.** Every interior fixed point
is transversal: the partial derivative in `x` is positive. Consequently it lies
on a locally unique continuous fixed-point branch in `β`. -/
theorem exists_local_stockOwnFixedPoint_branch_zero_discount
    {γh ζ η β₀ x₀ : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hfix : stockOwnFixedPoint γh ζ 0 η β₀ x₀) :
    ∃ ψ : ℝ → ℝ, ψ β₀ = x₀ ∧ ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ 0 η β (ψ β)) ∧
      (∀ᶠ v in 𝓝 (β₀, x₀),
        stockOwnFixedPoint γh ζ 0 η v.1 v.2 → v.2 = ψ v.1) := by
  let a : ℝ → ℝ → ℝ := fun _ _ => -stockHoldAfter γh ζ 0 η
  let b : ℝ → ℝ → ℝ := fun _ x => 1 / (1 - x) + 1 / x
  have hzero : stockOwnPhi γh ζ 0 η β₀ x₀ = 0 :=
    (stockOwnFixedPoint_iff_phi hx0 hx1).1 hfix
  have ha : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun β => stockOwnPhi γh ζ 0 η β v.2) (a v.1 v.2) v.1 := by
    exact Filter.Eventually.of_forall fun v =>
      hasDerivAt_stockOwnPhi_zero_discount_beta hγh hθ v.1 v.2
  have hsnd : Tendsto (fun v : ℝ × ℝ => v.2) (𝓝 (β₀, x₀)) (𝓝 x₀) :=
    continuousAt_snd
  have hv : ∀ᶠ v in 𝓝 (β₀, x₀), v.2 ∈ Set.Ioo 0 1 :=
    hsnd.eventually (Ioo_mem_nhds hx0 hx1)
  have hb : ∀ᶠ v in 𝓝 (β₀, x₀),
      HasDerivAt (fun x => stockOwnPhi γh ζ 0 η v.1 x) (b v.1 v.2) v.2 := by
    filter_upwards [hv] with v hv'
    exact hasDerivAt_stockOwnPhi_zero_discount_x hγh hθ hv'.1 hv'.2
  have hca : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) (β₀, x₀) :=
    continuousAt_const
  have hcb : ContinuousAt (fun v : ℝ × ℝ => b v.1 v.2) (β₀, x₀) := by
    have hx1' : 1 - x₀ ≠ 0 := sub_ne_zero.mpr hx1.ne'
    have hden1 : ContinuousAt (fun v : ℝ × ℝ => 1 - v.2) (β₀, x₀) :=
      continuousAt_const.sub continuousAt_snd
    have hden2 : ContinuousAt (fun v : ℝ × ℝ => v.2) (β₀, x₀) :=
      continuousAt_snd
    have hdiv1 : ContinuousAt (fun v : ℝ × ℝ => 1 / (1 - v.2)) (β₀, x₀) :=
      continuousAt_const.div hden1 hx1'
    have hdiv2 : ContinuousAt (fun v : ℝ × ℝ => 1 / v.2) (β₀, x₀) :=
      continuousAt_const.div hden2 hx0.ne'
    exact hdiv1.add hdiv2
  have hbpos : 0 < b β₀ x₀ := by
    dsimp [b]
    positivity
  obtain ⟨ψ, hψ0, hcont, hbranch, hunique⟩ :=
    exists_local_continuous_branch_of_hasDerivAt hzero ha hb hca hcb hbpos.ne'
  have htend : Tendsto ψ (𝓝 β₀) (𝓝 x₀) := by
    rw [← hψ0]
    exact hcont
  have hψmem : ∀ᶠ β in 𝓝 β₀, ψ β ∈ Set.Ioo 0 1 :=
    htend.eventually (Ioo_mem_nhds hx0 hx1)
  have hfixbranch : ∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ 0 η β (ψ β) := by
    filter_upwards [hbranch, hψmem] with β hβ hβmem
    exact (stockOwnFixedPoint_iff_phi hβmem.1 hβmem.2).2 hβ
  have hfixunique : ∀ᶠ v in 𝓝 (β₀, x₀),
      stockOwnFixedPoint γh ζ 0 η v.1 v.2 → v.2 = ψ v.1 := by
    filter_upwards [hunique] with v hv'
    intro hfixv
    have hbv := stockOwnFixedPoint_bounds hfixv
    exact hv' ((stockOwnFixedPoint_iff_phi hbv.1 hbv.2).1 hfixv)
  exact ⟨ψ, hψ0, hcont, hfixbranch, hfixunique⟩

/-- The local continuation theorem is non-vacuous at every strength: the
explicit logistic fixed point supplies the base point, and the local branch
agrees eventually with that explicit global branch. -/
theorem exists_local_stockOwnFixedPoint_branch_zero_discount_explicit
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) (β₀ : ℝ) :
    ∃ ψ : ℝ → ℝ,
      ψ β₀ = NoDiscount.stockLogistic (β₀ * stockHoldAfter γh ζ 0 η) ∧
      ContinuousAt ψ β₀ ∧
      (∀ᶠ β in 𝓝 β₀, stockOwnFixedPoint γh ζ 0 η β (ψ β)) ∧
      (∀ᶠ β in 𝓝 β₀,
        ψ β = NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η)) := by
  let x₀ := NoDiscount.stockLogistic (β₀ * stockHoldAfter γh ζ 0 η)
  have hx0 : 0 < x₀ := NoDiscount.stockLogistic_pos _
  have hx1 : x₀ < 1 := NoDiscount.stockLogistic_lt_one _
  have hfix : stockOwnFixedPoint γh ζ 0 η β₀ x₀ :=
    NoDiscount.stockOwnFixedPoint_zero_discount hγh hθ β₀
  obtain ⟨ψ, hψ0, hcont, hbranch, _hunique⟩ :=
    exists_local_stockOwnFixedPoint_branch_zero_discount hγh hθ hx0 hx1 hfix
  have hexplicit : ∀ᶠ β in 𝓝 β₀,
      ψ β = NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η) := by
    filter_upwards [hbranch] with β hβ
    exact NoDiscount.stockOwnFixedPoint_zero_discount_unique hγh hθ hβ
      (NoDiscount.stockOwnFixedPoint_zero_discount hγh hθ β)
  exact ⟨ψ, hψ0, hcont, hbranch, hexplicit⟩

/-- The project's logistic function is definitionally the real sigmoid up to
`1 / z = z⁻¹`. -/
lemma stockLogistic_eq_sigmoid (t : ℝ) :
    NoDiscount.stockLogistic t = Real.sigmoid t := by
  simp [NoDiscount.stockLogistic, Real.sigmoid_def, one_div]

/-- Function-level form of `stockLogistic_eq_sigmoid`. -/
lemma stockLogistic_eq_sigmoid_fun :
    NoDiscount.stockLogistic = Real.sigmoid := by
  funext t
  exact stockLogistic_eq_sigmoid t

/-- Exact derivative of the logistic probability. -/
lemma hasDerivAt_stockLogistic (t : ℝ) :
    HasDerivAt NoDiscount.stockLogistic
      (NoDiscount.stockLogistic t * (1 - NoDiscount.stockLogistic t)) t := by
  rw [stockLogistic_eq_sigmoid_fun]
  exact Real.hasDerivAt_sigmoid t

/-- Continuity of the logistic probability. -/
lemma continuous_stockLogistic : Continuous NoDiscount.stockLogistic := by
  rw [stockLogistic_eq_sigmoid_fun]
  exact continuous_sigmoid

/-- The explicit no-discount fixed-point branch is differentiable, with
derivative `ℓh * x * (1 - x)`. -/
lemma hasDerivAt_stockOwnFixedPoint_zero_discount_branch
    (γh ζ η β : ℝ) :
    HasDerivAt (fun b => NoDiscount.stockLogistic (b * stockHoldAfter γh ζ 0 η))
      (stockHoldAfter γh ζ 0 η *
        (NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η) *
          (1 - NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η)))) β := by
  have h := (hasDerivAt_stockLogistic (β * stockHoldAfter γh ζ 0 η)).comp β
    ((hasDerivAt_id β).mul_const (stockHoldAfter γh ζ 0 η))
  convert h using 1
  · funext b
    simp
  · ring

/-- The explicit no-discount fixed-point branch is continuous on the whole
real line, hence in particular on `β ≥ 0`. -/
lemma continuous_stockOwnFixedPoint_zero_discount_branch (γh ζ η : ℝ) :
    Continuous (fun β => NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η)) := by
  exact continuous_stockLogistic.comp (continuous_id.mul continuous_const)

/-- For positive stock parameters the explicit no-discount branch is strictly
increasing in `β`. -/
lemma strictMono_stockOwnFixedPoint_zero_discount_branch
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    StrictMono (fun β => NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η)) := by
  have hpos : 0 < stockHoldAfter γh ζ 0 η :=
    NoDiscount.stockHoldAfter_zero_discount_pos hγh hθ
  intro a b hab
  exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_right hab hpos)

/-- The explicit no-discount branch starts at `1/2` when `β = 0`. -/
lemma stockOwnFixedPoint_zero_discount_branch_at_zero (γh ζ η : ℝ) :
    NoDiscount.stockLogistic (0 * stockHoldAfter γh ζ 0 η) = 1 / 2 := by
  norm_num [NoDiscount.stockLogistic]

/-- The explicit no-discount branch tends to `1` as `β → ∞`. -/
lemma tendsto_stockOwnFixedPoint_zero_discount_branch_atTop
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    Tendsto (fun β => NoDiscount.stockLogistic (β * stockHoldAfter γh ζ 0 η))
      atTop (𝓝 1) :=
  NoDiscount.stockLogistic_mul_tendsto_one
    (NoDiscount.stockHoldAfter_zero_discount_pos hγh hθ)

end SafeAgents.StockChain.OwnFixedPoint.Continuation
