import Trial.Power.OwnReference.GeneralContinuation
import Trial.Power.OwnReference.StockOwnSaddleNode

/-!
# Local fold calculus for the own-reference fixed points

This file packages a scalar implicit-function theorem with an explicit
derivative formula, the tool for local branches and folds of `stockOwnPhi`
(whose partial derivatives in `x` and `β` are in `GeneralContinuation.lean`).
-/

namespace SafeAgents.StockChain.OwnFixedPoint.LocalFoldCalculus

open Filter Function
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-! ## A scalar implicit branch with explicit derivative -/

/-- **Scalar implicit branch with derivative.**  If `F p₀ x₀ = 0`, both partial
derivatives of `F` exist near `(p₀, x₀)` with continuous coefficients, and the
`x`-partial derivative at `(p₀, x₀)` is nonzero, then there is a locally unique
branch `ψ` through `(p₀, x₀)` which is differentiable at `p₀` with derivative
`- a / b`. -/
theorem exists_local_hasDerivAt_branch
    {F a b : ℝ → ℝ → ℝ} {p₀ x₀ : ℝ}
    (hzero : F p₀ x₀ = 0)
    (ha : ∀ᶠ v in 𝓝 (p₀, x₀),
      HasDerivAt (fun p => F p v.2) (a v.1 v.2) v.1)
    (hb : ∀ᶠ v in 𝓝 (p₀, x₀),
      HasDerivAt (fun x => F v.1 x) (b v.1 v.2) v.2)
    (hca : ContinuousAt (fun v : ℝ × ℝ => a v.1 v.2) (p₀, x₀))
    (hcb : ContinuousAt (fun v : ℝ × ℝ => b v.1 v.2) (p₀, x₀))
    (hb0 : b p₀ x₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ p₀ = x₀ ∧
      HasDerivAt ψ (-(a p₀ x₀ / b p₀ x₀)) p₀ ∧
      ContinuousAt ψ p₀ ∧
      (∀ᶠ p in 𝓝 p₀, F p (ψ p) = 0) ∧
      (∀ᶠ v in 𝓝 (p₀, x₀), F v.1 v.2 = 0 → v.2 = ψ v.1) := by
  let A : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun p x =>
    ContinuousLinearMap.toSpanSingleton ℝ (a p x)
  let B : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun p x =>
    ContinuousLinearMap.toSpanSingleton ℝ (b p x)
  have hdA : ∀ᶠ v in 𝓝 (p₀, x₀),
      HasFDerivAt (fun p => F p v.2) (A v.1 v.2) v.1 := by
    filter_upwards [ha] with v hv
    exact hv.hasFDerivAt
  have hdB : ∀ᶠ v in 𝓝 (p₀, x₀),
      HasFDerivAt (fun x => F v.1 x) (B v.1 v.2) v.2 := by
    filter_upwards [hb] with v hv
    exact hv.hasFDerivAt
  have hcA : ContinuousAt (uncurry A) (p₀, x₀) :=
    Continuation.continuousAt_toSpanSingleton_real hca
  have hcB : ContinuousAt (uncurry B) (p₀, x₀) :=
    Continuation.continuousAt_toSpanSingleton_real hcb
  have hB0 : (B p₀ x₀).IsInvertible :=
    Continuation.isInvertible_toSpanSingleton_real hb0
  let ψ : ℝ → ℝ := implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hψ0 : ψ p₀ = x₀ := by
    have h := (eventually_apply_eq_iff_implicitFunctionOfBivariate
      hdA hdB hcA hcB hB0).self_of_nhds
    exact h.mp rfl
  have hcont : ContinuousAt ψ p₀ := by
    rw [ContinuousAt, hψ0]
    exact tendsto_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hbranch : ∀ᶠ p in 𝓝 p₀, F p (ψ p) = 0 := by
    have h := eventually_apply_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
    filter_upwards [h] with p hp
    rw [hp, hzero]
  have hunique : ∀ᶠ v in 𝓝 (p₀, x₀), F v.1 v.2 = 0 → v.2 = ψ v.1 := by
    have h := eventually_apply_eq_iff_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
    filter_upwards [h] with v hv
    intro hFv
    have hψv : ψ v.1 = v.2 := hv.mp (by rw [hFv, hzero])
    exact hψv.symm
  have hstrict : HasStrictFDerivAt ψ (-(B p₀ x₀).inverse ∘L A p₀ x₀) p₀ :=
    hasStrictFDerivAt_implicitFunctionOfBivariate hdA hdB hcA hcB hB0
  have hF' : HasFDerivAt ψ (-(B p₀ x₀).inverse ∘L A p₀ x₀) p₀ :=
    hstrict.hasFDerivAt
  have hderiv0 : HasDerivAt ψ ((-(B p₀ x₀).inverse ∘L A p₀ x₀) 1) p₀ :=
    hasFDerivAt_iff_hasDerivAt.mp hF'
  have hval : ((-(B p₀ x₀).inverse ∘L A p₀ x₀) 1) = -(a p₀ x₀ / b p₀ x₀) := by
    have hA1 : A p₀ x₀ 1 = a p₀ x₀ := by
      simp [A, ContinuousLinearMap.toSpanSingleton_apply]
    have hinv : (B p₀ x₀).inverse (a p₀ x₀) = a p₀ x₀ / b p₀ x₀ := by
      rw [hB0.inverse_apply_eq]
      simp [B, ContinuousLinearMap.toSpanSingleton_apply]
      field_simp [hb0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, hA1,
      hinv]
  have hderiv : HasDerivAt ψ (-(a p₀ x₀ / b p₀ x₀)) p₀ :=
    hderiv0.congr_deriv hval
  exact ⟨ψ, hψ0, hderiv, hcont, hbranch, hunique⟩

end SafeAgents.StockChain.OwnFixedPoint.LocalFoldCalculus
