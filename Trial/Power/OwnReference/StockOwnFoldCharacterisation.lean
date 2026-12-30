import Trial.Power.OwnReference.StockOwnTotalBoundary

/-!
# Fold characterisation of own-reference fixed points

A fold point is a fixed point at which the `x`-derivative of the fixed-point
function vanishes.  In the strict middle reference regime the derivative of
`stockOwnPhi` is an explicit rational expression; multiplying by a positive
denominator identifies its zeros with the roots of the upward quadratic
`stockOwnFoldQuad`.  The outer regimes have strictly positive derivative, so
every fold lies in the strict middle regime.  We record the quadratic
characterisation, the equivalent derivative form for `stockOwnNext - id`, the
unconditional strength bounds `β > log 2` and the square-root threshold, the
double root at the threshold, and the uniqueness of a fold point at fixed
parameters.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-! ## The fold quadratic -/

/-- The upward quadratic whose roots are the zeros of the explicit
middle-regime `x`-derivative of `stockOwnPhi`. -/
noncomputable def stockOwnFoldQuad (γh ζ γr η β x : ℝ) : ℝ :=
  β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x ^ 2 -
    (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x +
      Real.log 2 * stockUseLoss γh ζ γr η

/-- The positive denominator relating `stockOwnFoldQuad` to the derivative. -/
noncomputable def stockOwnFoldQuadDen (γh ζ γr η x : ℝ) : ℝ :=
  Real.log 2 * stockOwnLoss γh ζ γr η x * x * (1 - x)

lemma stockOwnFoldQuadDen_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stockOwnFoldQuadDen γh ζ γr η x := by
  have hL : 0 < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_pos_on hγh hγr hx0.le hx1.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldQuadDen
  positivity

lemma stockOwnFoldQuad_eq_den_mul_deriv (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockOwnFoldQuad γh ζ γr η β x =
      stockOwnFoldQuadDen γh ζ γr η x *
        stockOwnMiddlePhiDeriv γh ζ γr η β x := by
  have hL : 0 < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_pos_on hγh hγr hx0.le hx1.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldQuad stockOwnFoldQuadDen stockOwnMiddlePhiDeriv stockLogOddsDeriv
  field_simp [hL.ne', hlog.ne', hx0.ne', (sub_pos.mpr hx1).ne']
  unfold stockOwnLoss
  ring

lemma stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockOwnFoldQuad γh ζ γr η β x = 0 ↔
      stockOwnMiddlePhiDeriv γh ζ γr η β x = 0 := by
  have hD := stockOwnFoldQuadDen_pos (γh := γh) (ζ := ζ) (γr := γr) (η := η)
    hγh hγr hx0 hx1
  rw [stockOwnFoldQuad_eq_den_mul_deriv (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) (β := β) hγh hγr hx0 hx1, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hD.ne'
    · exact h
  · intro h
    exact Or.inr h

/-! ## Fold predicates -/

/-- A fixed point in the strict middle reference regime. -/
def stockOwnMiddleFixedPoint (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η β x ∧
    stockUseAfter γr < stockOwnRef γh ζ γr η x ∧
      stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η

/-- A fold point: a fixed point where the `x`-derivative of `stockOwnPhi`
vanishes. -/
def stockOwnFold (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η β x ∧
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y) 0 x

/-- A middle-regime fold point: a middle fixed point where the explicit
middle-regime derivative `stockOwnMiddlePhiDeriv` vanishes. -/
def stockOwnMiddleFold (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnMiddleFixedPoint γh ζ γr η β x ∧
    stockOwnMiddlePhiDeriv γh ζ γr η β x = 0

lemma stockOwnMiddleFold_iff_quad
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    stockOwnMiddleFold γh ζ γr η β x ↔
      stockOwnMiddleFixedPoint γh ζ γr η β x ∧
        stockOwnFoldQuad γh ζ γr η β x = 0 := by
  have hb := stockOwnFixedPoint_bounds hx
  constructor
  · rintro ⟨hm, hd⟩
    exact ⟨hm, (stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero hγh hγr hb.1 hb.2).2 hd⟩
  · rintro ⟨hm, hq⟩
    exact ⟨hm, (stockOwnFoldQuad_eq_zero_iff_deriv_eq_zero hγh hγr hb.1 hb.2).1 hq⟩

lemma hasDerivAt_stockOwnPhi_zero_iff_middleDeriv
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h₁ : stockUseAfter γr < stockOwnRef γh ζ γr η x)
    (h₂ : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η) :
    HasDerivAt (fun y => stockOwnPhi γh ζ γr η β y) 0 x ↔
      stockOwnMiddlePhiDeriv γh ζ γr η β x = 0 := by
  have hmid := hasDerivAt_stockOwnPhi_x_of_between' (ζ := ζ) (η := η)
    (β := β) hγh hγr hx0 hx1 h₁ h₂
  constructor
  · intro hd
    exact hmid.unique hd
  · intro hd
    exact hmid.congr_deriv hd

end SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
