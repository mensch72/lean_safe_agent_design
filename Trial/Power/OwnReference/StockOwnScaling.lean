import Trial.Power.OwnReference.StockOwnLimit
import Trial.Power.OwnReference.StockOwnOrder
import Trial.Power.OwnReference.StockOwnSmallStrengthHomotopy
import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness

/-!
# Exact scaling reduction for the stock own-reference equation

The scalar equation depends on `(γh, ζ, η)` only through `A = γh ^ ζ` and
`θ = η / ζ`.  The positive reparametrization
`(γh, ζ, η) ↦ (γh ^ c, ζ / c, η / c)` leaves every loss, the map, its fixed
points, and its extreme fixed points unchanged.  Taking `c = ζ` gives the
canonical normalization `ζ = 1`, `γh = A`, and `η = θ`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Scaling

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open Set Filter
open scoped Topology

variable {γh ζ γr η β x y c : ℝ}

/-- The power `γh ^ ζ` is invariant under the scaling symmetry. -/
theorem stockOwn_rpow_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    (γh ^ c) ^ (ζ / c) = γh ^ ζ := by
  rw [← Real.rpow_mul hγh]
  have hmul : c * (ζ / c) = ζ := by
    field_simp [hc]
  rw [hmul]

/-- The exponent ratio `η / ζ` is invariant under the scaling symmetry. -/
theorem stockOwn_theta_scale (hc : c ≠ 0) :
    (η / c) / (ζ / c) = η / ζ :=
  div_div_div_cancel_right₀ hc η ζ

theorem stockStartCount_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockStartCount (γh ^ c) (ζ / c) = stockStartCount γh ζ := by
  simp only [stockStartCount, stockOwn_rpow_scale hγh hc]

theorem stockHoldTailLoss_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockHoldTailLoss (γh ^ c) (ζ / c) γr (η / c) =
      stockHoldTailLoss γh ζ γr η := by
  simp only [stockHoldTailLoss, stockStartCount_scale hγh hc,
    stockOwn_theta_scale hc]

theorem stockHoldLoss_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockHoldLoss (γh ^ c) (ζ / c) γr (η / c) =
      stockHoldLoss γh ζ γr η := by
  simp only [stockHoldLoss, stockHoldTailLoss_scale hγh hc,
    stockStartCount_scale hγh hc, stockOwn_theta_scale hc]

theorem stockUseLoss_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockUseLoss (γh ^ c) (ζ / c) γr (η / c) =
      stockUseLoss γh ζ γr η := by
  simp only [stockUseLoss, stockStartCount_scale hγh hc,
    stockOwn_theta_scale hc]

theorem stockOwnLoss_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnLoss (γh ^ c) (ζ / c) γr (η / c) x =
      stockOwnLoss γh ζ γr η x := by
  simp only [stockOwnLoss, stockHoldLoss_scale hγh hc,
    stockUseLoss_scale hγh hc]

theorem stockOwnRef_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnRef (γh ^ c) (ζ / c) γr (η / c) x =
      stockOwnRef γh ζ γr η x := by
  simp only [stockOwnRef, stockOwnLoss_scale hγh hc]

theorem stockHoldAfter_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockHoldAfter (γh ^ c) (ζ / c) γr (η / c) =
      stockHoldAfter γh ζ γr η := by
  simp only [stockHoldAfter, stockHoldTailLoss_scale hγh hc]

theorem stockOwnDelta_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnDelta (γh ^ c) (ζ / c) γr (η / c) x =
      stockOwnDelta γh ζ γr η x := by
  simp only [stockOwnDelta, stockOwnRef_scale hγh hc,
    stockHoldAfter_scale hγh hc]

theorem stockOwnNext_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnNext (γh ^ c) (ζ / c) γr (η / c) β x =
      stockOwnNext γh ζ γr η β x := by
  simp only [stockOwnNext, stockOwnRef_scale hγh hc,
    stockHoldAfter_scale hγh hc]

theorem stockOwnPhi_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnPhi (γh ^ c) (ζ / c) γr (η / c) β x =
      stockOwnPhi γh ζ γr η β x := by
  simp only [stockOwnPhi, stockOwnDelta_scale hγh hc]

/-- Scaling preserves the fixed-point relation in both directions. -/
theorem stockOwnFixedPoint_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x ↔
      stockOwnFixedPoint γh ζ γr η β x := by
  unfold stockOwnFixedPoint
  rw [stockOwnNext_scale hγh hc]

theorem stockOwnIterHalf_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) (n : ℕ) :
    stockOwnIterHalf (γh ^ c) (ζ / c) γr (η / c) β n =
      stockOwnIterHalf γh ζ γr η β n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterHalf_succ, stockOwnIterHalf_succ, ih,
        stockOwnNext_scale hγh hc]

theorem stockOwnIterOne_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) (n : ℕ) :
    stockOwnIterOne (γh ^ c) (ζ / c) γr (η / c) β n =
      stockOwnIterOne γh ζ γr η β n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterOne_succ, stockOwnIterOne_succ, ih,
        stockOwnNext_scale hγh hc]

/-- The least fixed point is exactly invariant, not merely equal after taking
limits on one side. -/
theorem stockOwnLeast_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnLeast (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnLeast γh ζ γr η β := by
  unfold stockOwnLeast
  exact iSup_congr fun n => stockOwnIterHalf_scale hγh hc n

/-- The greatest fixed point is exactly invariant under scaling. -/
theorem stockOwnGreatest_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockOwnGreatest (γh ^ c) (ζ / c) γr (η / c) β =
      stockOwnGreatest γh ζ γr η β := by
  unfold stockOwnGreatest
  exact iInf_congr fun n => stockOwnIterOne_scale hγh hc n

/-- Uniqueness of the own-reference fixed point is invariant under scaling. -/
theorem stockOwnFixedPoint_unique_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    (∀ x y : ℝ,
      stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x →
      stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β y → x = y) ↔
    (∀ x y : ℝ,
      stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) := by
  constructor
  · intro h x y hx hy
    apply h
    · exact (stockOwnFixedPoint_scale (γr := γr) (β := β) (x := x) hγh hc).mpr hx
    · exact (stockOwnFixedPoint_scale (γr := γr) (β := β) (x := y) hγh hc).mpr hy
  · intro h x y hx hy
    apply h
    · exact (stockOwnFixedPoint_scale (γr := γr) (β := β) (x := x) hγh hc).mp hx
    · exact (stockOwnFixedPoint_scale (γr := γr) (β := β) (x := y) hγh hc).mp hy

/-- Existence and uniqueness transfer across the scaling symmetry. -/
theorem stockOwnFixedPoint_existsUnique_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    (∃! x : ℝ, stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x) ↔
      (∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x) := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, (stockOwnFixedPoint_scale hγh hc).mp hx, ?_⟩
    intro y hy
    exact huniq y ((stockOwnFixedPoint_scale (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (x := y) (c := c) hγh hc).mpr hy)
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, (stockOwnFixedPoint_scale hγh hc).mpr hx, ?_⟩
    intro y hy
    exact huniq y ((stockOwnFixedPoint_scale (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (x := y) (c := c) hγh hc).mp hy)

/-! ## Canonical normalization `ζ = 1` -/

/-- With `A = γh ^ ζ` and `θ = η / ζ`, the normalized parameters are
`(A, 1, θ)`. -/
theorem stockOwnNext_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnNext (γh ^ ζ) 1 γr (η / ζ) β x =
      stockOwnNext γh ζ γr η β x := by
  simpa only [div_self hζ.ne'] using
    (stockOwnNext_scale (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) (x := x) (c := ζ) hγh hζ.ne')

/-- The original map is literally the map at `(A, 1, θ)`. -/
theorem stockOwnNext_eq_normalized (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnNext γh ζ γr η β x =
      stockOwnNext (γh ^ ζ) 1 γr (η / ζ) β x :=
  (stockOwnNext_normalize hγh hζ).symm

theorem stockOwnFixedPoint_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnFixedPoint (γh ^ ζ) 1 γr (η / ζ) β x ↔
      stockOwnFixedPoint γh ζ γr η β x := by
  simpa only [div_self hζ.ne'] using
    (stockOwnFixedPoint_scale (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) (x := x) (c := ζ) hγh hζ.ne')

theorem stockOwnLeast_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnLeast (γh ^ ζ) 1 γr (η / ζ) β =
      stockOwnLeast γh ζ γr η β := by
  simpa only [div_self hζ.ne'] using
    (stockOwnLeast_scale (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) (c := ζ) hγh hζ.ne')

theorem stockOwnGreatest_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnGreatest (γh ^ ζ) 1 γr (η / ζ) β =
      stockOwnGreatest γh ζ γr η β := by
  simpa only [div_self hζ.ne'] using
    (stockOwnGreatest_scale (γh := γh) (ζ := ζ) (γr := γr) (η := η)
      (β := β) (c := ζ) hγh hζ.ne')

theorem stockOwnFixedPoint_existsUnique_normalize (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    (∃! x : ℝ, stockOwnFixedPoint (γh ^ ζ) 1 γr (η / ζ) β x) ↔
      (∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x) := by
  simpa only [div_self hζ.ne'] using
    (stockOwnFixedPoint_existsUnique_scale (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (c := ζ) hγh hζ.ne')

/-! ## Dependence on the two invariants alone -/

section SameInvariants

variable {γh₁ ζ₁ η₁ γh₂ ζ₂ η₂ : ℝ}

/-- If two parameter triples have the same `A = γh ^ ζ` and `θ = η / ζ`,
their own-reference maps are definitionally equal after unfolding the losses.
No positivity hypothesis is needed for this algebraic observation. -/
theorem stockOwnNext_of_invariants_eq
    (hA : γh₁ ^ ζ₁ = γh₂ ^ ζ₂) (hθ : η₁ / ζ₁ = η₂ / ζ₂) :
    stockOwnNext γh₁ ζ₁ γr η₁ β x = stockOwnNext γh₂ ζ₂ γr η₂ β x := by
  simp only [stockOwnNext, stockOwnRef, stockOwnLoss, stockHoldLoss, stockUseLoss,
    stockHoldTailLoss, stockUseTailLoss, stockHoldAfter, stockStartCount, hA, hθ]

theorem stockOwnFixedPoint_of_invariants_eq
    (hA : γh₁ ^ ζ₁ = γh₂ ^ ζ₂) (hθ : η₁ / ζ₁ = η₂ / ζ₂) :
    stockOwnFixedPoint γh₁ ζ₁ γr η₁ β x ↔
      stockOwnFixedPoint γh₂ ζ₂ γr η₂ β x := by
  unfold stockOwnFixedPoint
  rw [stockOwnNext_of_invariants_eq hA hθ]

end SameInvariants

/-- The hold continuation loss in the reduced coordinates `A` and `θ`. -/
theorem stockHoldTailLoss_eq_reduced (γh ζ γr η : ℝ) :
    stockHoldTailLoss γh ζ γr η =
      (1 + γh ^ ζ) ^ (-(η / ζ)) + γr * (2 : ℝ) ^ (-(η / ζ)) := by
  rfl

/-- The full hold loss in the reduced coordinates `A` and `θ`. -/
theorem stockHoldLoss_eq_reduced (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η =
      (1 + γh ^ ζ) ^ (-(η / ζ)) * (1 + γr) +
        (2 : ℝ) ^ (-(η / ζ)) * γr ^ 2 := by
  unfold stockHoldLoss stockHoldTailLoss stockStartCount
  ring

/-- The full use loss in the reduced coordinates `A` and `θ`. -/
theorem stockUseLoss_eq_reduced (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η =
      (1 + γh ^ ζ) ^ (-(η / ζ)) + γr + γr ^ 2 := by
  unfold stockUseLoss stockUseTailLoss stockStartCount
  ring

/-! ## Transfer of the small-strength criteria -/

theorem stockLossS_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    stockLossS (γh ^ c) (ζ / c) (η / c) = stockLossS γh ζ η := by
  simp only [stockLossS, stockStartCount_scale hγh hc, stockOwn_theta_scale hc]

theorem stockLossC_scale (hc : c ≠ 0) :
    stockLossC (ζ / c) (η / c) = stockLossC ζ η := by
  simp only [stockLossC, stockOwn_theta_scale hc]

theorem stockOwnSoftProb_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    SmallBeta.stockOwnSoftProb (γh ^ c) (ζ / c) γr (η / c) β =
      SmallBeta.stockOwnSoftProb γh ζ γr η β := by
  simp only [SmallBeta.stockOwnSoftProb, stockHoldAfter_scale hγh hc]

theorem stockOwn_small_beta_criterion_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    β * (stockUseLoss (γh ^ c) (ζ / c) γr (η / c) -
        stockHoldLoss (γh ^ c) (ζ / c) γr (η / c)) ≤
      4 * Real.log 2 * stockHoldLoss (γh ^ c) (ζ / c) γr (η / c) ↔
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc]

theorem stockOwn_soft_beta_criterion_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    β * (stockUseLoss (γh ^ c) (ζ / c) γr (η / c) -
        stockHoldLoss (γh ^ c) (ζ / c) γr (η / c)) ≤
      4 * Real.log 2 *
        (SmallBeta.stockOwnSoftProb (γh ^ c) (ζ / c) γr (η / c) β *
            stockHoldLoss (γh ^ c) (ζ / c) γr (η / c) +
          (1 - SmallBeta.stockOwnSoftProb (γh ^ c) (ζ / c) γr (η / c) β) *
            stockUseLoss (γh ^ c) (ζ / c) γr (η / c)) ↔
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 *
        (SmallBeta.stockOwnSoftProb γh ζ γr η β * stockHoldLoss γh ζ γr η +
          (1 - SmallBeta.stockOwnSoftProb γh ζ γr η β) * stockUseLoss γh ζ γr η) := by
  rw [stockUseLoss_scale hγh hc, stockHoldLoss_scale hγh hc,
    stockOwnSoftProb_scale hγh hc]

theorem stockOwn_gammaR_small_beta_criterion_scale (hγh : 0 ≤ γh) (hc : c ≠ 0) :
    β * (2 - stockLossS (γh ^ c) (ζ / c) (η / c) -
        stockLossC (ζ / c) (η / c)) ≤
      4 * Real.log 2 * min (stockLossS (γh ^ c) (ζ / c) (η / c))
        (stockLossC (ζ / c) (η / c)) ↔
    β * (2 - stockLossS γh ζ η - stockLossC ζ η) ≤
      4 * Real.log 2 * min (stockLossS γh ζ η) (stockLossC ζ η) := by
  rw [stockLossS_scale hγh hc, stockLossC_scale hc]

/-- The universal small-strength existence-uniqueness theorem transfers to the
scaled parameters with exactly the same numerical threshold. -/
theorem existsUnique_stockOwnFixedPoint_of_small_beta_scale
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hsmall : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ∃! x : ℝ, stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x :=
  (stockOwnFixedPoint_existsUnique_scale hγh.le hc).mpr
    (SmallBeta.existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hγr hβ hsmall)

/-- The soft small-strength uniqueness criterion is also scaling invariant. -/
theorem stockOwnFixedPoint_unique_of_small_beta_soft_scale
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) (hc : c ≠ 0)
    (hsmall : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 *
        (SmallBeta.stockOwnSoftProb γh ζ γr η β * stockHoldLoss γh ζ γr η +
          (1 - SmallBeta.stockOwnSoftProb γh ζ γr η β) * stockUseLoss γh ζ γr η))
    (hx : stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β x)
    (hy : stockOwnFixedPoint (γh ^ c) (ζ / c) γr (η / c) β y) : x = y := by
  apply SmallBeta.stockOwnFixedPoint_unique_of_small_beta_soft hγh hθ hγr hβ hsmall
  · exact (stockOwnFixedPoint_scale hγh.le hc).mp hx
  · exact (stockOwnFixedPoint_scale hγh.le hc).mp hy

end SafeAgents.StockChain.OwnFixedPoint.Scaling
