import Trial.Power.OwnReference.StockOwnBetaBoundary

/-!
# Explicit exponential rates at large own-reference strength

The logistic form of the stock own-reference map gives quantitative bounds on
the distance of a fixed point from one. The upper rate uses the clipped gap at
`1 / 2`; the lower rate uses the full continuation-power gap and the standard
soft-maximum upper bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BetaBoundary

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order

variable {γh ζ γr η β x : ℝ}

/-- The positive gap which controls the large-strength lower bound for every
fixed point when the reference at `1 / 2` is above the use continuation. -/
noncomputable def stockOwnLargeStrengthGap (γh ζ γr η : ℝ) : ℝ :=
  min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
    (stockHoldAfter γh ζ γr η - stockUseAfter γr)

lemma stockOwnLargeStrengthGap_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    0 < stockOwnLargeStrengthGap γh ζ γr η := by
  unfold stockOwnLargeStrengthGap
  exact lt_min (sub_pos.mpr href)
    (sub_pos.mpr (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le))

/-- The complement of the logistic probability is the exponential odds divided
by one plus those odds. -/
lemma one_sub_stockLogistic_eq (t : ℝ) :
    1 - stockLogistic t = Real.exp (-t) / (1 + Real.exp (-t)) := by
  unfold stockLogistic
  have he : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- The logistic complement is at most the exponential odds. -/
lemma one_sub_stockLogistic_le_exp_neg (t : ℝ) :
    1 - stockLogistic t ≤ Real.exp (-t) := by
  rw [one_sub_stockLogistic_eq]
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-t) := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith [mul_nonneg he.le he.le]

/-- For a nonnegative logistic argument, the complement is at least half the
exponential odds. -/
lemma exp_neg_div_two_le_one_sub_stockLogistic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) / 2 ≤ 1 - stockLogistic t := by
  rw [one_sub_stockLogistic_eq]
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr ht)
  have hden : 0 < 1 + Real.exp (-t) := by positivity
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden).2
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]

/-- Every fixed point has an exponential upper bound on its distance from one,
with rate given by `stockOwnLargeStrengthGap`. -/
theorem one_sub_stockOwnFixedPoint_le_exp_neg
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    1 - x ≤ Real.exp (-(β * stockOwnLargeStrengthGap γh ζ γr η)) := by
  have hlower := stockOwnFixedPoint_ge_logistic hγh hθ hγr href hβ hx
  have hcomp := one_sub_stockLogistic_le_exp_neg
    (β * stockOwnLargeStrengthGap γh ζ γr η)
  change NoDiscount.stockLogistic
    (β * min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
      (stockHoldAfter γh ζ γr η - stockUseAfter γr)) ≤ x at hlower
  change 1 - NoDiscount.stockLogistic (β * stockOwnLargeStrengthGap γh ζ γr η) ≤
    Real.exp (-(β * stockOwnLargeStrengthGap γh ζ γr η)) at hcomp
  unfold stockOwnLargeStrengthGap at hcomp ⊢
  linarith

/-- Every fixed point also has an exponential lower bound on its distance from
one, using the full continuation-power gap. -/
theorem exp_neg_div_two_le_one_sub_stockOwnFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) / 2 ≤ 1 - x := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hupper := stockOwnFixedPoint_le hℓ.le hβ hx
  have hupper' : x ≤ NoDiscount.stockLogistic
      (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr)) := by
    simpa only [NoDiscount.stockLogistic] using hupper
  have hcomp := exp_neg_div_two_le_one_sub_stockLogistic
    (mul_nonneg hβ (sub_pos.mpr hℓ).le)
  linarith

/-- The two-sided exponential estimate for every own-reference fixed point in
the nondegenerate large-strength regime. -/
theorem stockOwnFixedPoint_exp_bounds
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) / 2 ≤ 1 - x ∧
      1 - x ≤ Real.exp (-(β * stockOwnLargeStrengthGap γh ζ γr η)) := by
  exact ⟨exp_neg_div_two_le_one_sub_stockOwnFixedPoint hγh hθ hγr hβ hx,
    one_sub_stockOwnFixedPoint_le_exp_neg hγh hθ hγr href hβ hx⟩

/-- The same exponential sandwich applies to the least extreme selection. -/
theorem stockOwnLeast_exp_bounds
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) / 2 ≤
        1 - stockOwnLeast γh ζ γr η β ∧
      1 - stockOwnLeast γh ζ γr η β ≤
        Real.exp (-(β * stockOwnLargeStrengthGap γh ζ γr η)) := by
  exact stockOwnFixedPoint_exp_bounds hγh hθ hγr href hβ
    (stockOwnLeast_fixedPoint hγh hθ hγr.le hβ)

/-- The same exponential sandwich applies to the greatest extreme selection. -/
theorem stockOwnGreatest_exp_bounds
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))) / 2 ≤
        1 - stockOwnGreatest γh ζ γr η β ∧
      1 - stockOwnGreatest γh ζ γr η β ≤
        Real.exp (-(β * stockOwnLargeStrengthGap γh ζ γr η)) := by
  exact stockOwnFixedPoint_exp_bounds hγh hθ hγr href hβ
    (stockOwnGreatest_fixedPoint hγh hθ hγr.le hβ)

end SafeAgents.StockChain.OwnFixedPoint.BetaBoundary
