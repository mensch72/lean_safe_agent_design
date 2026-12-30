import Trial.Power.OwnReference.StockOwnComparativeStatics
import Trial.Power.OwnReference.StockOwnSoftComparison

/-!
# Strict comparative statics through the clipped reference gap

The existing parameter comparisons are non-strict because the clipped reference
gap can be flat.  These lemmas isolate the exact additional inequality needed for
strictness of an extreme fixed point: the gap must strictly increase at the lower
extreme fixed point itself.  In particular, uniqueness alone is not used as a
substitute for this hypothesis, since a unique fixed point can remain `1 / 2` on
a flat branch.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.StrictParameterStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

/-- A pointwise strict increase at the least fixed point makes the least fixed
point strictly increase, given the usual pointwise non-strict comparison. -/
theorem stockOwnLeast_lt_of_next_le_of_next_lt
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y)
    (hstrict : stockOwnNext γh₁ ζ₁ γr₁ η₁ β (stockOwnLeast γh₁ ζ₁ γr₁ η₁ β) <
      stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnLeast γh₁ ζ₁ γr₁ η₁ β)) :
    stockOwnLeast γh₁ ζ₁ γr₁ η₁ β < stockOwnLeast γh₂ ζ₂ γr₂ η₂ β := by
  have hle := stockOwnLeast_le_of_next_le hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ hnext
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hfix₁ := stockOwnLeast_fixedPoint hγh₁ hθ₁ hγr₁ hβ
  have hfix₂ := stockOwnLeast_fixedPoint hγh₂ hθ₂ hγr₂ hβ
  rw [← heq] at hfix₂
  unfold stockOwnFixedPoint at hfix₁ hfix₂
  exact (ne_of_lt hstrict) (hfix₁.symm.trans hfix₂)

/-- A pointwise strict increase at the greatest fixed point makes the greatest
fixed point strictly increase, given the usual pointwise non-strict comparison. -/
theorem stockOwnGreatest_lt_of_next_le_of_next_lt
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ β : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁) (hγr₁ : 0 ≤ γr₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr₂ : 0 ≤ γr₂)
    (hβ : 0 ≤ β)
    (hnext : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      stockOwnNext γh₁ ζ₁ γr₁ η₁ β y ≤ stockOwnNext γh₂ ζ₂ γr₂ η₂ β y)
    (hstrict : stockOwnNext γh₁ ζ₁ γr₁ η₁ β (stockOwnGreatest γh₁ ζ₁ γr₁ η₁ β) <
      stockOwnNext γh₂ ζ₂ γr₂ η₂ β (stockOwnGreatest γh₁ ζ₁ γr₁ η₁ β)) :
    stockOwnGreatest γh₁ ζ₁ γr₁ η₁ β < stockOwnGreatest γh₂ ζ₂ γr₂ η₂ β := by
  have hle := stockOwnGreatest_le_of_next_le hγh₁ hθ₁ hγr₁ hγh₂ hθ₂ hγr₂ hβ hnext
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hfix₁ := stockOwnGreatest_fixedPoint hγh₁ hθ₁ hγr₁ hβ
  have hfix₂ := stockOwnGreatest_fixedPoint hγh₂ hθ₂ hγr₂ hβ
  rw [← heq] at hfix₂
  unfold stockOwnFixedPoint at hfix₁ hfix₂
  exact (ne_of_lt hstrict) (hfix₁.symm.trans hfix₂)

/-- Strict growth of the clipped gap at the lower least fixed point gives strict
growth of that least fixed point in `γh`. -/
theorem stockOwnLeast_lt_of_gammah_lt_of_refGap_lt
    {ζ γr η β a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef a ζ γr η (stockOwnLeast a ζ γr η β))
        (stockHoldAfter a ζ γr η) (stockUseAfter γr) <
      stockRefGap (stockOwnRef b ζ γr η (stockOwnLeast a ζ γr η β))
        (stockHoldAfter b ζ γr η) (stockUseAfter γr)) :
    stockOwnLeast a ζ γr η β < stockOwnLeast b ζ γr η β := by
  apply stockOwnLeast_lt_of_next_le_of_next_lt ha hθ hγr (ha.trans hab) hθ hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_gammah_le ha hab.le hζ hθ hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap at the lower greatest fixed point gives
strict growth of that greatest fixed point in `γh`. -/
theorem stockOwnGreatest_lt_of_gammah_lt_of_refGap_lt
    {ζ γr η β a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef a ζ γr η (stockOwnGreatest a ζ γr η β))
        (stockHoldAfter a ζ γr η) (stockUseAfter γr) <
      stockRefGap (stockOwnRef b ζ γr η (stockOwnGreatest a ζ γr η β))
        (stockHoldAfter b ζ γr η) (stockUseAfter γr)) :
    stockOwnGreatest a ζ γr η β < stockOwnGreatest b ζ γr η β := by
  apply stockOwnGreatest_lt_of_next_le_of_next_lt ha hθ hγr (ha.trans hab) hθ hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_gammah_le ha hab.le hζ hθ hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- At uniqueness at both endpoints, one strict gap inequality at the lower
unique fixed point gives strict growth of both extreme selections in `γh`. -/
theorem stockOwnGreatest_lt_of_gammah_lt_of_unique_of_refGap_lt
    {ζ γr η β a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hua : ∀ x y : ℝ, stockOwnFixedPoint a ζ γr η β x →
      stockOwnFixedPoint a ζ γr η β y → x = y)
    (hub : ∀ x y : ℝ, stockOwnFixedPoint b ζ γr η β x →
      stockOwnFixedPoint b ζ γr η β y → x = y)
    (hgap : stockRefGap (stockOwnRef a ζ γr η (stockOwnLeast a ζ γr η β))
        (stockHoldAfter a ζ γr η) (stockUseAfter γr) <
      stockRefGap (stockOwnRef b ζ γr η (stockOwnLeast a ζ γr η β))
        (stockHoldAfter b ζ γr η) (stockUseAfter γr)) :
    stockOwnGreatest a ζ γr η β < stockOwnGreatest b ζ γr η β := by
  have hlt := stockOwnLeast_lt_of_gammah_lt_of_refGap_lt ha hab hζ hθ hγr hβ hgap
  have haeq : stockOwnLeast a ζ γr η β = stockOwnGreatest a ζ γr η β :=
    hua _ _ (stockOwnLeast_fixedPoint ha hθ hγr hβ.le)
      (stockOwnGreatest_fixedPoint ha hθ hγr hβ.le)
  have hbeq : stockOwnLeast b ζ γr η β = stockOwnGreatest b ζ γr η β :=
    hub _ _ (stockOwnLeast_fixedPoint (ha.trans hab) hθ hγr hβ.le)
      (stockOwnGreatest_fixedPoint (ha.trans hab) hθ hγr hβ.le)
  rwa [haeq, hbeq] at hlt

/-- Strict growth of the clipped gap at the lower least fixed point gives strict
growth of that least fixed point in `η`. -/
theorem stockOwnLeast_lt_of_eta_lt_of_refGap_lt
    {γh ζ γr β a b : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (ha : 0 < a) (hab : a < b) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh ζ γr a (stockOwnLeast γh ζ γr a β))
        (stockHoldAfter γh ζ γr a) (stockUseAfter γr) <
      stockRefGap (stockOwnRef γh ζ γr b (stockOwnLeast γh ζ γr a β))
        (stockHoldAfter γh ζ γr b) (stockUseAfter γr)) :
    stockOwnLeast γh ζ γr a β < stockOwnLeast γh ζ γr b β := by
  apply stockOwnLeast_lt_of_next_le_of_next_lt hγh (div_pos ha hζ) hγr
    hγh (div_pos (ha.trans hab) hζ) hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_eta_le hγh hζ ha hab.le hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap at the lower greatest fixed point gives
strict growth of that greatest fixed point in `η`. -/
theorem stockOwnGreatest_lt_of_eta_lt_of_refGap_lt
    {γh ζ γr β a b : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (ha : 0 < a) (hab : a < b) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh ζ γr a (stockOwnGreatest γh ζ γr a β))
        (stockHoldAfter γh ζ γr a) (stockUseAfter γr) <
      stockRefGap (stockOwnRef γh ζ γr b (stockOwnGreatest γh ζ γr a β))
        (stockHoldAfter γh ζ γr b) (stockUseAfter γr)) :
    stockOwnGreatest γh ζ γr a β < stockOwnGreatest γh ζ γr b β := by
  apply stockOwnGreatest_lt_of_next_le_of_next_lt hγh (div_pos ha hζ) hγr
    hγh (div_pos (ha.trans hab) hζ) hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_eta_le hγh hζ ha hab.le hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap as `ζ` decreases gives a strict decrease
of the least fixed point as `ζ` increases. -/
theorem stockOwnLeast_lt_of_zeta_lt_of_refGap_lt
    {γh γr η β a b : ℝ} (hγh : 0 < γh) (ha : 0 < a) (hab : a < b)
    (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh b γr η (stockOwnLeast γh b γr η β))
        (stockHoldAfter γh b γr η) (stockUseAfter γr) <
      stockRefGap (stockOwnRef γh a γr η (stockOwnLeast γh b γr η β))
        (stockHoldAfter γh a γr η) (stockUseAfter γr)) :
    stockOwnLeast γh b γr η β < stockOwnLeast γh a γr η β := by
  apply stockOwnLeast_lt_of_next_le_of_next_lt hγh (div_pos hη (ha.trans hab)) hγr
    hγh (div_pos hη ha) hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_zeta_le hγh ha hab.le hη hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap as `ζ` decreases gives a strict decrease
of the greatest fixed point as `ζ` increases. -/
theorem stockOwnGreatest_lt_of_zeta_lt_of_refGap_lt
    {γh γr η β a b : ℝ} (hγh : 0 < γh) (ha : 0 < a) (hab : a < b)
    (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh b γr η (stockOwnGreatest γh b γr η β))
        (stockHoldAfter γh b γr η) (stockUseAfter γr) <
      stockRefGap (stockOwnRef γh a γr η (stockOwnGreatest γh b γr η β))
        (stockHoldAfter γh a γr η) (stockUseAfter γr)) :
    stockOwnGreatest γh b γr η β < stockOwnGreatest γh a γr η β := by
  apply stockOwnGreatest_lt_of_next_le_of_next_lt hγh (div_pos hη (ha.trans hab)) hγr
    hγh (div_pos hη ha) hγr hβ.le
  · intro y hy
    exact stockOwnNext_le_of_zeta_le hγh ha hab.le hη hγr hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap as `γr` decreases gives a strict decrease
of the least fixed point as `γr` increases. -/
theorem stockOwnLeast_lt_of_gammar_lt_of_refGap_lt
    {γh ζ η β a b : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (ha : 0 ≤ a) (hab : a < b) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh ζ b η (stockOwnLeast γh ζ b η β))
        (stockHoldAfter γh ζ b η) (stockUseAfter b) <
      stockRefGap (stockOwnRef γh ζ a η (stockOwnLeast γh ζ b η β))
        (stockHoldAfter γh ζ a η) (stockUseAfter a)) :
    stockOwnLeast γh ζ b η β < stockOwnLeast γh ζ a η β := by
  apply stockOwnLeast_lt_of_next_le_of_next_lt hγh hθ (ha.trans hab.le)
    hγh hθ ha hβ.le
  · intro y hy
    exact stockOwnNext_le_of_gammar_le hγh hθ ha hab.le hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

/-- Strict growth of the clipped gap as `γr` decreases gives a strict decrease
of the greatest fixed point as `γr` increases. -/
theorem stockOwnGreatest_lt_of_gammar_lt_of_refGap_lt
    {γh ζ η β a b : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (ha : 0 ≤ a) (hab : a < b) (hβ : 0 < β)
    (hgap : stockRefGap (stockOwnRef γh ζ b η (stockOwnGreatest γh ζ b η β))
        (stockHoldAfter γh ζ b η) (stockUseAfter b) <
      stockRefGap (stockOwnRef γh ζ a η (stockOwnGreatest γh ζ b η β))
        (stockHoldAfter γh ζ a η) (stockUseAfter a)) :
    stockOwnGreatest γh ζ b η β < stockOwnGreatest γh ζ a η β := by
  apply stockOwnGreatest_lt_of_next_le_of_next_lt hγh hθ (ha.trans hab.le)
    hγh hθ ha hβ.le
  · intro y hy
    exact stockOwnNext_le_of_gammar_le hγh hθ ha hab.le hβ.le hy
  · simp only [stockOwnNext_eq_stockLogistic_gap]
    exact NoDiscount.stockLogistic_strictMono (mul_lt_mul_of_pos_left hgap hβ)

end SafeAgents.StockChain.OwnFixedPoint.StrictParameterStatics
