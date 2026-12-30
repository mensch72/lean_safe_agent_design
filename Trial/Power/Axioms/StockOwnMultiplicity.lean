import Trial.Power.Axioms.TwoRatesStockOwnIntermediateExample

/-!
# Multiplicity of stock own-reference fixed points in the middle regime

At strength `2 * log 2`, the middle-regime fixed-point equation is algebraic:
it is a cubic whose leading coefficient is the squared difference of the two
pure losses.  Consequently no four distinct middle-regime fixed points exist.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Multiplicity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime

variable {γh ζ γr η x : ℝ}

/-- The algebraic equation for a middle-regime fixed point at strength
`2 * log 2`. -/
noncomputable def stockMiddleCubic (γh ζ γr η x : ℝ) : ℝ :=
  x * stockOwnLoss γh ζ γr η x ^ 2 - (1 - x) * stockUseTailLoss γr ^ 2

/-- A fixed point whose own loss lies strictly between the hold-tail and
use-tail losses. -/
def stockMiddleFixedPoint (γh ζ γr η x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η (2 * Real.log 2) x ∧
    stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr

/-- In the middle regime at strength `2 * log 2`, `stockOwnPhi` is the
logarithm of an explicit positive rational expression. -/
theorem stockOwnPhi_two_log_eq_log (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr) :
    stockOwnPhi γh ζ γr η (2 * Real.log 2) x =
      Real.log (x * (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) ^ 2 /
        (1 - x)) := by
  have hH : 0 < stockHoldTailLoss γh ζ γr η := stockHoldTailLoss_pos hγh hγr
  have hL : 0 < stockOwnLoss γh ζ γr η x := hH.trans hmiddle.1
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  have hlow : stockUseAfter γr < stockOwnRef γh ζ γr η x := by
    unfold stockUseAfter stockOwnRef
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    exact hmiddle.2
  have hhigh : stockOwnRef γh ζ γr η x < stockHoldAfter γh ζ γr η := by
    unfold stockOwnRef stockHoldAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hL]
    exact hmiddle.1
  have hΔ : stockOwnDelta γh ζ γr η x =
      Real.logb 2 (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) := by
    rw [stockOwnDelta_eq_of_between hlow.le hhigh.le]
    unfold stockOwnRef stockUseAfter
    rw [Real.logb_div hL.ne' hU.ne']
    ring
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hβlog : (2 * Real.log 2) *
      Real.logb 2 (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) =
        2 * Real.log (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) := by
    unfold Real.logb
    field_simp [hlog2] <;> ring
  unfold stockOwnPhi
  rw [hΔ, hβlog]
  have hy : 0 < stockOwnLoss γh ζ γr η x / stockUseTailLoss γr := div_pos hL hU
  rw [Real.log_div (by linarith : (1 - x) ≠ 0) hx0.ne']
  rw [Real.log_div (by positivity : x *
    (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) ^ 2 ≠ 0)
    (by linarith : (1 - x) ≠ 0)]
  rw [Real.log_mul hx0.ne' (pow_pos hy 2).ne', Real.log_pow]
  norm_num
  ring

/-- The signs of `stockOwnPhi` and of the general middle cubic agree. -/
theorem stockOwnPhi_two_log_sign_iff (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr) :
    (stockOwnPhi γh ζ γr η (2 * Real.log 2) x < 0 ↔
        stockMiddleCubic γh ζ γr η x < 0) ∧
      (0 < stockOwnPhi γh ζ γr η (2 * Real.log 2) x ↔
        0 < stockMiddleCubic γh ζ γr η x) := by
  have hH : 0 < stockHoldTailLoss γh ζ γr η := stockHoldTailLoss_pos hγh hγr
  have hL : 0 < stockOwnLoss γh ζ γr η x := hH.trans hmiddle.1
  have hU : 0 < stockUseTailLoss γr := stockUseTailLoss_pos hγr
  rw [stockOwnPhi_two_log_eq_log hγh hγr hx0 hx1 hmiddle]
  set R : ℝ := x * (stockOwnLoss γh ζ γr η x / stockUseTailLoss γr) ^ 2 /
    (1 - x) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    positivity
  have hden : 0 < (1 - x) * stockUseTailLoss γr ^ 2 := by positivity
  have hratio : R - 1 = stockMiddleCubic γh ζ γr η x /
      ((1 - x) * stockUseTailLoss γr ^ 2) := by
    rw [hRdef]
    unfold stockMiddleCubic
    field_simp [hU.ne', (sub_pos.mpr hx1).ne'] <;> ring
  constructor
  · rw [Real.log_neg_iff hRpos]
    constructor
    · intro h
      have hsub : R - 1 < 0 := by linarith
      rw [hratio] at hsub
      simpa using (div_lt_iff₀ hden).mp hsub
    · intro h
      have hdiv : stockMiddleCubic γh ζ γr η x /
          ((1 - x) * stockUseTailLoss γr ^ 2) < 0 :=
        (div_lt_iff₀ hden).2 (by simpa using h)
      have hsub : R - 1 < 0 := by rwa [hratio]
      linarith
  · rw [Real.log_pos_iff hRpos.le]
    constructor
    · intro h
      have hsub : 0 < R - 1 := by linarith
      rw [hratio] at hsub
      simpa using (lt_div_iff₀ hden).mp hsub
    · intro h
      have hdiv : 0 < stockMiddleCubic γh ζ γr η x /
          ((1 - x) * stockUseTailLoss γr ^ 2) :=
        (lt_div_iff₀ hden).2 (by simpa using h)
      have hsub : 0 < R - 1 := by rwa [hratio]
      linarith

/-- In the middle regime, zeros of `stockOwnPhi` are exactly zeros of the
 general middle cubic. -/
theorem stockOwnPhi_two_log_eq_zero_iff (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr) :
    stockOwnPhi γh ζ γr η (2 * Real.log 2) x = 0 ↔
      stockMiddleCubic γh ζ γr η x = 0 := by
  have hsign := stockOwnPhi_two_log_sign_iff hγh hγr hx0 hx1 hmiddle
  constructor
  · intro hφ
    rcases lt_trichotomy (stockMiddleCubic γh ζ γr η x) 0 with h | h | h
    · have := hsign.1.2 h
      linarith
    · exact h
    · have := hsign.2.2 h
      linarith
  · intro hC
    rcases lt_trichotomy (stockOwnPhi γh ζ γr η (2 * Real.log 2) x) 0 with h | h | h
    · have := hsign.1.1 h
      linarith
    · exact h
    · have := hsign.2.1 h
      linarith

/-- A middle-regime fixed point at strength `2 * log 2` is exactly a root of
`stockMiddleCubic` (with the bounds and middle inequalities made explicit). -/
theorem stockOwnFixedPoint_two_log_iff_middleCubic (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hmiddle : stockHoldTailLoss γh ζ γr η < stockOwnLoss γh ζ γr η x ∧
      stockOwnLoss γh ζ γr η x < stockUseTailLoss γr) :
    stockOwnFixedPoint γh ζ γr η (2 * Real.log 2) x ↔
      stockMiddleCubic γh ζ γr η x = 0 := by
  rw [stockOwnFixedPoint_iff_phi hx0 hx1]
  exact stockOwnPhi_two_log_eq_zero_iff hγh hγr hx0 hx1 hmiddle

/-- Every middle fixed point is a root of the general cubic. -/
theorem stockMiddleCubic_eq_zero_of_middleFixedPoint (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (h : stockMiddleFixedPoint γh ζ γr η x) :
    stockMiddleCubic γh ζ γr η x = 0 := by
  have hb := stockOwnFixedPoint_bounds h.1
  exact (stockOwnFixedPoint_two_log_iff_middleCubic hγh hγr hb.1 hb.2 h.2).1 h.1

/-- Expansion of the middle cubic.  Its leading coefficient is the squared
 difference of the pure hold and use losses. -/
theorem stockMiddleCubic_eq_expanded (γh ζ γr η x : ℝ) :
    stockMiddleCubic γh ζ γr η x =
      (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2 * x ^ 3 +
        2 * stockUseLoss γh ζ γr η *
          (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) * x ^ 2 +
        (stockUseLoss γh ζ γr η ^ 2 + stockUseTailLoss γr ^ 2) * x -
          stockUseTailLoss γr ^ 2 := by
  unfold stockMiddleCubic stockOwnLoss
  ring

/-- The monic cubic equation satisfied by every root of `stockMiddleCubic`.
The pure-loss strict inequality makes the leading coefficient nonzero. -/
theorem stockMiddleCubic_monic_eq_zero (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) {x : ℝ} (hx : stockMiddleCubic γh ζ γr η x = 0) :
    x ^ 3 +
        (2 * stockUseLoss γh ζ γr η *
          (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x ^ 2 +
        ((stockUseLoss γh ζ γr η ^ 2 + stockUseTailLoss γr ^ 2) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x +
        (-stockUseTailLoss γr ^ 2 /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) = 0 := by
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hd : stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η ≠ 0 :=
    sub_ne_zero.mpr hHU.ne
  have hA : (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2 ≠ 0 :=
    pow_ne_zero _ hd
  have hmonic : x ^ 3 +
        (2 * stockUseLoss γh ζ γr η *
          (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x ^ 2 +
        ((stockUseLoss γh ζ γr η ^ 2 + stockUseTailLoss γr ^ 2) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x +
        (-stockUseTailLoss γr ^ 2 /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) =
      stockMiddleCubic γh ζ γr η x /
        (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2 := by
    rw [stockMiddleCubic_eq_expanded]
    field_simp [hA] <;> ring
  rw [hmonic, hx, zero_div]

/-- The monic cubic equation associated with a middle fixed point. -/
theorem stockMiddleFixedPoint_monic_eq_zero (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) {x : ℝ} (hx : stockMiddleFixedPoint γh ζ γr η x) :
    x ^ 3 +
        (2 * stockUseLoss γh ζ γr η *
          (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x ^ 2 +
        ((stockUseLoss γh ζ γr η ^ 2 + stockUseTailLoss γr ^ 2) /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) * x +
        (-stockUseTailLoss γr ^ 2 /
            (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2) = 0 :=
  stockMiddleCubic_monic_eq_zero hγh hθ hγr
    (stockMiddleCubic_eq_zero_of_middleFixedPoint hγh.le hγr.le hx)

/-- **At most three middle-regime fixed points.**  Among any four middle fixed
points at strength `2 * log 2`, at least two must be equal. -/
theorem eq_or_eq_or_eq_of_stockMiddleFixedPoint (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) {x y z w : ℝ}
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hw : stockMiddleFixedPoint γh ζ γr η w) :
    x = y ∨ x = z ∨ x = w ∨ y = z ∨ y = w ∨ z = w := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  by_cases hyz : y = z
  · exact Or.inr (Or.inr (Or.inr (Or.inl hyz)))
  have h := eq_or_eq_or_eq_of_monic_cubic_roots
    (stockMiddleFixedPoint_monic_eq_zero hγh hθ hγr hx)
    (stockMiddleFixedPoint_monic_eq_zero hγh hθ hγr hy)
    (stockMiddleFixedPoint_monic_eq_zero hγh hθ hγr hz)
    (stockMiddleFixedPoint_monic_eq_zero hγh hθ hγr hw) hxy hxz hyz
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))

end SafeAgents.StockChain.OwnFixedPoint.Multiplicity
