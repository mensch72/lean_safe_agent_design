import Trial.Power.Axioms.TwoRatesFixedStateGeneralMinimizer

/-!
# The global fixed-stock minimiser of the two-round value for general `θ`

The stock-limited branch is identified with the real-power loss analysed in
`TwoRatesFixedStateGeneralMinimizer`.  Its unconstrained critical point gives
the global minimiser when it lies in that regime; otherwise the regime crossing
is global, by strict decrease on the step-limited side and the proved
monotonicity on the stock-limited side.
-/

namespace SafeAgents.TwoRates

open Set

/-- The stock-limited two-round value as a sum of two real powers. -/
theorem roundFixedStateValue_two_eq_stockLimited_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R) (hreg : a * R ≤ x) :
    roundFixedStateValue 2 a R x g θ =
      x ^ (-θ) + (g * (1 - a) ^ θ) * (R - x) ^ (-θ) := by
  rw [roundFixedStateValue_two_eq_of_ge ha ha1 hg hθ hx hxR hreg]
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hRx : 0 < R - x := sub_pos.mpr hxR
  congr 1
  rw [Real.div_rpow hRx.le hb.le, Real.rpow_neg hb.le]
  field_simp [(Real.rpow_pos_of_pos hRx (-θ)).ne',
    (Real.rpow_pos_of_pos hb θ).ne']

/-- The value at the unconstrained stock-branch critical point, when that
point belongs to the stock-limited regime. -/
theorem roundFixedStateValue_two_critical_rpow {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1) :
    roundFixedStateValue 2 a R
        (twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R) g θ =
      (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ := by
  let C := g * (1 - a) ^ θ
  let d := twoRoundStockRoot θ C
  let xstar := twoRoundStockCriticalPoint θ C R
  have hC : 0 < C := mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hd : 0 < d := twoRoundStockRoot_pos hC
  have hxstar : 0 < xstar := twoRoundStockCriticalPoint_pos hθ hC hR
  have hxstarR : xstar < R := twoRoundStockCriticalPoint_lt hθ hC hR
  have hreg : a * R ≤ xstar := by
    dsimp [xstar, twoRoundStockCriticalPoint]
    apply (le_div_iff₀ (by linarith : 0 < 1 + d)).2
    calc
      a * R * (1 + d) = (a * (1 + d)) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hcond hR.le
      _ = R := one_mul R
  change roundFixedStateValue 2 a R xstar g θ = (1 + d) ^ (θ + 1) / R ^ θ
  rw [roundFixedStateValue_two_eq_stockLimited_rpow ha ha1 hg hθ hxstar hxstarR hreg]
  exact twoRoundStockCriticalPoint_value hθ hC hR

/-- If the unconstrained stock-branch critical point is feasible for that
branch, it is the global minimiser on the whole feasible open interval. -/
theorem roundFixedStateValue_two_isMinOn_critical_rpow {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g θ) (Ioo 0 R)
      (twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R) := by
  let C := g * (1 - a) ^ θ
  let d := twoRoundStockRoot θ C
  let xstar := twoRoundStockCriticalPoint θ C R
  have hC : 0 < C := mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hcross : 0 < a * R := mul_pos ha hR
  have hcrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  rw [isMinOn_iff]
  intro x hx
  rw [roundFixedStateValue_two_critical_rpow ha ha1 hg hθ hR hcond]
  change (1 + d) ^ (θ + 1) / R ^ θ ≤ roundFixedStateValue 2 a R x g θ
  rcases le_total x (a * R) with hstep | hstock
  · have hstep_le : roundFixedStateValue 2 a R (a * R) g θ ≤
        roundFixedStateValue 2 a R x g θ := by
      rcases eq_or_lt_of_le hstep with heq | hlt
      · rw [← heq]
      · exact (roundFixedStateValue_two_lt_of_lt_of_le ha ha1 hg hθ
          hx.1 hcross hlt (le_refl (a * R))).le
    apply le_trans ?_ hstep_le
    rw [roundFixedStateValue_two_eq_stockLimited_rpow ha ha1 hg hθ
      hcross hcrossR (le_refl (a * R))]
    exact twoRoundStockLoss_rpow_lower_bound hθ hC hR hcross hcrossR
  · rw [roundFixedStateValue_two_eq_stockLimited_rpow ha ha1 hg hθ
      hx.1 hx.2 hstock]
    exact twoRoundStockLoss_rpow_lower_bound hθ hC hR hx.1 hx.2

/-- If the unconstrained critical point lies on the step-limited side of the
regime crossing, the crossing itself is the global minimiser. -/
theorem roundFixedStateValue_two_isMinOn_cross_rpow {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : 1 ≤ a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g θ) (Ioo 0 R) (a * R) := by
  let C := g * (1 - a) ^ θ
  let d := twoRoundStockRoot θ C
  let xstar := twoRoundStockCriticalPoint θ C R
  have hC : 0 < C := mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hd : 0 < d := twoRoundStockRoot_pos hC
  have hcross : 0 < a * R := mul_pos ha hR
  have hcrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  have hxstar_cross : xstar ≤ a * R := by
    dsimp [xstar, twoRoundStockCriticalPoint]
    apply (div_le_iff₀ (by linarith : 0 < 1 + d)).2
    calc
      R = 1 * R := (one_mul R).symm
      _ ≤ (a * (1 + d)) * R := mul_le_mul_of_nonneg_right hcond hR.le
      _ = a * R * (1 + d) := by ring
  rw [isMinOn_iff]
  intro x hx
  rcases le_total x (a * R) with hstep | hstock
  · rcases eq_or_lt_of_le hstep with heq | hlt
    · rw [← heq]
    · exact (roundFixedStateValue_two_lt_of_lt_of_le ha ha1 hg hθ
        hx.1 hcross hlt (le_refl (a * R))).le
  · rw [roundFixedStateValue_two_eq_stockLimited_rpow ha ha1 hg hθ
      hcross hcrossR (le_refl (a * R)),
      roundFixedStateValue_two_eq_stockLimited_rpow ha ha1 hg hθ
      hx.1 hx.2 hstock]
    exact twoRoundStockLoss_rpow_monotoneOn hθ hC hR hcross hcrossR hx.2
      hxstar_cross hstock

end SafeAgents.TwoRates
