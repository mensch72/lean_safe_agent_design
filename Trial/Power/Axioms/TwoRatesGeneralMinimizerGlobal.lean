import Trial.Power.Axioms.TwoRatesFixedStateGeneralMinimizer
import Trial.Power.Axioms.TwoRatesFixedStateBoundary

/-!
# The global fixed-stock minimiser of the two-round value for every `θ > 0`

For `0 < a < 1`, `R > 0`, `g > 0` and `θ > 0`, put
`C = g * (1 - a) ^ θ` and `d = C ^ (1 / (θ + 1)) = twoRoundStockRoot θ C`.
This file completes the general-`θ` analysis begun in
`TwoRatesFixedStateGeneralMinimizer.lean`.

* `roundFixedStateValue_two_eq_of_ge_rpow` rewrites the merged stock-limited
  value formula `x ^ (-θ) + g * ((R - x) / (1 - a)) ^ (-θ)` as the abstract
  loss `x ^ (-θ) + C * (R - x) ^ (-θ)`.
* `roundFixedStateValue_two_lower_bound_rpow` and
  `roundFixedStateValue_two_lower_bound_lt_rpow` extend the abstract critical
  lower bound to the actual two-round value on `(0, R)`, strictly off the
  critical point.
* If `a * (1 + d) ≤ 1` the point `twoRoundStockCriticalPoint θ C R` is the
  global minimiser on `(0, R)` with value `(1 + d) ^ (θ + 1) / R ^ θ`;
  otherwise `a * R` is the global minimiser with value
  `(a ^ (-θ) + g) * R ^ (-θ)`.  In both cases the minimiser is unique.
-/

namespace SafeAgents.TwoRates

open Set

/-- The stock-limited two-round value written with the abstract coefficient
`C = g * (1 - a) ^ θ`. -/
theorem roundFixedStateValue_two_eq_of_ge_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R) (h : a * R ≤ x) :
    roundFixedStateValue 2 a R x g θ =
      x ^ (-θ) + (g * (1 - a) ^ θ) * (R - x) ^ (-θ) := by
  rw [roundFixedStateValue_two_eq_of_ge ha ha1 hg hθ hx hxR h]
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hRx : 0 < R - x := sub_pos.mpr hxR
  have hdiv : ((R - x) / (1 - a)) ^ (-θ) = (R - x) ^ (-θ) * (1 - a) ^ θ := by
    rw [Real.div_rpow hRx.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul]
  rw [hdiv]
  ring

/-- Strict monotonicity of the stock-limited loss on `[R / (1 + d), R)`. -/
theorem twoRoundStockLoss_rpow_monotoneOn_lt {θ C R x y : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R)
    (hy : 0 < y) (hyR : y < R) (hxR : x < R)
    (hle : twoRoundStockCriticalPoint θ C R ≤ y) (hyx : y < x) :
    y ^ (-θ) + C * (R - y) ^ (-θ) < x ^ (-θ) + C * (R - x) ^ (-θ) := by
  have hx : 0 < x := hy.trans hyx
  have hRx : 0 < R - x := sub_pos.mpr hxR
  have hRy : 0 < R - y := sub_pos.mpr hyR
  have h1 := rpow_neg_sub_gt hθ hx hy hyx.ne'
  have hRne : R - x ≠ R - y := by
    intro h
    apply hyx.ne
    linarith
  have h2 := rpow_neg_sub_gt hθ hRx hRy hRne
  have hdiff : (R - x) - (R - y) = -(x - y) := by ring
  rw [hdiff] at h2
  have h2C := mul_lt_mul_of_pos_left h2 hC
  have h2C' : θ * C * (R - y) ^ (-θ - 1) * (x - y) <
      C * ((R - x) ^ (-θ) - (R - y) ^ (-θ)) := by
    have hEq : θ * C * (R - y) ^ (-θ - 1) * (x - y) =
        C * (-θ * (R - y) ^ (-θ - 1) * -(x - y)) := by ring
    rw [hEq]
    exact h2C
  have hcoef := twoRoundStockCoef_nonneg hθ hC hR hy hyR hle
  have hcoef' : 0 ≤ (C * (R - y) ^ (-θ - 1) - y ^ (-θ - 1)) * (x - y) :=
    mul_nonneg (sub_nonneg.mpr hcoef) (sub_pos.mpr hyx).le
  have hsum : 0 < (x ^ (-θ) - y ^ (-θ)) +
      C * ((R - x) ^ (-θ) - (R - y) ^ (-θ)) := by
    have h1' : -θ * y ^ (-θ - 1) * (x - y) < x ^ (-θ) - y ^ (-θ) := h1
    nlinarith [mul_nonneg hθ.le hcoef', h1', h2C']
  linarith

/-- In the step-limited regime the value at the crossing `a * R` is no larger
than at `x ≤ a * R`. -/
theorem roundFixedStateValue_two_step_ge_cross {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hreg : x ≤ a * R) :
    roundFixedStateValue 2 a R (a * R) g θ ≤ roundFixedStateValue 2 a R x g θ := by
  have hCross : 0 < a * R := mul_pos ha hR
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hCross le_rfl,
    roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hx hreg]
  have hpow : (a * R) ^ (-θ) ≤ x ^ (-θ) :=
    (Real.rpow_le_rpow_iff_of_neg hCross hx (neg_lt_zero.mpr hθ)).2 hreg
  have hcoeff : 0 ≤ 1 + g * a ^ θ := by
    have : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
    positivity
  exact mul_le_mul_of_nonneg_left hpow hcoeff

/-- Strict version of `roundFixedStateValue_two_step_ge_cross`. -/
theorem roundFixedStateValue_two_step_lt_cross {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hlt : x < a * R) :
    roundFixedStateValue 2 a R (a * R) g θ < roundFixedStateValue 2 a R x g θ := by
  have hCross : 0 < a * R := mul_pos ha hR
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hCross le_rfl,
    roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hx hlt.le]
  have hpow : (a * R) ^ (-θ) < x ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hCross hx (neg_lt_zero.mpr hθ)).2 hlt
  have hcoeff : 0 < 1 + g * a ^ θ := by
    have : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
    positivity
  exact mul_lt_mul_of_pos_left hpow hcoeff

/-- In the stock-limited regime under `1 ≤ a * (1 + d)`, the crossing `a * R`
is no larger than the value at `x ≥ a * R`. -/
theorem roundFixedStateValue_two_stock_ge_cross_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hxR : x < R)
    (hcond : 1 ≤ a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)))
    (hreg : a * R ≤ x) :
    roundFixedStateValue 2 a R (a * R) g θ ≤ roundFixedStateValue 2 a R x g θ := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  have hd := twoRoundStockRoot_pos (θ := θ) (C := g * (1 - a) ^ θ) hC
  have h1 : 0 < 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) := by linarith
  have hle : twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R ≤ a * R := by
    unfold twoRoundStockCriticalPoint
    apply (div_le_iff₀ h1).2
    calc
      R = 1 * R := (one_mul R).symm
      _ ≤ (a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))) * R :=
        mul_le_mul_of_nonneg_right hcond hR.le
      _ = (a * R) * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) := by ring
  rw [roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hCross hCrossR le_rfl,
    roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hx hxR hreg]
  exact twoRoundStockLoss_rpow_monotoneOn hθ hC hR hCross hCrossR hxR hle hreg

/-- Strict version of `roundFixedStateValue_two_stock_ge_cross_rpow`. -/
theorem roundFixedStateValue_two_stock_lt_cross_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hxR : x < R)
    (hcond : 1 ≤ a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)))
    (hreg : a * R < x) :
    roundFixedStateValue 2 a R (a * R) g θ < roundFixedStateValue 2 a R x g θ := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  have hd := twoRoundStockRoot_pos (θ := θ) (C := g * (1 - a) ^ θ) hC
  have h1 : 0 < 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) := by linarith
  have hle : twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R ≤ a * R := by
    unfold twoRoundStockCriticalPoint
    apply (div_le_iff₀ h1).2
    calc
      R = 1 * R := (one_mul R).symm
      _ ≤ (a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))) * R :=
        mul_le_mul_of_nonneg_right hcond hR.le
      _ = (a * R) * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) := by ring
  rw [roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hCross hCrossR le_rfl,
    roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hx hxR hreg.le]
  exact twoRoundStockLoss_rpow_monotoneOn_lt hθ hC hR hCross hCrossR hxR hle hreg

/-- The value at the crossing `x = a * R` in closed form. -/
theorem roundFixedStateValue_two_cross_value {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    roundFixedStateValue 2 a R (a * R) g θ = (a ^ (-θ) + g) * R ^ (-θ) := by
  have hCross : 0 < a * R := mul_pos ha hR
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hCross le_rfl]
  have hmul : (a * R) ^ (-θ) = a ^ (-θ) * R ^ (-θ) := by
    rw [Real.mul_rpow ha.le hR.le]
  rw [hmul]
  have haprod : a ^ θ * a ^ (-θ) = 1 := by
    rw [← Real.rpow_add ha]
    have h0 : θ + -θ = (0 : ℝ) := by ring
    rw [h0, Real.rpow_zero]
  have hga : g * a ^ θ * a ^ (-θ) = g := by
    rw [mul_assoc, haprod, mul_one]
  calc
    (1 + g * a ^ θ) * (a ^ (-θ) * R ^ (-θ)) =
        (a ^ (-θ) + g * a ^ θ * a ^ (-θ)) * R ^ (-θ) := by ring
    _ = (a ^ (-θ) + g) * R ^ (-θ) := by rw [hga]

/-- The critical point lies in the stock-limited regime exactly when
`a * (1 + d) ≤ 1`. -/
theorem twoRoundStockCriticalPoint_regime_iff {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    a * R ≤ twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R ↔
      a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1 := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hd := twoRoundStockRoot_pos (θ := θ) (C := g * (1 - a) ^ θ) hC
  have h1 : 0 < 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) := by linarith
  unfold twoRoundStockCriticalPoint
  rw [le_div_iff₀ h1]
  constructor
  · intro h
    by_contra hnot
    have hlt : 1 < a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) := lt_of_not_ge hnot
    have := mul_lt_mul_of_pos_right hlt hR
    nlinarith
  · intro h
    calc
      a * R * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) =
          (a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right h hR.le
      _ = R := one_mul R

/-- The critical point has the closed-form value `(1 + d) ^ (θ + 1) / R ^ θ`. -/
theorem roundFixedStateValue_two_critical_eq_rpow {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1) :
    roundFixedStateValue 2 a R
        (twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R) g θ =
      (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hxpos := twoRoundStockCriticalPoint_pos hθ hC hR
  have hxlt := twoRoundStockCriticalPoint_lt hθ hC hR
  have hreg : a * R ≤ twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R :=
    (twoRoundStockCriticalPoint_regime_iff ha ha1 hg hθ hR).2 hcond
  rw [roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hxpos hxlt hreg]
  exact twoRoundStockCriticalPoint_value hθ hC hR

/-- The critical lower bound for the actual two-round value on `(0, R)`. -/
theorem roundFixedStateValue_two_lower_bound_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hxR : x < R) :
    (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ ≤
      roundFixedStateValue 2 a R x g θ := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  rcases le_total x (a * R) with hreg | hreg
  · calc
      (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ
          ≤ (a * R) ^ (-θ) + (g * (1 - a) ^ θ) * (R - a * R) ^ (-θ) :=
            twoRoundStockLoss_rpow_lower_bound hθ hC hR hCross hCrossR
      _ = roundFixedStateValue 2 a R (a * R) g θ :=
            (roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hCross hCrossR le_rfl).symm
      _ ≤ roundFixedStateValue 2 a R x g θ :=
            roundFixedStateValue_two_step_ge_cross ha ha1 hg hθ hR hx hreg
  · rw [roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hx hxR hreg]
    exact twoRoundStockLoss_rpow_lower_bound hθ hC hR hx hxR

/-- Strict critical lower bound off the critical point. -/
theorem roundFixedStateValue_two_lower_bound_lt_rpow {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 < x) (hxR : x < R)
    (hne : x ≠ twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R) :
    (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ <
      roundFixedStateValue 2 a R x g θ := by
  have hC : 0 < g * (1 - a) ^ θ := by
    apply mul_pos hg
    exact Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  rcases le_total x (a * R) with hreg | hreg
  · rcases lt_or_eq_of_le hreg with hlt | heq
    · have hlb := roundFixedStateValue_two_lower_bound_rpow ha ha1 hg hθ hR hCross hCrossR
      have hltval := roundFixedStateValue_two_step_lt_cross ha ha1 hg hθ hR hx hlt
      exact lt_of_le_of_lt hlb hltval
    · subst heq
      have hne' : a * R ≠ twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R := hne
      have hlt := twoRoundStockLoss_rpow_lower_bound_lt hθ hC hR hCross hCrossR hne'
      rwa [← roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hCross hCrossR le_rfl] at hlt
  · rw [roundFixedStateValue_two_eq_of_ge_rpow ha ha1 hg hθ hx hxR hreg]
    exact twoRoundStockLoss_rpow_lower_bound_lt hθ hC hR hx hxR hne

/-- Uniqueness of the minimiser in the critical regime. -/
theorem roundFixedStateValue_two_eq_critical_iff {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1)
    (hx : x ∈ Ioo 0 R) :
    roundFixedStateValue 2 a R x g θ =
        (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ ↔
      x = twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R := by
  constructor
  · intro hval
    by_contra hne
    have hlt := roundFixedStateValue_two_lower_bound_lt_rpow ha ha1 hg hθ hR hx.1 hx.2 hne
    linarith
  · intro hxeq
    rw [hxeq]
    exact roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR hcond

/-- Uniqueness of the minimiser in the crossing regime. -/
theorem roundFixedStateValue_two_eq_cross_iff {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : 1 ≤ a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)))
    (hx : x ∈ Ioo 0 R) :
    roundFixedStateValue 2 a R x g θ = (a ^ (-θ) + g) * R ^ (-θ) ↔ x = a * R := by
  constructor
  · intro hval
    by_contra hne
    have hcrossval := roundFixedStateValue_two_cross_value ha ha1 hg hθ hR
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltval := roundFixedStateValue_two_step_lt_cross ha ha1 hg hθ hR hx.1 hlt
      rw [hcrossval] at hltval
      linarith
    · have hltval :=
        roundFixedStateValue_two_stock_lt_cross_rpow ha ha1 hg hθ hR hx.1 hx.2 hcond hgt
      rw [hcrossval] at hltval
      linarith
  · intro hxeq
    rw [hxeq]
    exact roundFixedStateValue_two_cross_value ha ha1 hg hθ hR

end SafeAgents.TwoRates
