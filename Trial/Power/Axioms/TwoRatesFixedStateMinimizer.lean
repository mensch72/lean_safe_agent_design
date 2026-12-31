import Trial.Power.Axioms.TwoRatesFixedStateBoundary

/-!
# The exact fixed-stock minimiser of the two-round value at `θ = 1`

Write `c = √(g * (1 - a))`.  On the stock-limited side, the value is
`x⁻¹ + c² / (R - x)`.  A square identity gives its unconstrained minimum at
`R / (1 + c)`.  If `a * (1 + c) ≤ 1`, this point lies in the stock-limited
regime and is the global minimiser on `0 < x < R`.  Otherwise the global
minimiser is the regime crossing `a * R`.  The proofs use only the merged
two-round value formulas and elementary field algebra.
-/

namespace SafeAgents.TwoRates

theorem twoRoundStockLoss_sub_minimum {R x c : ℝ} (hR : 0 < R) (hx : 0 < x) (hxR : x < R) :
    x⁻¹ + c ^ 2 / (R - x) - (1 + c) ^ 2 / R =
      (R - (1 + c) * x) ^ 2 / (R * x * (R - x)) := by
  have hx' : x ≠ 0 := hx.ne'
  have hRx : R - x ≠ 0 := (sub_pos.mpr hxR).ne'
  field_simp [hR.ne', hx', hRx]
  ring

theorem roundFixedStateValue_two_eq_stockLimited_inv {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hx : 0 < x) (hxR : x < R) (hreg : a * R ≤ x) :
    roundFixedStateValue 2 a R x g 1 =
      x⁻¹ + (Real.sqrt (g * (1 - a))) ^ 2 / (R - x) := by
  rw [roundFixedStateValue_two_eq_of_ge ha ha1 hg (by norm_num) hx hxR hreg]
  rw [Real.rpow_neg_one, Real.rpow_neg_one, inv_div]
  rw [Real.sq_sqrt (mul_nonneg hg.le (sub_pos.mpr ha1).le)]
  ring

theorem roundFixedStateValue_two_stockLimited_lower_bound {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R) (hx : 0 < x) (hxR : x < R) (hreg : a * R ≤ x) :
    (1 + Real.sqrt (g * (1 - a))) ^ 2 / R ≤ roundFixedStateValue 2 a R x g 1 := by
  rw [roundFixedStateValue_two_eq_stockLimited_inv ha ha1 hg hx hxR hreg]
  have hid := twoRoundStockLoss_sub_minimum hR hx hxR (c := Real.sqrt (g * (1 - a)))
  have hden : 0 < R * x * (R - x) := by positivity
  have hfrac : 0 ≤ (R - (1 + Real.sqrt (g * (1 - a))) * x) ^ 2 /
      (R * x * (R - x)) := div_nonneg (sq_nonneg _) hden.le
  linarith

theorem twoRoundStockLoss_critical {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    (R / (1 + c))⁻¹ + c ^ 2 / (R - R / (1 + c)) = (1 + c) ^ 2 / R := by
  have hc1 : 0 < 1 + c := by linarith
  have hx : 0 < R / (1 + c) := div_pos hR hc1
  have hxR : R / (1 + c) < R := by
    apply (div_lt_iff₀ hc1).2
    nlinarith [mul_pos hR hc]
  have hRx : R - R / (1 + c) ≠ 0 := (sub_pos.mpr hxR).ne'
  field_simp [hR.ne', hc1.ne', hc.ne', hx.ne', hRx]
  ring

theorem roundFixedStateValue_two_stepLimited_lower_bound {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R) (hx : 0 < x) (hreg : x ≤ a * R) :
    (1 + Real.sqrt (g * (1 - a))) ^ 2 / R ≤ roundFixedStateValue 2 a R x g 1 := by
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  have hlowcross := roundFixedStateValue_two_stockLimited_lower_bound ha ha1 hg hR hCross hCrossR (le_refl (a * R))
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg (by norm_num) hCross (le_refl _)] at hlowcross
  rw [Real.rpow_neg_one, Real.rpow_one] at hlowcross
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg (by norm_num) hx hreg,
    Real.rpow_neg_one, Real.rpow_one]
  have hinv : (a * R)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hCross hx).2 hreg
  have hC : 0 ≤ 1 + g * a := by positivity
  exact hlowcross.trans (mul_le_mul_of_nonneg_left hinv hC)

theorem roundFixedStateValue_two_lower_bound {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R) (hx : 0 < x) (hxR : x < R) :
    (1 + Real.sqrt (g * (1 - a))) ^ 2 / R ≤ roundFixedStateValue 2 a R x g 1 := by
  rcases le_total x (a * R) with hreg | hreg
  · exact roundFixedStateValue_two_stepLimited_lower_bound ha ha1 hg hR hx hreg
  · exact roundFixedStateValue_two_stockLimited_lower_bound ha ha1 hg hR hx hxR hreg

theorem roundFixedStateValue_two_critical {a R g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R)
    (hcond : a * (1 + Real.sqrt (g * (1 - a))) ≤ 1) :
    roundFixedStateValue 2 a R (R / (1 + Real.sqrt (g * (1 - a)))) g 1 =
      (1 + Real.sqrt (g * (1 - a))) ^ 2 / R := by
  have hc : 0 < Real.sqrt (g * (1 - a)) :=
    Real.sqrt_pos.2 (mul_pos hg (sub_pos.mpr ha1))
  have hc1 : 0 < 1 + Real.sqrt (g * (1 - a)) := by linarith
  have hx : 0 < R / (1 + Real.sqrt (g * (1 - a))) := div_pos hR hc1
  have hxR : R / (1 + Real.sqrt (g * (1 - a))) < R := by
    apply (div_lt_iff₀ hc1).2
    nlinarith [mul_pos hR hc]
  have hreg : a * R ≤ R / (1 + Real.sqrt (g * (1 - a))) := by
    apply (le_div_iff₀ hc1).2
    calc
      a * R * (1 + Real.sqrt (g * (1 - a))) =
          (a * (1 + Real.sqrt (g * (1 - a)))) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hcond hR.le
      _ = R := one_mul R
  rw [roundFixedStateValue_two_eq_stockLimited_inv ha ha1 hg hx hxR hreg]
  exact twoRoundStockLoss_critical hR hc

theorem roundFixedStateValue_two_isMinOn_critical {a R g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R)
    (hcond : a * (1 + Real.sqrt (g * (1 - a))) ≤ 1) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g 1) (Set.Ioo 0 R)
      (R / (1 + Real.sqrt (g * (1 - a)))) := by
  rw [isMinOn_iff]
  intro x hx
  rw [roundFixedStateValue_two_critical ha ha1 hg hR hcond]
  exact roundFixedStateValue_two_lower_bound ha ha1 hg hR hx.1 hx.2

theorem twoRoundStockLoss_sub_stockLoss {R x y c : ℝ}
    (hx : 0 < x) (hxR : x < R) (hy : 0 < y) (hyR : y < R) :
    (x⁻¹ + c ^ 2 / (R - x)) - (y⁻¹ + c ^ 2 / (R - y)) =
      (x - y) * (c ^ 2 * x * y - (R - x) * (R - y)) /
        (x * y * (R - x) * (R - y)) := by
  field_simp [hx.ne', hy.ne', (sub_pos.mpr hxR).ne', (sub_pos.mpr hyR).ne']
  ring

theorem twoRoundCrossBracket_nonneg {a R x c : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hR : 0 < R) (hc : 0 < c) (hcond : 1 ≤ a * (1 + c)) (hreg : a * R ≤ x) :
    0 ≤ c ^ 2 * x * (a * R) - (R - x) * (R - a * R) := by
  have hac : 0 ≤ a * c - (1 - a) := by nlinarith
  have hsum : 0 ≤ a * c + (1 - a) := by positivity
  have hbase : 0 ≤ a * R * (a * c ^ 2 + (1 - a)) - (1 - a) * R := by
    have heq : a * R * (a * c ^ 2 + (1 - a)) - (1 - a) * R =
        R * ((a * c - (1 - a)) * (a * c + (1 - a))) := by ring
    rw [heq]
    exact mul_nonneg hR.le (mul_nonneg hac hsum)
  have hcoef : 0 ≤ a * c ^ 2 + (1 - a) := by positivity
  have hxcoef : a * R * (a * c ^ 2 + (1 - a)) ≤
      x * (a * c ^ 2 + (1 - a)) :=
    mul_le_mul_of_nonneg_right hreg hcoef
  calc
    0 ≤ R * (a * R * (a * c ^ 2 + (1 - a)) - (1 - a) * R) :=
      mul_nonneg hR.le hbase
    _ ≤ R * (x * (a * c ^ 2 + (1 - a)) - (1 - a) * R) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hxcoef _) hR.le
    _ = c ^ 2 * x * (a * R) - (R - x) * (R - a * R) := by ring

theorem roundFixedStateValue_two_stockLimited_cross_lower {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R) (hx : 0 < x) (hxR : x < R)
    (hcond : 1 ≤ a * (1 + Real.sqrt (g * (1 - a)))) (hreg : a * R ≤ x) :
    roundFixedStateValue 2 a R (a * R) g 1 ≤ roundFixedStateValue 2 a R x g 1 := by
  have hc : 0 < Real.sqrt (g * (1 - a)) :=
    Real.sqrt_pos.2 (mul_pos hg (sub_pos.mpr ha1))
  have hCross : 0 < a * R := mul_pos ha hR
  have hCrossR : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  rw [roundFixedStateValue_two_eq_stockLimited_inv ha ha1 hg hCross hCrossR (le_refl _),
    roundFixedStateValue_two_eq_stockLimited_inv ha ha1 hg hx hxR hreg]
  have hid := twoRoundStockLoss_sub_stockLoss (R := R) (x := x) (y := a * R)
    (c := Real.sqrt (g * (1 - a))) hx hxR hCross hCrossR
  have hbracket := twoRoundCrossBracket_nonneg ha ha1 hR hc hcond hreg
  have hden : 0 < x * (a * R) * (R - x) * (R - a * R) := by positivity
  have hnum : 0 ≤ (x - a * R) *
      ((Real.sqrt (g * (1 - a))) ^ 2 * x * (a * R) -
        (R - x) * (R - a * R)) :=
    mul_nonneg (sub_nonneg.mpr hreg) hbracket
  have hfrac := div_nonneg hnum hden.le
  linarith

theorem roundFixedStateValue_two_stepLimited_cross_lower {a R x g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R) (hx : 0 < x) (hreg : x ≤ a * R) :
    roundFixedStateValue 2 a R (a * R) g 1 ≤ roundFixedStateValue 2 a R x g 1 := by
  have hCross : 0 < a * R := mul_pos ha hR
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg (by norm_num) hCross (le_refl _),
    roundFixedStateValue_two_eq_of_le ha ha1 hg (by norm_num) hx hreg,
    Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_one]
  have hinv : (a * R)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hCross hx).2 hreg
  have hC : 0 ≤ 1 + g * a := by positivity
  exact mul_le_mul_of_nonneg_left hinv hC

theorem roundFixedStateValue_two_isMinOn_cross {a R g : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hR : 0 < R)
    (hcond : 1 ≤ a * (1 + Real.sqrt (g * (1 - a)))) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g 1) (Set.Ioo 0 R) (a * R) := by
  rw [isMinOn_iff]
  intro x hx
  rcases le_total x (a * R) with hreg | hreg
  · exact roundFixedStateValue_two_stepLimited_cross_lower ha ha1 hg hR hx.1 hreg
  · exact roundFixedStateValue_two_stockLimited_cross_lower ha ha1 hg hR hx.1 hx.2 hcond hreg

end SafeAgents.TwoRates
