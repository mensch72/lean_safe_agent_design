import Trial.Power.Axioms.TwoRatesGeneralMinimizerGlobal
import Trial.Power.Axioms.TwoRatesFixedStateGeneralGlobal

/-!
# Comparative statics of the explicit two-round fixed-stock minimiser

The global minimiser is written as one piecewise function.  The regime
condition is independent of the stock `R`; the critical branch is linear in
`R`, and the crossing branch is `a * R`.  This file proves stock scaling and
monotonicity, and subsequently comparisons in `a` and `g`, without repeating
the global optimality arguments.
-/

namespace SafeAgents.TwoRates

open Set

/-- The explicit global minimiser of the two-round fixed-state value on
`Ioo 0 R`.  The critical branch applies when `a * (1 + d) ≤ 1`, where
`d = (g * (1 - a) ^ θ) ^ (θ + 1)⁻¹`; otherwise the minimiser is the regime
crossing `a * R`. -/
noncomputable def twoRoundMinimizer (a R g θ : ℝ) : ℝ :=
  if a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1 then
    twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R
  else
    a * R

/-- The value at `twoRoundMinimizer`, in closed form. -/
noncomputable def twoRoundMinimumValue (a R g θ : ℝ) : ℝ :=
  if a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1 then
    (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ
  else
    (a ^ (-θ) + g) * R ^ (-θ)

/-- The root `C ^ (θ + 1)⁻¹` is weakly monotone in `C` for `θ > 0`. -/
theorem twoRoundStockRoot_le_of_le {θ C D : ℝ} (hθ : 0 < θ)
    (hC : 0 ≤ C) (hCD : C ≤ D) :
    twoRoundStockRoot θ C ≤ twoRoundStockRoot θ D := by
  unfold twoRoundStockRoot
  exact Real.rpow_le_rpow hC hCD (inv_nonneg.mpr (by linarith))

/-- The root `C ^ (θ + 1)⁻¹` is strictly monotone in `C` for `θ > 0`. -/
theorem twoRoundStockRoot_lt_of_lt {θ C D : ℝ} (hθ : 0 < θ)
    (hC : 0 < C) (hCD : C < D) :
    twoRoundStockRoot θ C < twoRoundStockRoot θ D := by
  unfold twoRoundStockRoot
  exact Real.rpow_lt_rpow hC.le hCD (inv_pos.mpr (by linarith))

/-- Increasing `a` strictly decreases the critical-point root. -/
theorem twoRoundStockRoot_lt_of_a_lt {a b g θ : ℝ}
    (ha : 0 < a) (hb : b < 1) (hab : a < b) (hg : 0 < g) (hθ : 0 < θ) :
    twoRoundStockRoot θ (g * (1 - b) ^ θ) <
      twoRoundStockRoot θ (g * (1 - a) ^ θ) := by
  have hb0 : 0 < 1 - b := sub_pos.mpr hb
  have ha0 : 0 < 1 - a := by linarith
  have hpow : (1 - b) ^ θ < (1 - a) ^ θ :=
    Real.rpow_lt_rpow hb0.le (by linarith) hθ
  have hC : 0 < g * (1 - b) ^ θ := mul_pos hg (Real.rpow_pos_of_pos hb0 θ)
  apply twoRoundStockRoot_lt_of_lt hθ hC
  exact mul_lt_mul_of_pos_left hpow hg

/-- Increasing `g` strictly increases the critical-point root. -/
theorem twoRoundStockRoot_lt_of_g_lt {a g h θ : ℝ}
    (ha : a < 1) (hg : 0 < g) (hgh : g < h) (hθ : 0 < θ) :
    twoRoundStockRoot θ (g * (1 - a) ^ θ) <
      twoRoundStockRoot θ (h * (1 - a) ^ θ) := by
  have ha0 : 0 < 1 - a := sub_pos.mpr ha
  have hpow : 0 < (1 - a) ^ θ := Real.rpow_pos_of_pos ha0 θ
  have hC : 0 < g * (1 - a) ^ θ := mul_pos hg hpow
  apply twoRoundStockRoot_lt_of_lt hθ hC
  exact mul_lt_mul_of_pos_right hgh hpow

/-- Weak monotonicity of the critical-point root in `g`. -/
theorem twoRoundStockRoot_le_of_g_le {a g h θ : ℝ}
    (ha : a < 1) (hg : 0 ≤ g) (hgh : g ≤ h) (hθ : 0 < θ) :
    twoRoundStockRoot θ (g * (1 - a) ^ θ) ≤
      twoRoundStockRoot θ (h * (1 - a) ^ θ) := by
  have ha0 : 0 < 1 - a := sub_pos.mpr ha
  have hpow : 0 ≤ (1 - a) ^ θ := (Real.rpow_pos_of_pos ha0 θ).le
  have hC : 0 ≤ g * (1 - a) ^ θ := mul_nonneg hg hpow
  apply twoRoundStockRoot_le_of_le hθ hC
  exact mul_le_mul_of_nonneg_right hgh hpow

/-- The explicit minimiser is a global minimiser on the feasible open
interval. -/
theorem twoRoundMinimizer_isMinOn {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g θ) (Ioo 0 R)
      (twoRoundMinimizer a R g θ) := by
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · rw [twoRoundMinimizer, if_pos h]
    exact roundFixedStateValue_two_isMinOn_critical_rpow ha ha1 hg hθ hR h
  · rw [twoRoundMinimizer, if_neg h]
    exact roundFixedStateValue_two_isMinOn_cross_rpow ha ha1 hg hθ hR
      (lt_of_not_ge h).le

/-- The closed-form minimum value is the value at the explicit minimiser. -/
theorem roundFixedStateValue_two_minimizer {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    roundFixedStateValue 2 a R (twoRoundMinimizer a R g θ) g θ =
      twoRoundMinimumValue a R g θ := by
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimizer, twoRoundMinimumValue, if_pos h]
    exact roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR h
  · simp only [twoRoundMinimizer, twoRoundMinimumValue, if_neg h]
    exact roundFixedStateValue_two_cross_value ha ha1 hg hθ hR

/-- The explicit minimiser is positive. -/
theorem twoRoundMinimizer_pos {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    0 < twoRoundMinimizer a R g θ := by
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · rw [twoRoundMinimizer, if_pos h]
    exact twoRoundStockCriticalPoint_pos hθ hC hR
  · rw [twoRoundMinimizer, if_neg h]
    exact mul_pos ha hR

/-- The explicit minimiser lies below the stock bound. -/
theorem twoRoundMinimizer_lt_stock {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    twoRoundMinimizer a R g θ < R := by
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · rw [twoRoundMinimizer, if_pos h]
    exact twoRoundStockCriticalPoint_lt hθ hC hR
  · rw [twoRoundMinimizer, if_neg h]
    simpa using mul_lt_mul_of_pos_right ha1 hR

/-- The explicit minimiser is homogeneous of degree one in the stock. -/
theorem twoRoundMinimizer_scale (a R g θ c : ℝ) :
    twoRoundMinimizer a (c * R) g θ = c * twoRoundMinimizer a R g θ := by
  unfold twoRoundMinimizer twoRoundStockCriticalPoint
  split_ifs <;> ring

/-- The explicit minimiser strictly increases with the stock bound. -/
theorem twoRoundMinimizer_lt_of_stock_lt {a R S g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hR : 0 < R) (hRS : R < S) :
    twoRoundMinimizer a R g θ < twoRoundMinimizer a S g θ := by
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hC
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimizer, twoRoundStockCriticalPoint, if_pos h]
    exact div_lt_div_of_pos_right hRS (by linarith)
  · simp only [twoRoundMinimizer, if_neg h]
    exact mul_lt_mul_of_pos_left hRS ha

/-- The explicit minimiser strictly increases with `a`, including across a
change of regime. -/
theorem twoRoundMinimizer_lt_of_a_lt {a b R g θ : ℝ}
    (ha : 0 < a) (hb : b < 1) (hab : a < b) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) :
    twoRoundMinimizer a R g θ < twoRoundMinimizer b R g θ := by
  have ha1 : a < 1 := hab.trans hb
  have hb0 : 0 < b := ha.trans hab
  have hCa : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hCb : 0 < g * (1 - b) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr hb) θ)
  have hda : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hCa
  have hdb : 0 < twoRoundStockRoot θ (g * (1 - b) ^ θ) :=
    twoRoundStockRoot_pos hCb
  have hd : twoRoundStockRoot θ (g * (1 - b) ^ θ) <
      twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_lt_of_a_lt ha hb hab hg hθ
  have hcrit : R / (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) <
      R / (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ)) :=
    (div_lt_div_iff_of_pos_left hR (by linarith) (by linarith)).2 (by linarith)
  by_cases hareg : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · by_cases hbreg : b * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ)) ≤ 1
    · simpa only [twoRoundMinimizer, twoRoundStockCriticalPoint,
        if_pos hareg, if_pos hbreg] using hcrit
    · simp only [twoRoundMinimizer, twoRoundStockCriticalPoint,
        if_pos hareg, if_neg hbreg]
      apply hcrit.trans
      rw [div_lt_iff₀ (by linarith : 0 < 1 + twoRoundStockRoot θ (g * (1 - b) ^ θ))]
      calc
        R = 1 * R := by ring
        _ < (b * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ))) * R :=
          mul_lt_mul_of_pos_right (lt_of_not_ge hbreg) hR
        _ = b * R * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ)) := by ring
  · by_cases hbreg : b * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ)) ≤ 1
    · simp only [twoRoundMinimizer, twoRoundStockCriticalPoint,
        if_neg hareg, if_pos hbreg]
      apply (mul_lt_mul_of_pos_right hab hR).trans_le
      rw [le_div_iff₀ (by linarith : 0 < 1 + twoRoundStockRoot θ (g * (1 - b) ^ θ))]
      calc
        b * R * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ)) =
            (b * (1 + twoRoundStockRoot θ (g * (1 - b) ^ θ))) * R := by ring
        _ ≤ 1 * R := mul_le_mul_of_nonneg_right hbreg hR.le
        _ = R := by ring
    · simp only [twoRoundMinimizer, if_neg hareg, if_neg hbreg]
      exact mul_lt_mul_of_pos_right hab hR

/-- The explicit minimiser is weakly antitone in `g`.  It can stay constant
on the crossing branch, so strict decrease is not asserted across regimes. -/
theorem twoRoundMinimizer_le_of_g_le {a R g h θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hgh : g ≤ h) (hθ : 0 < θ)
    (hR : 0 < R) :
    twoRoundMinimizer a R h θ ≤ twoRoundMinimizer a R g θ := by
  have hh : 0 < h := hg.trans_le hgh
  have hCa : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hCh : 0 < h * (1 - a) ^ θ :=
    mul_pos hh (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hdg : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hCa
  have hdh : 0 < twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hCh
  have hd : twoRoundStockRoot θ (g * (1 - a) ^ θ) ≤
      twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_le_of_g_le ha1 hg.le hgh hθ
  by_cases hgreg : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · by_cases hhref : a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ≤ 1
    · simp only [twoRoundMinimizer, twoRoundStockCriticalPoint,
        if_pos hgreg, if_pos hhref]
      exact (div_le_div_iff_of_pos_left hR (by linarith) (by linarith)).2 (by linarith)
    · simp only [twoRoundMinimizer, twoRoundStockCriticalPoint,
        if_pos hgreg, if_neg hhref]
      rw [le_div_iff₀ (by linarith : 0 < 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))]
      calc
        a * R * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) =
            (a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ))) * R := by ring
        _ ≤ 1 * R := mul_le_mul_of_nonneg_right hgreg hR.le
        _ = R := by ring
  · by_cases hhref : a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ≤ 1
    · have hgt : 1 < a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) :=
        lt_of_not_ge hgreg
      have hgt' : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤
          a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith
    · simpa only [twoRoundMinimizer, if_neg hgreg, if_neg hhref] using
        (le_refl (a * R))

/-- On the critical branch, increasing `g` strictly decreases the explicit
minimiser. -/
theorem twoRoundMinimizer_lt_of_g_lt_of_critical {a R g h θ : ℝ}
    (ha1 : a < 1) (hg : 0 < g) (hgh : g < h) (hθ : 0 < θ) (hR : 0 < R)
    (hgreg : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1)
    (hhref : a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ≤ 1) :
    twoRoundMinimizer a R h θ < twoRoundMinimizer a R g θ := by
  have hh : 0 < h := hg.trans hgh
  have hdg : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ))
  have hdh : 0 < twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hh (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ))
  have hd : twoRoundStockRoot θ (g * (1 - a) ^ θ) <
      twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_lt_of_g_lt ha1 hg hgh hθ
  simp only [twoRoundMinimizer, twoRoundStockCriticalPoint,
    if_pos hgreg, if_pos hhref]
  exact (div_lt_div_iff_of_pos_left hR (by linarith) (by linarith)).2 (by linarith)

/-- The closed-form minimum value strictly decreases as the stock bound
increases. -/
theorem twoRoundMinimumValue_lt_of_stock_lt {a R S g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hRS : R < S) :
    twoRoundMinimumValue a S g θ < twoRoundMinimumValue a R g θ := by
  have hS : 0 < S := hR.trans hRS
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hC
  have hpow : S ^ (-θ) < R ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hS hR (neg_lt_zero.mpr hθ)).2 hRS
  by_cases h : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimumValue, if_pos h]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hS.le,
      ← Real.rpow_neg hR.le]
    exact mul_lt_mul_of_pos_left hpow
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) _)
  · simp only [twoRoundMinimumValue, if_neg h]
    exact mul_lt_mul_of_pos_left hpow
      (add_pos (Real.rpow_pos_of_pos ha (-θ)) hg)

/-- The critical-branch value strictly increases with `g`. -/
theorem twoRoundCriticalValue_lt_of_g_lt {a R g h θ : ℝ}
    (ha1 : a < 1) (hg : 0 < g) (hgh : g < h) (hθ : 0 < θ) (hR : 0 < R) :
    (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ <
      (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ^ (θ + 1) / R ^ θ := by
  have hdg : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ))
  have hd : twoRoundStockRoot θ (g * (1 - a) ^ θ) <
      twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_lt_of_g_lt ha1 hg hgh hθ
  apply div_lt_div_of_pos_right _ (Real.rpow_pos_of_pos hR θ)
  exact Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)

/-- The crossing-branch value strictly increases with `g`. -/
theorem twoRoundCrossValue_lt_of_g_lt {a R g h θ : ℝ}
    (hgh : g < h) (hR : 0 < R) :
    (a ^ (-θ) + g) * R ^ (-θ) < (a ^ (-θ) + h) * R ^ (-θ) := by
  exact mul_lt_mul_of_pos_right (by linarith [hgh])
    (Real.rpow_pos_of_pos hR (-θ))

/-- The closed-form minimum value strictly increases with `g`, including
across a change of regime. -/
theorem twoRoundMinimumValue_lt_of_g_lt {a R g h θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hgh : g < h) (hθ : 0 < θ)
    (hR : 0 < R) :
    twoRoundMinimumValue a R g θ < twoRoundMinimumValue a R h θ := by
  have hh : 0 < h := hg.trans hgh
  have hdg : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ))
  have hdh : 0 < twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hh (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ))
  have hd : twoRoundStockRoot θ (g * (1 - a) ^ θ) <
      twoRoundStockRoot θ (h * (1 - a) ^ θ) :=
    twoRoundStockRoot_lt_of_g_lt ha1 hg hgh hθ
  by_cases hgreg : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · by_cases hhref : a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ≤ 1
    · simp only [twoRoundMinimumValue, if_pos hgreg, if_pos hhref]
      exact twoRoundCriticalValue_lt_of_g_lt ha1 hg hgh hθ hR
    · simp only [twoRoundMinimumValue, if_pos hgreg, if_neg hhref]
      have hmin := roundFixedStateValue_two_isMinOn_critical_rpow ha ha1 hg hθ hR hgreg
      have hcross : 0 < a * R := mul_pos ha hR
      have hcrossR : a * R < R := by
        simpa using mul_lt_mul_of_pos_right ha1 hR
      have hle := (isMinOn_iff.mp hmin) (a * R) ⟨hcross, hcrossR⟩
      rw [roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR hgreg,
        roundFixedStateValue_two_cross_value ha ha1 hg hθ hR] at hle
      exact hle.trans_lt (twoRoundCrossValue_lt_of_g_lt hgh hR)
  · by_cases hhref : a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) ≤ 1
    · have hgt : 1 < a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) :=
        lt_of_not_ge hgreg
      have hgt' : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤
          a * (1 + twoRoundStockRoot θ (h * (1 - a) ^ θ)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith
    · simp only [twoRoundMinimumValue, if_neg hgreg, if_neg hhref]
      exact twoRoundCrossValue_lt_of_g_lt hgh hR

end SafeAgents.TwoRates
