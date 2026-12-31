import Trial.Power.OwnReference.StockOwnFoldThresholdGammahZeroSecondOrder
import Trial.Power.OwnReference.StockOwnFoldThresholdEtaZeroRates

/-!
# Second-order fold-threshold expansions at the small `γr` boundary

The pure-loss ratio tends to one as `γr → 0⁺`.  This file expands its
defect from one to second order and composes the expansion with the Möbius
threshold maps.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries

variable {L S c r q : ℝ}

/-- Exact second-order expansion of the pure-loss ratio about `r = 0`. -/
lemma foldLossRatio_gammaR_zero_secondOrder (S c r : ℝ)
    (hS : S ≠ 0) (hD : S + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r =
      1 - (1 - S) * r / S +
        r ^ 2 * ((1 - S) * (1 + r) - S * (1 - c)) /
          (S * (S + r + r ^ 2)) := by
  unfold foldLossRatio
  field_simp [hS, hD]
  ring

/-- The quadratic remainder in the small-`r` ratio expansion is explicit. -/
lemma abs_foldLossRatio_gammaR_zero_secondOrder_remainder_le
    (hS : 0 < S) (hS1 : S ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    |foldLossRatio S c r - 1 + (1 - S) * r / S| ≤
      3 * r ^ 2 / S ^ 2 := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS.le hr
  have hrewrite : foldLossRatio S c r - 1 + (1 - S) * r / S =
      r ^ 2 * ((1 - S) * (1 + r) - S * (1 - c)) /
        (S * (S + r + r ^ 2)) := by
    rw [foldLossRatio_gammaR_zero_secondOrder S c r hS.ne' hD.ne']
    ring
  rw [hrewrite, abs_div, abs_mul, abs_of_nonneg (sq_nonneg r),
    abs_of_pos (mul_pos hS hD)]
  have hX0 : 0 ≤ (1 - S) * (1 + r) :=
    mul_nonneg (by linarith) (by linarith)
  have hY0 : 0 ≤ S * (1 - c) :=
    mul_nonneg hS.le (by linarith)
  have hX : (1 - S) * (1 + r) ≤ 2 := by
    calc
      (1 - S) * (1 + r) ≤ 1 * (1 + r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = 1 + r := by ring
      _ ≤ 2 := by linarith
  have hY : S * (1 - c) ≤ 1 := by
    calc
      S * (1 - c) ≤ 1 * (1 - c) :=
        mul_le_mul_of_nonneg_right hS1 (by linarith)
      _ = 1 - c := by ring
      _ ≤ 1 := by linarith
  have hC : |(1 - S) * (1 + r) - S * (1 - c)| ≤ 3 := by
    calc
      |(1 - S) * (1 + r) - S * (1 - c)| ≤
          |(1 - S) * (1 + r)| + |S * (1 - c)| := abs_sub _ _
      _ = (1 - S) * (1 + r) + S * (1 - c) := by
        rw [abs_of_nonneg hX0, abs_of_nonneg hY0]
      _ ≤ 2 + 1 := add_le_add hX hY
      _ = 3 := by norm_num
  have hDge : S ≤ S + r + r ^ 2 := by
    nlinarith [sq_nonneg r]
  have hden : S ^ 2 ≤ S * (S + r + r ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hDge hS.le
    simpa [pow_two] using h
  have hnum : r ^ 2 * |(1 - S) * (1 + r) - S * (1 - c)| ≤ 3 * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hC (sq_nonneg r)
    simpa [mul_comm] using h
  calc
    r ^ 2 * |(1 - S) * (1 + r) - S * (1 - c)| /
        (S * (S + r + r ^ 2)) ≤
        (3 * r ^ 2) / (S * (S + r + r ^ 2)) :=
      div_le_div_of_nonneg_right hnum (mul_pos hS hD).le
    _ ≤ (3 * r ^ 2) / S ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hS) hden
    _ = 3 * r ^ 2 / S ^ 2 := by ring

/-- The whole defect of the pure-loss ratio from one is at most `2*r/S`
on the same small-`r` box. -/
lemma abs_foldLossRatio_sub_one_gammaR_zero_le
    (hS : 0 < S) (hS1 : S ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    |foldLossRatio S c r - 1| ≤ 2 * r / S := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS.le hr
  have hq1 : foldLossRatio S c r ≤ 1 :=
    (foldLossRatio_lt_one hS.le hS1 hc1 hr).le
  have habs : |foldLossRatio S c r - 1| = 1 - foldLossRatio S c r := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq1)]
    ring
  rw [habs, one_sub_foldLossRatio_eq (S := S) (c := c) (r := r) hD.ne']
  have hnum0 : 0 ≤ r * (1 - S) + r ^ 2 * (1 - c) := by
    exact add_nonneg
      (mul_nonneg hr.le (by linarith))
      (mul_nonneg (sq_nonneg r) (by linarith))
  have hnum : r * (1 - S) + r ^ 2 * (1 - c) ≤ 2 * r := by
    have h1 : r * (1 - S) ≤ r := by
      have h := mul_le_mul_of_nonneg_left (by linarith : 1 - S ≤ 1) hr.le
      simpa using h
    have h2 : r ^ 2 * (1 - c) ≤ r := by
      have h2a : r ^ 2 * (1 - c) ≤ r ^ 2 := by
        simpa using
          (mul_le_mul_of_nonneg_left (by linarith : 1 - c ≤ 1) (sq_nonneg r))
      have h2b : r ^ 2 ≤ r := by
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
      linarith
    linarith
  have hden : S ≤ S + r + r ^ 2 := by
    nlinarith [sq_nonneg r]
  calc
    (r * (1 - S) + r ^ 2 * (1 - c)) / (S + r + r ^ 2) ≤
        (2 * r) / (S + r + r ^ 2) :=
      div_le_div_of_nonneg_right hnum hD.le
    _ ≤ (2 * r) / S :=
      div_le_div_of_nonneg_left (by positivity) hS hden
    _ = 2 * r / S := by ring

/-- The lower Möbius map has an explicit linear expansion at ratio one,
with a quadratic remainder on the small-`r` ratio box. -/
lemma abs_foldLowerMobius_gammaR_zero_secondOrder_le
    (hS : 0 < S) (hS1 : S ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    |foldLowerMobius L (foldLossRatio S c r) -
      L * (1 - S) * r / (4 * S)| ≤
      (15 * |L| / 4) * (r ^ 2 / S ^ 2) := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS.le hr
  have hq0 : 0 ≤ foldLossRatio S c r :=
    foldLossRatio_nonneg hS.le hc0 hr.le
  have hδ : |foldLossRatio S c r - 1| ≤ 2 * r / S :=
    abs_foldLossRatio_sub_one_gammaR_zero_le hS hS1 hc0 hc1 hr hr1
  have hrem : |foldLossRatio S c r - 1 - (-((1 - S) * r / S))| ≤
      3 * r ^ 2 / S ^ 2 := by
    simpa only [sub_neg_eq_add] using
      (abs_foldLossRatio_gammaR_zero_secondOrder_remainder_le
        hS hS1 hc0 hc1 hr hr1)
  have hmain := abs_foldLowerMobius_sub_linear_sub_le
    (L := L) (q := foldLossRatio S c r) (q₀ := (1 : ℝ))
    (d := -((1 - S) * r / S)) (E := 2 * r / S) (F := 3 * r ^ 2 / S ^ 2)
    hq0 (by norm_num) hδ hrem
  have hM1 : foldLowerMobius L (1 : ℝ) = 0 := by
    simp [foldLowerMobius]
  simp only [Real.sqrt_one, hM1] at hmain
  norm_num at hmain
  convert hmain using 1 <;> ring

/-- Exact reciprocal form of the upper Möbius map near ratio one. -/
lemma foldUpperMobius_gammaR_zero_reciprocal_eq
    (hq : 0 ≤ q) (hq1 : q < 1) :
    foldUpperMobius L q - 4 * L / (1 - q) + L =
      -2 * L / (1 + Real.sqrt q) := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hδ : 0 < 1 - q := sub_pos.mpr hq1
  have hsden : 0 < 1 - Real.sqrt q := sub_pos.mpr hs1
  have hsum : 0 < 1 + Real.sqrt q := by linarith
  unfold foldUpperMobius
  field_simp [hδ.ne', hsden.ne', hsum.ne']
  ring_nf
  rw [hsq]
  ring

/-- A scaled second-order bound for the upper Möbius map near ratio one.
The hypothesis `E ≤ a*r/2` keeps the defect bounded away from zero. -/
lemma abs_mul_foldUpperMobius_gammaR_zero_sub_le
    (hq : 0 ≤ q) (hq1 : q < 1) {a r E : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hδ : |1 - q - a * r| ≤ E)
    (hE : E ≤ a * r / 2) :
    |r * foldUpperMobius L q - 4 * L / a| ≤
      8 * |L| * E / (a ^ 2 * r) + 3 * |L| * r := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have hδpos : 0 < 1 - q := sub_pos.mpr hq1
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hδ
  have hδbounds := abs_le.mp hδ
  have hδlow : a * r / 2 ≤ 1 - q := by linarith
  have hsum : 0 < 1 + Real.sqrt q := by linarith
  have hU := foldUpperMobius_gammaR_zero_reciprocal_eq (L := L) hq hq1
  have hid : r * foldUpperMobius L q - 4 * L / a =
      4 * L * (a * r - (1 - q)) / ((1 - q) * a) +
        r * (-L - 2 * L / (1 + Real.sqrt q)) := by
    have hU' : foldUpperMobius L q =
        4 * L / (1 - q) - L - 2 * L / (1 + Real.sqrt q) := by
      linear_combination hU
    rw [hU']
    field_simp [hδpos.ne', ha.ne', hsum.ne']
    ring
  rw [hid]
  have hfirst : |4 * L * (a * r - (1 - q)) / ((1 - q) * a)| ≤
      8 * |L| * E / (a ^ 2 * r) := by
    have hnum : |a * r - (1 - q)| ≤ E := by
      simpa only [abs_sub_comm] using hδ
    have habs : |4 * L * (a * r - (1 - q)) / ((1 - q) * a)| =
        4 * |L| * |a * r - (1 - q)| / ((1 - q) * a) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hδpos, abs_of_pos ha]
      norm_num
    rw [habs]
    have hden : a ^ 2 * r / 2 ≤ (1 - q) * a := by
      have h := mul_le_mul_of_nonneg_right hδlow ha.le
      nlinarith
    calc
      4 * |L| * |a * r - (1 - q)| / ((1 - q) * a) ≤
          4 * |L| * E / ((1 - q) * a) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hδpos ha).le
        exact mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ 4 * |L| * E / (a ^ 2 * r / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 8 * |L| * E / (a ^ 2 * r) := by
        field_simp [ha.ne', hr.ne']
        ring
  have hsecond : |r * (-L - 2 * L / (1 + Real.sqrt q))| ≤ 3 * |L| * r := by
    have hfrac : |2 * L / (1 + Real.sqrt q)| ≤ 2 * |L| := by
      rw [abs_div, abs_mul, abs_of_pos hsum]
      norm_num
      exact div_le_self (by positivity) (by linarith)
    have hinside : |-L - 2 * L / (1 + Real.sqrt q)| ≤ 3 * |L| := by
      calc
        |-L - 2 * L / (1 + Real.sqrt q)| ≤
            |-L| + |2 * L / (1 + Real.sqrt q)| := abs_sub _ _
        _ = |L| + |2 * L / (1 + Real.sqrt q)| := by rw [abs_neg]
        _ ≤ |L| + 2 * |L| := add_le_add le_rfl hfrac
        _ = 3 * |L| := by ring
    rw [abs_mul, abs_of_pos hr]
    have h := mul_le_mul_of_nonneg_left hinside hr.le
    simpa [mul_comm] using h
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

/-- The scaled upper Möbius expansion for the pure-loss ratio at small `r`. -/
lemma abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le
    (hS : 0 < S) (hS1 : S < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 0 < r) (hrsmall : r ≤ (1 - S) * S / 6) :
    |r * foldUpperMobius L (foldLossRatio S c r) - 4 * L / ((1 - S) / S)| ≤
      8 * |L| * (3 * r ^ 2 / S ^ 2) / (((1 - S) / S) ^ 2 * r) +
        3 * |L| * r := by
  have hprod : (1 - S) * S ≤ 1 := by
    calc
      (1 - S) * S ≤ 1 * S :=
        mul_le_mul_of_nonneg_right (by linarith) hS.le
      _ = S := by ring
      _ ≤ 1 := hS1.le
  have hr1 : r ≤ 1 := by linarith
  have hq0 : 0 ≤ foldLossRatio S c r :=
    foldLossRatio_nonneg hS.le hc0 hr.le
  have hq1 : foldLossRatio S c r < 1 :=
    foldLossRatio_lt_one hS.le hS1.le hc1 hr
  have ha : 0 < (1 - S) / S := div_pos (sub_pos.mpr hS1) hS
  have hδ : |1 - foldLossRatio S c r - ((1 - S) / S) * r| ≤
      3 * r ^ 2 / S ^ 2 := by
    have h := abs_foldLossRatio_gammaR_zero_secondOrder_remainder_le
      hS hS1.le hc0 hc1 hr hr1
    rw [show 1 - foldLossRatio S c r - ((1 - S) / S) * r =
      -(foldLossRatio S c r - 1 + (1 - S) * r / S) by ring, abs_neg]
    exact h
  have hE : 3 * r ^ 2 / S ^ 2 ≤ ((1 - S) / S) * r / 2 := by
    have h := mul_le_mul_of_nonneg_left hrsmall
      (show 0 ≤ 6 * r * S by positivity)
    field_simp [hS.ne']
    nlinarith [h]
  exact abs_mul_foldUpperMobius_gammaR_zero_sub_le
    (L := L) hq0 hq1 ha hr hδ hE

/-- Simplified form of the scaled upper pure-loss-ratio expansion. -/
lemma abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le_simplified
    (hS : 0 < S) (hS1 : S < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hr : 0 < r) (hrsmall : r ≤ (1 - S) * S / 6) :
    |r * foldUpperMobius L (foldLossRatio S c r) - 4 * L * S / (1 - S)| ≤
      (24 * |L| / (1 - S) ^ 2 + 3 * |L|) * r := by
  have h := abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le
    (L := L) hS hS1 hc0 hc1 hr hrsmall
  have hleading : 4 * L / ((1 - S) / S) = 4 * L * S / (1 - S) := by
    field_simp [hS.ne', (sub_pos.mpr hS1).ne']
  rw [hleading] at h
  calc
    |r * foldUpperMobius L (foldLossRatio S c r) - 4 * L * S / (1 - S)| ≤
        8 * |L| * (3 * r ^ 2 / S ^ 2) / (((1 - S) / S) ^ 2 * r) +
          3 * |L| * r := h
    _ = (24 * |L| / (1 - S) ^ 2 + 3 * |L|) * r := by
      field_simp [hS.ne', hr.ne', (sub_pos.mpr hS1).ne']
      ring

variable {γh ζ γr η : ℝ}

/-- Second-order expansion of the lower stock fold threshold as `γr → 0⁺`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammaR_zero_secondOrder_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 < γr) (hγr1 : γr ≤ 1) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 * (1 - stockLossS γh ζ η) * γr /
        (4 * stockLossS γh ζ η)| ≤
      (15 * Real.log 2 / 4) *
        (γr ^ 2 / (stockLossS γh ζ η) ^ 2) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS : 0 < stockLossS γh ζ η := stockLossS_pos hγh.le
  have hS1 : stockLossS γh ζ η ≤ 1 := (stockLossS_lt_one hγh hθ).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have h := abs_foldLowerMobius_gammaR_zero_secondOrder_le
    (L := Real.log 2) hS hS1 hc0 hc1 hγr hγr1
  rwa [abs_of_pos (Real.log_pos (by norm_num))] at h

/-- Scaled second-order expansion of the upper stock fold threshold as
`γr → 0⁺`.  Multiplying by `γr` removes the reciprocal singularity. -/
theorem abs_mul_stockOwnFoldStrengthThreshold_gammaR_zero_secondOrder_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hγrsmall : γr ≤ (1 - stockLossS γh ζ η) * stockLossS γh ζ η / 6) :
    |γr * stockOwnFoldStrengthThreshold γh ζ γr η -
      4 * Real.log 2 * stockLossS γh ζ η / (1 - stockLossS γh ζ η)| ≤
      (24 * Real.log 2 / (1 - stockLossS γh ζ η) ^ 2 +
        3 * Real.log 2) * γr := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS : 0 < stockLossS γh ζ η := stockLossS_pos hγh.le
  have hS1 : stockLossS γh ζ η < 1 := stockLossS_lt_one hγh hθ
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have h := abs_mul_foldUpperMobius_foldLossRatio_gammaR_zero_sub_le_simplified
    (L := Real.log 2) hS hS1 hc0 hc1 hγr hγrsmall
  rwa [abs_of_pos (Real.log_pos (by norm_num))] at h

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
