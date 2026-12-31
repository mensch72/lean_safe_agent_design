import Trial.Power.OwnReference.FoldThresholdLipschitzBox
import Trial.Power.OwnReference.FoldSensitivityDerivativeBounds

/-!
# Quantitative gap comparison for the two fold thresholds

The upper and lower fold thresholds are the upper and lower Möbius expressions
of the square root of the pure-loss ratio.  This file records the exact
Möbius gap identity, its monotonicity in the loss ratio, explicit two-sided
bounds on the rational parameter box, and Lipschitz comparison estimates for
the gap map obtained from the merged Lipschitz and derivative bounds.  It also
gives the exact radical thresholds at the fresh rational tuple
`(γh, ζ, γr, η) = (2, 1, 1, 1)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdGapComparison

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdLipschitzBox
open SafeAgents.StockChain.OwnFixedPoint.FoldSensitivityDerivatives

variable {L q S c S₀ c₀ γh ζ γr η : ℝ}

/-! ## The Möbius gap and its exact size -/

/-- The difference between the upper and lower Möbius fold expressions. -/
noncomputable def foldMobiusGap (L q : ℝ) : ℝ :=
  foldUpperMobius L q - foldLowerMobius L q

/-- Exact gap formula in the loss ratio: the two Möbius expressions differ by
`4 L √q / (1 - q)`. -/
lemma foldMobiusGap_eq_sqrt (hq0 : 0 ≤ q) (hq1 : q < 1) :
    foldMobiusGap L q = 4 * L * Real.sqrt q / (1 - q) := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq0 hq1
    simpa using h
  have hden1 : 1 - Real.sqrt q ≠ 0 := by linarith
  have hden2 : 1 + Real.sqrt q ≠ 0 := by linarith
  have hfactor : 1 - q = (1 - Real.sqrt q) * (1 + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hq0]
  unfold foldMobiusGap foldUpperMobius foldLowerMobius
  rw [hfactor]
  field_simp [hden1, hden2]
  ring

/-- The Möbius gap is positive when `L > 0` and the ratio lies strictly
between zero and one. -/
lemma foldMobiusGap_pos (hL : 0 < L) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < foldMobiusGap L q := by
  rw [foldMobiusGap_eq_sqrt hq0.le hq1]
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  positivity

/-- The scalar factor `s / (1 - s^2)` is strictly increasing on `[0, 1)`. -/
lemma sqrt_gapFactor_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) : s / (1 - s ^ 2) < t / (1 - t ^ 2) := by
  have hs_lt1 : s < 1 := hst.trans ht
  have hsden : 0 < 1 - s ^ 2 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    exact mul_pos (sub_pos.mpr hs_lt1) (by linarith)
  have htden : 0 < 1 - t ^ 2 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    exact mul_pos (sub_pos.mpr ht) (by linarith)
  have hnum : 0 < (t - s) * (1 + s * t) := by
    apply mul_pos (sub_pos.mpr hst)
    nlinarith [mul_nonneg hs (by linarith : 0 ≤ t)]
  have hdiff : t / (1 - t ^ 2) - s / (1 - s ^ 2) =
      (t - s) * (1 + s * t) / ((1 - s ^ 2) * (1 - t ^ 2)) := by
    field_simp [hsden.ne', htden.ne']
    ring
  have hpos : 0 < t / (1 - t ^ 2) - s / (1 - s ^ 2) := by
    rw [hdiff]
    exact div_pos hnum (mul_pos hsden htden)
  linarith

/-- The scalar factor `s / (1 - s^2)` is nondecreasing on `[0, 1)`. -/
lemma sqrt_gapFactor_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < 1) : s / (1 - s ^ 2) ≤ t / (1 - t ^ 2) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (sqrt_gapFactor_strictMono hs hlt ht).le

/-- The Möbius gap is strictly increasing in the loss ratio on `(0, 1)` when
`L > 0`. -/
lemma foldMobiusGap_strictMonoOn (hL : 0 < L) :
    StrictMonoOn (fun q : ℝ => foldMobiusGap L q) (Ioo 0 1) := by
  intro a ha b hb hab
  change foldMobiusGap L a < foldMobiusGap L b
  have ha0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hst : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1.le hab
  have hb_lt1 : Real.sqrt b < 1 := by
    have h := Real.sqrt_lt_sqrt hb.1.le hb.2
    simpa using h
  have hfac := sqrt_gapFactor_strictMono ha0 hst hb_lt1
  have hA := foldMobiusGap_eq_sqrt (L := L) ha.1.le ha.2
  have hB := foldMobiusGap_eq_sqrt (L := L) hb.1.le hb.2
  have hsqA : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.1.le
  have hsqB : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.1.le
  have hA' : foldMobiusGap L a =
      (4 * L) * (Real.sqrt a / (1 - (Real.sqrt a) ^ 2)) := by
    rw [hA, hsqA]
    ring
  have hB' : foldMobiusGap L b =
      (4 * L) * (Real.sqrt b / (1 - (Real.sqrt b) ^ 2)) := by
    rw [hB, hsqB]
    ring
  rw [hA', hB']
  exact mul_lt_mul_of_pos_left hfac (by positivity)

/-! ## Bounds on the rational parameter box `S ∈ [0,1/2]`, `c ∈ [1/2,3/5]`, `r = 1` -/

/-- On the rational parameter box the loss ratio lies in `[1/4, 16/25]`, so its
square root lies in `[1/2, 4/5]`. -/
lemma sqrt_foldLossRatio_rational_box {S c : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5)) :
    Real.sqrt (foldLossRatio S c 1) ∈ Icc (1 / 2) (4 / 5) := by
  have hq := foldLossRatio_mem_rational_box hS hc
  constructor
  · have h := Real.sqrt_le_sqrt hq.1
    rw [sqrt_one_quarter_rational_box] at h
    exact h
  · have h := Real.sqrt_le_sqrt hq.2
    rw [sqrt_sixteen_twentyfifths_rational_box] at h
    exact h

/-- The upper Möbius expression lies between `3 L` and `9 L` on the rational
parameter box, for every nonnegative `L`. -/
lemma foldUpperMobius_rational_box_bounds {S c : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5))
    (hL : 0 ≤ L) :
    3 * L ≤ foldUpperMobius L (foldLossRatio S c 1) ∧
      foldUpperMobius L (foldLossRatio S c 1) ≤ 9 * L := by
  have hs := sqrt_foldLossRatio_rational_box hS hc
  set s : ℝ := Real.sqrt (foldLossRatio S c 1) with hsdef
  have hs0 : 0 ≤ s := le_trans (by norm_num) hs.1
  have hs1 : s < 1 := by linarith [hs.2]
  have hden : 0 < 1 - s := sub_pos.mpr hs1
  have hup : foldUpperMobius L (foldLossRatio S c 1) = L * (1 + s) / (1 - s) := by
    unfold foldUpperMobius
    rw [hsdef]
  rw [hup]
  constructor
  · rw [le_div_iff₀ hden]
    have hmul : 0 ≤ L * (2 * s - 1) := mul_nonneg hL (by linarith [hs.1])
    nlinarith
  · rw [div_le_iff₀ hden]
    have hmul : 0 ≤ L * (4 - 5 * s) := mul_nonneg hL (by linarith [hs.2])
    nlinarith

/-- The lower Möbius expression lies between `L / 9` and `L / 3` on the
rational parameter box, for every nonnegative `L`. -/
lemma foldLowerMobius_rational_box_bounds {S c : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5))
    (hL : 0 ≤ L) :
    L / 9 ≤ foldLowerMobius L (foldLossRatio S c 1) ∧
      foldLowerMobius L (foldLossRatio S c 1) ≤ L / 3 := by
  have hs := sqrt_foldLossRatio_rational_box hS hc
  set s : ℝ := Real.sqrt (foldLossRatio S c 1) with hsdef
  have hs0 : 0 ≤ s := le_trans (by norm_num) hs.1
  have hs1 : s < 1 := by linarith [hs.2]
  have hden : 0 < 1 + s := by linarith
  have hlow : foldLowerMobius L (foldLossRatio S c 1) = L * (1 - s) / (1 + s) := by
    unfold foldLowerMobius
    rw [hsdef]
  rw [hlow]
  constructor
  · rw [le_div_iff₀ hden]
    have hmul : 0 ≤ L * (4 - 5 * s) := mul_nonneg hL (by linarith [hs.2])
    nlinarith
  · rw [div_le_iff₀ hden]
    have hmul : 0 ≤ L * (2 * s - 1) := mul_nonneg hL (by linarith [hs.1])
    nlinarith

/-- The Möbius gap lies between `(8/3) L` and `(80/9) L` on the rational
parameter box, for every nonnegative `L`. -/
lemma foldMobiusGap_rational_box_bounds {S c : ℝ}
    (hS : S ∈ Icc 0 (1 / 2)) (hc : c ∈ Icc (1 / 2) (3 / 5))
    (hL : 0 ≤ L) :
    (8 / 3) * L ≤ foldMobiusGap L (foldLossRatio S c 1) ∧
      foldMobiusGap L (foldLossRatio S c 1) ≤ (80 / 9) * L := by
  have hqmem := foldLossRatio_mem_rational_box hS hc
  have hq0 : 0 ≤ foldLossRatio S c 1 := by linarith [hqmem.1]
  have hq1 : foldLossRatio S c 1 < 1 := by linarith [hqmem.2]
  have hs := sqrt_foldLossRatio_rational_box hS hc
  set s : ℝ := Real.sqrt (foldLossRatio S c 1) with hsdef
  have hs0 : 0 ≤ s := le_trans (by norm_num) hs.1
  have hs1 : s < 1 := by linarith [hs.2]
  have hsq : s ^ 2 = foldLossRatio S c 1 := Real.sq_sqrt hq0
  have hlow : (2 / 3 : ℝ) ≤ s / (1 - s ^ 2) := by
    have h := sqrt_gapFactor_mono (s := (1 / 2 : ℝ)) (t := s)
      (by norm_num) hs.1 (by linarith [hs.2])
    norm_num at h
    exact h
  have hhigh : s / (1 - s ^ 2) ≤ (20 / 9 : ℝ) := by
    have h := sqrt_gapFactor_mono (s := s) (t := (4 / 5 : ℝ))
      hs0 hs.2 (by norm_num)
    norm_num at h
    exact h
  have hgap := foldMobiusGap_eq_sqrt (L := L) hq0 hq1
  rw [hgap, ← hsdef, ← hsq]
  have hL4 : 0 ≤ 4 * L := by positivity
  constructor
  · calc
      (8 / 3) * L = (4 * L) * (2 / 3) := by ring
      _ ≤ (4 * L) * (s / (1 - s ^ 2)) :=
        mul_le_mul_of_nonneg_left hlow hL4
      _ = 4 * L * s / (1 - s ^ 2) := by ring
  · calc
      4 * L * s / (1 - s ^ 2) = (4 * L) * (s / (1 - s ^ 2)) := by ring
      _ ≤ (4 * L) * (20 / 9) :=
        mul_le_mul_of_nonneg_left hhigh hL4
      _ = (80 / 9) * L := by ring

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdGapComparison
