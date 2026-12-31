import Trial.Power.OwnReference.StockOwnFoldThresholdQuantitative
import Mathlib.Analysis.Complex.Exponential

/-!
# Quantitative estimates for the pure-loss ratio of the fold thresholds

The pure-loss ratio is written as a function of the two negative powers
`S = stockLossS` and `c = stockLossC`.  Exact difference formulas in these
variables give bounds on the ratio and on its variation on compact ratio boxes,
together with the Mobius ratio forms of both fold thresholds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.GammahInfinity
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

variable {L S S₀ c c₀ r q q₀ m R : ℝ}

/-- The pure hold-to-use loss ratio as a function of the two negative powers. -/
noncomputable def foldLossRatio (S c r : ℝ) : ℝ :=
  (S * (1 + r) + c * r ^ 2) / (S + r + r ^ 2)

/-- The stock loss ratio is the two-power ratio above. -/
theorem stockOwnLossRatio_eq_foldLossRatio (γh ζ γr η : ℝ) :
    stockOwnLossRatio γh ζ γr η =
      foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr := by
  rw [stockOwnLossRatio, foldLossRatio, stockHoldLoss_eq_formula,
    stockUseLoss_eq_formula]

/-- The denominator of `foldLossRatio` is positive for nonnegative `S` and
positive robot discounting. -/
lemma foldLossRatio_denom_pos (hS : 0 ≤ S) (hr : 0 < r) :
    0 < S + r + r ^ 2 := by
  positivity

/-- The two-power loss ratio is nonnegative in the physical parameter range. -/
lemma foldLossRatio_nonneg (hS : 0 ≤ S) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ foldLossRatio S c r := by
  unfold foldLossRatio
  positivity

/-- The two-power loss ratio is below one when both powers are at most one,
with `c < 1` and positive discounting. -/
lemma foldLossRatio_lt_one (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (hc1 : c < 1) (hr : 0 < r) : foldLossRatio S c r < 1 := by
  rw [foldLossRatio, div_lt_one (foldLossRatio_denom_pos hS hr)]
  nlinarith [sq_pos_of_pos hr, mul_nonneg hr.le (sub_nonneg.mpr hS1),
    mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hc1)]

/-- Exact difference formula in the first negative power. -/
lemma foldLossRatio_sub_sub_left (hS : S + r + r ^ 2 ≠ 0)
    (hS₀ : S₀ + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r - foldLossRatio S₀ c r =
      (S - S₀) * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        ((S + r + r ^ 2) * (S₀ + r + r ^ 2)) := by
  unfold foldLossRatio
  field_simp [hS, hS₀]
  ring

/-- Exact difference formula in the second negative power. -/
lemma foldLossRatio_sub_sub_right (hS : S + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r - foldLossRatio S c₀ r =
      (c - c₀) * r ^ 2 / (S + r + r ^ 2) := by
  unfold foldLossRatio
  field_simp [hS]
  ring

/-- The bracket in the first-power difference formula is positive. -/
lemma foldLossRatio_bracket_pos (hc1 : c < 1) (hr : 0 < r) :
    0 < (r + r ^ 2) * (1 + r) - c * r ^ 2 := by
  nlinarith [sq_pos_of_pos hr, mul_pos hr (sub_pos.mpr hc1)]

/-- The bracket in the first-power difference formula has an explicit upper
bound when `c` is nonnegative. -/
lemma foldLossRatio_bracket_le (hc : 0 ≤ c) :
    (r + r ^ 2) * (1 + r) - c * r ^ 2 ≤ (r + r ^ 2) * (1 + r) := by
  nlinarith [mul_nonneg hc (sq_nonneg r)]

/-- A global Lipschitz estimate in the first negative power, with constant
`1 / γr`. -/
lemma abs_foldLossRatio_sub_le_of_left (hS : 0 ≤ S) (hS₀ : 0 ≤ S₀)
    (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r) :
    |foldLossRatio S c r - foldLossRatio S₀ c r| ≤ |S - S₀| / r := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hD₀ : 0 < S₀ + r + r ^ 2 := foldLossRatio_denom_pos hS₀ hr
  have hA : 0 < r + r ^ 2 := by positivity
  have hDA : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  have hDA₀ : r + r ^ 2 ≤ S₀ + r + r ^ 2 := by linarith
  have hprod : (r + r ^ 2) * (r + r ^ 2) ≤
      (S + r + r ^ 2) * (S₀ + r + r ^ 2) :=
    mul_le_mul hDA hDA₀ (by positivity) (by positivity)
  rw [foldLossRatio_sub_sub_left hD.ne' hD₀.ne', abs_div, abs_mul,
    abs_of_pos (foldLossRatio_bracket_pos hc1 hr), abs_of_pos (mul_pos hD hD₀)]
  rw [div_le_iff₀ (mul_pos hD hD₀)]
  have hbr := foldLossRatio_bracket_le (c := c) (r := r) hc
  have hcount : 0 ≤ |S - S₀| := abs_nonneg _
  calc
    |S - S₀| * ((r + r ^ 2) * (1 + r) - c * r ^ 2)
        ≤ |S - S₀| * ((r + r ^ 2) * (1 + r)) :=
      mul_le_mul_of_nonneg_left hbr hcount
    _ = (|S - S₀| / r) * ((r + r ^ 2) * (r + r ^ 2)) := by
      field_simp [hr.ne']
    _ ≤ (|S - S₀| / r) * ((S + r + r ^ 2) * (S₀ + r + r ^ 2)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)

/-- A global Lipschitz estimate in the second negative power. -/
lemma abs_foldLossRatio_sub_le_of_right (hS : 0 ≤ S) (hr : 0 < r) :
    |foldLossRatio S c r - foldLossRatio S c₀ r| ≤
      (r / (1 + r)) * |c - c₀| := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hA : 0 < r + r ^ 2 := by positivity
  have hDA : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  rw [foldLossRatio_sub_sub_right hD.ne', abs_div, abs_mul,
    abs_of_pos hD, abs_of_pos (sq_pos_of_pos hr)]
  rw [div_le_iff₀ hD]
  calc
    |c - c₀| * r ^ 2 = (r / (1 + r)) * |c - c₀| * (r + r ^ 2) := by
      have hr1 : 1 + r ≠ 0 := by linarith
      field_simp [hr1]
    _ ≤ (r / (1 + r)) * |c - c₀| * (S + r + r ^ 2) := by
      apply mul_le_mul_of_nonneg_left hDA
      positivity

/-- Joint Lipschitz estimate in the two negative powers. -/
lemma abs_foldLossRatio_sub_le (hS : 0 ≤ S) (hS₀ : 0 ≤ S₀)
    (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r) :
    |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      |S - S₀| / r + (r / (1 + r)) * |c - c₀| := by
  calc
    |foldLossRatio S c r - foldLossRatio S₀ c₀ r|
        ≤ |foldLossRatio S c r - foldLossRatio S₀ c r| +
          |foldLossRatio S₀ c r - foldLossRatio S₀ c₀ r| := by
      rw [← sub_add_sub_cancel (foldLossRatio S c r) (foldLossRatio S₀ c r)
        (foldLossRatio S₀ c₀ r)]
      exact abs_add_le _ _
    _ ≤ |S - S₀| / r + (r / (1 + r)) * |c - c₀| :=
      add_le_add (abs_foldLossRatio_sub_le_of_left hS hS₀ hc hc1 hr)
        (abs_foldLossRatio_sub_le_of_right hS₀ hr)

/-- The upper Möbius expression in the square root of the loss ratio. -/
noncomputable def foldUpperMobius (L q : ℝ) : ℝ :=
  L * (1 + Real.sqrt q) / (1 - Real.sqrt q)

/-- The lower Möbius expression in the square root of the loss ratio. -/
noncomputable def foldLowerMobius (L q : ℝ) : ℝ :=
  L * (1 - Real.sqrt q) / (1 + Real.sqrt q)

/-- The upper stock threshold is the upper Möbius expression of its loss ratio. -/
theorem stockOwnFoldStrengthThreshold_eq_foldUpperMobius
    {γh ζ γr η : ℝ} (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η) :
    stockOwnFoldStrengthThreshold γh ζ γr η =
      foldUpperMobius (Real.log 2) (stockOwnLossRatio γh ζ γr η) := by
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU]
  rfl

/-- The lower stock threshold is the lower Möbius expression of its loss ratio. -/
theorem stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
    {γh ζ γr η : ℝ} (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η =
      foldLowerMobius (Real.log 2) (stockOwnLossRatio γh ζ γr η) := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU]
  rfl

/-- The radical and ratio forms of the upper Möbius expression agree. -/
lemma foldUpperMobius_div_eq {H U : ℝ} (hU : 0 < U) (hH : 0 ≤ H) :
    foldUpperMobius L (H / U) =
      L * (Real.sqrt U + Real.sqrt H) / (Real.sqrt U - Real.sqrt H) := by
  unfold foldUpperMobius
  calc
    L * (1 + Real.sqrt (H / U)) / (1 - Real.sqrt (H / U)) =
        L * ((1 + Real.sqrt (H / U)) / (1 - Real.sqrt (H / U))) := by ring
    _ = L * ((Real.sqrt U + Real.sqrt H) / (Real.sqrt U - Real.sqrt H)) := by
      rw [← foldUpperRatio_eq_sqrt_ratio hU hH]
    _ = L * (Real.sqrt U + Real.sqrt H) / (Real.sqrt U - Real.sqrt H) := by ring

/-- The radical and ratio forms of the lower Möbius expression agree. -/
lemma foldLowerMobius_div_eq {H U : ℝ} (hU : 0 < U) (hH : 0 ≤ H) :
    foldLowerMobius L (H / U) =
      L * (Real.sqrt U - Real.sqrt H) / (Real.sqrt U + Real.sqrt H) := by
  unfold foldLowerMobius
  calc
    L * (1 - Real.sqrt (H / U)) / (1 + Real.sqrt (H / U)) =
        L * ((1 - Real.sqrt (H / U)) / (1 + Real.sqrt (H / U))) := by ring
    _ = L * ((Real.sqrt U - Real.sqrt H) / (Real.sqrt U + Real.sqrt H)) := by
      rw [← foldLowerRatio_eq_sqrt_ratio hU hH]
    _ = L * (Real.sqrt U - Real.sqrt H) / (Real.sqrt U + Real.sqrt H) := by ring

/-- `foldLossRatio` is monotone in the first negative power. -/
lemma foldLossRatio_mono_left (hS : 0 ≤ S) (hSS₀ : S ≤ S₀)
    (hc1 : c < 1) (hr : 0 < r) :
    foldLossRatio S c r ≤ foldLossRatio S₀ c r := by
  have hS₀ : 0 ≤ S₀ := hS.trans hSS₀
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hD₀ : 0 < S₀ + r + r ^ 2 := foldLossRatio_denom_pos hS₀ hr
  rw [← sub_nonneg, foldLossRatio_sub_sub_left (S := S₀) (S₀ := S) hD₀.ne' hD.ne']
  exact div_nonneg
    (mul_nonneg (sub_nonneg.mpr hSS₀) (foldLossRatio_bracket_pos hc1 hr).le)
    (mul_pos hD₀ hD).le

/-- `foldLossRatio` is monotone in the second negative power. -/
lemma foldLossRatio_mono_right (hS : 0 ≤ S) (hcc₀ : c ≤ c₀) (hr : 0 < r) :
    foldLossRatio S c r ≤ foldLossRatio S c₀ r := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  rw [← sub_nonneg, foldLossRatio_sub_sub_right (S := S) (c := c₀) (c₀ := c) hD.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hcc₀) (sq_nonneg r)) hD.le

/-- A compact box for the two powers gives a compact box for the loss ratio. -/
lemma foldLossRatio_mem_box {Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax) (hclo : cmin ≤ c) (hchi : c ≤ cmax) :
    foldLossRatio Smin cmin r ≤ foldLossRatio S c r ∧
      foldLossRatio S c r ≤ foldLossRatio Smax cmax r := by
  have hS : 0 ≤ S := hSmin.trans hSlo
  have hc1 : c < 1 := hchi.trans_lt hcmax1
  have hcmin1 : cmin < 1 := hclo.trans_lt (hchi.trans_lt hcmax1)
  constructor
  · exact (foldLossRatio_mono_left hSmin hSlo hcmin1 hr).trans
      (foldLossRatio_mono_right hS hclo hr)
  · exact (foldLossRatio_mono_left hS hShi hc1 hr).trans
      (foldLossRatio_mono_right (hS.trans hShi) hchi hr)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
