import Trial.Power.OwnReference.StockOwnFoldThresholdRates

/-!
# Quantitative estimates for the own-reference fold thresholds

The ratio forms of the two thresholds are Möbius functions of the square root
of the pure-loss ratio.  This file gives explicit Lipschitz estimates for those
functions, first in the square-root variable and then in the loss ratio itself.
The upper estimates use a compact bound away from ratio one; the lower estimate
in the square-root variable is global on the nonnegative half-line.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

variable {L s t r a b m : ℝ}

/-- Exact difference formula for the lower Möbius expression. -/
lemma foldLowerMobius_sub_eq (hs : 1 + s ≠ 0) (ht : 1 + t ≠ 0) :
    L * (1 - s) / (1 + s) - L * (1 - t) / (1 + t) =
      2 * L * (t - s) / ((1 + s) * (1 + t)) := by
  field_simp [hs, ht]
  ring

/-- Exact difference formula for the upper Möbius expression. -/
lemma foldUpperMobius_sub_eq (hs : 1 - s ≠ 0) (ht : 1 - t ≠ 0) :
    L * (1 + s) / (1 - s) - L * (1 + t) / (1 - t) =
      2 * L * (s - t) / ((1 - s) * (1 - t)) := by
  field_simp [hs, ht]
  ring

/-- The lower Möbius expression is globally Lipschitz on nonnegative
square-root rates, with constant `2 * |L|`. -/
lemma abs_foldLowerMobius_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |L * (1 - s) / (1 + s) - L * (1 - t) / (1 + t)| ≤
      2 * |L| * |s - t| := by
  have hs' : 1 + s ≠ 0 := by positivity
  have ht' : 1 + t ≠ 0 := by positivity
  have hD : 0 < (1 + s) * (1 + t) := by positivity
  have hD1 : 1 ≤ (1 + s) * (1 + t) := by
    nlinarith [mul_nonneg hs ht]
  have hnum : |2 * L * (t - s)| = 2 * |L| * |s - t| := by
    calc
      |2 * L * (t - s)| = |2 * L| * |t - s| := abs_mul _ _
      _ = 2 * |L| * |s - t| := by rw [abs_mul, abs_sub_comm]; norm_num
  rw [foldLowerMobius_sub_eq hs' ht', abs_div, abs_of_pos hD, hnum]
  apply (div_le_iff₀ hD).2
  have hA : 0 ≤ 2 * |L| * |s - t| := by positivity
  simpa using mul_le_mul_of_nonneg_left hD1 hA

/-- On square-root rates bounded by `r < 1`, the upper Möbius expression is
Lipschitz with the explicit constant `2 * |L| / (1 - r)^2`. -/
lemma abs_foldUpperMobius_sub_le (hsr : s ≤ r) (htr : t ≤ r) (hr : r < 1) :
    |L * (1 + s) / (1 - s) - L * (1 + t) / (1 - t)| ≤
      (2 * |L| / (1 - r) ^ 2) * |s - t| := by
  have hs1 : s < 1 := hsr.trans_lt hr
  have ht1 : t < 1 := htr.trans_lt hr
  have hs' : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have ht' : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hr0 : 0 < 1 - r := sub_pos.mpr hr
  have hD : 0 < (1 - s) * (1 - t) := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ht1)
  have hBD : (1 - r) ^ 2 ≤ (1 - s) * (1 - t) := by
    have h := mul_le_mul (show 1 - r ≤ 1 - s by linarith)
      (show 1 - r ≤ 1 - t by linarith) hr0.le (show 0 ≤ 1 - s by linarith)
    simpa only [pow_two] using h
  have hnum : |2 * L * (s - t)| = 2 * |L| * |s - t| := by
    rw [abs_mul, abs_mul]
    norm_num
  rw [foldUpperMobius_sub_eq hs' ht', abs_div, abs_of_pos hD, hnum]
  have hA : 0 ≤ 2 * |L| * |s - t| := by positivity
  calc
    2 * |L| * |s - t| / ((1 - s) * (1 - t)) ≤
        2 * |L| * |s - t| / (1 - r) ^ 2 :=
      div_le_div_of_nonneg_left hA (sq_pos_of_pos hr0) hBD
    _ = (2 * |L| / (1 - r) ^ 2) * |s - t| := by ring

/-- On a loss-ratio region bounded below by `m > 0`, the square root has the
explicit modulus `|a - b| / (2 * sqrt m)`. -/
lemma abs_sqrt_sub_le_div_two_sqrt (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (2 * Real.sqrt m) := by
  have ha : 0 ≤ a := hm.le.trans hma
  have hb : 0 ≤ b := hm.le.trans hmb
  have ha' : 0 < a := hm.trans_le hma
  have hb' : 0 < b := hm.trans_le hmb
  have hsum : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos (Real.sqrt_pos.mpr ha') (Real.sqrt_pos.mpr hb')
  have hid : Real.sqrt a - Real.sqrt b =
      (a - b) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsum.ne']
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hid, abs_div, abs_of_pos hsum]
  have hma' : Real.sqrt m ≤ Real.sqrt a := Real.sqrt_le_sqrt hma
  have hmb' : Real.sqrt m ≤ Real.sqrt b := Real.sqrt_le_sqrt hmb
  exact div_le_div_of_nonneg_left (abs_nonneg (a - b))
    (by positivity : 0 < 2 * Real.sqrt m) (by linarith)

/-- The lower Möbius expression is Lipschitz in the loss ratio itself on a
region bounded below by `m > 0`, with constant `|L| / sqrt m`. -/
lemma abs_foldLowerMobius_sub_le_of_ratio_bounds
    (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    |L * (1 - Real.sqrt a) / (1 + Real.sqrt a) -
      L * (1 - Real.sqrt b) / (1 + Real.sqrt b)| ≤
        (|L| / Real.sqrt m) * |a - b| := by
  have h₁ := abs_foldLowerMobius_sub_le (L := L) (s := Real.sqrt a)
    (t := Real.sqrt b) (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have h₂ := abs_sqrt_sub_le_div_two_sqrt (a := a) (b := b) (m := m) hm hma hmb
  have hcoef : 0 ≤ 2 * |L| := by positivity
  calc
    |L * (1 - Real.sqrt a) / (1 + Real.sqrt a) -
        L * (1 - Real.sqrt b) / (1 + Real.sqrt b)| ≤
        2 * |L| * |Real.sqrt a - Real.sqrt b| := h₁
    _ ≤ 2 * |L| * (|a - b| / (2 * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left h₂ hcoef
    _ = (|L| / Real.sqrt m) * |a - b| := by
      have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp [hsm]

/-- The upper Möbius expression is Lipschitz in the loss ratio on a compact
box with `m ≤ a, b` and `sqrt a, sqrt b ≤ r < 1`.  Its explicit constant is
`|L| / ((1 - r)^2 * sqrt m)`. -/
lemma abs_foldUpperMobius_sub_le_of_ratio_bounds
    (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b)
    (hra : Real.sqrt a ≤ r) (hrb : Real.sqrt b ≤ r) (hr : r < 1) :
    |L * (1 + Real.sqrt a) / (1 - Real.sqrt a) -
      L * (1 + Real.sqrt b) / (1 - Real.sqrt b)| ≤
        (|L| / ((1 - r) ^ 2 * Real.sqrt m)) * |a - b| := by
  have h₁ := abs_foldUpperMobius_sub_le (L := L) (s := Real.sqrt a)
    (t := Real.sqrt b) (r := r) hra hrb hr
  have h₂ := abs_sqrt_sub_le_div_two_sqrt (a := a) (b := b) (m := m) hm hma hmb
  have hr0 : 0 < 1 - r := sub_pos.mpr hr
  have hcoef : 0 ≤ 2 * |L| / (1 - r) ^ 2 := by positivity
  calc
    |L * (1 + Real.sqrt a) / (1 - Real.sqrt a) -
        L * (1 + Real.sqrt b) / (1 - Real.sqrt b)| ≤
        (2 * |L| / (1 - r) ^ 2) * |Real.sqrt a - Real.sqrt b| := h₁
    _ ≤ (2 * |L| / (1 - r) ^ 2) * (|a - b| / (2 * Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left h₂ hcoef
    _ = (|L| / ((1 - r) ^ 2 * Real.sqrt m)) * |a - b| := by
      have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp [hsm, hr0.ne']

/-! ## Estimates between two stock parameter points -/

/-- The lower stock fold threshold is globally Lipschitz in the square-root
loss ratio, with constant `2 * log 2`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_sub_le_sqrt_lossRatio
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hH₁ : 0 ≤ stockHoldLoss γh₁ ζ₁ γr₁ η₁)
    (hU₁ : 0 < stockUseLoss γh₁ ζ₁ γr₁ η₁)
    (hH₂ : 0 ≤ stockHoldLoss γh₂ ζ₂ γr₂ η₂)
    (hU₂ : 0 < stockUseLoss γh₂ ζ₂ γr₂ η₂) :
    |stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ -
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂| ≤
        2 * Real.log 2 *
          |Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁) -
            Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂)| := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₂ hU₂]
  have h := abs_foldLowerMobius_sub_le (L := Real.log 2)
    (s := Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁))
    (t := Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h

/-- On square-root loss ratios bounded by `r < 1`, the upper stock fold
threshold has Lipschitz constant `2 * log 2 / (1 - r)^2`. -/
theorem abs_stockOwnFoldStrengthThreshold_sub_le_sqrt_lossRatio
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ r : ℝ}
    (hH₁ : 0 ≤ stockHoldLoss γh₁ ζ₁ γr₁ η₁)
    (hU₁ : 0 < stockUseLoss γh₁ ζ₁ γr₁ η₁)
    (hH₂ : 0 ≤ stockHoldLoss γh₂ ζ₂ γr₂ η₂)
    (hU₂ : 0 < stockUseLoss γh₂ ζ₂ γr₂ η₂)
    (hr₁ : Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁) ≤ r)
    (hr₂ : Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂) ≤ r) (hr : r < 1) :
    |stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ -
      stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂| ≤
        (2 * Real.log 2 / (1 - r) ^ 2) *
          |Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁) -
            Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂)| := by
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldStrengthThreshold_eq_lossRatio hH₂ hU₂]
  have h := abs_foldUpperMobius_sub_le (L := Real.log 2)
    (s := Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁))
    (t := Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂)) (r := r) hr₁ hr₂ hr
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h

/-- On loss ratios bounded below by `m > 0`, the lower stock fold threshold
is Lipschitz in the loss ratio with constant `log 2 / sqrt m`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_sub_le_lossRatio
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ m : ℝ}
    (hH₁ : 0 ≤ stockHoldLoss γh₁ ζ₁ γr₁ η₁)
    (hU₁ : 0 < stockUseLoss γh₁ ζ₁ γr₁ η₁)
    (hH₂ : 0 ≤ stockHoldLoss γh₂ ζ₂ γr₂ η₂)
    (hU₂ : 0 < stockUseLoss γh₂ ζ₂ γr₂ η₂)
    (hm : 0 < m) (hm₁ : m ≤ stockOwnLossRatio γh₁ ζ₁ γr₁ η₁)
    (hm₂ : m ≤ stockOwnLossRatio γh₂ ζ₂ γr₂ η₂) :
    |stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ -
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂| ≤
        (Real.log 2 / Real.sqrt m) *
          |stockOwnLossRatio γh₁ ζ₁ γr₁ η₁ -
            stockOwnLossRatio γh₂ ζ₂ γr₂ η₂| := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₂ hU₂]
  have h := abs_foldLowerMobius_sub_le_of_ratio_bounds (L := Real.log 2)
    (a := stockOwnLossRatio γh₁ ζ₁ γr₁ η₁)
    (b := stockOwnLossRatio γh₂ ζ₂ γr₂ η₂) (m := m) hm hm₁ hm₂
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h

/-- On a compact loss-ratio box with lower bound `m > 0` and square-root upper
bound `r < 1`, the upper stock fold threshold has Lipschitz constant
`log 2 / ((1 - r)^2 * sqrt m)` in the loss ratio. -/
theorem abs_stockOwnFoldStrengthThreshold_sub_le_lossRatio
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ m r : ℝ}
    (hH₁ : 0 ≤ stockHoldLoss γh₁ ζ₁ γr₁ η₁)
    (hU₁ : 0 < stockUseLoss γh₁ ζ₁ γr₁ η₁)
    (hH₂ : 0 ≤ stockHoldLoss γh₂ ζ₂ γr₂ η₂)
    (hU₂ : 0 < stockUseLoss γh₂ ζ₂ γr₂ η₂)
    (hm : 0 < m) (hm₁ : m ≤ stockOwnLossRatio γh₁ ζ₁ γr₁ η₁)
    (hm₂ : m ≤ stockOwnLossRatio γh₂ ζ₂ γr₂ η₂)
    (hr₁ : Real.sqrt (stockOwnLossRatio γh₁ ζ₁ γr₁ η₁) ≤ r)
    (hr₂ : Real.sqrt (stockOwnLossRatio γh₂ ζ₂ γr₂ η₂) ≤ r) (hr : r < 1) :
    |stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ -
      stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂| ≤
        (Real.log 2 / ((1 - r) ^ 2 * Real.sqrt m)) *
          |stockOwnLossRatio γh₁ ζ₁ γr₁ η₁ -
            stockOwnLossRatio γh₂ ζ₂ γr₂ η₂| := by
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldStrengthThreshold_eq_lossRatio hH₂ hU₂]
  have h := abs_foldUpperMobius_sub_le_of_ratio_bounds (L := Real.log 2)
    (a := stockOwnLossRatio γh₁ ζ₁ γr₁ η₁)
    (b := stockOwnLossRatio γh₂ ζ₂ γr₂ η₂) (m := m) (r := r)
    hm hm₁ hm₂ hr₁ hr₂ hr
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at h

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
