import Trial.Power.OwnReference.StockOwnFoldThresholdUniformBoxHigherOrder
import Trial.Power.OwnReference.StockOwnFoldQuadratic
import Trial.Power.OwnReference.FoldNormalForm

/-!
# Uniform third-order fold-threshold bounds on a ratio box

The merged higher-order file records the exact cubic expansions of the two
own-reference fold-threshold Mobius maps, but its docstring's third-order box
estimates are not yet stated.  This file proves them.

For every ratio box `[qmin, qmax]` bounded away from zero, the cubic remainder
of the lower Mobius map has one explicit constant depending only on `qmin` and
`qmax`; for the upper map the box additionally needs `qmax < 1`.  Error-form
corollaries replace `|q - q₀| ^ 3` by `E ^ 3` whenever `|q - q₀| ≤ E`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Set
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

/-- A crude polynomial numerator bound shared by the two exact cubic
remainders on a ratio box with square-root endpoint `√qmax`. -/
noncomputable def foldThirdOrderNumeratorBound (qmax : ℝ) : ℝ :=
  20 * Real.sqrt qmax ^ 3 + 16 * Real.sqrt qmax ^ 2 + 4 * Real.sqrt qmax

/-- The shared third-order numerator bound is nonnegative. -/
lemma foldThirdOrderNumeratorBound_nonneg (qmax : ℝ) :
    0 ≤ foldThirdOrderNumeratorBound qmax := by
  unfold foldThirdOrderNumeratorBound
  positivity

/-- One uniform constant for the lower-Mobius cubic remainder on the ratio box
`[qmin, qmax]` with `qmin > 0`. -/
noncomputable def foldLowerThirdOrderBoxConst (L qmin qmax : ℝ) : ℝ :=
  |L| * foldThirdOrderNumeratorBound qmax / (4 * Real.sqrt qmin ^ 6)

/-- One uniform constant for the upper-Mobius cubic remainder on the ratio box
`[qmin, qmax]` with `qmin > 0` and `qmax < 1`. -/
noncomputable def foldUpperThirdOrderBoxConst (L qmin qmax : ℝ) : ℝ :=
  |L| * foldThirdOrderNumeratorBound qmax /
    (4 * Real.sqrt qmin ^ 6 * (1 - Real.sqrt qmax) ^ 4)

/-- The lower-Mobius third-order box constant is nonnegative. -/
lemma foldLowerThirdOrderBoxConst_nonneg {L qmin qmax : ℝ} (hqmin : 0 < qmin) :
    0 ≤ foldLowerThirdOrderBoxConst L qmin qmax := by
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  unfold foldLowerThirdOrderBoxConst
  have hnum := foldThirdOrderNumeratorBound_nonneg qmax
  positivity

/-- The upper-Mobius third-order box constant is nonnegative. -/
lemma foldUpperThirdOrderBoxConst_nonneg {L qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hbox : qmin ≤ qmax) (hqmax1 : qmax < 1) :
    0 ≤ foldUpperThirdOrderBoxConst L qmin qmax := by
  have hqmax0 : 0 ≤ qmax := le_trans hqmin.le hbox
  have hsmin : 0 < Real.sqrt qmin := Real.sqrt_pos.mpr hqmin
  have hsmax1 : Real.sqrt qmax < 1 := by
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hfac : 0 < 1 - Real.sqrt qmax := sub_pos.mpr hsmax1
  unfold foldUpperThirdOrderBoxConst
  have hnum := foldThirdOrderNumeratorBound_nonneg qmax
  positivity

/-- The lower cubic numerator is bounded by `20 b³ + 16 b² + 4 b` whenever
`0 ≤ s, t ≤ b`. -/
lemma lower_cubic_num_bound {s t b : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hsb : s ≤ b) (htb : t ≤ b) :
    3 * s ^ 2 * t + s ^ 2 + 9 * s * t ^ 2 + 6 * s * t + s + 8 * t ^ 3 +
      9 * t ^ 2 + 3 * t ≤ 20 * b ^ 3 + 16 * b ^ 2 + 4 * b := by
  have hb0 : 0 ≤ b := hs0.trans hsb
  have hs2 : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs0 hsb 2
  have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht0 htb 2
  have hst : s * t ≤ b ^ 2 := by
    calc s * t ≤ b * b := mul_le_mul hsb htb ht0 hb0
      _ = b ^ 2 := by ring
  have hs2t : s ^ 2 * t ≤ b ^ 3 := by
    calc s ^ 2 * t ≤ b ^ 2 * b := mul_le_mul hs2 htb ht0 (sq_nonneg b)
      _ = b ^ 3 := by ring
  have hst2 : s * t ^ 2 ≤ b ^ 3 := by
    calc s * t ^ 2 ≤ b * b ^ 2 := mul_le_mul hsb ht2 (sq_nonneg t) hb0
      _ = b ^ 3 := by ring
  have ht3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht0 htb 3
  nlinarith

/-- The absolute value of the upper cubic numerator is bounded by the same
`20 b³ + 16 b² + 4 b` whenever `0 ≤ s, t ≤ b`. -/
lemma upper_cubic_num_abs_bound {s t b : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hsb : s ≤ b) (htb : t ≤ b) :
    |3 * s ^ 2 * t - s ^ 2 + 9 * s * t ^ 2 - 6 * s * t + s + 8 * t ^ 3 -
      9 * t ^ 2 + 3 * t| ≤ 20 * b ^ 3 + 16 * b ^ 2 + 4 * b := by
  have hb0 : 0 ≤ b := hs0.trans hsb
  have hs2 : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs0 hsb 2
  have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht0 htb 2
  have hst : s * t ≤ b ^ 2 := by
    calc s * t ≤ b * b := mul_le_mul hsb htb ht0 hb0
      _ = b ^ 2 := by ring
  have hs2t : s ^ 2 * t ≤ b ^ 3 := by
    calc s ^ 2 * t ≤ b ^ 2 * b := mul_le_mul hs2 htb ht0 (sq_nonneg b)
      _ = b ^ 3 := by ring
  have hst2 : s * t ^ 2 ≤ b ^ 3 := by
    calc s * t ^ 2 ≤ b * b ^ 2 := mul_le_mul hsb ht2 (sq_nonneg t) hb0
      _ = b ^ 3 := by ring
  have ht3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht0 htb 3
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg b,
    mul_nonneg hs0 ht0, mul_nonneg hs0 (sq_nonneg t),
    mul_nonneg (sq_nonneg s) ht0]

/-- Lower denominator lower bound on a ratio box. -/
lemma lower_cubic_denom_bound {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hat : a ≤ t) (hsum : a ≤ s + t) :
    4 * a ^ 6 ≤ 4 * t ^ 3 * (s + 1) * (s + t) ^ 3 * (t + 1) ^ 3 := by
  have ht3 : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha hat 3
  have hsum3 : a ^ 3 ≤ (s + t) ^ 3 := pow_le_pow_left₀ ha hsum 3
  have hs1 : 1 ≤ s + 1 := by linarith
  have ht1 : 1 ≤ t + 1 := by linarith
  have ht1pow : 1 ≤ (t + 1) ^ 3 := by
    simpa using pow_le_pow_left₀ zero_le_one ht1 3
  calc
    4 * a ^ 6 = 4 * a ^ 3 * 1 * a ^ 3 * 1 := by ring
    _ ≤ 4 * t ^ 3 * (s + 1) * (s + t) ^ 3 * (t + 1) ^ 3 := by
      gcongr

/-- Upper denominator lower bound on a ratio box with `qmax < 1`. -/
lemma upper_cubic_denom_bound {a b s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hat : a ≤ t) (hsum : a ≤ s + t) (hsb : s ≤ b)
    (htb : t ≤ b) (hb1 : b < 1) :
    4 * a ^ 6 * (1 - b) ^ 4 ≤
      4 * t ^ 3 * (1 - s) * (s + t) ^ 3 * (1 - t) ^ 3 := by
  have hb0 : 0 ≤ b := hs.trans hsb
  have ht3 : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha hat 3
  have hsum3 : a ^ 3 ≤ (s + t) ^ 3 := pow_le_pow_left₀ ha hsum 3
  have h1b0 : 0 ≤ 1 - b := by linarith
  have hs1 : 1 - b ≤ 1 - s := by linarith
  have ht1 : 1 - b ≤ 1 - t := by linarith
  have ht1pow : (1 - b) ^ 3 ≤ (1 - t) ^ 3 :=
    pow_le_pow_left₀ h1b0 ht1 3
  have hs0' : 0 ≤ 1 - s := by linarith
  have ht0' : 0 ≤ 1 - t := by linarith
  calc
    4 * a ^ 6 * (1 - b) ^ 4 =
        4 * a ^ 3 * (1 - b) * a ^ 3 * (1 - b) ^ 3 := by ring
    _ ≤ 4 * t ^ 3 * (1 - s) * (s + t) ^ 3 * (1 - t) ^ 3 := by
      gcongr

/-- **Uniform lower-Mobius third-order bound on a ratio box.**  After the
linear and quadratic terms, the exact cubic remainder is bounded by an explicit
box constant times `|q - q₀| ^ 3`. -/
theorem abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box
    {L q q₀ qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) -
      L * (1 + 3 * Real.sqrt q₀) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 3)| ≤
      foldLowerThirdOrderBoxConst L qmin qmax * |q - q₀| ^ 3 := by
  have hq0 : 0 ≤ q := le_trans hqmin.le hq.1
  have hq₀pos : 0 < q₀ := lt_of_lt_of_le hqmin hq₀.1
  set a := Real.sqrt qmin with hadef
  set b := Real.sqrt qmax with hbdef
  set s := Real.sqrt q with hsdef
  set t := Real.sqrt q₀ with htdef
  set Δ := q - q₀ with hΔdef
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsb : s ≤ b := by
    rw [hsdef, hbdef]
    exact Real.sqrt_le_sqrt hq.2
  have htb : t ≤ b := by
    rw [htdef, hbdef]
    exact Real.sqrt_le_sqrt hq₀.2
  have hat : a ≤ t := by
    rw [hadef, htdef]
    exact Real.sqrt_le_sqrt hq₀.1
  have hsum : a ≤ s + t := by linarith
  set N : ℝ :=
    3 * s ^ 2 * t + s ^ 2 + 9 * s * t ^ 2 + 6 * s * t + s + 8 * t ^ 3 +
      9 * t ^ 2 + 3 * t with hNdef
  set D : ℝ := 4 * t ^ 3 * (s + 1) * (s + t) ^ 3 * (t + 1) ^ 3 with hDdef
  have hNnonneg : 0 ≤ N := by
    rw [hNdef]
    positivity
  have hDpos : 0 < D := by
    rw [hDdef]
    have htpos : 0 < t := by
      have hapos : 0 < a := Real.sqrt_pos.mpr hqmin
      linarith
    positivity
  have hDge : 4 * a ^ 6 ≤ D := by
    rw [hDdef]
    exact lower_cubic_denom_bound ha0 hs0 ht0 hat hsum
  have hNle : N ≤ foldThirdOrderNumeratorBound qmax := by
    have hraw : N ≤ 20 * b ^ 3 + 16 * b ^ 2 + 4 * b := by
      rw [hNdef]
      exact lower_cubic_num_bound hs0 ht0 hsb htb
    rw [foldThirdOrderNumeratorBound, ← hbdef]
    exact hraw
  have hBnonneg : 0 ≤ foldThirdOrderNumeratorBound qmax :=
    foldThirdOrderNumeratorBound_nonneg qmax
  have hquot : N / D ≤ foldThirdOrderNumeratorBound qmax / (4 * a ^ 6) := by
    have hDminpos : 0 < 4 * a ^ 6 := by
      have hapos : 0 < a := Real.sqrt_pos.mpr hqmin
      positivity
    calc
      N / D ≤ foldThirdOrderNumeratorBound qmax / D :=
        div_le_div_of_nonneg_right hNle hDpos.le
      _ ≤ foldThirdOrderNumeratorBound qmax / (4 * a ^ 6) :=
        div_le_div_of_nonneg_left hBnonneg hDminpos hDge
  rw [foldLowerMobius_sub_eq_linear_quadratic_add_cubic hq0 hq₀pos]
  have hRabs : |-L * Δ ^ 3 * N / D| = |L| * |Δ| ^ 3 * (N / D) := by
    simp only [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos hDpos,
      abs_of_nonneg hNnonneg]
    ring
  have hconst : foldLowerThirdOrderBoxConst L qmin qmax =
      |L| * (foldThirdOrderNumeratorBound qmax / (4 * a ^ 6)) := by
    unfold foldLowerThirdOrderBoxConst
    rw [← hadef]
    ring
  calc
    |-L * Δ ^ 3 * N / D| = |L| * |Δ| ^ 3 * (N / D) := hRabs
    _ ≤ |L| * |Δ| ^ 3 *
        (foldThirdOrderNumeratorBound qmax / (4 * a ^ 6)) := by
      apply mul_le_mul_of_nonneg_left hquot
      positivity
    _ = (|L| * (foldThirdOrderNumeratorBound qmax / (4 * a ^ 6))) *
        |Δ| ^ 3 := by ring
    _ = foldLowerThirdOrderBoxConst L qmin qmax * |Δ| ^ 3 := by
      rw [hconst]


/-- **Uniform upper-Mobius third-order bound on a ratio box.**  After the
linear and quadratic terms, the exact cubic remainder is bounded by an explicit
two-sided box constant times `|q - q₀| ^ 3`. -/
theorem abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box
    {L q q₀ qmin qmax : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) -
      L * (3 * Real.sqrt q₀ - 1) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)| ≤
      foldUpperThirdOrderBoxConst L qmin qmax * |q - q₀| ^ 3 := by
  have hbox : qmin ≤ qmax := le_trans hq.1 hq.2
  have hqmax0 : 0 ≤ qmax := le_trans hqmin.le hbox
  have hq1 : q < 1 := lt_of_le_of_lt hq.2 hqmax1
  have hq₀1 : q₀ < 1 := lt_of_le_of_lt hq₀.2 hqmax1
  set a := Real.sqrt qmin with hadef
  set b := Real.sqrt qmax with hbdef
  set s := Real.sqrt q with hsdef
  set t := Real.sqrt q₀ with htdef
  set Δ := q - q₀ with hΔdef
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsb : s ≤ b := by
    rw [hsdef, hbdef]
    exact Real.sqrt_le_sqrt hq.2
  have htb : t ≤ b := by
    rw [htdef, hbdef]
    exact Real.sqrt_le_sqrt hq₀.2
  have hat : a ≤ t := by
    rw [hadef, htdef]
    exact Real.sqrt_le_sqrt hq₀.1
  have hsum : a ≤ s + t := by linarith
  have hb1 : b < 1 := by
    rw [hbdef]
    have h := Real.sqrt_lt_sqrt hqmax0 hqmax1
    simpa using h
  have hs1 : s < 1 := lt_of_le_of_lt hsb hb1
  have ht1 : t < 1 := lt_of_le_of_lt htb hb1
  set N : ℝ :=
    3 * s ^ 2 * t - s ^ 2 + 9 * s * t ^ 2 - 6 * s * t + s + 8 * t ^ 3 -
      9 * t ^ 2 + 3 * t with hNdef
  set D : ℝ := 4 * t ^ 3 * (1 - s) * (s + t) ^ 3 * (1 - t) ^ 3 with hDdef
  have hNle : |N| ≤ foldThirdOrderNumeratorBound qmax := by
    have hraw : |N| ≤ 20 * b ^ 3 + 16 * b ^ 2 + 4 * b := by
      rw [hNdef]
      exact upper_cubic_num_abs_bound hs0 ht0 hsb htb
    rw [foldThirdOrderNumeratorBound, ← hbdef]
    exact hraw
  have hDpos : 0 < D := by
    rw [hDdef]
    have htpos : 0 < t := by
      have hapos : 0 < a := Real.sqrt_pos.mpr hqmin
      linarith
    have hs1pos : 0 < 1 - s := sub_pos.mpr hs1
    have ht1pos : 0 < 1 - t := sub_pos.mpr ht1
    have hsumpos : 0 < s + t := by positivity
    positivity
  have hDge : 4 * a ^ 6 * (1 - b) ^ 4 ≤ D := by
    rw [hDdef]
    exact upper_cubic_denom_bound ha0 hs0 ht0 hat hsum hsb htb hb1
  have hBnonneg : 0 ≤ foldThirdOrderNumeratorBound qmax :=
    foldThirdOrderNumeratorBound_nonneg qmax
  have hquot : |N| / D ≤
      foldThirdOrderNumeratorBound qmax / (4 * a ^ 6 * (1 - b) ^ 4) := by
    have hDminpos : 0 < 4 * a ^ 6 * (1 - b) ^ 4 := by
      have hapos : 0 < a := Real.sqrt_pos.mpr hqmin
      have h1bpos : 0 < 1 - b := sub_pos.mpr hb1
      positivity
    calc
      |N| / D ≤ foldThirdOrderNumeratorBound qmax / D :=
        div_le_div_of_nonneg_right hNle hDpos.le
      _ ≤ foldThirdOrderNumeratorBound qmax / (4 * a ^ 6 * (1 - b) ^ 4) :=
        div_le_div_of_nonneg_left hBnonneg hDminpos hDge
  rw [foldUpperMobius_sub_eq_linear_quadratic_add_cubic
    (le_trans hqmin.le hq.1) hq1 (lt_of_lt_of_le hqmin hq₀.1) hq₀1]
  have hRabs : |L * Δ ^ 3 * N / D| = |L| * |Δ| ^ 3 * (|N| / D) := by
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos hDpos]
    ring
  have hconst : foldUpperThirdOrderBoxConst L qmin qmax =
      |L| * (foldThirdOrderNumeratorBound qmax /
        (4 * a ^ 6 * (1 - b) ^ 4)) := by
    unfold foldUpperThirdOrderBoxConst
    rw [← hadef, ← hbdef]
    ring
  calc
    |L * Δ ^ 3 * N / D| = |L| * |Δ| ^ 3 * (|N| / D) := hRabs
    _ ≤ |L| * |Δ| ^ 3 *
        (foldThirdOrderNumeratorBound qmax / (4 * a ^ 6 * (1 - b) ^ 4)) := by
      apply mul_le_mul_of_nonneg_left hquot
      positivity
    _ = (|L| * (foldThirdOrderNumeratorBound qmax /
          (4 * a ^ 6 * (1 - b) ^ 4))) * |Δ| ^ 3 := by ring
    _ = foldUpperThirdOrderBoxConst L qmin qmax * |Δ| ^ 3 := by
      rw [hconst]

/-- Error-form lower third-order box bound: a ratio error `E` produces a
cubic remainder `E ^ 3`. -/
theorem abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box_of_error
    {L q q₀ qmin qmax E : ℝ} (hqmin : 0 < qmin)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax)
    (hδ : |q - q₀| ≤ E) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) -
      L * (1 + 3 * Real.sqrt q₀) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 3)| ≤
      foldLowerThirdOrderBoxConst L qmin qmax * E ^ 3 := by
  refine (abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box
    (L := L) hqmin hq hq₀).trans ?_
  apply mul_le_mul_of_nonneg_left ?_
    (foldLowerThirdOrderBoxConst_nonneg (L := L) hqmin)
  exact pow_le_pow_left₀ (abs_nonneg (q - q₀)) hδ 3

/-- Error-form upper third-order box bound: a ratio error `E` produces a
cubic remainder `E ^ 3`. -/
theorem abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box_of_error
    {L q q₀ qmin qmax E : ℝ} (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hq : q ∈ Icc qmin qmax) (hq₀ : q₀ ∈ Icc qmin qmax)
    (hδ : |q - q₀| ≤ E) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) -
      L * (3 * Real.sqrt q₀ - 1) * (q - q₀) ^ 2 /
        (4 * Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)| ≤
      foldUpperThirdOrderBoxConst L qmin qmax * E ^ 3 := by
  refine (abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box
    (L := L) hqmin hqmax1 hq hq₀).trans ?_
  apply mul_le_mul_of_nonneg_left ?_
    (foldUpperThirdOrderBoxConst_nonneg (L := L) hqmin
      (le_trans hq.1 hq.2) hqmax1)
  exact pow_le_pow_left₀ (abs_nonneg (q - q₀)) hδ 3


/-- **Transport of the upper third-order box bound to the stock fold
threshold.**  Two parameter tuples whose pure-loss ratios lie in the same box
satisfy the cubic remainder estimate with the box constant at `L = log 2`. -/
theorem abs_stockOwnFoldStrengthThreshold_thirdOrder_remainder_le_uniform_box
    {γh ζ γr η γh₀ ζ₀ γr₀ η₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hH₀ : 0 ≤ stockHoldLoss γh₀ ζ₀ γr₀ η₀)
    (hU₀ : 0 < stockUseLoss γh₀ ζ₀ γr₀ η₀)
    (hq : stockOwnLossRatio γh ζ γr η ∈ Icc qmin qmax)
    (hq₀ : stockOwnLossRatio γh₀ ζ₀ γr₀ η₀ ∈ Icc qmin qmax) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      stockOwnFoldStrengthThreshold γh₀ ζ₀ γr₀ η₀ -
      Real.log 2 *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) /
        (Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) *
          (1 - Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 2) -
      Real.log 2 *
        (3 * Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) - 1) *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 2 /
        (4 * Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 3 *
          (1 - Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 3)| ≤
      foldUpperThirdOrderBoxConst (Real.log 2) qmin qmax *
        |stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀| ^ 3 := by
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius hH hU,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius hH₀ hU₀]
  exact abs_foldUpperMobius_thirdOrder_remainder_le_uniform_box
    (L := Real.log 2) hqmin hqmax1 hq hq₀

/-- **Transport of the lower third-order box bound to the stock fold
threshold.**  The box need not be bounded away from one for the lower map. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_thirdOrder_remainder_le_uniform_box
    {γh ζ γr η γh₀ ζ₀ γr₀ η₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin)
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hH₀ : 0 ≤ stockHoldLoss γh₀ ζ₀ γr₀ η₀)
    (hU₀ : 0 < stockUseLoss γh₀ ζ₀ γr₀ η₀)
    (hq : stockOwnLossRatio γh ζ γr η ∈ Icc qmin qmax)
    (hq₀ : stockOwnLossRatio γh₀ ζ₀ γr₀ η₀ ∈ Icc qmin qmax) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      stockOwnFoldLowerStrengthThreshold γh₀ ζ₀ γr₀ η₀ +
      Real.log 2 *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) /
        (Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) *
          (1 + Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 2) -
      Real.log 2 *
        (1 + 3 * Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 2 /
        (4 * Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 3 *
          (1 + Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 3)| ≤
      foldLowerThirdOrderBoxConst (Real.log 2) qmin qmax *
        |stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀| ^ 3 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius hH hU,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius hH₀ hU₀]
  exact abs_foldLowerMobius_thirdOrder_remainder_le_uniform_box
    (L := Real.log 2) hqmin hq hq₀

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
