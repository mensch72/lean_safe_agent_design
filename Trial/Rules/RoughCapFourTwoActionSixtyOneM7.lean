import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-one bracket

At exponent sixty-one the fixed-pair scalar value is `pairValue 60 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 61*w^60 - 60*w^61) / ((1 + w^60) * (1 + w^61))`.
The derivative numerator is `w^59 * Q w`, where
`Q w = 3600*w^122 - 3721*w^121 - 242*w^61 - 3721*w + 3600`.
With `y = w + 1/w - 2`, the identity `Q w = w^61 * pairSixtyOneShift y`
reduces the sign classification to a strictly increasing degree-sixty-one polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `24 * 10^-92`.
-/





namespace SafeAgents.Rough.Cap4.TwoActionSixtyOneM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-one two-action first coefficient. -/
noncomputable def pairSixtyOneNum (w : ℝ) : ℝ := 1 + 61 * w ^60 - 60 * w ^61

/-- Denominator of the fixed exponent-sixty-one two-action first coefficient. -/
noncomputable def pairSixtyOneDen (w : ℝ) : ℝ := (1 + w ^60) * (1 + w ^61)

/-- The first coefficient at `pairU 60 w`, as a rational function. -/
noncomputable def pairSixtyOneU (w : ℝ) : ℝ := pairSixtyOneNum w / pairSixtyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyOneCritical (w : ℝ) : ℝ :=
  3600 * w ^122 - 3721 * w ^121 - 242 * w ^61 - 3721 * w + 3600

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-one polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-484`. -/
noncomputable def pairSixtyOneShift (y : ℝ) : ℝ :=
    3600 * y ^61 +
    435479 * y ^60 +
    25685880 * y ^59 +
    984477780 * y ^58 +
    27569511200 * y ^57 +
    601393915650 * y ^56 +
    10638539515296 * y ^55 +
    156884635333360 * y ^54 +
    1967646100923360 * y ^53 +
    21308282895816675 * y ^52 +
    201602478696333000 * y ^51 +
    1682124430428950508 * y ^50 +
    12471845617859284800 * y ^49 +
    82683347115954519550 * y ^48 +
    492675592734784536000 * y ^47 +
    2649899527289265636000 * y ^46 +
    12911880807784288410080 * y ^45 +
    57168334875374620231950 * y ^44 +
    230583683498237122561200 * y ^43 +
    849037247300317558637000 * y ^42 +
    2858965316676075353208000 * y ^41 +
    8816436401204014373146356 * y ^40 +
    24927072191767983940274880 * y ^39 +
    64672673569783133227195680 * y ^38 +
    154068364174323151042776000 * y ^37 +
    337149370537491645459000675 * y ^36 +
    677839881947719466905008552 * y ^35 +
    1252038413568430513025417340 * y ^34 +
    2124205003851517727447303040 * y ^33 +
    3308869277808908154202783350 * y ^32 +
    4729301995081714880448643200 * y ^31 +
    6197137206888558239639740608 * y ^30 +
    7437284966422824156251102880 * y ^29 +
    8164439820356578731740529630 * y ^28 +
    8186316340046513220115964400 * y ^27 +
    7484422874141681841289257000 * y ^26 +
    6227039831285879291952661824 * y ^25 +
    4704173295969531559705229700 * y ^24 +
    3218515191551925648194011200 * y ^23 +
    1988584561043297059625244000 * y ^22 +
    1105938268516730757440024000 * y ^21 +
    551586711422719465273211970 * y ^20 +
    245686286233780060671802800 * y ^19 +
    97270151950569982942049800 * y ^18 +
    34046917551973936664208000 * y ^17 +
    10471667076018299599024500 * y ^16 +
    2810251446410476228623232 * y ^15 +
    652754946580598171069760 * y ^14 +
    130000721710993734807360 * y ^13 +
    21955431789342526546500 * y ^12 +
    3103559115932669565600 * y ^11 +
    361473355855687396464 * y ^10 +
    34029450074361751680 * y ^9 +
    2528131314486781080 * y ^8 +
    143745916957315200 * y ^7 +
    6005912967454400 * y ^6 +
    174237475099776 * y ^5 +
    3223966438935 * y ^4 +
    32939631560 * y ^3 +
    135072300 * y ^2 +
    (-484)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyOneLower : ℝ :=
  96111645049775787574783097193990666219023961632311363238598632617851087926786578098569852537 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyOneUpper : ℝ :=
  96111645049775787574783097193990666219023961632311363238598632617851087926786578098569852538 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000


lemma pairSixtyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyOneDen w := by
  unfold pairSixtyOneDen
  positivity

lemma pairSixtyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 60 w = pairSixtyOneU w := by
  unfold pairU pairSixtyOneU pairSixtyOneNum pairSixtyOneDen
  norm_num [Real.rpow_natCast]
  have h60 : (1 + w ^ 60 : ℝ) ≠ 0 := by positivity
  have h61 : (1 + w ^ 61 : ℝ) ≠ 0 := by positivity
  field_simp [h60, h61]
  ring

lemma hasDerivAt_pairSixtyOneNum (w : ℝ) :
    HasDerivAt pairSixtyOneNum (3660 * w ^ 59 - 3660 * w ^ 60) w := by
  unfold pairSixtyOneNum
  convert (((hasDerivAt_pow 60 w).const_mul 61).sub
    ((hasDerivAt_pow 61 w).const_mul 60) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyOneDen (w : ℝ) :
    HasDerivAt pairSixtyOneDen (w ^ 59 * (60 + 61 * w + 121 * w ^ 61)) w := by
  unfold pairSixtyOneDen
  convert ((hasDerivAt_pow 60 w).add_const 1).mul
    ((hasDerivAt_pow 61 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyOneU
      (w ^ 59 * pairSixtyOneCritical w / (pairSixtyOneDen w) ^ 2) w := by
  have hD := (pairSixtyOneDen_pos hw).ne'
  unfold pairSixtyOneU
  convert (hasDerivAt_pairSixtyOneNum w).div (hasDerivAt_pairSixtyOneDen w) hD using 1
  unfold pairSixtyOneCritical pairSixtyOneNum pairSixtyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyOneU : ContinuousOn pairSixtyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyOneU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyOneCritical w = w ^ 61 * pairSixtyOneShift (pairSixtyOneY w) := by
  unfold pairSixtyOneCritical pairSixtyOneShift pairSixtyOneY
  field_simp [hw]
  ring

lemma pairSixtyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyOneY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyOneY
  field_simp [hw]
  ring

lemma pairSixtyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyOneY w := by
  rw [pairSixtyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyOneShift : StrictMonoOn pairSixtyOneShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^2 < b ^2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^3 < b ^3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^4 < b ^4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^5 < b ^5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^6 < b ^6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^7 < b ^7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^8 < b ^8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^9 < b ^9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^10 < b ^10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^11 < b ^11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^12 < b ^12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^13 < b ^13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^14 < b ^14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^15 < b ^15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^16 < b ^16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^17 < b ^17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^18 < b ^18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^19 < b ^19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^20 < b ^20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^21 < b ^21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^22 < b ^22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^23 < b ^23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^24 < b ^24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^25 < b ^25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^26 < b ^26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^27 < b ^27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^28 < b ^28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^29 < b ^29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^30 < b ^30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^31 < b ^31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^32 < b ^32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^33 < b ^33 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h34 : a ^34 < b ^34 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h35 : a ^35 < b ^35 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h36 : a ^36 < b ^36 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h37 : a ^37 < b ^37 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h38 : a ^38 < b ^38 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h39 : a ^39 < b ^39 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h40 : a ^40 < b ^40 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h41 : a ^41 < b ^41 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h42 : a ^42 < b ^42 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h43 : a ^43 < b ^43 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h44 : a ^44 < b ^44 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h45 : a ^45 < b ^45 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h46 : a ^46 < b ^46 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h47 : a ^47 < b ^47 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h48 : a ^48 < b ^48 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h49 : a ^49 < b ^49 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h50 : a ^50 < b ^50 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h51 : a ^51 < b ^51 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h52 : a ^52 < b ^52 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h53 : a ^53 < b ^53 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h54 : a ^54 < b ^54 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h55 : a ^55 < b ^55 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h56 : a ^56 < b ^56 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h57 : a ^57 < b ^57 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h58 : a ^58 < b ^58 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h59 : a ^59 < b ^59 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h60 : a ^60 < b ^60 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h61 : a ^61 < b ^61 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSixtyOneShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61]

lemma strictAntiOn_pairSixtyOneY : StrictAntiOn pairSixtyOneY (Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hprod : a * b < 1 := by
    calc
      a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb.2 ha0.le
      _ = a := mul_one a
      _ < 1 := hab.trans_le hb.2
  have hinv : 1 < 1 / (a * b) := by
    apply (lt_div_iff₀ (mul_pos ha0 hb0)).2
    simpa using hprod
  have hdiff : 0 < pairSixtyOneY a - pairSixtyOneY b := by
    rw [show pairSixtyOneY a - pairSixtyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyOneCritical r = 0) : pairSixtyOneShift (pairSixtyOneY r) = 0 := by
  have hmul : r ^ 61 * pairSixtyOneShift (pairSixtyOneY r) = 0 := by
    rw [← pairSixtyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 61 hr.ne')

lemma pairSixtyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyOneCritical r₀ = 0) : 0 < pairSixtyOneCritical w := by
  have hy : pairSixtyOneY r₀ < pairSixtyOneY w :=
    strictAntiOn_pairSixtyOneY hw hr₀ h
  have hs : pairSixtyOneShift (pairSixtyOneY r₀) <
      pairSixtyOneShift (pairSixtyOneY w) :=
    strictMonoOn_pairSixtyOneShift (pairSixtyOneY_nonneg hr₀.1)
      (pairSixtyOneY_nonneg hw.1) hy
  rw [pairSixtyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 61) hs

lemma pairSixtyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyOneCritical r₀ = 0) : pairSixtyOneCritical w < 0 := by
  have hy : pairSixtyOneY w < pairSixtyOneY r₀ :=
    strictAntiOn_pairSixtyOneY hr₀ hw h
  have hs : pairSixtyOneShift (pairSixtyOneY w) <
      pairSixtyOneShift (pairSixtyOneY r₀) :=
    strictMonoOn_pairSixtyOneShift (pairSixtyOneY_nonneg hw.1)
      (pairSixtyOneY_nonneg hr₀.1) hy
  rw [pairSixtyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 61) hs

lemma deriv_pairSixtyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyOneCritical r₀ = 0) : 0 < deriv pairSixtyOneU w := by
  rw [(hasDerivAt_pairSixtyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 59)
      (pairSixtyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyOneDen_pos hw.1.le))

lemma deriv_pairSixtyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyOneCritical r₀ = 0) : deriv pairSixtyOneU w < 0 := by
  rw [(hasDerivAt_pairSixtyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 59)
      (pairSixtyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyOneCritical_root :
    ∃ r ∈ Ioo pairSixtyOneLower pairSixtyOneUpper, pairSixtyOneCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyOneCritical (Icc pairSixtyOneLower pairSixtyOneUpper) := by
    unfold pairSixtyOneCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyOneCritical pairSixtyOneLower := by
    norm_num [pairSixtyOneCritical, pairSixtyOneLower]
  have hupneg : pairSixtyOneCritical pairSixtyOneUpper < 0 := by
    norm_num [pairSixtyOneCritical, pairSixtyOneUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyOneCritical pairSixtyOneLower)
      (-pairSixtyOneCritical pairSixtyOneUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyOneLower, pairSixtyOneUpper] : pairSixtyOneLower ≤ pairSixtyOneUpper)
    hcont.neg hzero
  have hroot : pairSixtyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyOneLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyOneUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyOneLower pairSixtyOneUpper,
      pairSixtyOneCritical r₀ = 0 ∧
      IsMaxOn pairSixtyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyOneU w < pairSixtyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyOneLower] : (0 : ℝ) < pairSixtyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
  have hroot_left : r₀ ∈ Icc (0 : ℝ) r₀ := ⟨hr₀0.le, le_rfl⟩
  have hroot_right : r₀ ∈ Icc r₀ 1 := ⟨le_rfl, hr₀1.le⟩
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro w hw
    by_cases h : w ≤ r₀
    · exact hleft.monotoneOn ⟨hw.1, h⟩ hroot_left h
    · have hle : r₀ ≤ w := (not_le.mp h).le
      exact hright.antitoneOn hroot_right ⟨hle, hw.2⟩ hle
  · intro w hw hne
    by_cases h : w < r₀
    · exact hleft ⟨hw.1, h.le⟩ hroot_left h
    · have hle : r₀ ≤ w := not_lt.mp h
      have hlt : r₀ < w := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right ⟨hle, hw.2⟩ hlt

/-- Rational upper value for the first coefficient at the maximizer. -/
noncomputable def pairSixtyOneCapU : ℝ :=
  pairSixtyOneNum pairSixtyOneUpper / pairSixtyOneDen pairSixtyOneLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyOneWitnessValue : ℝ :=
  2 * pairSixtyOneU pairSixtyOneLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyOneCap : ℝ := 2 * pairSixtyOneCapU - 1

lemma monotoneOn_pairSixtyOneNum : MonotoneOn pairSixtyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyOneNum w).deriv]
    have hw60 : w ^ 60 = w ^ 59 * w := by rw [pow_succ]
    rw [hw60]
    have h := mul_nonneg (pow_nonneg hw.1.le 59) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairSixtyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyOneDen a ≤ pairSixtyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyOneDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyOneLower pairSixtyOneUpper,
      pairSixtyOneCritical r₀ = 0 ∧
      IsMaxOn pairSixtyOneU (Icc 0 1) r₀ ∧
      pairSixtyOneWitnessValue < 2 * pairSixtyOneU r₀ - 1 ∧
      2 * pairSixtyOneU r₀ - 1 ≤ pairSixtyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyOneLower] : (0 : ℝ) ≤ pairSixtyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyOneUpper] : pairSixtyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyOneLower
      (by constructor <;> norm_num [pairSixtyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyOneWitnessValue]
    linarith
  · have hN : pairSixtyOneNum r₀ ≤ pairSixtyOneNum pairSixtyOneUpper :=
      monotoneOn_pairSixtyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyOneUpper]) hr₀.2.le
    have hD : pairSixtyOneDen pairSixtyOneLower ≤ pairSixtyOneDen r₀ :=
      pairSixtyOneDen_mono (by norm_num [pairSixtyOneLower]) hr₀.1.le
    have hDr : 0 < pairSixtyOneDen r₀ := pairSixtyOneDen_pos hr₀0
    have hDl : 0 < pairSixtyOneDen pairSixtyOneLower :=
      pairSixtyOneDen_pos (by norm_num [pairSixtyOneLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyOneUpper := by norm_num [pairSixtyOneUpper]
    have hU1 : pairSixtyOneUpper ≤ 1 := by norm_num [pairSixtyOneUpper]
    have hNu : 0 ≤ pairSixtyOneNum pairSixtyOneUpper := by
      have hw60 : 0 ≤ pairSixtyOneUpper ^ 60 := pow_nonneg hU0 60
      have hlin : 0 ≤ 61 - 60 * pairSixtyOneUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyOneUpper ^ 60 * (61 - 60 * pairSixtyOneUpper) :=
        mul_nonneg hw60 hlin
      have hid : pairSixtyOneNum pairSixtyOneUpper =
          1 + pairSixtyOneUpper ^ 60 * (61 - 60 * pairSixtyOneUpper) := by
        unfold pairSixtyOneNum
        ring
      linarith

    have hvalue : pairSixtyOneU r₀ ≤ pairSixtyOneCapU := by
      unfold pairSixtyOneU pairSixtyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyOneCap]
    linarith

lemma pairSixtyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyOneU w ≤ pairSixtyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyOne_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyOneU w ≤ pairSixtyOneU r₀ at h
  dsimp [pairSixtyOneCap] at hup
  dsimp [pairSixtyOneCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyOneCap : (1 : ℝ) ≤ pairSixtyOneCap := by
  norm_num [pairSixtyOneCap, pairSixtyOneCapU, pairSixtyOneNum, pairSixtyOneDen,
    pairSixtyOneLower, pairSixtyOneUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyOneU w) : pairValue 60 w = 2 * pairSixtyOneU w - 1 := by
  have hlower := pairU_lower (s := 60) (w := w) (by norm_num) hw hw1
  rw [pairSixtyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyOneU w ≤ 1) : pairValue 60 w = 1 := by
  have hlower := pairU_lower (s := 60) (w := w) (by norm_num) hw hw1
  rw [pairSixtyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-one two-action scalar value is at most the cap. -/
lemma pairValue_sixtyOne_le_pairSixtyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 60 w ≤ pairSixtyOneCap := by
  have huCap : pairSixtyOneU w ≤ pairSixtyOneCapU :=
    pairSixtyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyOneU w
  · rw [pairValue_sixtyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyOneCap]
    linarith
  · rw [pairValue_sixtyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyOneCap

lemma one_le_pairSixtyOneU_lower : 1 ≤ pairSixtyOneU pairSixtyOneLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyOneLower := by norm_num [pairSixtyOneLower]
  have hLle : pairSixtyOneLower ≤ 25 / 26 := by norm_num [pairSixtyOneLower]
  have hL61 : pairSixtyOneLower ^ 61 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 60 - 61 * pairSixtyOneLower - pairSixtyOneLower ^ 61 := by
    nlinarith [hLle, hL61]
  have hnon : 0 ≤ pairSixtyOneLower ^ 60 *
      (60 - 61 * pairSixtyOneLower - pairSixtyOneLower ^ 61) :=
    mul_nonneg (pow_nonneg hL0 60) hpos
  have hden : 0 < pairSixtyOneDen pairSixtyOneLower := pairSixtyOneDen_pos hL0
  rw [pairSixtyOneU, le_div_iff₀ hden]
  unfold pairSixtyOneNum pairSixtyOneDen
  have hid : (1 + 61 * pairSixtyOneLower ^ 60 - 60 * pairSixtyOneLower ^ 61) -
      (1 + pairSixtyOneLower ^ 60) * (1 + pairSixtyOneLower ^ 61) =
      pairSixtyOneLower ^ 60 *
        (60 - 61 * pairSixtyOneLower - pairSixtyOneLower ^ 61) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyOne_lower_eq_witness :
    pairValue 60 pairSixtyOneLower = pairSixtyOneWitnessValue := by
  rw [pairValue_sixtyOne_eq_two_mul_sub_one
    (by norm_num [pairSixtyOneLower]) (by norm_num [pairSixtyOneLower])
    one_le_pairSixtyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyOneWitnessValue_le_sharpMenuConstant :
    pairSixtyOneWitnessValue ≤ sharpMenuConstant 2 61 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 61) (w := pairSixtyOneLower)
    (by norm_num) (by norm_num [pairSixtyOneLower]) (by norm_num [pairSixtyOneLower])
  have hsub : (61 : ℝ) - 1 = 60 := by norm_num
  rw [hsub, pairValue_sixtyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyOne_le_pairSixtyOneCap :
    sharpMenuConstant 2 61 ≤ pairSixtyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 61)]
  apply csSup_le (fixedPairValueSet_nonempty 61)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (61 : ℝ) - 1 = 60 := by norm_num
  rw [hsub]
  exact pairValue_sixtyOne_le_pairSixtyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-one menus. -/
lemma universalMenuBound_two_sixtyOne_pairSixtyOneCap :
    UniversalMenuBound 2 61 pairSixtyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyOne_le_pairSixtyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyOne_pairSixtyOneCap :
    MenuMeanBound (Fin 2) 2 61 pairSixtyOneCap :=
  universalMenuBound_two_sixtyOne_pairSixtyOneCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-one sharp constant. -/
theorem sharpMenuConstant_two_sixtyOne_bracket :
    pairSixtyOneWitnessValue ≤ sharpMenuConstant 2 61 ∧
      sharpMenuConstant 2 61 ≤ pairSixtyOneCap :=
  ⟨pairSixtyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyOne_le_pairSixtyOneCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyOneCompactWitness : ℝ :=
  119966664342847181015274551958603536105872660342593287502580229827002637374379497700922649345 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyOneCompactCap : ℝ :=
  119966664342847181015274551958603536105872660342593287502580229827002637374379497700922649369 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyOneCompactWitness_le_witness :
    pairSixtyOneCompactWitness ≤ pairSixtyOneWitnessValue := by
  norm_num [pairSixtyOneCompactWitness, pairSixtyOneWitnessValue, pairSixtyOneU,
    pairSixtyOneNum, pairSixtyOneDen, pairSixtyOneLower]

lemma pairSixtyOneCap_le_compactCap :
    pairSixtyOneCap ≤ pairSixtyOneCompactCap := by
  norm_num [pairSixtyOneCompactCap, pairSixtyOneCap, pairSixtyOneCapU,
    pairSixtyOneNum, pairSixtyOneDen, pairSixtyOneLower, pairSixtyOneUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyOne_compact_bracket :
    pairSixtyOneCompactWitness ≤ sharpMenuConstant 2 61 ∧
      sharpMenuConstant 2 61 ≤ pairSixtyOneCompactCap := by
  constructor
  · exact pairSixtyOneCompactWitness_le_witness.trans
      pairSixtyOneWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyOne_le_pairSixtyOneCap.trans
      pairSixtyOneCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyOne_compactCap :
    UniversalMenuBound 2 61 pairSixtyOneCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyOne_le_pairSixtyOneCap.trans
      pairSixtyOneCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyOne_compactCap :
    MenuMeanBound (Fin 2) 2 61 pairSixtyOneCompactCap :=
  universalMenuBound_two_sixtyOne_compactCap (Fin 2)

/-- The compact rational bracket has width `24 * 10⁻^92`. -/
lemma pairSixtyOne_compact_bracket_width :
    pairSixtyOneCompactCap - pairSixtyOneCompactWitness =
      24 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyOneCompactCap, pairSixtyOneCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^89`. -/
lemma pairSixtyOne_compact_bracket_width_certificate_1e89 :
    0 < pairSixtyOneCompactCap - pairSixtyOneCompactWitness ∧
      pairSixtyOneCompactCap - pairSixtyOneCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyOne_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyOneM7
