import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-eight bracket

At exponent fifty-eight the fixed-pair scalar value is `pairValue 57 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 58*w^57 - 57*w^58) / ((1 + w^57) * (1 + w^58))`.
The derivative numerator is `w^56 * Q w`, where
`Q w = 3249*w^116 - 3364*w^115 - 230*w^58 - 3364*w + 3249`.
With `y = w + 1/w - 2`, the identity `Q w = w^58 * pairFiftyEightShift y`
reduces the sign classification to a strictly increasing degree-fifty-eight polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `23 * 10^-92`.
-/




namespace SafeAgents.Rough.Cap4.TwoActionFiftyEightM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-eight two-action first coefficient. -/
noncomputable def pairFiftyEightNum (w : ℝ) : ℝ := 1 + 58 * w ^57 - 57 * w ^58

/-- Denominator of the fixed exponent-fifty-eight two-action first coefficient. -/
noncomputable def pairFiftyEightDen (w : ℝ) : ℝ := (1 + w ^57) * (1 + w ^58)

/-- The first coefficient at `pairU 57 w`, as a rational function. -/
noncomputable def pairFiftyEightU (w : ℝ) : ℝ := pairFiftyEightNum w / pairFiftyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyEightCritical (w : ℝ) : ℝ :=
  3249 * w ^116 - 3364 * w ^115 - 230 * w ^58 - 3364 * w + 3249

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-eight polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-460`. -/
noncomputable def pairFiftyEightShift (y : ℝ) : ℝ :=
    3249 * y ^58 +
    373520 * y ^57 +
    20910450 * y ^56 +
    759619620 * y ^55 +
    20133278275 * y ^54 +
    415036998792 * y ^53 +
    6927412715370 * y ^52 +
    96232032637000 * y ^51 +
    1134993869418045 * y ^50 +
    11537866058004000 * y ^49 +
    102279977641411570 * y ^48 +
    798030356720074800 * y ^47 +
    5521618862215249500 * y ^46 +
    34087274962904424800 * y ^45 +
    188708372693088129000 * y ^44 +
    940768289243532931104 * y ^43 +
    4238180374717100390530 * y ^42 +
    17303659164657642914400 * y ^41 +
    64179628618192819376580 * y ^40 +
    216674814565693706442300 * y ^39 +
    666896269285562144501673 * y ^38 +
    1873642685415774693334200 * y ^37 +
    4809514805739661687692750 * y ^36 +
    11287228589738038328578200 * y ^35 +
    24227959557723900145336125 * y ^34 +
    47572291984372832996482752 * y ^33 +
    85439702773899944093051010 * y ^32 +
    140311535347167063613221600 * y ^31 +
    210578661382137235946509560 * y ^30 +
    288589952661524801966347200 * y ^29 +
    360785943339958359567508176 * y ^28 +
    410931022681115455341725760 * y ^27 +
    425772049826717603534819250 * y ^26 +
    400584470471114885880032160 * y ^25 +
    341517412718580909878658500 * y ^24 +
    263201742671562231663005880 * y ^23 +
    182863120987290790985661450 * y ^22 +
    114172532392157270417078000 * y ^21 +
    63832824928342473915002700 * y ^20 +
    31828001349312036855126000 * y ^19 +
    14088016449097338979837438 * y ^18 +
    5506502997669594668919360 * y ^17 +
    1889156177649610206252300 * y ^16 +
    564956955107618142644960 * y ^15 +
    146096194491200868696600 * y ^14 +
    32365926164204500142016 * y ^13 +
    6075834175437465238800 * y ^12 +
    953993760621652296000 * y ^11 +
    123342850020672582300 * y ^10 +
    12882644955089832000 * y ^9 +
    1061331749761631544 * y ^8 +
    66890656497581820 * y ^7 +
    3096789652665825 * y ^6 +
    99519472708920 * y ^5 +
    2039333457150 * y ^4 +
    23071247192 * y ^3 +
    104742345 * y ^2 +
    (-460)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyEightLower : ℝ :=
  19182593303716268866180546874827129307029218112339054778066311969813466923680017593934618907 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyEightUpper : ℝ :=
  11989120814822668041362841796766955816893261320211909236291444981133416827300010996209136817 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000


lemma pairFiftyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyEightDen w := by
  unfold pairFiftyEightDen
  positivity

lemma pairFiftyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 57 w = pairFiftyEightU w := by
  unfold pairU pairFiftyEightU pairFiftyEightNum pairFiftyEightDen
  norm_num [Real.rpow_natCast]
  have h57 : (1 + w ^ 57 : ℝ) ≠ 0 := by positivity
  have h58 : (1 + w ^ 58 : ℝ) ≠ 0 := by positivity
  field_simp [h57, h58]
  ring

lemma hasDerivAt_pairFiftyEightNum (w : ℝ) :
    HasDerivAt pairFiftyEightNum (3306 * w ^ 56 - 3306 * w ^ 57) w := by
  unfold pairFiftyEightNum
  convert (((hasDerivAt_pow 57 w).const_mul 58).sub
    ((hasDerivAt_pow 58 w).const_mul 57) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyEightDen (w : ℝ) :
    HasDerivAt pairFiftyEightDen (w ^ 56 * (57 + 58 * w + 115 * w ^ 58)) w := by
  unfold pairFiftyEightDen
  convert ((hasDerivAt_pow 57 w).add_const 1).mul
    ((hasDerivAt_pow 58 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyEightU
      (w ^ 56 * pairFiftyEightCritical w / (pairFiftyEightDen w) ^ 2) w := by
  have hD := (pairFiftyEightDen_pos hw).ne'
  unfold pairFiftyEightU
  convert (hasDerivAt_pairFiftyEightNum w).div (hasDerivAt_pairFiftyEightDen w) hD using 1
  unfold pairFiftyEightCritical pairFiftyEightNum pairFiftyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyEightU : ContinuousOn pairFiftyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyEightU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyEightCritical w = w ^ 58 * pairFiftyEightShift (pairFiftyEightY w) := by
  unfold pairFiftyEightCritical pairFiftyEightShift pairFiftyEightY
  field_simp [hw]
  ring

lemma pairFiftyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyEightY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyEightY
  field_simp [hw]
  ring

lemma pairFiftyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyEightY w := by
  rw [pairFiftyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyEightShift : StrictMonoOn pairFiftyEightShift (Ici 0) := by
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
  unfold pairFiftyEightShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58]

lemma strictAntiOn_pairFiftyEightY : StrictAntiOn pairFiftyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyEightY a - pairFiftyEightY b := by
    rw [show pairFiftyEightY a - pairFiftyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyEightCritical r = 0) : pairFiftyEightShift (pairFiftyEightY r) = 0 := by
  have hmul : r ^ 58 * pairFiftyEightShift (pairFiftyEightY r) = 0 := by
    rw [← pairFiftyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 58 hr.ne')

lemma pairFiftyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyEightCritical r₀ = 0) : 0 < pairFiftyEightCritical w := by
  have hy : pairFiftyEightY r₀ < pairFiftyEightY w :=
    strictAntiOn_pairFiftyEightY hw hr₀ h
  have hs : pairFiftyEightShift (pairFiftyEightY r₀) <
      pairFiftyEightShift (pairFiftyEightY w) :=
    strictMonoOn_pairFiftyEightShift (pairFiftyEightY_nonneg hr₀.1)
      (pairFiftyEightY_nonneg hw.1) hy
  rw [pairFiftyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 58) hs

lemma pairFiftyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyEightCritical r₀ = 0) : pairFiftyEightCritical w < 0 := by
  have hy : pairFiftyEightY w < pairFiftyEightY r₀ :=
    strictAntiOn_pairFiftyEightY hr₀ hw h
  have hs : pairFiftyEightShift (pairFiftyEightY w) <
      pairFiftyEightShift (pairFiftyEightY r₀) :=
    strictMonoOn_pairFiftyEightShift (pairFiftyEightY_nonneg hw.1)
      (pairFiftyEightY_nonneg hr₀.1) hy
  rw [pairFiftyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 58) hs

lemma deriv_pairFiftyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyEightCritical r₀ = 0) : 0 < deriv pairFiftyEightU w := by
  rw [(hasDerivAt_pairFiftyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 56)
      (pairFiftyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyEightDen_pos hw.1.le))

lemma deriv_pairFiftyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyEightCritical r₀ = 0) : deriv pairFiftyEightU w < 0 := by
  rw [(hasDerivAt_pairFiftyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 56)
      (pairFiftyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyEightCritical_root :
    ∃ r ∈ Ioo pairFiftyEightLower pairFiftyEightUpper, pairFiftyEightCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyEightCritical (Icc pairFiftyEightLower pairFiftyEightUpper) := by
    unfold pairFiftyEightCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyEightCritical pairFiftyEightLower := by
    norm_num [pairFiftyEightCritical, pairFiftyEightLower]
  have hupneg : pairFiftyEightCritical pairFiftyEightUpper < 0 := by
    norm_num [pairFiftyEightCritical, pairFiftyEightUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyEightCritical pairFiftyEightLower)
      (-pairFiftyEightCritical pairFiftyEightUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyEightLower, pairFiftyEightUpper] : pairFiftyEightLower ≤ pairFiftyEightUpper)
    hcont.neg hzero
  have hroot : pairFiftyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyEightLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyEightUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyEightLower pairFiftyEightUpper,
      pairFiftyEightCritical r₀ = 0 ∧
      IsMaxOn pairFiftyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyEightU w < pairFiftyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyEightLower] : (0 : ℝ) < pairFiftyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyEightCapU : ℝ :=
  pairFiftyEightNum pairFiftyEightUpper / pairFiftyEightDen pairFiftyEightLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyEightWitnessValue : ℝ :=
  2 * pairFiftyEightU pairFiftyEightLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyEightCap : ℝ := 2 * pairFiftyEightCapU - 1

lemma monotoneOn_pairFiftyEightNum : MonotoneOn pairFiftyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyEightNum w).deriv]
    have hw57 : w ^ 57 = w ^ 56 * w := by rw [pow_succ]
    rw [hw57]
    have h := mul_nonneg (pow_nonneg hw.1.le 56) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyEightDen a ≤ pairFiftyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyEightDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyEightLower pairFiftyEightUpper,
      pairFiftyEightCritical r₀ = 0 ∧
      IsMaxOn pairFiftyEightU (Icc 0 1) r₀ ∧
      pairFiftyEightWitnessValue < 2 * pairFiftyEightU r₀ - 1 ∧
      2 * pairFiftyEightU r₀ - 1 ≤ pairFiftyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyEightLower] : (0 : ℝ) ≤ pairFiftyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyEightUpper] : pairFiftyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyEightLower
      (by constructor <;> norm_num [pairFiftyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyEightWitnessValue]
    linarith
  · have hN : pairFiftyEightNum r₀ ≤ pairFiftyEightNum pairFiftyEightUpper :=
      monotoneOn_pairFiftyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyEightUpper]) hr₀.2.le
    have hD : pairFiftyEightDen pairFiftyEightLower ≤ pairFiftyEightDen r₀ :=
      pairFiftyEightDen_mono (by norm_num [pairFiftyEightLower]) hr₀.1.le
    have hDr : 0 < pairFiftyEightDen r₀ := pairFiftyEightDen_pos hr₀0
    have hDl : 0 < pairFiftyEightDen pairFiftyEightLower :=
      pairFiftyEightDen_pos (by norm_num [pairFiftyEightLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyEightUpper := by norm_num [pairFiftyEightUpper]
    have hU1 : pairFiftyEightUpper ≤ 1 := by norm_num [pairFiftyEightUpper]
    have hNu : 0 ≤ pairFiftyEightNum pairFiftyEightUpper := by
      have hw57 : 0 ≤ pairFiftyEightUpper ^ 57 := pow_nonneg hU0 57
      have hlin : 0 ≤ 58 - 57 * pairFiftyEightUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyEightUpper ^ 57 * (58 - 57 * pairFiftyEightUpper) :=
        mul_nonneg hw57 hlin
      have hid : pairFiftyEightNum pairFiftyEightUpper =
          1 + pairFiftyEightUpper ^ 57 * (58 - 57 * pairFiftyEightUpper) := by
        unfold pairFiftyEightNum
        ring
      linarith

    have hvalue : pairFiftyEightU r₀ ≤ pairFiftyEightCapU := by
      unfold pairFiftyEightU pairFiftyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyEightCap]
    linarith

lemma pairFiftyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyEightU w ≤ pairFiftyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyEight_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyEightU w ≤ pairFiftyEightU r₀ at h
  dsimp [pairFiftyEightCap] at hup
  dsimp [pairFiftyEightCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyEightCap : (1 : ℝ) ≤ pairFiftyEightCap := by
  norm_num [pairFiftyEightCap, pairFiftyEightCapU, pairFiftyEightNum, pairFiftyEightDen,
    pairFiftyEightLower, pairFiftyEightUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyEightU w) : pairValue 57 w = 2 * pairFiftyEightU w - 1 := by
  have hlower := pairU_lower (s := 57) (w := w) (by norm_num) hw hw1
  rw [pairFiftyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyEightU w ≤ 1) : pairValue 57 w = 1 := by
  have hlower := pairU_lower (s := 57) (w := w) (by norm_num) hw hw1
  rw [pairFiftyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-eight two-action scalar value is at most the cap. -/
lemma pairValue_fiftyEight_le_pairFiftyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 57 w ≤ pairFiftyEightCap := by
  have huCap : pairFiftyEightU w ≤ pairFiftyEightCapU :=
    pairFiftyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyEightU w
  · rw [pairValue_fiftyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyEightCap]
    linarith
  · rw [pairValue_fiftyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyEightCap

lemma one_le_pairFiftyEightU_lower : 1 ≤ pairFiftyEightU pairFiftyEightLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyEightLower := by norm_num [pairFiftyEightLower]
  have hLle : pairFiftyEightLower ≤ 24 / 25 := by norm_num [pairFiftyEightLower]
  have hL58 : pairFiftyEightLower ^ 58 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 57 - 58 * pairFiftyEightLower - pairFiftyEightLower ^ 58 := by
    nlinarith [hLle, hL58]
  have hnon : 0 ≤ pairFiftyEightLower ^ 57 *
      (57 - 58 * pairFiftyEightLower - pairFiftyEightLower ^ 58) :=
    mul_nonneg (pow_nonneg hL0 57) hpos
  have hden : 0 < pairFiftyEightDen pairFiftyEightLower := pairFiftyEightDen_pos hL0
  rw [pairFiftyEightU, le_div_iff₀ hden]
  unfold pairFiftyEightNum pairFiftyEightDen
  have hid : (1 + 58 * pairFiftyEightLower ^ 57 - 57 * pairFiftyEightLower ^ 58) -
      (1 + pairFiftyEightLower ^ 57) * (1 + pairFiftyEightLower ^ 58) =
      pairFiftyEightLower ^ 57 *
        (57 - 58 * pairFiftyEightLower - pairFiftyEightLower ^ 58) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyEight_lower_eq_witness :
    pairValue 57 pairFiftyEightLower = pairFiftyEightWitnessValue := by
  rw [pairValue_fiftyEight_eq_two_mul_sub_one
    (by norm_num [pairFiftyEightLower]) (by norm_num [pairFiftyEightLower])
    one_le_pairFiftyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyEightWitnessValue_le_sharpMenuConstant :
    pairFiftyEightWitnessValue ≤ sharpMenuConstant 2 58 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 58) (w := pairFiftyEightLower)
    (by norm_num) (by norm_num [pairFiftyEightLower]) (by norm_num [pairFiftyEightLower])
  have hsub : (58 : ℝ) - 1 = 57 := by norm_num
  rw [hsub, pairValue_fiftyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyEight_le_pairFiftyEightCap :
    sharpMenuConstant 2 58 ≤ pairFiftyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 58)]
  apply csSup_le (fixedPairValueSet_nonempty 58)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (58 : ℝ) - 1 = 57 := by norm_num
  rw [hsub]
  exact pairValue_fiftyEight_le_pairFiftyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-eight menus. -/
lemma universalMenuBound_two_fiftyEight_pairFiftyEightCap :
    UniversalMenuBound 2 58 pairFiftyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyEight_le_pairFiftyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyEight_pairFiftyEightCap :
    MenuMeanBound (Fin 2) 2 58 pairFiftyEightCap :=
  universalMenuBound_two_fiftyEight_pairFiftyEightCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-eight sharp constant. -/
theorem sharpMenuConstant_two_fiftyEight_bracket :
    pairFiftyEightWitnessValue ≤ sharpMenuConstant 2 58 ∧
      sharpMenuConstant 2 58 ≤ pairFiftyEightCap :=
  ⟨pairFiftyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyEight_le_pairFiftyEightCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyEightCompactWitness : ℝ :=
  119966535891980670864325522261467428764298730342001012268893742164218177093353058805035398181 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyEightCompactCap : ℝ :=
  29991633972995167716081380565366857191074682585500253067223435541054544273338264701258849551 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyEightCompactWitness_le_witness :
    pairFiftyEightCompactWitness ≤ pairFiftyEightWitnessValue := by
  norm_num [pairFiftyEightCompactWitness, pairFiftyEightWitnessValue, pairFiftyEightU,
    pairFiftyEightNum, pairFiftyEightDen, pairFiftyEightLower]

lemma pairFiftyEightCap_le_compactCap :
    pairFiftyEightCap ≤ pairFiftyEightCompactCap := by
  norm_num [pairFiftyEightCompactCap, pairFiftyEightCap, pairFiftyEightCapU,
    pairFiftyEightNum, pairFiftyEightDen, pairFiftyEightLower, pairFiftyEightUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyEight_compact_bracket :
    pairFiftyEightCompactWitness ≤ sharpMenuConstant 2 58 ∧
      sharpMenuConstant 2 58 ≤ pairFiftyEightCompactCap := by
  constructor
  · exact pairFiftyEightCompactWitness_le_witness.trans
      pairFiftyEightWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyEight_le_pairFiftyEightCap.trans
      pairFiftyEightCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyEight_compactCap :
    UniversalMenuBound 2 58 pairFiftyEightCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyEight_le_pairFiftyEightCap.trans
      pairFiftyEightCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyEight_compactCap :
    MenuMeanBound (Fin 2) 2 58 pairFiftyEightCompactCap :=
  universalMenuBound_two_fiftyEight_compactCap (Fin 2)

/-- The compact rational bracket has width `23 * 10⁻^92`. -/
lemma pairFiftyEight_compact_bracket_width :
    pairFiftyEightCompactCap - pairFiftyEightCompactWitness =
      23 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyEightCompactCap, pairFiftyEightCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^89`. -/
lemma pairFiftyEight_compact_bracket_width_certificate_1e89 :
    0 < pairFiftyEightCompactCap - pairFiftyEightCompactWitness ∧
      pairFiftyEightCompactCap - pairFiftyEightCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyEight_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyEightM6
