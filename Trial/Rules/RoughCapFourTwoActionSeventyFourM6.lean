import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-four bracket

At exponent seventy-four the fixed-pair scalar value is `pairValue 73 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 74*w^73 - 73*w^74) / ((1 + w^73) * (1 + w^74))`.
The derivative numerator is `w^72 * Q w`, where
`Q w = 5329*w^148 - 5476*w^147 - 294*w^74 - 5476*w + 5329`.
With `y = w + 1/w - 2`, the identity `Q w = w^74 * pairSeventyFourShift y`
reduces the sign classification to a strictly increasing degree-seventy-four
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyFourM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-four two-action first coefficient. -/
noncomputable def pairSeventyFourNum (w : ℝ) : ℝ := 1 + 74 * w ^73 - 73 * w ^74

/-- Denominator of the fixed exponent-seventy-four two-action first coefficient. -/
noncomputable def pairSeventyFourDen (w : ℝ) : ℝ := (1 + w ^73) * (1 + w ^74)

/-- The first coefficient at `pairU 73 w`, as a rational function. -/
noncomputable def pairSeventyFourU (w : ℝ) : ℝ := pairSeventyFourNum w / pairSeventyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyFourCritical (w : ℝ) : ℝ :=
  5329 * w ^148 - 5476 * w ^147 - 294 * w ^74 - 5476 * w + 5329

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-four polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-588`. -/
noncomputable def pairSeventyFourShift (y : ℝ) : ℝ :=
    5329 * y ^74 +
    783216 * y ^73 +
    56380674 * y ^72 +
    2649626980 * y ^71 +
    91421262891 * y ^70 +
    2469400464552 * y ^69 +
    54373426979018 * y ^68 +
    1003465486995048 * y ^67 +
    15838845161593545 * y ^66 +
    217126964872954752 * y ^65 +
    2616295730587653114 * y ^64 +
    27978219278699167296 * y ^63 +
    267623199641678862800 * y ^62 +
    2304749980765402128000 * y ^61 +
    17967601447793350399200 * y ^60 +
    127388171743882593174400 * y ^59 +
    824617519811746969908600 * y ^58 +
    4890229991269091501155200 * y ^57 +
    26645570714240064134086000 * y ^56 +
    133731442108622561116983300 * y ^55 +
    619585298314132246376562975 * y ^54 +
    2654888409564753037226951400 * y ^53 +
    10538421733714970395252688274 * y ^52 +
    38805782530166227646903032200 * y ^51 +
    132717353724003058155158244231 * y ^50 +
    421995894878864190266518552416 * y ^49 +
    1248544248687279486223615251414 * y ^48 +
    3439645936493876346601858880176 * y ^47 +
    8828242046540307531641169064620 * y ^46 +
    21118526308201571561890993999584 * y ^45 +
    47098251854013644736221931256648 * y ^44 +
    97941751042254931139390242643232 * y ^43 +
    189920562919734895262594782754937 * y ^42 +
    343389262244107750099405045413680 * y ^41 +
    578805750346103483668985451287538 * y ^40 +
    909249012317636137087542817773516 * y ^39 +
    1330640732938528908223143802034049 * y ^38 +
    1813184662985497921292178153777720 * y ^37 +
    2299069318570390659227373541597950 * y ^36 +
    2710599919428045446336937596785080 * y ^35 +
    2968956302622568469568749886967935 * y ^34 +
    3018101474514701796952733851544640 * y ^33 +
    2844227006063706008905499397087030 * y ^32 +
    2481661511436507291514291123778400 * y ^31 +
    2001939329592036236530629757824120 * y ^30 +
    1490738684915953961121749091695040 * y ^29 +
    1022894628966298832157074960202960 * y ^28 +
    645495680753516237030248721931072 * y ^27 +
    373811965471332611042429876118300 * y ^26 +
    198187288449141008143511676427968 * y ^25 +
    95943760344579860901090059851512 * y ^24 +
    42287232820245343636712328169848 * y ^23 +
    16914114930953856163856136414642 * y ^22 +
    6117548020371374254366349352240 * y ^21 +
    1992771168165179439011929690428 * y ^20 +
    582036763075496553437226812016 * y ^19 +
    151664079790582140897616815594 * y ^18 +
    35059601520217130609975404224 * y ^17 +
    7144191853754047706386648260 * y ^16 +
    1273992507253931876557495776 * y ^15 +
    197165507075013266610088632 * y ^14 +
    26227828971297110687802048 * y ^13 +
    2965353844794028169161680 * y ^12 +
    281192077634560494292800 * y ^11 +
    22010479269663074835645 * y ^10 +
    1394868813420382478640 * y ^9 +
    69860853870801984410 * y ^8 +
    2681226801011590020 * y ^7 +
    75698572503119475 * y ^6 +
    1485278568623080 * y ^5 +
    18600427343610 * y ^4 +
    128690873640 * y ^3 +
    357474649 * y ^2 +
    (-588)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyFourLower : ℝ :=
  967882270665340961954141007802547669282847179454583379726320650759013746262585740708854706694855068177696 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyFourUpper : ℝ :=
  967882270665340961954141007802547669282847179454583379726320650759013746262585740708854706694855068177697 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyFourDen w := by
  unfold pairSeventyFourDen
  positivity

lemma pairSeventyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 73 w = pairSeventyFourU w := by
  unfold pairU pairSeventyFourU pairSeventyFourNum pairSeventyFourDen
  norm_num [Real.rpow_natCast]
  have h73 : (1 + w ^ 73 : ℝ) ≠ 0 := by positivity
  have h74 : (1 + w ^ 74 : ℝ) ≠ 0 := by positivity
  field_simp [h73, h74]
  ring

lemma hasDerivAt_pairSeventyFourNum (w : ℝ) :
    HasDerivAt pairSeventyFourNum (5402 * w ^ 72 - 5402 * w ^ 73) w := by
  unfold pairSeventyFourNum
  convert (((hasDerivAt_pow 73 w).const_mul 74).sub
    ((hasDerivAt_pow 74 w).const_mul 73) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyFourDen (w : ℝ) :
    HasDerivAt pairSeventyFourDen (w ^ 72 * (73 + 74 * w + 147 * w ^ 74)) w := by
  unfold pairSeventyFourDen
  convert ((hasDerivAt_pow 73 w).add_const 1).mul
    ((hasDerivAt_pow 74 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyFourU
      (w ^ 72 * pairSeventyFourCritical w / (pairSeventyFourDen w) ^ 2) w := by
  have hD := (pairSeventyFourDen_pos hw).ne'
  unfold pairSeventyFourU
  convert (hasDerivAt_pairSeventyFourNum w).div (hasDerivAt_pairSeventyFourDen w) hD using 1
  unfold pairSeventyFourCritical pairSeventyFourNum pairSeventyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyFourU : ContinuousOn pairSeventyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyFourU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyFourCritical w = w ^ 74 * pairSeventyFourShift (pairSeventyFourY w) := by
  unfold pairSeventyFourCritical pairSeventyFourShift pairSeventyFourY
  field_simp [hw]
  ring

lemma pairSeventyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyFourY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyFourY
  field_simp [hw]
  ring

lemma pairSeventyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyFourY w := by
  rw [pairSeventyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyFourShift : StrictMonoOn pairSeventyFourShift (Ici 0) := by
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
  have h62 : a ^62 < b ^62 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h63 : a ^63 < b ^63 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h64 : a ^64 < b ^64 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h65 : a ^65 < b ^65 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h66 : a ^66 < b ^66 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h67 : a ^67 < b ^67 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h68 : a ^68 < b ^68 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h69 : a ^69 < b ^69 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h70 : a ^70 < b ^70 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h71 : a ^71 < b ^71 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h72 : a ^72 < b ^72 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h73 : a ^73 < b ^73 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h74 : a ^74 < b ^74 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventyFourShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74]

lemma strictAntiOn_pairSeventyFourY : StrictAntiOn pairSeventyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyFourY a - pairSeventyFourY b := by
    rw [show pairSeventyFourY a - pairSeventyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyFourCritical r = 0) : pairSeventyFourShift (pairSeventyFourY r) = 0 := by
  have hmul : r ^ 74 * pairSeventyFourShift (pairSeventyFourY r) = 0 := by
    rw [← pairSeventyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 74 hr.ne')

lemma pairSeventyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyFourCritical r₀ = 0) : 0 < pairSeventyFourCritical w := by
  have hy : pairSeventyFourY r₀ < pairSeventyFourY w :=
    strictAntiOn_pairSeventyFourY hw hr₀ h
  have hs : pairSeventyFourShift (pairSeventyFourY r₀) <
      pairSeventyFourShift (pairSeventyFourY w) :=
    strictMonoOn_pairSeventyFourShift (pairSeventyFourY_nonneg hr₀.1)
      (pairSeventyFourY_nonneg hw.1) hy
  rw [pairSeventyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 74) hs

lemma pairSeventyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyFourCritical r₀ = 0) : pairSeventyFourCritical w < 0 := by
  have hy : pairSeventyFourY w < pairSeventyFourY r₀ :=
    strictAntiOn_pairSeventyFourY hr₀ hw h
  have hs : pairSeventyFourShift (pairSeventyFourY w) <
      pairSeventyFourShift (pairSeventyFourY r₀) :=
    strictMonoOn_pairSeventyFourShift (pairSeventyFourY_nonneg hw.1)
      (pairSeventyFourY_nonneg hr₀.1) hy
  rw [pairSeventyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 74) hs

lemma deriv_pairSeventyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyFourCritical r₀ = 0) : 0 < deriv pairSeventyFourU w := by
  rw [(hasDerivAt_pairSeventyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 72)
      (pairSeventyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyFourDen_pos hw.1.le))

lemma deriv_pairSeventyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyFourCritical r₀ = 0) : deriv pairSeventyFourU w < 0 := by
  rw [(hasDerivAt_pairSeventyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 72)
      (pairSeventyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyFourCritical_root :
    ∃ r ∈ Ioo pairSeventyFourLower pairSeventyFourUpper, pairSeventyFourCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyFourCritical (Icc pairSeventyFourLower pairSeventyFourUpper) := by
    unfold pairSeventyFourCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyFourCritical pairSeventyFourLower := by
    norm_num [pairSeventyFourCritical, pairSeventyFourLower]
  have hupneg : pairSeventyFourCritical pairSeventyFourUpper < 0 := by
    norm_num [pairSeventyFourCritical, pairSeventyFourUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyFourCritical pairSeventyFourLower)
      (-pairSeventyFourCritical pairSeventyFourUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyFourLower, pairSeventyFourUpper] : pairSeventyFourLower ≤ pairSeventyFourUpper)
    hcont.neg hzero
  have hroot : pairSeventyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyFourLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyFourUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyFourLower pairSeventyFourUpper,
      pairSeventyFourCritical r₀ = 0 ∧
      IsMaxOn pairSeventyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyFourU w < pairSeventyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyFourLower] : (0 : ℝ) < pairSeventyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyFourCapU : ℝ :=
  pairSeventyFourNum pairSeventyFourUpper / pairSeventyFourDen pairSeventyFourLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyFourWitnessValue : ℝ :=
  2 * pairSeventyFourU pairSeventyFourLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyFourCap : ℝ := 2 * pairSeventyFourCapU - 1

lemma monotoneOn_pairSeventyFourNum : MonotoneOn pairSeventyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyFourNum w).deriv]
    have hw73 : w ^ 73 = w ^ 72 * w := by rw [pow_succ]
    rw [hw73]
    have hfac : (5402 : ℝ) * w ^ 72 - 5402 * (w ^ 72 * w) =
        5402 * (w ^ 72 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 72) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyFourDen a ≤ pairSeventyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyFourDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyFourLower pairSeventyFourUpper,
      pairSeventyFourCritical r₀ = 0 ∧
      IsMaxOn pairSeventyFourU (Icc 0 1) r₀ ∧
      pairSeventyFourWitnessValue < 2 * pairSeventyFourU r₀ - 1 ∧
      2 * pairSeventyFourU r₀ - 1 ≤ pairSeventyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyFourLower] : (0 : ℝ) ≤ pairSeventyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyFourUpper] : pairSeventyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyFourLower
      (by constructor <;> norm_num [pairSeventyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyFourWitnessValue]
    linarith
  · have hN : pairSeventyFourNum r₀ ≤ pairSeventyFourNum pairSeventyFourUpper :=
      monotoneOn_pairSeventyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyFourUpper]) hr₀.2.le
    have hD : pairSeventyFourDen pairSeventyFourLower ≤ pairSeventyFourDen r₀ :=
      pairSeventyFourDen_mono (by norm_num [pairSeventyFourLower]) hr₀.1.le
    have hDr : 0 < pairSeventyFourDen r₀ := pairSeventyFourDen_pos hr₀0
    have hDl : 0 < pairSeventyFourDen pairSeventyFourLower :=
      pairSeventyFourDen_pos (by norm_num [pairSeventyFourLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyFourUpper := by norm_num [pairSeventyFourUpper]
    have hU1 : pairSeventyFourUpper ≤ 1 := by norm_num [pairSeventyFourUpper]
    have hNu : 0 ≤ pairSeventyFourNum pairSeventyFourUpper := by
      have hw73 : 0 ≤ pairSeventyFourUpper ^ 73 := pow_nonneg hU0 73
      have hlin : 0 ≤ 74 - 73 * pairSeventyFourUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyFourUpper ^ 73 * (74 - 73 * pairSeventyFourUpper) :=
        mul_nonneg hw73 hlin
      have hid : pairSeventyFourNum pairSeventyFourUpper =
          1 + pairSeventyFourUpper ^ 73 * (74 - 73 * pairSeventyFourUpper) := by
        unfold pairSeventyFourNum
        ring
      linarith

    have hvalue : pairSeventyFourU r₀ ≤ pairSeventyFourCapU := by
      unfold pairSeventyFourU pairSeventyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyFourCap]
    linarith

lemma pairSeventyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyFourU w ≤ pairSeventyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyFour_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyFourU w ≤ pairSeventyFourU r₀ at h
  dsimp [pairSeventyFourCap] at hup
  dsimp [pairSeventyFourCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyFourCap : (1 : ℝ) ≤ pairSeventyFourCap := by
  norm_num [pairSeventyFourCap, pairSeventyFourCapU, pairSeventyFourNum, pairSeventyFourDen,
    pairSeventyFourLower, pairSeventyFourUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyFourU w) : pairValue 73 w = 2 * pairSeventyFourU w - 1 := by
  have hlower := pairU_lower (s := 73) (w := w) (by norm_num) hw hw1
  rw [pairSeventyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyFourU w ≤ 1) : pairValue 73 w = 1 := by
  have hlower := pairU_lower (s := 73) (w := w) (by norm_num) hw hw1
  rw [pairSeventyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-four two-action scalar value is at most the cap. -/
lemma pairValue_seventyFour_le_pairSeventyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 73 w ≤ pairSeventyFourCap := by
  have huCap : pairSeventyFourU w ≤ pairSeventyFourCapU :=
    pairSeventyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyFourU w
  · rw [pairValue_seventyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyFourCap]
    linarith
  · rw [pairValue_seventyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyFourCap

lemma one_le_pairSeventyFourU_lower : 1 ≤ pairSeventyFourU pairSeventyFourLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyFourLower := by norm_num [pairSeventyFourLower]
  have hLle : pairSeventyFourLower ≤ 97 / 100 := by norm_num [pairSeventyFourLower]
  have hL74 : pairSeventyFourLower ^ 74 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 73 - 74 * pairSeventyFourLower - pairSeventyFourLower ^ 74 := by
    nlinarith [hLle, hL74]
  have hnon : 0 ≤ pairSeventyFourLower ^ 73 *
      (73 - 74 * pairSeventyFourLower - pairSeventyFourLower ^ 74) :=
    mul_nonneg (pow_nonneg hL0 73) hpos
  have hden : 0 < pairSeventyFourDen pairSeventyFourLower := pairSeventyFourDen_pos hL0
  rw [pairSeventyFourU, le_div_iff₀ hden]
  unfold pairSeventyFourNum pairSeventyFourDen
  have hid : (1 + 74 * pairSeventyFourLower ^ 73 - 73 * pairSeventyFourLower ^ 74) -
      (1 + pairSeventyFourLower ^ 73) * (1 + pairSeventyFourLower ^ 74) =
      pairSeventyFourLower ^ 73 *
        (73 - 74 * pairSeventyFourLower - pairSeventyFourLower ^ 74) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyFour_lower_eq_witness :
    pairValue 73 pairSeventyFourLower = pairSeventyFourWitnessValue := by
  rw [pairValue_seventyFour_eq_two_mul_sub_one
    (by norm_num [pairSeventyFourLower]) (by norm_num [pairSeventyFourLower])
    one_le_pairSeventyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyFourWitnessValue_le_sharpMenuConstant :
    pairSeventyFourWitnessValue ≤ sharpMenuConstant 2 74 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 74) (w := pairSeventyFourLower)
    (by norm_num) (by norm_num [pairSeventyFourLower]) (by norm_num [pairSeventyFourLower])
  have hsub : (74 : ℝ) - 1 = 73 := by norm_num
  rw [hsub, pairValue_seventyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyFour_le_pairSeventyFourCap :
    sharpMenuConstant 2 74 ≤ pairSeventyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 74)]
  apply csSup_le (fixedPairValueSet_nonempty 74)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (74 : ℝ) - 1 = 73 := by norm_num
  rw [hsub]
  exact pairValue_seventyFour_le_pairSeventyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-four menus. -/
lemma universalMenuBound_two_seventyFour_pairSeventyFourCap :
    UniversalMenuBound 2 74 pairSeventyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyFour_le_pairSeventyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyFour_pairSeventyFourCap :
    MenuMeanBound (Fin 2) 2 74 pairSeventyFourCap :=
  universalMenuBound_two_seventyFour_pairSeventyFourCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-four sharp constant. -/
theorem sharpMenuConstant_two_seventyFour_bracket :
    pairSeventyFourWitnessValue ≤ sharpMenuConstant 2 74 ∧
      sharpMenuConstant 2 74 ≤ pairSeventyFourCap :=
  ⟨pairSeventyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyFour_le_pairSeventyFourCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyFourCompactWitness : ℝ :=
  11996705119211480394069420675304482646621942486565583338514934528338793294544573818258115514908313291 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyFourCompactCap : ℝ :=
  11996705119211480394069420675304482646621942486565583338514934528338793294544573818258115514908313292 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyFourCompactWitness_le_witness :
    pairSeventyFourCompactWitness ≤ pairSeventyFourWitnessValue := by
  norm_num [pairSeventyFourCompactWitness, pairSeventyFourWitnessValue, pairSeventyFourU,
    pairSeventyFourNum, pairSeventyFourDen, pairSeventyFourLower]

lemma pairSeventyFourCap_le_compactCap :
    pairSeventyFourCap ≤ pairSeventyFourCompactCap := by
  norm_num [pairSeventyFourCompactCap, pairSeventyFourCap, pairSeventyFourCapU,
    pairSeventyFourNum, pairSeventyFourDen, pairSeventyFourLower, pairSeventyFourUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyFour_compact_bracket :
    pairSeventyFourCompactWitness ≤ sharpMenuConstant 2 74 ∧
      sharpMenuConstant 2 74 ≤ pairSeventyFourCompactCap := by
  constructor
  · exact pairSeventyFourCompactWitness_le_witness.trans
      pairSeventyFourWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyFour_le_pairSeventyFourCap.trans
      pairSeventyFourCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyFour_compactCap :
    UniversalMenuBound 2 74 pairSeventyFourCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyFour_le_pairSeventyFourCap.trans
      pairSeventyFourCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyFour_compactCap :
    MenuMeanBound (Fin 2) 2 74 pairSeventyFourCompactCap :=
  universalMenuBound_two_seventyFour_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyFour_compact_bracket_width :
    pairSeventyFourCompactCap - pairSeventyFourCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyFourCompactCap, pairSeventyFourCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyFour_compact_bracket_width_certificate :
    0 < pairSeventyFourCompactCap - pairSeventyFourCompactWitness ∧
      pairSeventyFourCompactCap - pairSeventyFourCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyFour_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyFourM6
