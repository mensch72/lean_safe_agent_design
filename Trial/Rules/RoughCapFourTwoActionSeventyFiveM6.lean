import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-five bracket

At exponent seventy-five the fixed-pair scalar value is `pairValue 74 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 75*w^74 - 74*w^75) / ((1 + w^74) * (1 + w^75))`.
The derivative numerator is `w^73 * Q w`, where
`Q w = 5476*w^150 - 5625*w^149 - 298*w^75 - 5625*w + 5476`.
With `y = w + 1/w - 2`, the identity `Q w = w^75 * pairSeventyFiveShift y`
reduces the sign classification to a strictly increasing degree-seventy-five
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyFiveM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-five two-action first coefficient. -/
noncomputable def pairSeventyFiveNum (w : ℝ) : ℝ := 1 + 75 * w ^74 - 74 * w ^75

/-- Denominator of the fixed exponent-seventy-five two-action first coefficient. -/
noncomputable def pairSeventyFiveDen (w : ℝ) : ℝ := (1 + w ^74) * (1 + w ^75)

/-- The first coefficient at `pairU 74 w`, as a rational function. -/
noncomputable def pairSeventyFiveU (w : ℝ) : ℝ := pairSeventyFiveNum w / pairSeventyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyFiveCritical (w : ℝ) : ℝ :=
  5476 * w ^150 - 5625 * w ^149 - 298 * w ^75 - 5625 * w + 5476

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-five polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-596`. -/
noncomputable def pairSeventyFiveShift (y : ℝ) : ℝ :=
    5476 * y ^ 75 +
    815775 * y ^ 74 +
    59540400 * y ^ 73 +
    2837816750 * y ^ 72 +
    99333234000 * y ^ 71 +
    2722830372405 * y ^ 70 +
    60860561724200 * y ^ 69 +
    1140552066178950 * y ^ 68 +
    18287225729239500 * y ^ 67 +
    254743517334330375 * y ^ 66 +
    3120327545231825280 * y ^ 65 +
    33932983930468500150 * y ^ 64 +
    330206082531660566400 * y ^ 63 +
    2894153169175055550000 * y ^ 62 +
    22972481986082720400000 * y ^ 61 +
    165904369532625489172000 * y ^ 60 +
    1094436050574277870140000 * y ^ 59 +
    6617322012039948488565000 * y ^ 58 +
    36779639568727014559600000 * y ^ 57 +
    188394609823877798479050000 * y ^ 56 +
    891293704184948799840336000 * y ^ 55 +
    3902050334810470498749850625 * y ^ 54 +
    15834394935182057565029985000 * y ^ 53 +
    59643770219895626530485018750 * y ^ 52 +
    208792178625987565815214222500 * y ^ 51 +
    679986285071234008054119413481 * y ^ 50 +
    2062063551619318200324932325600 * y ^ 49 +
    5826837164285963267668323177850 * y ^ 48 +
    15351269355932372767792552812000 * y ^ 47 +
    37725111518804573482770566908500 * y ^ 46 +
    86503105384120778865242628017120 * y ^ 45 +
    185112732910760474331201341815800 * y ^ 44 +
    369728741135713899089063145147300 * y ^ 43 +
    689228498070513090859227218192375 * y ^ 42 +
    1199002205364011544999197096934000 * y ^ 41 +
    1946034669630844753092117904734270 * y ^ 40 +
    2945816543494842018396257443971600 * y ^ 39 +
    4157089793287129032539455406130975 * y ^ 38 +
    5465859479851594053010240855395000 * y ^ 37 +
    6691466277230904478131612526091250 * y ^ 36 +
    7621431000740164125393835582797300 * y ^ 35 +
    8068839252935695041889336930376625 * y ^ 34 +
    7932274766112398022596662282056000 * y ^ 33 +
    7232566511801282175742719647396250 * y ^ 32 +
    6108443270964132746668338001320000 * y ^ 31 +
    4771807984849032417301210650347400 * y ^ 30 +
    3442319671170988000195746784344000 * y ^ 29 +
    2289084111747308621442523015854000 * y ^ 28 +
    1400423662057851075702215828670000 * y ^ 27 +
    786501672058392813708740522302500 * y ^ 26 +
    404519259985233016621688216270784 * y ^ 25 +
    190031515107441980847606800944200 * y ^ 24 +
    81298866994901910090580463611200 * y ^ 23 +
    31572163988961424668002543892750 * y ^ 22 +
    11089674977650610873825454942000 * y ^ 21 +
    3509013403469755189263261458340 * y ^ 20 +
    995766597637548768236239608600 * y ^ 19 +
    252148627179556431248226535350 * y ^ 18 +
    56653771748878336869628056000 * y ^ 17 +
    11222728090085009528199625500 * y ^ 16 +
    1945833304807747969134037440 * y ^ 15 +
    292838176992969309278608200 * y ^ 14 +
    37885798204275656338603200 * y ^ 13 +
    4166412224076703316430000 * y ^ 12 +
    384334817461621027852500 * y ^ 11 +
    29268574560538832121075 * y ^ 10 +
    1804723270131800934000 * y ^ 9 +
    87953159005786257750 * y ^ 8 +
    3284898562307610000 * y ^ 7 +
    90255365087558125 * y ^ 6 +
    1723502089194600 * y ^ 5 +
    21006932289750 * y ^ 4 +
    141460823500 * y ^ 3 +
    382464375 * y ^ 2 +
    (-596)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyFiveLower : ℝ :=
  968306488411085221113623712110047082599717792449508632185230917922180999576908355443376356533470420869773 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyFiveUpper : ℝ :=
  968306488411085221113623712110047082599717792449508632185230917922180999576908355443376356533470420869774 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyFiveDen w := by
  unfold pairSeventyFiveDen
  positivity

lemma pairSeventyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 74 w = pairSeventyFiveU w := by
  unfold pairU pairSeventyFiveU pairSeventyFiveNum pairSeventyFiveDen
  norm_num [Real.rpow_natCast]
  have h74 : (1 + w ^ 74 : ℝ) ≠ 0 := by positivity
  have h75 : (1 + w ^ 75 : ℝ) ≠ 0 := by positivity
  field_simp [h74, h75]
  ring

lemma hasDerivAt_pairSeventyFiveNum (w : ℝ) :
    HasDerivAt pairSeventyFiveNum (5550 * w ^ 73 - 5550 * w ^ 74) w := by
  unfold pairSeventyFiveNum
  convert (((hasDerivAt_pow 74 w).const_mul 75).sub
    ((hasDerivAt_pow 75 w).const_mul 74) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyFiveDen (w : ℝ) :
    HasDerivAt pairSeventyFiveDen (w ^ 73 * (74 + 75 * w + 149 * w ^ 75)) w := by
  unfold pairSeventyFiveDen
  convert ((hasDerivAt_pow 74 w).add_const 1).mul
    ((hasDerivAt_pow 75 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyFiveU
      (w ^ 73 * pairSeventyFiveCritical w / (pairSeventyFiveDen w) ^ 2) w := by
  have hD := (pairSeventyFiveDen_pos hw).ne'
  unfold pairSeventyFiveU
  convert (hasDerivAt_pairSeventyFiveNum w).div (hasDerivAt_pairSeventyFiveDen w) hD using 1
  unfold pairSeventyFiveCritical pairSeventyFiveNum pairSeventyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyFiveU : ContinuousOn pairSeventyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyFiveCritical w = w ^ 75 * pairSeventyFiveShift (pairSeventyFiveY w) := by
  unfold pairSeventyFiveCritical pairSeventyFiveShift pairSeventyFiveY
  field_simp [hw]
  ring

lemma pairSeventyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyFiveY
  field_simp [hw]
  ring

lemma pairSeventyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyFiveY w := by
  rw [pairSeventyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyFiveShift : StrictMonoOn pairSeventyFiveShift (Ici 0) := by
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
  have h75 : a ^75 < b ^75 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventyFiveShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75]

lemma strictAntiOn_pairSeventyFiveY : StrictAntiOn pairSeventyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyFiveY a - pairSeventyFiveY b := by
    rw [show pairSeventyFiveY a - pairSeventyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyFiveCritical r = 0) : pairSeventyFiveShift (pairSeventyFiveY r) = 0 := by
  have hmul : r ^ 75 * pairSeventyFiveShift (pairSeventyFiveY r) = 0 := by
    rw [← pairSeventyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 75 hr.ne')

lemma pairSeventyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyFiveCritical r₀ = 0) : 0 < pairSeventyFiveCritical w := by
  have hy : pairSeventyFiveY r₀ < pairSeventyFiveY w :=
    strictAntiOn_pairSeventyFiveY hw hr₀ h
  have hs : pairSeventyFiveShift (pairSeventyFiveY r₀) <
      pairSeventyFiveShift (pairSeventyFiveY w) :=
    strictMonoOn_pairSeventyFiveShift (pairSeventyFiveY_nonneg hr₀.1)
      (pairSeventyFiveY_nonneg hw.1) hy
  rw [pairSeventyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 75) hs

lemma pairSeventyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyFiveCritical r₀ = 0) : pairSeventyFiveCritical w < 0 := by
  have hy : pairSeventyFiveY w < pairSeventyFiveY r₀ :=
    strictAntiOn_pairSeventyFiveY hr₀ hw h
  have hs : pairSeventyFiveShift (pairSeventyFiveY w) <
      pairSeventyFiveShift (pairSeventyFiveY r₀) :=
    strictMonoOn_pairSeventyFiveShift (pairSeventyFiveY_nonneg hw.1)
      (pairSeventyFiveY_nonneg hr₀.1) hy
  rw [pairSeventyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 75) hs

lemma deriv_pairSeventyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyFiveCritical r₀ = 0) : 0 < deriv pairSeventyFiveU w := by
  rw [(hasDerivAt_pairSeventyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 73)
      (pairSeventyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyFiveDen_pos hw.1.le))

lemma deriv_pairSeventyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyFiveCritical r₀ = 0) : deriv pairSeventyFiveU w < 0 := by
  rw [(hasDerivAt_pairSeventyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 73)
      (pairSeventyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyFiveCritical_root :
    ∃ r ∈ Ioo pairSeventyFiveLower pairSeventyFiveUpper, pairSeventyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyFiveCritical (Icc pairSeventyFiveLower pairSeventyFiveUpper) := by
    unfold pairSeventyFiveCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyFiveCritical pairSeventyFiveLower := by
    norm_num [pairSeventyFiveCritical, pairSeventyFiveLower]
  have hupneg : pairSeventyFiveCritical pairSeventyFiveUpper < 0 := by
    norm_num [pairSeventyFiveCritical, pairSeventyFiveUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyFiveCritical pairSeventyFiveLower)
      (-pairSeventyFiveCritical pairSeventyFiveUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyFiveLower, pairSeventyFiveUpper] : pairSeventyFiveLower ≤ pairSeventyFiveUpper)
    hcont.neg hzero
  have hroot : pairSeventyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyFiveLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyFiveUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyFiveLower pairSeventyFiveUpper,
      pairSeventyFiveCritical r₀ = 0 ∧
      IsMaxOn pairSeventyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyFiveU w < pairSeventyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyFiveLower] : (0 : ℝ) < pairSeventyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyFiveCapU : ℝ :=
  pairSeventyFiveNum pairSeventyFiveUpper / pairSeventyFiveDen pairSeventyFiveLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyFiveWitnessValue : ℝ :=
  2 * pairSeventyFiveU pairSeventyFiveLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyFiveCap : ℝ := 2 * pairSeventyFiveCapU - 1

lemma monotoneOn_pairSeventyFiveNum : MonotoneOn pairSeventyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyFiveNum w).deriv]
    have hw74 : w ^ 74 = w ^ 73 * w := by rw [pow_succ]
    rw [hw74]
    have hfac : (5550 : ℝ) * w ^ 73 - 5550 * (w ^ 73 * w) =
        5550 * (w ^ 73 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 73) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyFiveDen a ≤ pairSeventyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyFiveDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyFiveLower pairSeventyFiveUpper,
      pairSeventyFiveCritical r₀ = 0 ∧
      IsMaxOn pairSeventyFiveU (Icc 0 1) r₀ ∧
      pairSeventyFiveWitnessValue < 2 * pairSeventyFiveU r₀ - 1 ∧
      2 * pairSeventyFiveU r₀ - 1 ≤ pairSeventyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyFiveLower] : (0 : ℝ) ≤ pairSeventyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyFiveUpper] : pairSeventyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyFiveLower
      (by constructor <;> norm_num [pairSeventyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyFiveWitnessValue]
    linarith
  · have hN : pairSeventyFiveNum r₀ ≤ pairSeventyFiveNum pairSeventyFiveUpper :=
      monotoneOn_pairSeventyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyFiveUpper]) hr₀.2.le
    have hD : pairSeventyFiveDen pairSeventyFiveLower ≤ pairSeventyFiveDen r₀ :=
      pairSeventyFiveDen_mono (by norm_num [pairSeventyFiveLower]) hr₀.1.le
    have hDr : 0 < pairSeventyFiveDen r₀ := pairSeventyFiveDen_pos hr₀0
    have hDl : 0 < pairSeventyFiveDen pairSeventyFiveLower :=
      pairSeventyFiveDen_pos (by norm_num [pairSeventyFiveLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyFiveUpper := by norm_num [pairSeventyFiveUpper]
    have hU1 : pairSeventyFiveUpper ≤ 1 := by norm_num [pairSeventyFiveUpper]
    have hNu : 0 ≤ pairSeventyFiveNum pairSeventyFiveUpper := by
      have hw74 : 0 ≤ pairSeventyFiveUpper ^ 74 := pow_nonneg hU0 74
      have hlin : 0 ≤ 75 - 74 * pairSeventyFiveUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyFiveUpper ^ 74 * (75 - 74 * pairSeventyFiveUpper) :=
        mul_nonneg hw74 hlin
      have hid : pairSeventyFiveNum pairSeventyFiveUpper =
          1 + pairSeventyFiveUpper ^ 74 * (75 - 74 * pairSeventyFiveUpper) := by
        unfold pairSeventyFiveNum
        ring
      linarith

    have hvalue : pairSeventyFiveU r₀ ≤ pairSeventyFiveCapU := by
      unfold pairSeventyFiveU pairSeventyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyFiveCap]
    linarith

lemma pairSeventyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyFiveU w ≤ pairSeventyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyFive_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyFiveU w ≤ pairSeventyFiveU r₀ at h
  dsimp [pairSeventyFiveCap] at hup
  dsimp [pairSeventyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyFiveCap : (1 : ℝ) ≤ pairSeventyFiveCap := by
  norm_num [pairSeventyFiveCap, pairSeventyFiveCapU, pairSeventyFiveNum, pairSeventyFiveDen,
    pairSeventyFiveLower, pairSeventyFiveUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyFiveU w) : pairValue 74 w = 2 * pairSeventyFiveU w - 1 := by
  have hlower := pairU_lower (s := 74) (w := w) (by norm_num) hw hw1
  rw [pairSeventyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyFiveU w ≤ 1) : pairValue 74 w = 1 := by
  have hlower := pairU_lower (s := 74) (w := w) (by norm_num) hw hw1
  rw [pairSeventyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-five two-action scalar value is at most the cap. -/
lemma pairValue_seventyFive_le_pairSeventyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 74 w ≤ pairSeventyFiveCap := by
  have huCap : pairSeventyFiveU w ≤ pairSeventyFiveCapU :=
    pairSeventyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyFiveU w
  · rw [pairValue_seventyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyFiveCap]
    linarith
  · rw [pairValue_seventyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyFiveCap

lemma one_le_pairSeventyFiveU_lower : 1 ≤ pairSeventyFiveU pairSeventyFiveLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyFiveLower := by norm_num [pairSeventyFiveLower]
  have hLle : pairSeventyFiveLower ≤ 97 / 100 := by norm_num [pairSeventyFiveLower]
  have hL75 : pairSeventyFiveLower ^ 75 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 74 - 75 * pairSeventyFiveLower - pairSeventyFiveLower ^ 75 := by
    nlinarith [hLle, hL75]
  have hnon : 0 ≤ pairSeventyFiveLower ^ 74 *
      (74 - 75 * pairSeventyFiveLower - pairSeventyFiveLower ^ 75) :=
    mul_nonneg (pow_nonneg hL0 74) hpos
  have hden : 0 < pairSeventyFiveDen pairSeventyFiveLower := pairSeventyFiveDen_pos hL0
  rw [pairSeventyFiveU, le_div_iff₀ hden]
  unfold pairSeventyFiveNum pairSeventyFiveDen
  have hid : (1 + 75 * pairSeventyFiveLower ^ 74 - 74 * pairSeventyFiveLower ^ 75) -
      (1 + pairSeventyFiveLower ^ 74) * (1 + pairSeventyFiveLower ^ 75) =
      pairSeventyFiveLower ^ 74 *
        (74 - 75 * pairSeventyFiveLower - pairSeventyFiveLower ^ 75) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyFive_lower_eq_witness :
    pairValue 74 pairSeventyFiveLower = pairSeventyFiveWitnessValue := by
  rw [pairValue_seventyFive_eq_two_mul_sub_one
    (by norm_num [pairSeventyFiveLower]) (by norm_num [pairSeventyFiveLower])
    one_le_pairSeventyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyFiveWitnessValue_le_sharpMenuConstant :
    pairSeventyFiveWitnessValue ≤ sharpMenuConstant 2 75 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 75) (w := pairSeventyFiveLower)
    (by norm_num) (by norm_num [pairSeventyFiveLower]) (by norm_num [pairSeventyFiveLower])
  have hsub : (75 : ℝ) - 1 = 74 := by norm_num
  rw [hsub, pairValue_seventyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyFive_le_pairSeventyFiveCap :
    sharpMenuConstant 2 75 ≤ pairSeventyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 75)]
  apply csSup_le (fixedPairValueSet_nonempty 75)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (75 : ℝ) - 1 = 74 := by norm_num
  rw [hsub]
  exact pairValue_seventyFive_le_pairSeventyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-five menus. -/
lemma universalMenuBound_two_seventyFive_pairSeventyFiveCap :
    UniversalMenuBound 2 75 pairSeventyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyFive_le_pairSeventyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyFive_pairSeventyFiveCap :
    MenuMeanBound (Fin 2) 2 75 pairSeventyFiveCap :=
  universalMenuBound_two_seventyFive_pairSeventyFiveCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-five sharp constant. -/
theorem sharpMenuConstant_two_seventyFive_bracket :
    pairSeventyFiveWitnessValue ≤ sharpMenuConstant 2 75 ∧
      sharpMenuConstant 2 75 ≤ pairSeventyFiveCap :=
  ⟨pairSeventyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyFive_le_pairSeventyFiveCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyFiveCompactWitness : ℝ :=
  11996707286679151955711524406517513925990306843129610974791488841419885860249254831242085736524315029 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyFiveCompactCap : ℝ :=
  11996707286679151955711524406517513925990306843129610974791488841419885860249254831242085736524315030 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyFiveCompactWitness_le_witness :
    pairSeventyFiveCompactWitness ≤ pairSeventyFiveWitnessValue := by
  norm_num [pairSeventyFiveCompactWitness, pairSeventyFiveWitnessValue, pairSeventyFiveU,
    pairSeventyFiveNum, pairSeventyFiveDen, pairSeventyFiveLower]

lemma pairSeventyFiveCap_le_compactCap :
    pairSeventyFiveCap ≤ pairSeventyFiveCompactCap := by
  norm_num [pairSeventyFiveCompactCap, pairSeventyFiveCap, pairSeventyFiveCapU,
    pairSeventyFiveNum, pairSeventyFiveDen, pairSeventyFiveLower, pairSeventyFiveUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyFive_compact_bracket :
    pairSeventyFiveCompactWitness ≤ sharpMenuConstant 2 75 ∧
      sharpMenuConstant 2 75 ≤ pairSeventyFiveCompactCap := by
  constructor
  · exact pairSeventyFiveCompactWitness_le_witness.trans
      pairSeventyFiveWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyFive_le_pairSeventyFiveCap.trans
      pairSeventyFiveCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyFive_compactCap :
    UniversalMenuBound 2 75 pairSeventyFiveCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyFive_le_pairSeventyFiveCap.trans
      pairSeventyFiveCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyFive_compactCap :
    MenuMeanBound (Fin 2) 2 75 pairSeventyFiveCompactCap :=
  universalMenuBound_two_seventyFive_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyFive_compact_bracket_width :
    pairSeventyFiveCompactCap - pairSeventyFiveCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyFiveCompactCap, pairSeventyFiveCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyFive_compact_bracket_width_certificate :
    0 < pairSeventyFiveCompactCap - pairSeventyFiveCompactWitness ∧
      pairSeventyFiveCompactCap - pairSeventyFiveCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyFive_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyFiveM6
