import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-seventy-one bracket

At exponent seventy-one the fixed-pair scalar value is `pairValue 70 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 71*w^70 - 70*w^71) / ((1 + w^70) * (1 + w^71))`.
The derivative numerator is `w^69 * Q w`, where
`Q w = 4900*w^142 - 5041*w^141 - 282*w^71 - 5041*w + 4900`.
With `y = w + 1/w - 2`, the identity `Q w = w^71 * pairSeventyOneShift y`
reduces the sign classification to a strictly increasing degree-seventy-one
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyOneM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-one two-action first coefficient. -/
noncomputable def pairSeventyOneNum (w : ℝ) : ℝ := 1 + 71 * w ^70 - 70 * w ^71

/-- Denominator of the fixed exponent-seventy-one two-action first coefficient. -/
noncomputable def pairSeventyOneDen (w : ℝ) : ℝ := (1 + w ^70) * (1 + w ^71)

/-- The first coefficient at `pairU 70 w`, as a rational function. -/
noncomputable def pairSeventyOneU (w : ℝ) : ℝ := pairSeventyOneNum w / pairSeventyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyOneCritical (w : ℝ) : ℝ :=
  4900 * w ^142 - 5041 * w ^141 - 282 * w ^71 - 5041 * w + 4900

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-one polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-564`. -/
noncomputable def pairSeventyOneShift (y : ℝ) : ℝ :=
    4900 * y ^71 +
    690759 * y ^70 +
    47652360 * y ^69 +
    2144122610 * y ^68 +
    70763754600 * y ^67 +
    1826534229975 * y ^66 +
    38393229133952 * y ^65 +
    675686808907110 * y ^64 +
    10159413645226560 * y ^63 +
    132516789666170000 * y ^62 +
    1517566819663440000 * y ^61 +
    15404859698373314400 * y ^60 +
    139698254681609008000 * y ^59 +
    1139075181694035518625 * y ^58 +
    8396332600524068970000 * y ^57 +
    56206402218417499111250 * y ^56 +
    343026650804416207666884 * y ^55 +
    1914954896572864989511515 * y ^54 +
    9806543069057911460324040 * y ^53 +
    46181124662253121741419450 * y ^52 +
    200410066189456911397701000 * y ^51 +
    802909528510360872696322773 * y ^50 +
    2974248982305572774865472800 * y ^49 +
    10200510538046920408836478050 * y ^48 +
    32424972577752349290136686000 * y ^47 +
    95619639897766092108297383100 * y ^46 +
    261785325231217389949827502176 * y ^45 +
    665771158731970329171976243240 * y ^44 +
    1573516358690666240010490878240 * y ^43 +
    3457062132471114669786126415650 * y ^42 +
    7061491888255654135427780962400 * y ^41 +
    13410518590542288386605143144708 * y ^40 +
    23675827339924694034691037238540 * y ^39 +
    38848202072868637823978909542965 * y ^38 +
    59222107969575237964730192103000 * y ^37 +
    83835908608921759823237027709750 * y ^36 +
    110138712044591634401792753682360 * y ^35 +
    134179782566860252899151178682825 * y ^34 +
    151455837320478855938070397195200 * y ^33 +
    158230516318269883195104183344250 * y ^32 +
    152823085706307290572339524252000 * y ^31 +
    136270978813791634271488246674072 * y ^30 +
    112016548241221963385828025827520 * y ^29 +
    84741517468200851716606051608720 * y ^28 +
    58888721570112848462857202721600 * y ^27 +
    37513248115576694333310477695250 * y ^26 +
    21854857812908242022210940817824 * y ^25 +
    11614618584553525708763265005700 * y ^24 +
    5614546805249343423497529694200 * y ^23 +
    2460921489313835591468073080250 * y ^22 +
    974581571487551426281024441200 * y ^21 +
    347345967929517511601988645612 * y ^20 +
    110920652088669104828547527280 * y ^19 +
    31580253314076721741137114030 * y ^18 +
    7971576225324752839773172800 * y ^17 +
    1772748782666696489077464300 * y ^16 +
    344817018118698611208793056 * y ^15 +
    58179384098974837283259480 * y ^14 +
    8433788829789711479878080 * y ^13 +
    1038679725316874002362000 * y ^12 +
    107248636059654779144000 * y ^11 +
    9138111244591077288540 * y ^10 +
    630185975762371828800 * y ^9 +
    34337056371667695800 * y ^8 +
    1433365061897074500 * y ^7 +
    44006822075787375 * y ^6 +
    938812204283464 * y ^5 +
    12781327912290 * y ^4 +
    96126022440 * y ^3 +
    290235575 * y ^2 +
    (-564)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyOneLower : ℝ :=
  966538634768668569024527741599915286790194957683121238742935332314498703655820524221491000344739629250523 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyOneUpper : ℝ :=
  966538634768668569024527741599915286790194957683121238742935332314498703655820524221491000344739629250524 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyOneDen w := by
  unfold pairSeventyOneDen
  positivity

lemma pairSeventyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 70 w = pairSeventyOneU w := by
  unfold pairU pairSeventyOneU pairSeventyOneNum pairSeventyOneDen
  norm_num [Real.rpow_natCast]
  have h70 : (1 + w ^ 70 : ℝ) ≠ 0 := by positivity
  have h71 : (1 + w ^ 71 : ℝ) ≠ 0 := by positivity
  field_simp [h70, h71]
  ring

lemma hasDerivAt_pairSeventyOneNum (w : ℝ) :
    HasDerivAt pairSeventyOneNum (4970 * w ^ 69 - 4970 * w ^ 70) w := by
  unfold pairSeventyOneNum
  convert (((hasDerivAt_pow 70 w).const_mul 71).sub
    ((hasDerivAt_pow 71 w).const_mul 70) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyOneDen (w : ℝ) :
    HasDerivAt pairSeventyOneDen (w ^ 69 * (70 + 71 * w + 141 * w ^ 71)) w := by
  unfold pairSeventyOneDen
  convert ((hasDerivAt_pow 70 w).add_const 1).mul
    ((hasDerivAt_pow 71 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyOneU
      (w ^ 69 * pairSeventyOneCritical w / (pairSeventyOneDen w) ^ 2) w := by
  have hD := (pairSeventyOneDen_pos hw).ne'
  unfold pairSeventyOneU
  convert (hasDerivAt_pairSeventyOneNum w).div (hasDerivAt_pairSeventyOneDen w) hD using 1
  unfold pairSeventyOneCritical pairSeventyOneNum pairSeventyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyOneU : ContinuousOn pairSeventyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyOneU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyOneCritical w = w ^ 71 * pairSeventyOneShift (pairSeventyOneY w) := by
  unfold pairSeventyOneCritical pairSeventyOneShift pairSeventyOneY
  field_simp [hw]
  ring

lemma pairSeventyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyOneY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyOneY
  field_simp [hw]
  ring

lemma pairSeventyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyOneY w := by
  rw [pairSeventyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyOneShift : StrictMonoOn pairSeventyOneShift (Ici 0) := by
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
  unfold pairSeventyOneShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71]
lemma strictAntiOn_pairSeventyOneY : StrictAntiOn pairSeventyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyOneY a - pairSeventyOneY b := by
    rw [show pairSeventyOneY a - pairSeventyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyOneCritical r = 0) : pairSeventyOneShift (pairSeventyOneY r) = 0 := by
  have hmul : r ^ 71 * pairSeventyOneShift (pairSeventyOneY r) = 0 := by
    rw [← pairSeventyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 71 hr.ne')

lemma pairSeventyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyOneCritical r₀ = 0) : 0 < pairSeventyOneCritical w := by
  have hy : pairSeventyOneY r₀ < pairSeventyOneY w :=
    strictAntiOn_pairSeventyOneY hw hr₀ h
  have hs : pairSeventyOneShift (pairSeventyOneY r₀) <
      pairSeventyOneShift (pairSeventyOneY w) :=
    strictMonoOn_pairSeventyOneShift (pairSeventyOneY_nonneg hr₀.1)
      (pairSeventyOneY_nonneg hw.1) hy
  rw [pairSeventyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 71) hs

lemma pairSeventyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyOneCritical r₀ = 0) : pairSeventyOneCritical w < 0 := by
  have hy : pairSeventyOneY w < pairSeventyOneY r₀ :=
    strictAntiOn_pairSeventyOneY hr₀ hw h
  have hs : pairSeventyOneShift (pairSeventyOneY w) <
      pairSeventyOneShift (pairSeventyOneY r₀) :=
    strictMonoOn_pairSeventyOneShift (pairSeventyOneY_nonneg hw.1)
      (pairSeventyOneY_nonneg hr₀.1) hy
  rw [pairSeventyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 71) hs

lemma deriv_pairSeventyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyOneCritical r₀ = 0) : 0 < deriv pairSeventyOneU w := by
  rw [(hasDerivAt_pairSeventyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 69)
      (pairSeventyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyOneDen_pos hw.1.le))

lemma deriv_pairSeventyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyOneCritical r₀ = 0) : deriv pairSeventyOneU w < 0 := by
  rw [(hasDerivAt_pairSeventyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 69)
      (pairSeventyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyOneCritical_root :
    ∃ r ∈ Ioo pairSeventyOneLower pairSeventyOneUpper, pairSeventyOneCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyOneCritical (Icc pairSeventyOneLower pairSeventyOneUpper) := by
    unfold pairSeventyOneCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyOneCritical pairSeventyOneLower := by
    norm_num [pairSeventyOneCritical, pairSeventyOneLower]
  have hupneg : pairSeventyOneCritical pairSeventyOneUpper < 0 := by
    norm_num [pairSeventyOneCritical, pairSeventyOneUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyOneCritical pairSeventyOneLower)
      (-pairSeventyOneCritical pairSeventyOneUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyOneLower, pairSeventyOneUpper] : pairSeventyOneLower ≤ pairSeventyOneUpper)
    hcont.neg hzero
  have hroot : pairSeventyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyOneLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyOneUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyOneLower pairSeventyOneUpper,
      pairSeventyOneCritical r₀ = 0 ∧
      IsMaxOn pairSeventyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyOneU w < pairSeventyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyOneLower] : (0 : ℝ) < pairSeventyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyOneCapU : ℝ :=
  pairSeventyOneNum pairSeventyOneUpper / pairSeventyOneDen pairSeventyOneLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyOneWitnessValue : ℝ :=
  2 * pairSeventyOneU pairSeventyOneLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyOneCap : ℝ := 2 * pairSeventyOneCapU - 1

lemma monotoneOn_pairSeventyOneNum : MonotoneOn pairSeventyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyOneNum w).deriv]
    have hw69 : w ^ 70 = w ^ 69 * w := by rw [pow_succ]
    rw [hw69]
    have hfac : (4970 : ℝ) * w ^ 69 - 4970 * (w ^ 69 * w) =
        4970 * (w ^ 69 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 69) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyOneDen a ≤ pairSeventyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyOneDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyOneLower pairSeventyOneUpper,
      pairSeventyOneCritical r₀ = 0 ∧
      IsMaxOn pairSeventyOneU (Icc 0 1) r₀ ∧
      pairSeventyOneWitnessValue < 2 * pairSeventyOneU r₀ - 1 ∧
      2 * pairSeventyOneU r₀ - 1 ≤ pairSeventyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyOneLower] : (0 : ℝ) ≤ pairSeventyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyOneUpper] : pairSeventyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyOneLower
      (by constructor <;> norm_num [pairSeventyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyOneWitnessValue]
    linarith
  · have hN : pairSeventyOneNum r₀ ≤ pairSeventyOneNum pairSeventyOneUpper :=
      monotoneOn_pairSeventyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyOneUpper]) hr₀.2.le
    have hD : pairSeventyOneDen pairSeventyOneLower ≤ pairSeventyOneDen r₀ :=
      pairSeventyOneDen_mono (by norm_num [pairSeventyOneLower]) hr₀.1.le
    have hDr : 0 < pairSeventyOneDen r₀ := pairSeventyOneDen_pos hr₀0
    have hDl : 0 < pairSeventyOneDen pairSeventyOneLower :=
      pairSeventyOneDen_pos (by norm_num [pairSeventyOneLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyOneUpper := by norm_num [pairSeventyOneUpper]
    have hU1 : pairSeventyOneUpper ≤ 1 := by norm_num [pairSeventyOneUpper]
    have hNu : 0 ≤ pairSeventyOneNum pairSeventyOneUpper := by
      have hw69 : 0 ≤ pairSeventyOneUpper ^ 70 := pow_nonneg hU0 70
      have hlin : 0 ≤ 71 - 70 * pairSeventyOneUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyOneUpper ^ 70 * (71 - 70 * pairSeventyOneUpper) :=
        mul_nonneg hw69 hlin
      have hid : pairSeventyOneNum pairSeventyOneUpper =
          1 + pairSeventyOneUpper ^ 70 * (71 - 70 * pairSeventyOneUpper) := by
        unfold pairSeventyOneNum
        ring
      linarith

    have hvalue : pairSeventyOneU r₀ ≤ pairSeventyOneCapU := by
      unfold pairSeventyOneU pairSeventyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyOneCap]
    linarith

lemma pairSeventyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyOneU w ≤ pairSeventyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyOne_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyOneU w ≤ pairSeventyOneU r₀ at h
  dsimp [pairSeventyOneCap] at hup
  dsimp [pairSeventyOneCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyOneCap : (1 : ℝ) ≤ pairSeventyOneCap := by
  norm_num [pairSeventyOneCap, pairSeventyOneCapU, pairSeventyOneNum, pairSeventyOneDen,
    pairSeventyOneLower, pairSeventyOneUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyOneU w) : pairValue 70 w = 2 * pairSeventyOneU w - 1 := by
  have hlower := pairU_lower (s := 70) (w := w) (by norm_num) hw hw1
  rw [pairSeventyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyOneU w ≤ 1) : pairValue 70 w = 1 := by
  have hlower := pairU_lower (s := 70) (w := w) (by norm_num) hw hw1
  rw [pairSeventyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-one two-action scalar value is at most the cap. -/
lemma pairValue_seventyOne_le_pairSeventyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 70 w ≤ pairSeventyOneCap := by
  have huCap : pairSeventyOneU w ≤ pairSeventyOneCapU :=
    pairSeventyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyOneU w
  · rw [pairValue_seventyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyOneCap]
    linarith
  · rw [pairValue_seventyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyOneCap

lemma one_le_pairSeventyOneU_lower : 1 ≤ pairSeventyOneU pairSeventyOneLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyOneLower := by norm_num [pairSeventyOneLower]
  have hLle : pairSeventyOneLower ≤ 29 / 30 := by norm_num [pairSeventyOneLower]
  have hL71 : pairSeventyOneLower ^ 71 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 70 - 71 * pairSeventyOneLower - pairSeventyOneLower ^ 71 := by
    nlinarith [hLle, hL71]
  have hnon : 0 ≤ pairSeventyOneLower ^ 70 *
      (70 - 71 * pairSeventyOneLower - pairSeventyOneLower ^ 71) :=
    mul_nonneg (pow_nonneg hL0 70) hpos
  have hden : 0 < pairSeventyOneDen pairSeventyOneLower := pairSeventyOneDen_pos hL0
  rw [pairSeventyOneU, le_div_iff₀ hden]
  unfold pairSeventyOneNum pairSeventyOneDen
  have hid : (1 + 71 * pairSeventyOneLower ^ 70 - 70 * pairSeventyOneLower ^ 71) -
      (1 + pairSeventyOneLower ^ 70) * (1 + pairSeventyOneLower ^ 71) =
      pairSeventyOneLower ^ 70 *
        (70 - 71 * pairSeventyOneLower - pairSeventyOneLower ^ 71) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyOne_lower_eq_witness :
    pairValue 70 pairSeventyOneLower = pairSeventyOneWitnessValue := by
  rw [pairValue_seventyOne_eq_two_mul_sub_one
    (by norm_num [pairSeventyOneLower]) (by norm_num [pairSeventyOneLower])
    one_le_pairSeventyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyOneWitnessValue_le_sharpMenuConstant :
    pairSeventyOneWitnessValue ≤ sharpMenuConstant 2 71 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 71) (w := pairSeventyOneLower)
    (by norm_num) (by norm_num [pairSeventyOneLower]) (by norm_num [pairSeventyOneLower])
  have hsub : (71 : ℝ) - 1 = 70 := by norm_num
  rw [hsub, pairValue_seventyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyOne_le_pairSeventyOneCap :
    sharpMenuConstant 2 71 ≤ pairSeventyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 71)]
  apply csSup_le (fixedPairValueSet_nonempty 71)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (71 : ℝ) - 1 = 70 := by norm_num
  rw [hsub]
  exact pairValue_seventyOne_le_pairSeventyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-one menus. -/
lemma universalMenuBound_two_seventyOne_pairSeventyOneCap :
    UniversalMenuBound 2 71 pairSeventyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyOne_le_pairSeventyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyOne_pairSeventyOneCap :
    MenuMeanBound (Fin 2) 2 71 pairSeventyOneCap :=
  universalMenuBound_two_seventyOne_pairSeventyOneCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-one sharp constant. -/
theorem sharpMenuConstant_two_seventyOne_bracket :
    pairSeventyOneWitnessValue ≤ sharpMenuConstant 2 71 ∧
      sharpMenuConstant 2 71 ≤ pairSeventyOneCap :=
  ⟨pairSeventyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyOne_le_pairSeventyOneCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyOneCompactWitness : ℝ :=
  11996698054260072165296809435051389594734036393465128570283574189641580278981847123099411438076304360 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyOneCompactCap : ℝ :=
  11996698054260072165296809435051389594734036393465128570283574189641580278981847123099411438076304361 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyOneCompactWitness_le_witness :
    pairSeventyOneCompactWitness ≤ pairSeventyOneWitnessValue := by
  norm_num [pairSeventyOneCompactWitness, pairSeventyOneWitnessValue, pairSeventyOneU,
    pairSeventyOneNum, pairSeventyOneDen, pairSeventyOneLower]

lemma pairSeventyOneCap_le_compactCap :
    pairSeventyOneCap ≤ pairSeventyOneCompactCap := by
  norm_num [pairSeventyOneCompactCap, pairSeventyOneCap, pairSeventyOneCapU,
    pairSeventyOneNum, pairSeventyOneDen, pairSeventyOneLower, pairSeventyOneUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyOne_compact_bracket :
    pairSeventyOneCompactWitness ≤ sharpMenuConstant 2 71 ∧
      sharpMenuConstant 2 71 ≤ pairSeventyOneCompactCap := by
  constructor
  · exact pairSeventyOneCompactWitness_le_witness.trans
      pairSeventyOneWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyOne_le_pairSeventyOneCap.trans
      pairSeventyOneCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyOne_compactCap :
    UniversalMenuBound 2 71 pairSeventyOneCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyOne_le_pairSeventyOneCap.trans
      pairSeventyOneCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyOne_compactCap :
    MenuMeanBound (Fin 2) 2 71 pairSeventyOneCompactCap :=
  universalMenuBound_two_seventyOne_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyOne_compact_bracket_width :
    pairSeventyOneCompactCap - pairSeventyOneCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyOneCompactCap, pairSeventyOneCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyOne_compact_bracket_width_certificate :
    0 < pairSeventyOneCompactCap - pairSeventyOneCompactWitness ∧
      pairSeventyOneCompactCap - pairSeventyOneCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyOne_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyOneM8
