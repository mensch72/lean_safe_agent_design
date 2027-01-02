import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-three bracket

At exponent seventy-three the fixed-pair scalar value is `pairValue 72 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 73*w^72 - 72*w^73) / ((1 + w^72) * (1 + w^73))`.
The derivative numerator is `w^71 * Q w`, where
`Q w = 5184*w^146 - 5329*w^145 - 290*w^73 - 5329*w + 5184`.
With `y = w + 1/w - 2`, the identity `Q w = w^73 * pairSeventyThreeShift y`
reduces the sign classification to a strictly increasing degree-seventy-three
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyThreeM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-three two-action first coefficient. -/
noncomputable def pairSeventyThreeNum (w : ℝ) : ℝ := 1 + 73 * w ^72 - 72 * w ^73

/-- Denominator of the fixed exponent-seventy-three two-action first coefficient. -/
noncomputable def pairSeventyThreeDen (w : ℝ) : ℝ := (1 + w ^72) * (1 + w ^73)

/-- The first coefficient at `pairU 72 w`, as a rational function. -/
noncomputable def pairSeventyThreeU (w : ℝ) : ℝ := pairSeventyThreeNum w / pairSeventyThreeDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyThreeCritical (w : ℝ) : ℝ :=
  5184 * w ^146 - 5329 * w ^145 - 290 * w ^73 - 5329 * w + 5184

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-three polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-580`. -/
noncomputable def pairSeventyThreeShift (y : ℝ) : ℝ :=
    5184 * y ^73 +
    751535 * y ^72 +
    53348400 * y ^71 +
    2471555160 * y ^70 +
    84041512800 * y ^69 +
    2236461183756 * y ^68 +
    48499484663520 * y ^67 +
    881223069495600 * y ^66 +
    13689486192222720 * y ^65 +
    184628766556183950 * y ^64 +
    2187914923063071488 * y ^63 +
    23001261241441392000 * y ^62 +
    216205618423803840000 * y ^61 +
    1828923980294865432000 * y ^60 +
    13999112779692617280000 * y ^59 +
    97404861265047459129600 * y ^58 +
    618500336252558937408000 * y ^57 +
    3596160002283847596695625 * y ^56 +
    19201486534742788828398000 * y ^55 +
    94386960056259475979935000 * y ^54 +
    428062316538316937585318496 * y ^53 +
    1794436168739253539536470060 * y ^52 +
    6964190049539470717039356000 * y ^51 +
    25057086305256063713613918960 * y ^50 +
    83678581353359767503719952000 * y ^49 +
    259625582876505441978104219406 * y ^48 +
    749000292455896539758862603840 * y ^47 +
    2010488994304055376618759789600 * y ^46 +
    5023740400581985286760950387840 * y ^45 +
    11690134216385074534638648133200 * y ^44 +
    25338631867523110797183192345984 * y ^43 +
    51164479458157163992129346066880 * y ^42 +
    96243997081338157606606356782400 * y ^41 +
    168634013230219654153815594211305 * y ^40 +
    275156228291886131436280305910800 * y ^39 +
    417947828868622829118476296241352 * y ^38 +
    590702361654140869321922858560800 * y ^37 +
    776360357009428971768267954538500 * y ^36 +
    948195073649742328192671749296800 * y ^35 +
    1075249813519397462154799155642000 * y ^34 +
    1131044883207936470436309368682240 * y ^33 +
    1102380826526028019489657473477450 * y ^32 +
    994317814091750922684063114192000 * y ^31 +
    828809767547918055161443032667200 * y ^30 +
    637447035595065315711243624864000 * y ^29 +
    451585692787989842944579590814368 * y ^28 +
    294108413266824660640234337191680 * y ^27 +
    175719437600131137219085196784000 * y ^26 +
    96084113095989232145363699354880 * y ^25 +
    47958650199821014308666777021750 * y ^24 +
    21787494066064225008400452880032 * y ^23 +
    8979997412028405403678534595280 * y ^22 +
    3345967762329698496151834939200 * y ^21 +
    1122573556684814144761030922280 * y ^20 +
    337616107273628314213843886400 * y ^19 +
    90569025769408125323673362208 * y ^18 +
    21549801240572984214489365760 * y ^17 +
    4519078385153051788400319300 * y ^16 +
    829184312498422291416351360 * y ^15 +
    132018618367548230698785600 * y ^14 +
    18064448051740536182494464 * y ^13 +
    2100585538152888916615200 * y ^12 +
    204841044599582143584000 * y ^11 +
    16487206028746855459200 * y ^10 +
    1074269254273629128000 * y ^9 +
    55314537083031576735 * y ^8 +
    2182391731041850800 * y ^7 +
    63336410104863000 * y ^6 +
    1277372976904800 * y ^5 +
    16442157883500 * y ^4 +
    116922011616 * y ^3 +
    333808560 * y ^2 +
    (-580)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyThreeLower : ℝ :=
  967446543423627004754459154792531958989909095692727466445647620000450987035604125456242730183873868910692 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyThreeUpper : ℝ :=
  967446543423627004754459154792531958989909095692727466445647620000450987035604125456242730183873868910693 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyThreeDen w := by
  unfold pairSeventyThreeDen
  positivity

lemma pairSeventyThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 72 w = pairSeventyThreeU w := by
  unfold pairU pairSeventyThreeU pairSeventyThreeNum pairSeventyThreeDen
  norm_num [Real.rpow_natCast]
  have h72 : (1 + w ^ 72 : ℝ) ≠ 0 := by positivity
  have h73 : (1 + w ^ 73 : ℝ) ≠ 0 := by positivity
  field_simp [h72, h73]
  ring

lemma hasDerivAt_pairSeventyThreeNum (w : ℝ) :
    HasDerivAt pairSeventyThreeNum (5256 * w ^ 71 - 5256 * w ^ 72) w := by
  unfold pairSeventyThreeNum
  convert (((hasDerivAt_pow 72 w).const_mul 73).sub
    ((hasDerivAt_pow 73 w).const_mul 72) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyThreeDen (w : ℝ) :
    HasDerivAt pairSeventyThreeDen (w ^ 71 * (72 + 73 * w + 145 * w ^ 73)) w := by
  unfold pairSeventyThreeDen
  convert ((hasDerivAt_pow 72 w).add_const 1).mul
    ((hasDerivAt_pow 73 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyThreeU
      (w ^ 71 * pairSeventyThreeCritical w / (pairSeventyThreeDen w) ^ 2) w := by
  have hD := (pairSeventyThreeDen_pos hw).ne'
  unfold pairSeventyThreeU
  convert (hasDerivAt_pairSeventyThreeNum w).div (hasDerivAt_pairSeventyThreeDen w) hD using 1
  unfold pairSeventyThreeCritical pairSeventyThreeNum pairSeventyThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyThreeU : ContinuousOn pairSeventyThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyThreeU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyThreeCritical w = w ^ 73 * pairSeventyThreeShift (pairSeventyThreeY w) := by
  unfold pairSeventyThreeCritical pairSeventyThreeShift pairSeventyThreeY
  field_simp [hw]
  ring

lemma pairSeventyThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyThreeY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyThreeY
  field_simp [hw]
  ring

lemma pairSeventyThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyThreeY w := by
  rw [pairSeventyThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyThreeShift : StrictMonoOn pairSeventyThreeShift (Ici 0) := by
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
  unfold pairSeventyThreeShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73]
lemma strictAntiOn_pairSeventyThreeY : StrictAntiOn pairSeventyThreeY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyThreeY a - pairSeventyThreeY b := by
    rw [show pairSeventyThreeY a - pairSeventyThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyThreeCritical r = 0) : pairSeventyThreeShift (pairSeventyThreeY r) = 0 := by
  have hmul : r ^ 73 * pairSeventyThreeShift (pairSeventyThreeY r) = 0 := by
    rw [← pairSeventyThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 73 hr.ne')

lemma pairSeventyThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyThreeCritical r₀ = 0) : 0 < pairSeventyThreeCritical w := by
  have hy : pairSeventyThreeY r₀ < pairSeventyThreeY w :=
    strictAntiOn_pairSeventyThreeY hw hr₀ h
  have hs : pairSeventyThreeShift (pairSeventyThreeY r₀) <
      pairSeventyThreeShift (pairSeventyThreeY w) :=
    strictMonoOn_pairSeventyThreeShift (pairSeventyThreeY_nonneg hr₀.1)
      (pairSeventyThreeY_nonneg hw.1) hy
  rw [pairSeventyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 73) hs

lemma pairSeventyThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyThreeCritical r₀ = 0) : pairSeventyThreeCritical w < 0 := by
  have hy : pairSeventyThreeY w < pairSeventyThreeY r₀ :=
    strictAntiOn_pairSeventyThreeY hr₀ hw h
  have hs : pairSeventyThreeShift (pairSeventyThreeY w) <
      pairSeventyThreeShift (pairSeventyThreeY r₀) :=
    strictMonoOn_pairSeventyThreeShift (pairSeventyThreeY_nonneg hw.1)
      (pairSeventyThreeY_nonneg hr₀.1) hy
  rw [pairSeventyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 73) hs

lemma deriv_pairSeventyThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyThreeCritical r₀ = 0) : 0 < deriv pairSeventyThreeU w := by
  rw [(hasDerivAt_pairSeventyThreeU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 71)
      (pairSeventyThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyThreeDen_pos hw.1.le))

lemma deriv_pairSeventyThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyThreeCritical r₀ = 0) : deriv pairSeventyThreeU w < 0 := by
  rw [(hasDerivAt_pairSeventyThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 71)
      (pairSeventyThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyThreeCritical_root :
    ∃ r ∈ Ioo pairSeventyThreeLower pairSeventyThreeUpper, pairSeventyThreeCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyThreeCritical (Icc pairSeventyThreeLower pairSeventyThreeUpper) := by
    unfold pairSeventyThreeCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyThreeCritical pairSeventyThreeLower := by
    norm_num [pairSeventyThreeCritical, pairSeventyThreeLower]
  have hupneg : pairSeventyThreeCritical pairSeventyThreeUpper < 0 := by
    norm_num [pairSeventyThreeCritical, pairSeventyThreeUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyThreeCritical pairSeventyThreeLower)
      (-pairSeventyThreeCritical pairSeventyThreeUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyThreeLower, pairSeventyThreeUpper] : pairSeventyThreeLower ≤ pairSeventyThreeUpper)
    hcont.neg hzero
  have hroot : pairSeventyThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyThreeLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyThreeUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyThreeLower pairSeventyThreeUpper,
      pairSeventyThreeCritical r₀ = 0 ∧
      IsMaxOn pairSeventyThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyThreeU w < pairSeventyThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyThreeLower] : (0 : ℝ) < pairSeventyThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyThreeCapU : ℝ :=
  pairSeventyThreeNum pairSeventyThreeUpper / pairSeventyThreeDen pairSeventyThreeLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyThreeWitnessValue : ℝ :=
  2 * pairSeventyThreeU pairSeventyThreeLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyThreeCap : ℝ := 2 * pairSeventyThreeCapU - 1

lemma monotoneOn_pairSeventyThreeNum : MonotoneOn pairSeventyThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyThreeNum w).deriv]
    have hw71 : w ^ 72 = w ^ 71 * w := by rw [pow_succ]
    rw [hw71]
    have hfac : (5256 : ℝ) * w ^ 71 - 5256 * (w ^ 71 * w) =
        5256 * (w ^ 71 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 71) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyThreeDen a ≤ pairSeventyThreeDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyThreeDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyThreeLower pairSeventyThreeUpper,
      pairSeventyThreeCritical r₀ = 0 ∧
      IsMaxOn pairSeventyThreeU (Icc 0 1) r₀ ∧
      pairSeventyThreeWitnessValue < 2 * pairSeventyThreeU r₀ - 1 ∧
      2 * pairSeventyThreeU r₀ - 1 ≤ pairSeventyThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyThreeLower] : (0 : ℝ) ≤ pairSeventyThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyThreeUpper] : pairSeventyThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyThreeLower
      (by constructor <;> norm_num [pairSeventyThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyThreeWitnessValue]
    linarith
  · have hN : pairSeventyThreeNum r₀ ≤ pairSeventyThreeNum pairSeventyThreeUpper :=
      monotoneOn_pairSeventyThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyThreeUpper]) hr₀.2.le
    have hD : pairSeventyThreeDen pairSeventyThreeLower ≤ pairSeventyThreeDen r₀ :=
      pairSeventyThreeDen_mono (by norm_num [pairSeventyThreeLower]) hr₀.1.le
    have hDr : 0 < pairSeventyThreeDen r₀ := pairSeventyThreeDen_pos hr₀0
    have hDl : 0 < pairSeventyThreeDen pairSeventyThreeLower :=
      pairSeventyThreeDen_pos (by norm_num [pairSeventyThreeLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyThreeUpper := by norm_num [pairSeventyThreeUpper]
    have hU1 : pairSeventyThreeUpper ≤ 1 := by norm_num [pairSeventyThreeUpper]
    have hNu : 0 ≤ pairSeventyThreeNum pairSeventyThreeUpper := by
      have hw72 : 0 ≤ pairSeventyThreeUpper ^ 72 := pow_nonneg hU0 72
      have hlin : 0 ≤ 73 - 72 * pairSeventyThreeUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyThreeUpper ^ 72 * (73 - 72 * pairSeventyThreeUpper) :=
        mul_nonneg hw72 hlin
      have hid : pairSeventyThreeNum pairSeventyThreeUpper =
          1 + pairSeventyThreeUpper ^ 72 * (73 - 72 * pairSeventyThreeUpper) := by
        unfold pairSeventyThreeNum
        ring
      linarith

    have hvalue : pairSeventyThreeU r₀ ≤ pairSeventyThreeCapU := by
      unfold pairSeventyThreeU pairSeventyThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyThreeCap]
    linarith

lemma pairSeventyThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyThreeU w ≤ pairSeventyThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyThree_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyThreeU w ≤ pairSeventyThreeU r₀ at h
  dsimp [pairSeventyThreeCap] at hup
  dsimp [pairSeventyThreeCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyThreeCap : (1 : ℝ) ≤ pairSeventyThreeCap := by
  norm_num [pairSeventyThreeCap, pairSeventyThreeCapU, pairSeventyThreeNum, pairSeventyThreeDen,
    pairSeventyThreeLower, pairSeventyThreeUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyThree_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyThreeU w) : pairValue 72 w = 2 * pairSeventyThreeU w - 1 := by
  have hlower := pairU_lower (s := 72) (w := w) (by norm_num) hw hw1
  rw [pairSeventyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyThree_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyThreeU w ≤ 1) : pairValue 72 w = 1 := by
  have hlower := pairU_lower (s := 72) (w := w) (by norm_num) hw hw1
  rw [pairSeventyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-three two-action scalar value is at most the cap. -/
lemma pairValue_seventyThree_le_pairSeventyThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 72 w ≤ pairSeventyThreeCap := by
  have huCap : pairSeventyThreeU w ≤ pairSeventyThreeCapU :=
    pairSeventyThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyThreeU w
  · rw [pairValue_seventyThree_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyThreeCap]
    linarith
  · rw [pairValue_seventyThree_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyThreeCap

lemma one_le_pairSeventyThreeU_lower : 1 ≤ pairSeventyThreeU pairSeventyThreeLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyThreeLower := by norm_num [pairSeventyThreeLower]
  have hLle : pairSeventyThreeLower ≤ 97 / 100 := by norm_num [pairSeventyThreeLower]
  have hL73 : pairSeventyThreeLower ^ 73 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 72 - 73 * pairSeventyThreeLower - pairSeventyThreeLower ^ 73 := by
    nlinarith [hLle, hL73]
  have hnon : 0 ≤ pairSeventyThreeLower ^ 72 *
      (72 - 73 * pairSeventyThreeLower - pairSeventyThreeLower ^ 73) :=
    mul_nonneg (pow_nonneg hL0 72) hpos
  have hden : 0 < pairSeventyThreeDen pairSeventyThreeLower := pairSeventyThreeDen_pos hL0
  rw [pairSeventyThreeU, le_div_iff₀ hden]
  unfold pairSeventyThreeNum pairSeventyThreeDen
  have hid : (1 + 73 * pairSeventyThreeLower ^ 72 - 72 * pairSeventyThreeLower ^ 73) -
      (1 + pairSeventyThreeLower ^ 72) * (1 + pairSeventyThreeLower ^ 73) =
      pairSeventyThreeLower ^ 72 *
        (72 - 73 * pairSeventyThreeLower - pairSeventyThreeLower ^ 73) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyThree_lower_eq_witness :
    pairValue 72 pairSeventyThreeLower = pairSeventyThreeWitnessValue := by
  rw [pairValue_seventyThree_eq_two_mul_sub_one
    (by norm_num [pairSeventyThreeLower]) (by norm_num [pairSeventyThreeLower])
    one_le_pairSeventyThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyThreeWitnessValue_le_sharpMenuConstant :
    pairSeventyThreeWitnessValue ≤ sharpMenuConstant 2 73 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 73) (w := pairSeventyThreeLower)
    (by norm_num) (by norm_num [pairSeventyThreeLower]) (by norm_num [pairSeventyThreeLower])
  have hsub : (73 : ℝ) - 1 = 72 := by norm_num
  rw [hsub, pairValue_seventyThree_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyThree_le_pairSeventyThreeCap :
    sharpMenuConstant 2 73 ≤ pairSeventyThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 73)]
  apply csSup_le (fixedPairValueSet_nonempty 73)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (73 : ℝ) - 1 = 72 := by norm_num
  rw [hsub]
  exact pairValue_seventyThree_le_pairSeventyThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-three menus. -/
lemma universalMenuBound_two_seventyThree_pairSeventyThreeCap :
    UniversalMenuBound 2 73 pairSeventyThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyThree_le_pairSeventyThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyThree_pairSeventyThreeCap :
    MenuMeanBound (Fin 2) 2 73 pairSeventyThreeCap :=
  universalMenuBound_two_seventyThree_pairSeventyThreeCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-three sharp constant. -/
theorem sharpMenuConstant_two_seventyThree_bracket :
    pairSeventyThreeWitnessValue ≤ sharpMenuConstant 2 73 ∧
      sharpMenuConstant 2 73 ≤ pairSeventyThreeCap :=
  ⟨pairSeventyThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyThree_le_pairSeventyThreeCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyThreeCompactWitness : ℝ :=
  11996702861437826873459891467493224156641589868163755459038786404356043170889891206024039367160612395 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyThreeCompactCap : ℝ :=
  11996702861437826873459891467493224156641589868163755459038786404356043170889891206024039367160612396 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyThreeCompactWitness_le_witness :
    pairSeventyThreeCompactWitness ≤ pairSeventyThreeWitnessValue := by
  norm_num [pairSeventyThreeCompactWitness, pairSeventyThreeWitnessValue, pairSeventyThreeU,
    pairSeventyThreeNum, pairSeventyThreeDen, pairSeventyThreeLower]

lemma pairSeventyThreeCap_le_compactCap :
    pairSeventyThreeCap ≤ pairSeventyThreeCompactCap := by
  norm_num [pairSeventyThreeCompactCap, pairSeventyThreeCap, pairSeventyThreeCapU,
    pairSeventyThreeNum, pairSeventyThreeDen, pairSeventyThreeLower, pairSeventyThreeUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyThree_compact_bracket :
    pairSeventyThreeCompactWitness ≤ sharpMenuConstant 2 73 ∧
      sharpMenuConstant 2 73 ≤ pairSeventyThreeCompactCap := by
  constructor
  · exact pairSeventyThreeCompactWitness_le_witness.trans
      pairSeventyThreeWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyThree_le_pairSeventyThreeCap.trans
      pairSeventyThreeCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyThree_compactCap :
    UniversalMenuBound 2 73 pairSeventyThreeCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyThree_le_pairSeventyThreeCap.trans
      pairSeventyThreeCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyThree_compactCap :
    MenuMeanBound (Fin 2) 2 73 pairSeventyThreeCompactCap :=
  universalMenuBound_two_seventyThree_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyThree_compact_bracket_width :
    pairSeventyThreeCompactCap - pairSeventyThreeCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyThreeCompactCap, pairSeventyThreeCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyThree_compact_bracket_width_certificate :
    0 < pairSeventyThreeCompactCap - pairSeventyThreeCompactWitness ∧
      pairSeventyThreeCompactCap - pairSeventyThreeCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyThree_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyThreeM2
