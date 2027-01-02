import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-nine bracket

At exponent seventy-nine the fixed-pair scalar value is `pairValue 78 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 79*w^78 - 78*w^79) / ((1 + w^78) * (1 + w^79))`.
The derivative numerator is `w^77 * Q w`, where
`Q w = 6084*w^158 - 6241*w^157 - 314*w^79 - 6241*w + 6084`.
With `y = w + 1/w - 2`, the identity `Q w = w^79 * pairSeventyNineShift y`
reduces the sign classification to a strictly increasing degree-seventy-nine
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyNineM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-nine two-action first coefficient. -/
noncomputable def pairSeventyNineNum (w : ℝ) : ℝ := 1 + 79 * w ^78 - 78 * w ^79

/-- Denominator of the fixed exponent-seventy-nine two-action first coefficient. -/
noncomputable def pairSeventyNineDen (w : ℝ) : ℝ := (1 + w ^78) * (1 + w ^79)

/-- The first coefficient at `pairU 78 w`, as a rational function. -/
noncomputable def pairSeventyNineU (w : ℝ) : ℝ := pairSeventyNineNum w / pairSeventyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyNineCritical (w : ℝ) : ℝ :=
  6084 * w ^158 - 6241 * w ^157 - 314 * w ^79 - 6241 * w + 6084

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-nine polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-628`. -/
noncomputable def pairSeventyNineShift (y : ℝ) : ℝ :=
    6084 * y ^79 +
    955031 * y ^78 +
    73524984 * y ^77 +
    3700435050 * y ^76 +
    136928028536 * y ^75 +
    3972349305795 * y ^74 +
    94082298644880 * y ^73 +
    1870532812488886 * y ^72 +
    31858644687990120 * y ^71 +
    472043019005391834 * y ^70 +
    6158385942910922864 * y ^69 +
    71431028776803455916 * y ^68 +
    742470950682615849552 * y ^67 +
    6961446382084164389055 * y ^66 +
    59203482469038344112768 * y ^65 +
    458840018070449684115174 * y ^64 +
    3253771295541344872428576 * y ^63 +
    21185014720732902454498200 * y ^62 +
    127025138389204005282072000 * y ^61 +
    703239006363999123013366800 * y ^60 +
    3602936252820231557865835200 * y ^59 +
    17116426764385073545168405800 * y ^58 +
    75531073601903392646834460800 * y ^57 +
    310063739673244256536853874000 * y ^56 +
    1185660003573477558967720651200 * y ^55 +
    4228122123854308554417606297520 * y ^54 +
    14074659156923632336122672727680 * y ^53 +
    43771634764653525218898272629920 * y ^52 +
    127266885870347361231851968496000 * y ^51 +
    346142615590407366676273760737305 * y ^50 +
    881070067644552898626414329114400 * y ^49 +
    2099581023651479738191813058917850 * y ^48 +
    4685192718309940317905475608921364 * y ^47 +
    9791682410301900960840000902044155 * y ^46 +
    19166493788820291477457407153856216 * y ^45 +
    35136871703658574587931949893563426 * y ^44 +
    60319534510297595275688675081550744 * y ^43 +
    96945343672679602531513582200190763 * y ^42 +
    145824303100489140106301484363648720 * y ^41 +
    205204453642679845039418317615117542 * y ^40 +
    270008226971433221480751167863503336 * y ^39 +
    332000399573092345092600405166678314 * y ^38 +
    381212478274291025756821683958381680 * y ^37 +
    408426511102725668887088466079668300 * y ^36 +
    407928945188728554522049604139610320 * y ^35 +
    379433908576280604022347609732799305 * y ^34 +
    328303175106844602438166047776022720 * y ^33 +
    263908602861818566720573638139103370 * y ^32 +
    196818490444445927237598570023835600 * y ^31 +
    135970385455819730458335449502861180 * y ^30 +
    86866803779444741753336833739758944 * y ^29 +
    51225520842983963178388777372221096 * y ^28 +
    27826208852978942961100076597255904 * y ^27 +
    13892522911065670487235615165050100 * y ^26 +
    6359088804340221468332056339626816 * y ^25 +
    2661427912392836302291379788606440 * y ^24 +
    1015404880910470230577192067432160 * y ^23 +
    351990830727098412465634283662488 * y ^22 +
    110458717177633510206329313610560 * y ^21 +
    31252060780160958032952978923472 * y ^20 +
    7935954663654546044179052705472 * y ^19 +
    1799533131931835909494229259318 * y ^18 +
    362314870066371835967279155776 * y ^17 +
    64354939876910650955434272540 * y ^16 +
    10010768425297212370845331284 * y ^15 +
    1352386417703194838918546307 * y ^14 +
    157135807543781648846910168 * y ^13 +
    15526824543090641089765170 * y ^12 +
    1287449250103051415242200 * y ^11 +
    88162285604882868652455 * y ^10 +
    4889862219281954400720 * y ^9 +
    214421979890721141630 * y ^8 +
    7207461508931803080 * y ^7 +
    178266742039789650 * y ^6 +
    3064957336275120 * y ^5 +
    33639775642044 * y ^4 +
    204009902096 * y ^3 +
    496777359 * y ^2 +
    (-628)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyNineLower : ℝ :=
  969896926718994647263961055214580459508563686890757697933598474404262151530224443631792393958848157350968 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyNineUpper : ℝ :=
  969896926718994647263961055214580459508563686890757697933598474404262151530224443631792393958848157350969 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyNineDen w := by
  unfold pairSeventyNineDen
  positivity

lemma pairSeventyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 78 w = pairSeventyNineU w := by
  unfold pairU pairSeventyNineU pairSeventyNineNum pairSeventyNineDen
  norm_num [Real.rpow_natCast]
  have h78 : (1 + w ^ 78 : ℝ) ≠ 0 := by positivity
  have h79 : (1 + w ^ 79 : ℝ) ≠ 0 := by positivity
  field_simp [h78, h79]
  ring

lemma hasDerivAt_pairSeventyNineNum (w : ℝ) :
    HasDerivAt pairSeventyNineNum (6162 * w ^ 77 - 6162 * w ^ 78) w := by
  unfold pairSeventyNineNum
  convert (((hasDerivAt_pow 78 w).const_mul 79).sub
    ((hasDerivAt_pow 79 w).const_mul 78) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyNineDen (w : ℝ) :
    HasDerivAt pairSeventyNineDen (w ^ 77 * (78 + 79 * w + 157 * w ^ 79)) w := by
  unfold pairSeventyNineDen
  convert ((hasDerivAt_pow 78 w).add_const 1).mul
    ((hasDerivAt_pow 79 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyNineU
      (w ^ 77 * pairSeventyNineCritical w / (pairSeventyNineDen w) ^ 2) w := by
  have hD := (pairSeventyNineDen_pos hw).ne'
  unfold pairSeventyNineU
  convert (hasDerivAt_pairSeventyNineNum w).div (hasDerivAt_pairSeventyNineDen w) hD using 1
  unfold pairSeventyNineCritical pairSeventyNineNum pairSeventyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyNineU : ContinuousOn pairSeventyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyNineU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyNineCritical w = w ^ 79 * pairSeventyNineShift (pairSeventyNineY w) := by
  unfold pairSeventyNineCritical pairSeventyNineShift pairSeventyNineY
  field_simp [hw]
  ring

lemma pairSeventyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyNineY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyNineY
  field_simp [hw]
  ring

lemma pairSeventyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyNineY w := by
  rw [pairSeventyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyNineShift : StrictMonoOn pairSeventyNineShift (Ici 0) := by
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
  have h76 : a ^76 < b ^76 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h77 : a ^77 < b ^77 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h78 : a ^78 < b ^78 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h79 : a ^79 < b ^79 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventyNineShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79]

lemma strictAntiOn_pairSeventyNineY : StrictAntiOn pairSeventyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyNineY a - pairSeventyNineY b := by
    rw [show pairSeventyNineY a - pairSeventyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyNineCritical r = 0) : pairSeventyNineShift (pairSeventyNineY r) = 0 := by
  have hmul : r ^ 79 * pairSeventyNineShift (pairSeventyNineY r) = 0 := by
    rw [← pairSeventyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 79 hr.ne')

lemma pairSeventyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyNineCritical r₀ = 0) : 0 < pairSeventyNineCritical w := by
  have hy : pairSeventyNineY r₀ < pairSeventyNineY w :=
    strictAntiOn_pairSeventyNineY hw hr₀ h
  have hs : pairSeventyNineShift (pairSeventyNineY r₀) <
      pairSeventyNineShift (pairSeventyNineY w) :=
    strictMonoOn_pairSeventyNineShift (pairSeventyNineY_nonneg hr₀.1)
      (pairSeventyNineY_nonneg hw.1) hy
  rw [pairSeventyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 79) hs

lemma pairSeventyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyNineCritical r₀ = 0) : pairSeventyNineCritical w < 0 := by
  have hy : pairSeventyNineY w < pairSeventyNineY r₀ :=
    strictAntiOn_pairSeventyNineY hr₀ hw h
  have hs : pairSeventyNineShift (pairSeventyNineY w) <
      pairSeventyNineShift (pairSeventyNineY r₀) :=
    strictMonoOn_pairSeventyNineShift (pairSeventyNineY_nonneg hw.1)
      (pairSeventyNineY_nonneg hr₀.1) hy
  rw [pairSeventyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 79) hs

lemma deriv_pairSeventyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyNineCritical r₀ = 0) : 0 < deriv pairSeventyNineU w := by
  rw [(hasDerivAt_pairSeventyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 77)
      (pairSeventyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyNineDen_pos hw.1.le))

lemma deriv_pairSeventyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyNineCritical r₀ = 0) : deriv pairSeventyNineU w < 0 := by
  rw [(hasDerivAt_pairSeventyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 77)
      (pairSeventyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyNineCritical_root :
    ∃ r ∈ Ioo pairSeventyNineLower pairSeventyNineUpper, pairSeventyNineCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyNineCritical (Icc pairSeventyNineLower pairSeventyNineUpper) := by
    unfold pairSeventyNineCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyNineCritical pairSeventyNineLower := by
    norm_num [pairSeventyNineCritical, pairSeventyNineLower]
  have hupneg : pairSeventyNineCritical pairSeventyNineUpper < 0 := by
    norm_num [pairSeventyNineCritical, pairSeventyNineUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyNineCritical pairSeventyNineLower)
      (-pairSeventyNineCritical pairSeventyNineUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyNineLower, pairSeventyNineUpper] : pairSeventyNineLower ≤ pairSeventyNineUpper)
    hcont.neg hzero
  have hroot : pairSeventyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyNineLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyNineUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyNineLower pairSeventyNineUpper,
      pairSeventyNineCritical r₀ = 0 ∧
      IsMaxOn pairSeventyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyNineU w < pairSeventyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyNineLower] : (0 : ℝ) < pairSeventyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyNineCapU : ℝ :=
  pairSeventyNineNum pairSeventyNineUpper / pairSeventyNineDen pairSeventyNineLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyNineWitnessValue : ℝ :=
  2 * pairSeventyNineU pairSeventyNineLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyNineCap : ℝ := 2 * pairSeventyNineCapU - 1

lemma monotoneOn_pairSeventyNineNum : MonotoneOn pairSeventyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyNineNum w).deriv]
    have hw78 : w ^ 78 = w ^ 77 * w := by rw [pow_succ]
    rw [hw78]
    have hfac : (6162 : ℝ) * w ^ 77 - 6162 * (w ^ 77 * w) =
        6162 * (w ^ 77 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 77) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyNineDen a ≤ pairSeventyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyNineDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyNineLower pairSeventyNineUpper,
      pairSeventyNineCritical r₀ = 0 ∧
      IsMaxOn pairSeventyNineU (Icc 0 1) r₀ ∧
      pairSeventyNineWitnessValue < 2 * pairSeventyNineU r₀ - 1 ∧
      2 * pairSeventyNineU r₀ - 1 ≤ pairSeventyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyNineLower] : (0 : ℝ) ≤ pairSeventyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyNineUpper] : pairSeventyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyNineLower
      (by constructor <;> norm_num [pairSeventyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyNineWitnessValue]
    linarith
  · have hN : pairSeventyNineNum r₀ ≤ pairSeventyNineNum pairSeventyNineUpper :=
      monotoneOn_pairSeventyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyNineUpper]) hr₀.2.le
    have hD : pairSeventyNineDen pairSeventyNineLower ≤ pairSeventyNineDen r₀ :=
      pairSeventyNineDen_mono (by norm_num [pairSeventyNineLower]) hr₀.1.le
    have hDr : 0 < pairSeventyNineDen r₀ := pairSeventyNineDen_pos hr₀0
    have hDl : 0 < pairSeventyNineDen pairSeventyNineLower :=
      pairSeventyNineDen_pos (by norm_num [pairSeventyNineLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyNineUpper := by norm_num [pairSeventyNineUpper]
    have hU1 : pairSeventyNineUpper ≤ 1 := by norm_num [pairSeventyNineUpper]
    have hNu : 0 ≤ pairSeventyNineNum pairSeventyNineUpper := by
      have hw78 : 0 ≤ pairSeventyNineUpper ^ 78 := pow_nonneg hU0 78
      have hlin : 0 ≤ 79 - 78 * pairSeventyNineUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyNineUpper ^ 78 * (79 - 78 * pairSeventyNineUpper) :=
        mul_nonneg hw78 hlin
      have hid : pairSeventyNineNum pairSeventyNineUpper =
          1 + pairSeventyNineUpper ^ 78 * (79 - 78 * pairSeventyNineUpper) := by
        unfold pairSeventyNineNum
        ring
      linarith

    have hvalue : pairSeventyNineU r₀ ≤ pairSeventyNineCapU := by
      unfold pairSeventyNineU pairSeventyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyNineCap]
    linarith

lemma pairSeventyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyNineU w ≤ pairSeventyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyNine_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyNineU w ≤ pairSeventyNineU r₀ at h
  dsimp [pairSeventyNineCap] at hup
  dsimp [pairSeventyNineCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyNineCap : (1 : ℝ) ≤ pairSeventyNineCap := by
  norm_num [pairSeventyNineCap, pairSeventyNineCapU, pairSeventyNineNum, pairSeventyNineDen,
    pairSeventyNineLower, pairSeventyNineUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyNineU w) : pairValue 78 w = 2 * pairSeventyNineU w - 1 := by
  have hlower := pairU_lower (s := 78) (w := w) (by norm_num) hw hw1
  rw [pairSeventyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyNineU w ≤ 1) : pairValue 78 w = 1 := by
  have hlower := pairU_lower (s := 78) (w := w) (by norm_num) hw hw1
  rw [pairSeventyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-nine two-action scalar value is at most the cap. -/
lemma pairValue_seventyNine_le_pairSeventyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 78 w ≤ pairSeventyNineCap := by
  have huCap : pairSeventyNineU w ≤ pairSeventyNineCapU :=
    pairSeventyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyNineU w
  · rw [pairValue_seventyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyNineCap]
    linarith
  · rw [pairValue_seventyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyNineCap

lemma one_le_pairSeventyNineU_lower : 1 ≤ pairSeventyNineU pairSeventyNineLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyNineLower := by norm_num [pairSeventyNineLower]
  have hLle : pairSeventyNineLower ≤ 97 / 100 := by norm_num [pairSeventyNineLower]
  have hL79 : pairSeventyNineLower ^ 79 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 78 - 79 * pairSeventyNineLower - pairSeventyNineLower ^ 79 := by
    nlinarith [hLle, hL79]
  have hnon : 0 ≤ pairSeventyNineLower ^ 78 *
      (78 - 79 * pairSeventyNineLower - pairSeventyNineLower ^ 79) :=
    mul_nonneg (pow_nonneg hL0 78) hpos
  have hden : 0 < pairSeventyNineDen pairSeventyNineLower := pairSeventyNineDen_pos hL0
  rw [pairSeventyNineU, le_div_iff₀ hden]
  unfold pairSeventyNineNum pairSeventyNineDen
  have hid : (1 + 79 * pairSeventyNineLower ^ 78 - 78 * pairSeventyNineLower ^ 79) -
      (1 + pairSeventyNineLower ^ 78) * (1 + pairSeventyNineLower ^ 79) =
      pairSeventyNineLower ^ 78 *
        (78 - 79 * pairSeventyNineLower - pairSeventyNineLower ^ 79) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyNine_lower_eq_witness :
    pairValue 78 pairSeventyNineLower = pairSeventyNineWitnessValue := by
  rw [pairValue_seventyNine_eq_two_mul_sub_one
    (by norm_num [pairSeventyNineLower]) (by norm_num [pairSeventyNineLower])
    one_le_pairSeventyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyNineWitnessValue_le_sharpMenuConstant :
    pairSeventyNineWitnessValue ≤ sharpMenuConstant 2 79 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 79) (w := pairSeventyNineLower)
    (by norm_num) (by norm_num [pairSeventyNineLower]) (by norm_num [pairSeventyNineLower])
  have hsub : (79 : ℝ) - 1 = 78 := by norm_num
  rw [hsub, pairValue_seventyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyNine_le_pairSeventyNineCap :
    sharpMenuConstant 2 79 ≤ pairSeventyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 79)]
  apply csSup_le (fixedPairValueSet_nonempty 79)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (79 : ℝ) - 1 = 78 := by norm_num
  rw [hsub]
  exact pairValue_seventyNine_le_pairSeventyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-nine menus. -/
lemma universalMenuBound_two_seventyNine_pairSeventyNineCap :
    UniversalMenuBound 2 79 pairSeventyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyNine_le_pairSeventyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyNine_pairSeventyNineCap :
    MenuMeanBound (Fin 2) 2 79 pairSeventyNineCap :=
  universalMenuBound_two_seventyNine_pairSeventyNineCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-nine sharp constant. -/
theorem sharpMenuConstant_two_seventyNine_bracket :
    pairSeventyNineWitnessValue ≤ sharpMenuConstant 2 79 ∧
      sharpMenuConstant 2 79 ≤ pairSeventyNineCap :=
  ⟨pairSeventyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyNine_le_pairSeventyNineCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyNineCompactWitness : ℝ :=
  11996715144054039189603254672022658482780909998973438360888575321827710753362216326194312684745534923 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyNineCompactCap : ℝ :=
  11996715144054039189603254672022658482780909998973438360888575321827710753362216326194312684745534924 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyNineCompactWitness_le_witness :
    pairSeventyNineCompactWitness ≤ pairSeventyNineWitnessValue := by
  norm_num [pairSeventyNineCompactWitness, pairSeventyNineWitnessValue, pairSeventyNineU,
    pairSeventyNineNum, pairSeventyNineDen, pairSeventyNineLower]

lemma pairSeventyNineCap_le_compactCap :
    pairSeventyNineCap ≤ pairSeventyNineCompactCap := by
  norm_num [pairSeventyNineCompactCap, pairSeventyNineCap, pairSeventyNineCapU,
    pairSeventyNineNum, pairSeventyNineDen, pairSeventyNineLower, pairSeventyNineUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyNine_compact_bracket :
    pairSeventyNineCompactWitness ≤ sharpMenuConstant 2 79 ∧
      sharpMenuConstant 2 79 ≤ pairSeventyNineCompactCap := by
  constructor
  · exact pairSeventyNineCompactWitness_le_witness.trans
      pairSeventyNineWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyNine_le_pairSeventyNineCap.trans
      pairSeventyNineCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyNine_compactCap :
    UniversalMenuBound 2 79 pairSeventyNineCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyNine_le_pairSeventyNineCap.trans
      pairSeventyNineCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyNine_compactCap :
    MenuMeanBound (Fin 2) 2 79 pairSeventyNineCompactCap :=
  universalMenuBound_two_seventyNine_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyNine_compact_bracket_width :
    pairSeventyNineCompactCap - pairSeventyNineCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyNineCompactCap, pairSeventyNineCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyNine_compact_bracket_width_certificate :
    0 < pairSeventyNineCompactCap - pairSeventyNineCompactWitness ∧
      pairSeventyNineCompactCap - pairSeventyNineCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyNine_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyNineM7
