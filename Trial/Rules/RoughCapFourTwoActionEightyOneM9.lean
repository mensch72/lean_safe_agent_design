import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-eighty-one bracket

At exponent eighty-one the fixed-pair scalar value is `pairValue 80 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 81*w^80 - 80*w^81) / ((1 + w^80) * (1 + w^81))`.
The derivative numerator is `w^79 * Q w`, where
`Q w = 6400*w^162 - 6561*w^161 - 322*w^81 - 6561*w + 6400`.
With `y = w + 1/w - 2`, the identity `Q w = w^81 * pairEightyOneShift y`
reduces the sign classification to a strictly increasing degree-eighty-one
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
This is a finite rational bracket, not a claim of optimality beyond these inequalities.
-/

namespace SafeAgents.Rough.Cap4.TwoActionEightyOneM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eighty-one two-action first coefficient. -/
noncomputable def pairEightyOneNum (w : ℝ) : ℝ := 1 + 81 * w ^80 - 80 * w ^81

/-- Denominator of the fixed exponent-eighty-one two-action first coefficient. -/
noncomputable def pairEightyOneDen (w : ℝ) : ℝ := (1 + w ^80) * (1 + w ^81)

/-- The first coefficient at `pairU 80 w`, as a rational function. -/
noncomputable def pairEightyOneU (w : ℝ) : ℝ := pairEightyOneNum w / pairEightyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairEightyOneCritical (w : ℝ) : ℝ :=
  6400 * w ^162 - 6561 * w ^161 - 322 * w ^81 - 6561 * w + 6400

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairEightyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eighty-one polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-644`. -/
noncomputable def pairEightyOneShift (y : ℝ) : ℝ :=
    6400 * y ^81 +
    1030239 * y ^80 +
    81375840 * y ^79 +
    4204070640 * y ^78 +
    159767899200 * y ^77 +
    4762716651000 * y ^76 +
    115974574486848 * y ^75 +
    2371989131575200 * y ^74 +
    41583396894883200 * y ^73 +
    634571519359081500 * y ^72 +
    8531823252168216000 * y ^71 +
    102050799962674713696 * y ^70 +
    1094590203406025639040 * y ^69 +
    10597710039094560115440 * y ^68 +
    93134046364193784470400 * y ^67 +
    746431944995662140196800 * y ^66 +
    5477899710499730388661248 * y ^65 +
    36939949851537416723629590 * y ^64 +
    229589799933207035360183040 * y ^63 +
    1318649419437508424533680000 * y ^62 +
    7015012537586633585974080000 * y ^61 +
    34635948354372898042929777600 * y ^60 +
    158998779888405012000067392000 * y ^59 +
    679675476625498212596728992000 * y ^58 +
    2709185811554574768100164480000 * y ^57 +
    10081330038574221475560123612000 * y ^56 +
    35057648962113208778786980907520 * y ^55 +
    114029053221311553255613715155200 * y ^54 +
    347168931911946821686649316019200 * y ^53 +
    989990258124238276635684185616000 * y ^52 +
    2645506073199331542015029934720000 * y ^51 +
    6627524440391444981370238615319040 * y ^50 +
    15570121490240936240048733339264000 * y ^49 +
    34310142536955620537412470302552125 * y ^48 +
    70924240916813447556765245638380000 * y ^47 +
    137537647314725634104090900037870000 * y ^46 +
    250194904029781987079781514395802944 * y ^45 +
    426877579827701760570505800721974360 * y ^44 +
    682963347706546638579411495724752960 * y ^43 +
    1024294646315624277150440458093965600 * y ^42 +
    1439504590629415936362199329536611200 * y ^41 +
    1894747917415968726236744867502564492 * y ^40 +
    2334485896135987981310558312450189760 * y ^39 +
    2690569699039123712127849352267006560 * y ^38 +
    2898553635328483303558635665832912000 * y ^37 +
    2916291697698788517474623485201302000 * y ^36 +
    2737644220327469806347444551530477440 * y ^35 +
    2395280900895831480324743577873892800 * y ^34 +
    1950996654059427589945388708464012800 * y ^33 +
    1477445363881213984983357122008410750 * y ^32 +
    1038720088434011296853164065551510400 * y ^31 +
    676914687220828823626032848375273664 * y ^30 +
    408194727796270368419270775624541440 * y ^29 +
    227340257765240875672862059335366240 * y ^28 +
    116696843979337264745476415724883200 * y ^27 +
    55084174605631226365871734695312000 * y ^26 +
    23850323437409634664863973944811008 * y ^25 +
    9446452750351670837305196607836400 * y ^24 +
    3412223569565611322958410489222400 * y ^23 +
    1120346223216842836709584156368000 * y ^22 +
    333128249933406670918518501312000 * y ^21 +
    89338443289518028353377773163328 * y ^20 +
    21510722570095404264742911889920 * y ^19 +
    4626473840751721850914993701120 * y ^18 +
    883771534164216120702379027200 * y ^17 +
    148977112579965517942919060775 * y ^16 +
    21998874423291452559184050144 * y ^15 +
    2821839923415895391330259120 * y ^14 +
    311386802233603403276262720 * y ^13 +
    29227258401205948506423000 * y ^12 +
    2302475615451075149928000 * y ^11 +
    149823061174422073136160 * y ^10 +
    7897456408139879011200 * y ^9 +
    329163130958818898700 * y ^8 +
    10517794092679608000 * y ^7 +
    247317638871794400 * y ^6 +
    4042839421805184 * y ^5 +
    42191042203440 * y ^4 +
    243301242240 * y ^3 +
    563371200 * y ^2 +
    (-644)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairEightyOneLower : ℝ :=
  9706337563181652377808455154421448788624318924014953972662099416594133108802594377707219390606781073553447620 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairEightyOneUpper : ℝ :=
  9706337563181652377808455154421448788624318924014953972662099416594133108802594377707219390606781073553447621 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairEightyOneDen w := by
  unfold pairEightyOneDen
  positivity

lemma pairEightyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 80 w = pairEightyOneU w := by
  unfold pairU pairEightyOneU pairEightyOneNum pairEightyOneDen
  norm_num [Real.rpow_natCast]
  have h80 : (1 + w ^ 80 : ℝ) ≠ 0 := by positivity
  have h81 : (1 + w ^ 81 : ℝ) ≠ 0 := by positivity
  field_simp [h80, h81]
  ring

lemma hasDerivAt_pairEightyOneNum (w : ℝ) :
    HasDerivAt pairEightyOneNum (6480 * w ^ 79 - 6480 * w ^ 80) w := by
  unfold pairEightyOneNum
  convert (((hasDerivAt_pow 80 w).const_mul 81).sub
    ((hasDerivAt_pow 81 w).const_mul 80) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairEightyOneDen (w : ℝ) :
    HasDerivAt pairEightyOneDen (w ^ 79 * (80 + 81 * w + 161 * w ^ 81)) w := by
  unfold pairEightyOneDen
  convert ((hasDerivAt_pow 80 w).add_const 1).mul
    ((hasDerivAt_pow 81 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairEightyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairEightyOneU
      (w ^ 79 * pairEightyOneCritical w / (pairEightyOneDen w) ^ 2) w := by
  have hD := (pairEightyOneDen_pos hw).ne'
  unfold pairEightyOneU
  convert (hasDerivAt_pairEightyOneNum w).div (hasDerivAt_pairEightyOneDen w) hD using 1
  unfold pairEightyOneCritical pairEightyOneNum pairEightyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairEightyOneU : ContinuousOn pairEightyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairEightyOneU hw.1).continuousAt.continuousWithinAt

lemma pairEightyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairEightyOneCritical w = w ^ 81 * pairEightyOneShift (pairEightyOneY w) := by
  unfold pairEightyOneCritical pairEightyOneShift pairEightyOneY
  field_simp [hw]
  ring

lemma pairEightyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairEightyOneY w = (1 - w) ^ 2 / w := by
  unfold pairEightyOneY
  field_simp [hw]
  ring

lemma pairEightyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairEightyOneY w := by
  rw [pairEightyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairEightyOneShift : StrictMonoOn pairEightyOneShift (Ici 0) := by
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
  have h80 : a ^80 < b ^80 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h81 : a ^81 < b ^81 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairEightyOneShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81]

lemma strictAntiOn_pairEightyOneY : StrictAntiOn pairEightyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairEightyOneY a - pairEightyOneY b := by
    rw [show pairEightyOneY a - pairEightyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairEightyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairEightyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairEightyOneCritical r = 0) : pairEightyOneShift (pairEightyOneY r) = 0 := by
  have hmul : r ^ 81 * pairEightyOneShift (pairEightyOneY r) = 0 := by
    rw [← pairEightyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 81 hr.ne')

lemma pairEightyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyOneCritical r₀ = 0) : 0 < pairEightyOneCritical w := by
  have hy : pairEightyOneY r₀ < pairEightyOneY w :=
    strictAntiOn_pairEightyOneY hw hr₀ h
  have hs : pairEightyOneShift (pairEightyOneY r₀) <
      pairEightyOneShift (pairEightyOneY w) :=
    strictMonoOn_pairEightyOneShift (pairEightyOneY_nonneg hr₀.1)
      (pairEightyOneY_nonneg hw.1) hy
  rw [pairEightyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 81) hs

lemma pairEightyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyOneCritical r₀ = 0) : pairEightyOneCritical w < 0 := by
  have hy : pairEightyOneY w < pairEightyOneY r₀ :=
    strictAntiOn_pairEightyOneY hr₀ hw h
  have hs : pairEightyOneShift (pairEightyOneY w) <
      pairEightyOneShift (pairEightyOneY r₀) :=
    strictMonoOn_pairEightyOneShift (pairEightyOneY_nonneg hw.1)
      (pairEightyOneY_nonneg hr₀.1) hy
  rw [pairEightyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 81) hs

lemma deriv_pairEightyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyOneCritical r₀ = 0) : 0 < deriv pairEightyOneU w := by
  rw [(hasDerivAt_pairEightyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 79)
      (pairEightyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyOneDen_pos hw.1.le))

lemma deriv_pairEightyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyOneCritical r₀ = 0) : deriv pairEightyOneU w < 0 := by
  rw [(hasDerivAt_pairEightyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 79)
      (pairEightyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairEightyOneCritical_root :
    ∃ r ∈ Ioo pairEightyOneLower pairEightyOneUpper, pairEightyOneCritical r = 0 := by
  have hcont : ContinuousOn pairEightyOneCritical (Icc pairEightyOneLower pairEightyOneUpper) := by
    unfold pairEightyOneCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairEightyOneCritical pairEightyOneLower := by
    norm_num [pairEightyOneCritical, pairEightyOneLower]
  have hupneg : pairEightyOneCritical pairEightyOneUpper < 0 := by
    norm_num [pairEightyOneCritical, pairEightyOneUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairEightyOneCritical pairEightyOneLower)
      (-pairEightyOneCritical pairEightyOneUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairEightyOneLower, pairEightyOneUpper] : pairEightyOneLower ≤ pairEightyOneUpper)
    hcont.neg hzero
  have hroot : pairEightyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairEightyOneLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairEightyOneUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairEightyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairEightyOneLower pairEightyOneUpper,
      pairEightyOneCritical r₀ = 0 ∧
      IsMaxOn pairEightyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairEightyOneU w < pairEightyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairEightyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairEightyOneLower] : (0 : ℝ) < pairEightyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairEightyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairEightyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairEightyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairEightyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairEightyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairEightyOneCapU : ℝ :=
  pairEightyOneNum pairEightyOneUpper / pairEightyOneDen pairEightyOneLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairEightyOneWitnessValue : ℝ :=
  2 * pairEightyOneU pairEightyOneLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairEightyOneCap : ℝ := 2 * pairEightyOneCapU - 1

lemma monotoneOn_pairEightyOneNum : MonotoneOn pairEightyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairEightyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairEightyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairEightyOneNum w).deriv]
    have hw80 : w ^ 80 = w ^ 79 * w := by rw [pow_succ]
    rw [hw80]
    have hfac : (6480 : ℝ) * w ^ 79 - 6480 * (w ^ 79 * w) =
        6480 * (w ^ 79 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 79) (sub_nonneg.mpr hw.2.le))

lemma pairEightyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairEightyOneDen a ≤ pairEightyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairEightyOneDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEightyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairEightyOneLower pairEightyOneUpper,
      pairEightyOneCritical r₀ = 0 ∧
      IsMaxOn pairEightyOneU (Icc 0 1) r₀ ∧
      pairEightyOneWitnessValue < 2 * pairEightyOneU r₀ - 1 ∧
      2 * pairEightyOneU r₀ - 1 ≤ pairEightyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEightyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairEightyOneLower] : (0 : ℝ) ≤ pairEightyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairEightyOneUpper] : pairEightyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairEightyOneLower
      (by constructor <;> norm_num [pairEightyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairEightyOneWitnessValue]
    linarith
  · have hN : pairEightyOneNum r₀ ≤ pairEightyOneNum pairEightyOneUpper :=
      monotoneOn_pairEightyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairEightyOneUpper]) hr₀.2.le
    have hD : pairEightyOneDen pairEightyOneLower ≤ pairEightyOneDen r₀ :=
      pairEightyOneDen_mono (by norm_num [pairEightyOneLower]) hr₀.1.le
    have hDr : 0 < pairEightyOneDen r₀ := pairEightyOneDen_pos hr₀0
    have hDl : 0 < pairEightyOneDen pairEightyOneLower :=
      pairEightyOneDen_pos (by norm_num [pairEightyOneLower])
    have hU0 : (0 : ℝ) ≤ pairEightyOneUpper := by norm_num [pairEightyOneUpper]
    have hU1 : pairEightyOneUpper ≤ 1 := by norm_num [pairEightyOneUpper]
    have hNu : 0 ≤ pairEightyOneNum pairEightyOneUpper := by
      have hw80 : 0 ≤ pairEightyOneUpper ^ 80 := pow_nonneg hU0 80
      have hlin : 0 ≤ 81 - 80 * pairEightyOneUpper := by nlinarith
      have hprod : 0 ≤ pairEightyOneUpper ^ 80 * (81 - 80 * pairEightyOneUpper) :=
        mul_nonneg hw80 hlin
      have hid : pairEightyOneNum pairEightyOneUpper =
          1 + pairEightyOneUpper ^ 80 * (81 - 80 * pairEightyOneUpper) := by
        unfold pairEightyOneNum
        ring
      linarith

    have hvalue : pairEightyOneU r₀ ≤ pairEightyOneCapU := by
      unfold pairEightyOneU pairEightyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairEightyOneCap]
    linarith

lemma pairEightyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairEightyOneU w ≤ pairEightyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEightyOne_maximizer_value_bounds
  have h := hmax hw
  change pairEightyOneU w ≤ pairEightyOneU r₀ at h
  dsimp [pairEightyOneCap] at hup
  dsimp [pairEightyOneCapU] at hup ⊢
  linarith

lemma one_le_pairEightyOneCap : (1 : ℝ) ≤ pairEightyOneCap := by
  norm_num [pairEightyOneCap, pairEightyOneCapU, pairEightyOneNum, pairEightyOneDen,
    pairEightyOneLower, pairEightyOneUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eightyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairEightyOneU w) : pairValue 80 w = 2 * pairEightyOneU w - 1 := by
  have hlower := pairU_lower (s := 80) (w := w) (by norm_num) hw hw1
  rw [pairEightyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairEightyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eightyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairEightyOneU w ≤ 1) : pairValue 80 w = 1 := by
  have hlower := pairU_lower (s := 80) (w := w) (by norm_num) hw hw1
  rw [pairEightyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eighty-one two-action scalar value is at most the cap. -/
lemma pairValue_eightyOne_le_pairEightyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 80 w ≤ pairEightyOneCap := by
  have huCap : pairEightyOneU w ≤ pairEightyOneCapU :=
    pairEightyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairEightyOneU w
  · rw [pairValue_eightyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairEightyOneCap]
    linarith
  · rw [pairValue_eightyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairEightyOneCap

lemma one_le_pairEightyOneU_lower : 1 ≤ pairEightyOneU pairEightyOneLower := by
  have hL0 : (0 : ℝ) ≤ pairEightyOneLower := by norm_num [pairEightyOneLower]
  have hLle : pairEightyOneLower ≤ 39 / 40 := by norm_num [pairEightyOneLower]
  have hL81 : pairEightyOneLower ^ 81 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 80 - 81 * pairEightyOneLower - pairEightyOneLower ^ 81 := by
    nlinarith [hLle, hL81]
  have hnon : 0 ≤ pairEightyOneLower ^ 80 *
      (80 - 81 * pairEightyOneLower - pairEightyOneLower ^ 81) :=
    mul_nonneg (pow_nonneg hL0 80) hpos
  have hden : 0 < pairEightyOneDen pairEightyOneLower := pairEightyOneDen_pos hL0
  rw [pairEightyOneU, le_div_iff₀ hden]
  unfold pairEightyOneNum pairEightyOneDen
  have hid : (1 + 81 * pairEightyOneLower ^ 80 - 80 * pairEightyOneLower ^ 81) -
      (1 + pairEightyOneLower ^ 80) * (1 + pairEightyOneLower ^ 81) =
      pairEightyOneLower ^ 80 *
        (80 - 81 * pairEightyOneLower - pairEightyOneLower ^ 81) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_eightyOne_lower_eq_witness :
    pairValue 80 pairEightyOneLower = pairEightyOneWitnessValue := by
  rw [pairValue_eightyOne_eq_two_mul_sub_one
    (by norm_num [pairEightyOneLower]) (by norm_num [pairEightyOneLower])
    one_le_pairEightyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairEightyOneWitnessValue_le_sharpMenuConstant :
    pairEightyOneWitnessValue ≤ sharpMenuConstant 2 81 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 81) (w := pairEightyOneLower)
    (by norm_num) (by norm_num [pairEightyOneLower]) (by norm_num [pairEightyOneLower])
  have hsub : (81 : ℝ) - 1 = 80 := by norm_num
  rw [hsub, pairValue_eightyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eightyOne_le_pairEightyOneCap :
    sharpMenuConstant 2 81 ≤ pairEightyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 81)]
  apply csSup_le (fixedPairValueSet_nonempty 81)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (81 : ℝ) - 1 = 80 := by norm_num
  rw [hsub]
  exact pairValue_eightyOne_le_pairEightyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-eighty-one menus. -/
lemma universalMenuBound_two_eightyOne_pairEightyOneCap :
    UniversalMenuBound 2 81 pairEightyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eightyOne_le_pairEightyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eightyOne_pairEightyOneCap :
    MenuMeanBound (Fin 2) 2 81 pairEightyOneCap :=
  universalMenuBound_two_eightyOne_pairEightyOneCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-eighty-one sharp constant. -/
theorem sharpMenuConstant_two_eightyOne_bracket :
    pairEightyOneWitnessValue ≤ sharpMenuConstant 2 81 ∧
      sharpMenuConstant 2 81 ≤ pairEightyOneCap :=
  ⟨pairEightyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eightyOne_le_pairEightyOneCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairEightyOneCompactWitness : ℝ :=
  11996718640877455121677993037317181671290713248980466729634370093663317932510451265269200642698290553 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairEightyOneCompactCap : ℝ :=
  11996718640877455121677993037317181671290713248980466729634370093663317932510451265269200642698290554 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyOneCompactWitness_le_witness :
    pairEightyOneCompactWitness ≤ pairEightyOneWitnessValue := by
  norm_num [pairEightyOneCompactWitness, pairEightyOneWitnessValue, pairEightyOneU,
    pairEightyOneNum, pairEightyOneDen, pairEightyOneLower]

lemma pairEightyOneCap_le_compactCap :
    pairEightyOneCap ≤ pairEightyOneCompactCap := by
  norm_num [pairEightyOneCompactCap, pairEightyOneCap, pairEightyOneCapU,
    pairEightyOneNum, pairEightyOneDen, pairEightyOneLower, pairEightyOneUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_eightyOne_compact_bracket :
    pairEightyOneCompactWitness ≤ sharpMenuConstant 2 81 ∧
      sharpMenuConstant 2 81 ≤ pairEightyOneCompactCap := by
  constructor
  · exact pairEightyOneCompactWitness_le_witness.trans
      pairEightyOneWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_eightyOne_le_pairEightyOneCap.trans
      pairEightyOneCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_eightyOne_compactCap :
    UniversalMenuBound 2 81 pairEightyOneCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_eightyOne_le_pairEightyOneCap.trans
      pairEightyOneCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eightyOne_compactCap :
    MenuMeanBound (Fin 2) 2 81 pairEightyOneCompactCap :=
  universalMenuBound_two_eightyOne_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairEightyOne_compact_bracket_width :
    pairEightyOneCompactCap - pairEightyOneCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairEightyOneCompactCap, pairEightyOneCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairEightyOne_compact_bracket_width_certificate :
    0 < pairEightyOneCompactCap - pairEightyOneCompactWitness ∧
      pairEightyOneCompactCap - pairEightyOneCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairEightyOne_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionEightyOneM9
