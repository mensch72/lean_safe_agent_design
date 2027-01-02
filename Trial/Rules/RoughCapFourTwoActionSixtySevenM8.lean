import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-seven bracket

At exponent sixty-seven the fixed-pair scalar value is `pairValue 66 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 67*w^66 - 66*w^67) / ((1 + w^66) * (1 + w^67))`.
The derivative numerator is `w^65 * Q w`, where
`Q w = 4356*w^134 - 4489*w^133 - 266*w^67 - 4489*w + 4356`.
With `y = w + 1/w - 2`, the identity `Q w = w^67 * pairSixtySevenShift y`
reduces the sign classification to a strictly increasing degree-sixty-seven
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtySevenM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-seven two-action first coefficient. -/
noncomputable def pairSixtySevenNum (w : ℝ) : ℝ := 1 + 67 * w ^66 - 66 * w ^67

/-- Denominator of the fixed exponent-sixty-seven two-action first coefficient. -/
noncomputable def pairSixtySevenDen (w : ℝ) : ℝ := (1 + w ^66) * (1 + w ^67)

/-- The first coefficient at `pairU 66 w`, as a rational function. -/
noncomputable def pairSixtySevenU (w : ℝ) : ℝ := pairSixtySevenNum w / pairSixtySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtySevenCritical (w : ℝ) : ℝ :=
  4356 * w ^134 - 4489 * w ^133 - 266 * w ^67 - 4489 * w + 4356

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-seven polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-532`. -/
noncomputable def pairSixtySevenShift (y : ℝ) : ℝ :=
    4356 * y ^67 +
    579215 * y ^66 +
    37640064 * y ^65 +
    1593233334 * y ^64 +
    49396310656 * y ^63 +
    1196005682025 * y ^62 +
    23546506599000 * y ^61 +
    387528690371350 * y ^60 +
    5440114618867236 * y ^59 +
    66139146557913429 * y ^58 +
    704729539931873456 * y ^57 +
    6643973897396365530 * y ^56 +
    55851311151907178544 * y ^55 +
    421318051967028190282 * y ^54 +
    2867279816571279574608 * y ^53 +
    17683116495875221913676 * y ^52 +
    99202668794942693742300 * y ^51 +
    507883456413280749652389 * y ^50 +
    2379436246550241666516960 * y ^49 +
    10225158559424150433304290 * y ^48 +
    40384659375349459515908640 * y ^47 +
    146840072756476669984502550 * y ^46 +
    492230265912801874318420560 * y ^45 +
    1522986619550362464709787940 * y ^44 +
    4353525651533124877785734760 * y ^43 +
    11506130273553728898775683994 * y ^42 +
    28132328125832125644742006560 * y ^41 +
    63656027367743729583880851636 * y ^40 +
    133330119768335374994460363936 * y ^39 +
    258523714532659358003097261924 * y ^38 +
    463999529625659934070108966560 * y ^37 +
    770683033473219514149233100600 * y ^36 +
    1184148485519035867355462400540 * y ^35 +
    1682187407369689188037318645473 * y ^34 +
    2207903153596947425253756459072 * y ^33 +
    2675191694577788247854382939978 * y ^32 +
    2989239805048675927100341429440 * y ^31 +
    3076706487782739098465758702122 * y ^30 +
    2913011243375920330880943763056 * y ^29 +
    2533134689484660203560661699964 * y ^28 +
    2019647808979804750110889973448 * y ^27 +
    1473466440293917018827332751450 * y ^26 +
    981509073697825540704574306272 * y ^25 +
    595478427033510650502829049940 * y ^24 +
    328138576303761609070440238560 * y ^23 +
    163730302019335596261387019860 * y ^22 +
    73719742847762534953129207200 * y ^21 +
    29836251193630561833207340440 * y ^20 +
    10807558481903330447322782760 * y ^19 +
    3486695049595796948924375790 * y ^18 +
    996339790217594138771302848 * y ^17 +
    250603758210218037953147820 * y ^16 +
    55086815353331878934683712 * y ^15 +
    10495820108594736367103652 * y ^14 +
    1716940387774017244083168 * y ^13 +
    238463942746391283900440 * y ^12 +
    27751749113680213508400 * y ^11 +
    2663706667005593900460 * y ^10 +
    206836992789195541696 * y ^9 +
    12684517823936579544 * y ^8 +
    595750347895260096 * y ^7 +
    20572738941434680 * y ^6 +
    493521406682304 * y ^5 +
    7553899081872 * y ^4 +
    63861465668 * y ^3 +
    216724431 * y ^2 +
    (-532)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtySevenLower : ℝ :=
  964561928770923327674077090292142902555111789326585326423037846727156400035439031201630231608524893078752 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtySevenUpper : ℝ :=
  964561928770923327674077090292142902555111789326585326423037846727156400035439031201630231608524893078753 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtySevenDen w := by
  unfold pairSixtySevenDen
  positivity

lemma pairSixtySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 66 w = pairSixtySevenU w := by
  unfold pairU pairSixtySevenU pairSixtySevenNum pairSixtySevenDen
  norm_num [Real.rpow_natCast]
  have h66 : (1 + w ^ 66 : ℝ) ≠ 0 := by positivity
  have h67 : (1 + w ^ 67 : ℝ) ≠ 0 := by positivity
  field_simp [h66, h67]
  ring

lemma hasDerivAt_pairSixtySevenNum (w : ℝ) :
    HasDerivAt pairSixtySevenNum (4422 * w ^ 65 - 4422 * w ^ 66) w := by
  unfold pairSixtySevenNum
  convert (((hasDerivAt_pow 66 w).const_mul 67).sub
    ((hasDerivAt_pow 67 w).const_mul 66) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtySevenDen (w : ℝ) :
    HasDerivAt pairSixtySevenDen (w ^ 65 * (66 + 67 * w + 133 * w ^ 67)) w := by
  unfold pairSixtySevenDen
  convert ((hasDerivAt_pow 66 w).add_const 1).mul
    ((hasDerivAt_pow 67 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtySevenU
      (w ^ 65 * pairSixtySevenCritical w / (pairSixtySevenDen w) ^ 2) w := by
  have hD := (pairSixtySevenDen_pos hw).ne'
  unfold pairSixtySevenU
  convert (hasDerivAt_pairSixtySevenNum w).div (hasDerivAt_pairSixtySevenDen w) hD using 1
  unfold pairSixtySevenCritical pairSixtySevenNum pairSixtySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtySevenU : ContinuousOn pairSixtySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtySevenU hw.1).continuousAt.continuousWithinAt

lemma pairSixtySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtySevenCritical w = w ^ 67 * pairSixtySevenShift (pairSixtySevenY w) := by
  unfold pairSixtySevenCritical pairSixtySevenShift pairSixtySevenY
  field_simp [hw]
  ring

lemma pairSixtySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtySevenY w = (1 - w) ^ 2 / w := by
  unfold pairSixtySevenY
  field_simp [hw]
  ring

lemma pairSixtySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtySevenY w := by
  rw [pairSixtySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtySevenShift : StrictMonoOn pairSixtySevenShift (Ici 0) := by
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
  unfold pairSixtySevenShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67]

lemma strictAntiOn_pairSixtySevenY : StrictAntiOn pairSixtySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtySevenY a - pairSixtySevenY b := by
    rw [show pairSixtySevenY a - pairSixtySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtySevenCritical r = 0) : pairSixtySevenShift (pairSixtySevenY r) = 0 := by
  have hmul : r ^ 67 * pairSixtySevenShift (pairSixtySevenY r) = 0 := by
    rw [← pairSixtySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 67 hr.ne')

lemma pairSixtySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtySevenCritical r₀ = 0) : 0 < pairSixtySevenCritical w := by
  have hy : pairSixtySevenY r₀ < pairSixtySevenY w :=
    strictAntiOn_pairSixtySevenY hw hr₀ h
  have hs : pairSixtySevenShift (pairSixtySevenY r₀) <
      pairSixtySevenShift (pairSixtySevenY w) :=
    strictMonoOn_pairSixtySevenShift (pairSixtySevenY_nonneg hr₀.1)
      (pairSixtySevenY_nonneg hw.1) hy
  rw [pairSixtySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 67) hs

lemma pairSixtySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtySevenCritical r₀ = 0) : pairSixtySevenCritical w < 0 := by
  have hy : pairSixtySevenY w < pairSixtySevenY r₀ :=
    strictAntiOn_pairSixtySevenY hr₀ hw h
  have hs : pairSixtySevenShift (pairSixtySevenY w) <
      pairSixtySevenShift (pairSixtySevenY r₀) :=
    strictMonoOn_pairSixtySevenShift (pairSixtySevenY_nonneg hw.1)
      (pairSixtySevenY_nonneg hr₀.1) hy
  rw [pairSixtySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 67) hs

lemma deriv_pairSixtySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtySevenCritical r₀ = 0) : 0 < deriv pairSixtySevenU w := by
  rw [(hasDerivAt_pairSixtySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 65)
      (pairSixtySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtySevenDen_pos hw.1.le))

lemma deriv_pairSixtySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtySevenCritical r₀ = 0) : deriv pairSixtySevenU w < 0 := by
  rw [(hasDerivAt_pairSixtySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 65)
      (pairSixtySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtySevenCritical_root :
    ∃ r ∈ Ioo pairSixtySevenLower pairSixtySevenUpper, pairSixtySevenCritical r = 0 := by
  have hcont : ContinuousOn pairSixtySevenCritical (Icc pairSixtySevenLower pairSixtySevenUpper) := by
    unfold pairSixtySevenCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtySevenCritical pairSixtySevenLower := by
    norm_num [pairSixtySevenCritical, pairSixtySevenLower]
  have hupneg : pairSixtySevenCritical pairSixtySevenUpper < 0 := by
    norm_num [pairSixtySevenCritical, pairSixtySevenUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtySevenCritical pairSixtySevenLower)
      (-pairSixtySevenCritical pairSixtySevenUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtySevenLower, pairSixtySevenUpper] : pairSixtySevenLower ≤ pairSixtySevenUpper)
    hcont.neg hzero
  have hroot : pairSixtySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtySevenLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtySevenUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtySevenLower pairSixtySevenUpper,
      pairSixtySevenCritical r₀ = 0 ∧
      IsMaxOn pairSixtySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtySevenU w < pairSixtySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtySevenLower] : (0 : ℝ) < pairSixtySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtySevenCapU : ℝ :=
  pairSixtySevenNum pairSixtySevenUpper / pairSixtySevenDen pairSixtySevenLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtySevenWitnessValue : ℝ :=
  2 * pairSixtySevenU pairSixtySevenLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtySevenCap : ℝ := 2 * pairSixtySevenCapU - 1

lemma monotoneOn_pairSixtySevenNum : MonotoneOn pairSixtySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtySevenNum w).deriv]
    have hw65 : w ^ 66 = w ^ 65 * w := by rw [pow_succ]
    rw [hw65]
    have hfac : (4422 : ℝ) * w ^ 65 - 4422 * (w ^ 65 * w) =
        4422 * (w ^ 65 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 65) (sub_nonneg.mpr hw.2.le))

lemma pairSixtySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtySevenDen a ≤ pairSixtySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtySevenDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtySevenLower pairSixtySevenUpper,
      pairSixtySevenCritical r₀ = 0 ∧
      IsMaxOn pairSixtySevenU (Icc 0 1) r₀ ∧
      pairSixtySevenWitnessValue < 2 * pairSixtySevenU r₀ - 1 ∧
      2 * pairSixtySevenU r₀ - 1 ≤ pairSixtySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtySevenLower] : (0 : ℝ) ≤ pairSixtySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtySevenUpper] : pairSixtySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtySevenLower
      (by constructor <;> norm_num [pairSixtySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtySevenWitnessValue]
    linarith
  · have hN : pairSixtySevenNum r₀ ≤ pairSixtySevenNum pairSixtySevenUpper :=
      monotoneOn_pairSixtySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtySevenUpper]) hr₀.2.le
    have hD : pairSixtySevenDen pairSixtySevenLower ≤ pairSixtySevenDen r₀ :=
      pairSixtySevenDen_mono (by norm_num [pairSixtySevenLower]) hr₀.1.le
    have hDr : 0 < pairSixtySevenDen r₀ := pairSixtySevenDen_pos hr₀0
    have hDl : 0 < pairSixtySevenDen pairSixtySevenLower :=
      pairSixtySevenDen_pos (by norm_num [pairSixtySevenLower])
    have hU0 : (0 : ℝ) ≤ pairSixtySevenUpper := by norm_num [pairSixtySevenUpper]
    have hU1 : pairSixtySevenUpper ≤ 1 := by norm_num [pairSixtySevenUpper]
    have hNu : 0 ≤ pairSixtySevenNum pairSixtySevenUpper := by
      have hw66 : 0 ≤ pairSixtySevenUpper ^ 66 := pow_nonneg hU0 66
      have hlin : 0 ≤ 67 - 66 * pairSixtySevenUpper := by nlinarith
      have hprod : 0 ≤ pairSixtySevenUpper ^ 66 * (67 - 66 * pairSixtySevenUpper) :=
        mul_nonneg hw66 hlin
      have hid : pairSixtySevenNum pairSixtySevenUpper =
          1 + pairSixtySevenUpper ^ 66 * (67 - 66 * pairSixtySevenUpper) := by
        unfold pairSixtySevenNum
        ring
      linarith

    have hvalue : pairSixtySevenU r₀ ≤ pairSixtySevenCapU := by
      unfold pairSixtySevenU pairSixtySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtySevenCap]
    linarith

lemma pairSixtySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtySevenU w ≤ pairSixtySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtySeven_maximizer_value_bounds
  have h := hmax hw
  change pairSixtySevenU w ≤ pairSixtySevenU r₀ at h
  dsimp [pairSixtySevenCap] at hup
  dsimp [pairSixtySevenCapU] at hup ⊢
  linarith

lemma one_le_pairSixtySevenCap : (1 : ℝ) ≤ pairSixtySevenCap := by
  norm_num [pairSixtySevenCap, pairSixtySevenCapU, pairSixtySevenNum, pairSixtySevenDen,
    pairSixtySevenLower, pairSixtySevenUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtySevenU w) : pairValue 66 w = 2 * pairSixtySevenU w - 1 := by
  have hlower := pairU_lower (s := 66) (w := w) (by norm_num) hw hw1
  rw [pairSixtySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtySevenU w ≤ 1) : pairValue 66 w = 1 := by
  have hlower := pairU_lower (s := 66) (w := w) (by norm_num) hw hw1
  rw [pairSixtySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-seven two-action scalar value is at most the cap. -/
lemma pairValue_sixtySeven_le_pairSixtySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 66 w ≤ pairSixtySevenCap := by
  have huCap : pairSixtySevenU w ≤ pairSixtySevenCapU :=
    pairSixtySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtySevenU w
  · rw [pairValue_sixtySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtySevenCap]
    linarith
  · rw [pairValue_sixtySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtySevenCap

lemma one_le_pairSixtySevenU_lower : 1 ≤ pairSixtySevenU pairSixtySevenLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtySevenLower := by norm_num [pairSixtySevenLower]
  have hLle : pairSixtySevenLower ≤ 28 / 29 := by norm_num [pairSixtySevenLower]
  have hL67 : pairSixtySevenLower ^ 67 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 66 - 67 * pairSixtySevenLower - pairSixtySevenLower ^ 67 := by
    nlinarith [hLle, hL67]
  have hnon : 0 ≤ pairSixtySevenLower ^ 66 *
      (66 - 67 * pairSixtySevenLower - pairSixtySevenLower ^ 67) :=
    mul_nonneg (pow_nonneg hL0 66) hpos
  have hden : 0 < pairSixtySevenDen pairSixtySevenLower := pairSixtySevenDen_pos hL0
  rw [pairSixtySevenU, le_div_iff₀ hden]
  unfold pairSixtySevenNum pairSixtySevenDen
  have hid : (1 + 67 * pairSixtySevenLower ^ 66 - 66 * pairSixtySevenLower ^ 67) -
      (1 + pairSixtySevenLower ^ 66) * (1 + pairSixtySevenLower ^ 67) =
      pairSixtySevenLower ^ 66 *
        (66 - 67 * pairSixtySevenLower - pairSixtySevenLower ^ 67) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtySeven_lower_eq_witness :
    pairValue 66 pairSixtySevenLower = pairSixtySevenWitnessValue := by
  rw [pairValue_sixtySeven_eq_two_mul_sub_one
    (by norm_num [pairSixtySevenLower]) (by norm_num [pairSixtySevenLower])
    one_le_pairSixtySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtySevenWitnessValue_le_sharpMenuConstant :
    pairSixtySevenWitnessValue ≤ sharpMenuConstant 2 67 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 67) (w := pairSixtySevenLower)
    (by norm_num) (by norm_num [pairSixtySevenLower]) (by norm_num [pairSixtySevenLower])
  have hsub : (67 : ℝ) - 1 = 66 := by norm_num
  rw [hsub, pairValue_sixtySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtySeven_le_pairSixtySevenCap :
    sharpMenuConstant 2 67 ≤ pairSixtySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 67)]
  apply csSup_le (fixedPairValueSet_nonempty 67)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (67 : ℝ) - 1 = 66 := by norm_num
  rw [hsub]
  exact pairValue_sixtySeven_le_pairSixtySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-seven menus. -/
lemma universalMenuBound_two_sixtySeven_pairSixtySevenCap :
    UniversalMenuBound 2 67 pairSixtySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtySeven_le_pairSixtySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtySeven_pairSixtySevenCap :
    MenuMeanBound (Fin 2) 2 67 pairSixtySevenCap :=
  universalMenuBound_two_sixtySeven_pairSixtySevenCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-seven sharp constant. -/
theorem sharpMenuConstant_two_sixtySeven_bracket :
    pairSixtySevenWitnessValue ≤ sharpMenuConstant 2 67 ∧
      sharpMenuConstant 2 67 ≤ pairSixtySevenCap :=
  ⟨pairSixtySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtySeven_le_pairSixtySevenCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtySevenCompactWitness : ℝ :=
  11996687106184575162055779028236013770987125953292941336583424927066653393210082927276540482667228142 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtySevenCompactCap : ℝ :=
  11996687106184575162055779028236013770987125953292941336583424927066653393210082927276540482667228143 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtySevenCompactWitness_le_witness :
    pairSixtySevenCompactWitness ≤ pairSixtySevenWitnessValue := by
  norm_num [pairSixtySevenCompactWitness, pairSixtySevenWitnessValue, pairSixtySevenU,
    pairSixtySevenNum, pairSixtySevenDen, pairSixtySevenLower]

lemma pairSixtySevenCap_le_compactCap :
    pairSixtySevenCap ≤ pairSixtySevenCompactCap := by
  norm_num [pairSixtySevenCompactCap, pairSixtySevenCap, pairSixtySevenCapU,
    pairSixtySevenNum, pairSixtySevenDen, pairSixtySevenLower, pairSixtySevenUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtySeven_compact_bracket :
    pairSixtySevenCompactWitness ≤ sharpMenuConstant 2 67 ∧
      sharpMenuConstant 2 67 ≤ pairSixtySevenCompactCap := by
  constructor
  · exact pairSixtySevenCompactWitness_le_witness.trans
      pairSixtySevenWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtySeven_le_pairSixtySevenCap.trans
      pairSixtySevenCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtySeven_compactCap :
    UniversalMenuBound 2 67 pairSixtySevenCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtySeven_le_pairSixtySevenCap.trans
      pairSixtySevenCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtySeven_compactCap :
    MenuMeanBound (Fin 2) 2 67 pairSixtySevenCompactCap :=
  universalMenuBound_two_sixtySeven_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSixtySeven_compact_bracket_width :
    pairSixtySevenCompactCap - pairSixtySevenCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtySevenCompactCap, pairSixtySevenCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtySeven_compact_bracket_width_certificate :
    0 < pairSixtySevenCompactCap - pairSixtySevenCompactWitness ∧
      pairSixtySevenCompactCap - pairSixtySevenCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtySeven_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtySevenM8
