import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-nine bracket

At exponent sixty-nine the fixed-pair scalar value is `pairValue 68 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 69*w^68 - 68*w^69) / ((1 + w^68) * (1 + w^69))`.
The derivative numerator is `w^67 * Q w`, where
`Q w = 4624*w^138 - 4761*w^137 - 274*w^69 - 4761*w + 4624`.
With `y = w + 1/w - 2`, the identity `Q w = w^69 * pairSixtyNineShift y`
reduces the sign classification to a strictly increasing degree-sixty-nine
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyNineM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-nine two-action first coefficient. -/
noncomputable def pairSixtyNineNum (w : ℝ) : ℝ := 1 + 69 * w ^68 - 68 * w ^69

/-- Denominator of the fixed exponent-sixty-nine two-action first coefficient. -/
noncomputable def pairSixtyNineDen (w : ℝ) : ℝ := (1 + w ^68) * (1 + w ^69)

/-- The first coefficient at `pairU 68 w`, as a rational function. -/
noncomputable def pairSixtyNineU (w : ℝ) : ℝ := pairSixtyNineNum w / pairSixtyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyNineCritical (w : ℝ) : ℝ :=
  4624 * w ^138 - 4761 * w ^137 - 274 * w ^69 - 4761 * w + 4624

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-nine polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-548`. -/
noncomputable def pairSixtyNineShift (y : ℝ) : ℝ :=
    4624 * y ^69 +
    633351 * y ^68 +
    42425064 * y ^67 +
    1852346860 * y ^66 +
    59281956096 * y ^65 +
    1482764664654 * y ^64 +
    30179671798016 * y ^63 +
    513915627081600 * y ^62 +
    7470683515296000 * y ^61 +
    94135584101782025 * y ^60 +
    1040529242979580200 * y ^59 +
    10186049703050664300 * y ^58 +
    88998673335286178464 * y ^57 +
    698516151683618511870 * y ^56 +
    4951255950559183278816 * y ^55 +
    31839451719306255800336 * y ^54 +
    186464102326833782799504 * y ^53 +
    997762239854644231999269 * y ^52 +
    4891904722232725972234200 * y ^51 +
    22028757537677391662193396 * y ^50 +
    91296577550185736245197120 * y ^49 +
    348844310268088769252032530 * y ^48 +
    1230738920558982427689956160 * y ^47 +
    4014197459280155351283055200 * y ^46 +
    12116534658145790449372635840 * y ^45 +
    33874172340139241919459553266 * y ^44 +
    87771824399397681813454352784 * y ^43 +
    210887393704853929904684977336 * y ^42 +
    470001888856644694976653026240 * y ^41 +
    971809940019536466294398520204 * y ^40 +
    1864285287923091922240296737856 * y ^39 +
    3317785223218481381491520819424 * y ^38 +
    5476267115544018496477317182640 * y ^37 +
    8380259514503266455654027128025 * y ^36 +
    11883463699900332349876112809560 * y ^35 +
    15604755965786076563245622184180 * y ^34 +
    18960634244790176303536234869120 * y ^33 +
    21297084022083154954453411108482 * y ^32 +
    22089273750331656319482469925760 * y ^31 +
    21129490374924781107694037471808 * y ^30 +
    18613180643108285668277932760448 * y ^29 +
    15075581904808469397156511633122 * y ^28 +
    11206280506238394405683592792912 * y ^27 +
    7629594738147119854286349715800 * y ^26 +
    4746905629458337091746017465408 * y ^25 +
    2692110831521510619161514534780 * y ^24 +
    1387802455286520441328489264320 * y ^23 +
    648267491202504229363307847840 * y ^22 +
    273435458657735420446624408800 * y ^21 +
    103736796571936311296065136910 * y ^20 +
    35244153027706855670822855952 * y ^19 +
    10670387415365167759082027448 * y ^18 +
    2862856139123792680637392512 * y ^17 +
    676407637318247849493588780 * y ^16 +
    139728532903106145080573568 * y ^15 +
    25028978573552906253742272 * y ^14 +
    3850612088238908654421888 * y ^13 +
    503141016646714124252860 * y ^12 +
    55103734214710963173600 * y ^11 +
    4978733743258761079440 * y ^10 +
    364005545442679982720 * y ^9 +
    21022969109637093480 * y ^8 +
    930048403006986624 * y ^7 +
    30256829927654720 * y ^6 +
    683887251789456 * y ^5 +
    9863758439271 * y ^4 +
    78584503144 * y ^3 +
    251336364 * y ^2 +
    (-548)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyNineLower : ℝ :=
  965578634909074252952863239286718909798818037017796068139898572724858864801272364439797975667611531068391 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyNineUpper : ℝ :=
  965578634909074252952863239286718909798818037017796068139898572724858864801272364439797975667611531068392 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyNineDen w := by
  unfold pairSixtyNineDen
  positivity

lemma pairSixtyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 68 w = pairSixtyNineU w := by
  unfold pairU pairSixtyNineU pairSixtyNineNum pairSixtyNineDen
  norm_num [Real.rpow_natCast]
  have h68 : (1 + w ^ 68 : ℝ) ≠ 0 := by positivity
  have h69 : (1 + w ^ 69 : ℝ) ≠ 0 := by positivity
  field_simp [h68, h69]
  ring

lemma hasDerivAt_pairSixtyNineNum (w : ℝ) :
    HasDerivAt pairSixtyNineNum (4692 * w ^ 67 - 4692 * w ^ 68) w := by
  unfold pairSixtyNineNum
  convert (((hasDerivAt_pow 68 w).const_mul 69).sub
    ((hasDerivAt_pow 69 w).const_mul 68) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyNineDen (w : ℝ) :
    HasDerivAt pairSixtyNineDen (w ^ 67 * (68 + 69 * w + 137 * w ^ 69)) w := by
  unfold pairSixtyNineDen
  convert ((hasDerivAt_pow 68 w).add_const 1).mul
    ((hasDerivAt_pow 69 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyNineU
      (w ^ 67 * pairSixtyNineCritical w / (pairSixtyNineDen w) ^ 2) w := by
  have hD := (pairSixtyNineDen_pos hw).ne'
  unfold pairSixtyNineU
  convert (hasDerivAt_pairSixtyNineNum w).div (hasDerivAt_pairSixtyNineDen w) hD using 1
  unfold pairSixtyNineCritical pairSixtyNineNum pairSixtyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyNineU : ContinuousOn pairSixtyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyNineU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyNineCritical w = w ^ 69 * pairSixtyNineShift (pairSixtyNineY w) := by
  unfold pairSixtyNineCritical pairSixtyNineShift pairSixtyNineY
  field_simp [hw]
  ring

lemma pairSixtyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyNineY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyNineY
  field_simp [hw]
  ring

lemma pairSixtyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyNineY w := by
  rw [pairSixtyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyNineShift : StrictMonoOn pairSixtyNineShift (Ici 0) := by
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
  unfold pairSixtyNineShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69]
lemma strictAntiOn_pairSixtyNineY : StrictAntiOn pairSixtyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyNineY a - pairSixtyNineY b := by
    rw [show pairSixtyNineY a - pairSixtyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyNineCritical r = 0) : pairSixtyNineShift (pairSixtyNineY r) = 0 := by
  have hmul : r ^ 69 * pairSixtyNineShift (pairSixtyNineY r) = 0 := by
    rw [← pairSixtyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 69 hr.ne')

lemma pairSixtyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyNineCritical r₀ = 0) : 0 < pairSixtyNineCritical w := by
  have hy : pairSixtyNineY r₀ < pairSixtyNineY w :=
    strictAntiOn_pairSixtyNineY hw hr₀ h
  have hs : pairSixtyNineShift (pairSixtyNineY r₀) <
      pairSixtyNineShift (pairSixtyNineY w) :=
    strictMonoOn_pairSixtyNineShift (pairSixtyNineY_nonneg hr₀.1)
      (pairSixtyNineY_nonneg hw.1) hy
  rw [pairSixtyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 69) hs

lemma pairSixtyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyNineCritical r₀ = 0) : pairSixtyNineCritical w < 0 := by
  have hy : pairSixtyNineY w < pairSixtyNineY r₀ :=
    strictAntiOn_pairSixtyNineY hr₀ hw h
  have hs : pairSixtyNineShift (pairSixtyNineY w) <
      pairSixtyNineShift (pairSixtyNineY r₀) :=
    strictMonoOn_pairSixtyNineShift (pairSixtyNineY_nonneg hw.1)
      (pairSixtyNineY_nonneg hr₀.1) hy
  rw [pairSixtyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 69) hs

lemma deriv_pairSixtyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyNineCritical r₀ = 0) : 0 < deriv pairSixtyNineU w := by
  rw [(hasDerivAt_pairSixtyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 67)
      (pairSixtyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyNineDen_pos hw.1.le))

lemma deriv_pairSixtyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyNineCritical r₀ = 0) : deriv pairSixtyNineU w < 0 := by
  rw [(hasDerivAt_pairSixtyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 67)
      (pairSixtyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyNineCritical_root :
    ∃ r ∈ Ioo pairSixtyNineLower pairSixtyNineUpper, pairSixtyNineCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyNineCritical (Icc pairSixtyNineLower pairSixtyNineUpper) := by
    unfold pairSixtyNineCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyNineCritical pairSixtyNineLower := by
    norm_num [pairSixtyNineCritical, pairSixtyNineLower]
  have hupneg : pairSixtyNineCritical pairSixtyNineUpper < 0 := by
    norm_num [pairSixtyNineCritical, pairSixtyNineUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyNineCritical pairSixtyNineLower)
      (-pairSixtyNineCritical pairSixtyNineUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyNineLower, pairSixtyNineUpper] : pairSixtyNineLower ≤ pairSixtyNineUpper)
    hcont.neg hzero
  have hroot : pairSixtyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyNineLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyNineUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyNineLower pairSixtyNineUpper,
      pairSixtyNineCritical r₀ = 0 ∧
      IsMaxOn pairSixtyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyNineU w < pairSixtyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyNineLower] : (0 : ℝ) < pairSixtyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyNineCapU : ℝ :=
  pairSixtyNineNum pairSixtyNineUpper / pairSixtyNineDen pairSixtyNineLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyNineWitnessValue : ℝ :=
  2 * pairSixtyNineU pairSixtyNineLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyNineCap : ℝ := 2 * pairSixtyNineCapU - 1

lemma monotoneOn_pairSixtyNineNum : MonotoneOn pairSixtyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyNineNum w).deriv]
    have hw67 : w ^ 68 = w ^ 67 * w := by rw [pow_succ]
    rw [hw67]
    have hfac : (4692 : ℝ) * w ^ 67 - 4692 * (w ^ 67 * w) =
        4692 * (w ^ 67 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 67) (sub_nonneg.mpr hw.2.le))

lemma pairSixtyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyNineDen a ≤ pairSixtyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyNineDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyNineLower pairSixtyNineUpper,
      pairSixtyNineCritical r₀ = 0 ∧
      IsMaxOn pairSixtyNineU (Icc 0 1) r₀ ∧
      pairSixtyNineWitnessValue < 2 * pairSixtyNineU r₀ - 1 ∧
      2 * pairSixtyNineU r₀ - 1 ≤ pairSixtyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyNineLower] : (0 : ℝ) ≤ pairSixtyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyNineUpper] : pairSixtyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyNineLower
      (by constructor <;> norm_num [pairSixtyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyNineWitnessValue]
    linarith
  · have hN : pairSixtyNineNum r₀ ≤ pairSixtyNineNum pairSixtyNineUpper :=
      monotoneOn_pairSixtyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyNineUpper]) hr₀.2.le
    have hD : pairSixtyNineDen pairSixtyNineLower ≤ pairSixtyNineDen r₀ :=
      pairSixtyNineDen_mono (by norm_num [pairSixtyNineLower]) hr₀.1.le
    have hDr : 0 < pairSixtyNineDen r₀ := pairSixtyNineDen_pos hr₀0
    have hDl : 0 < pairSixtyNineDen pairSixtyNineLower :=
      pairSixtyNineDen_pos (by norm_num [pairSixtyNineLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyNineUpper := by norm_num [pairSixtyNineUpper]
    have hU1 : pairSixtyNineUpper ≤ 1 := by norm_num [pairSixtyNineUpper]
    have hNu : 0 ≤ pairSixtyNineNum pairSixtyNineUpper := by
      have hw68 : 0 ≤ pairSixtyNineUpper ^ 68 := pow_nonneg hU0 68
      have hlin : 0 ≤ 69 - 68 * pairSixtyNineUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyNineUpper ^ 68 * (69 - 68 * pairSixtyNineUpper) :=
        mul_nonneg hw68 hlin
      have hid : pairSixtyNineNum pairSixtyNineUpper =
          1 + pairSixtyNineUpper ^ 68 * (69 - 68 * pairSixtyNineUpper) := by
        unfold pairSixtyNineNum
        ring
      linarith

    have hvalue : pairSixtyNineU r₀ ≤ pairSixtyNineCapU := by
      unfold pairSixtyNineU pairSixtyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyNineCap]
    linarith

lemma pairSixtyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyNineU w ≤ pairSixtyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyNine_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyNineU w ≤ pairSixtyNineU r₀ at h
  dsimp [pairSixtyNineCap] at hup
  dsimp [pairSixtyNineCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyNineCap : (1 : ℝ) ≤ pairSixtyNineCap := by
  norm_num [pairSixtyNineCap, pairSixtyNineCapU, pairSixtyNineNum, pairSixtyNineDen,
    pairSixtyNineLower, pairSixtyNineUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyNineU w) : pairValue 68 w = 2 * pairSixtyNineU w - 1 := by
  have hlower := pairU_lower (s := 68) (w := w) (by norm_num) hw hw1
  rw [pairSixtyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyNineU w ≤ 1) : pairValue 68 w = 1 := by
  have hlower := pairU_lower (s := 68) (w := w) (by norm_num) hw hw1
  rw [pairSixtyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-nine two-action scalar value is at most the cap. -/
lemma pairValue_sixtyNine_le_pairSixtyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 68 w ≤ pairSixtyNineCap := by
  have huCap : pairSixtyNineU w ≤ pairSixtyNineCapU :=
    pairSixtyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyNineU w
  · rw [pairValue_sixtyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyNineCap]
    linarith
  · rw [pairValue_sixtyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyNineCap

lemma one_le_pairSixtyNineU_lower : 1 ≤ pairSixtyNineU pairSixtyNineLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyNineLower := by norm_num [pairSixtyNineLower]
  have hLle : pairSixtyNineLower ≤ 29 / 30 := by norm_num [pairSixtyNineLower]
  have hL69 : pairSixtyNineLower ^ 69 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 68 - 69 * pairSixtyNineLower - pairSixtyNineLower ^ 69 := by
    nlinarith [hLle, hL69]
  have hnon : 0 ≤ pairSixtyNineLower ^ 68 *
      (68 - 69 * pairSixtyNineLower - pairSixtyNineLower ^ 69) :=
    mul_nonneg (pow_nonneg hL0 68) hpos
  have hden : 0 < pairSixtyNineDen pairSixtyNineLower := pairSixtyNineDen_pos hL0
  rw [pairSixtyNineU, le_div_iff₀ hden]
  unfold pairSixtyNineNum pairSixtyNineDen
  have hid : (1 + 69 * pairSixtyNineLower ^ 68 - 68 * pairSixtyNineLower ^ 69) -
      (1 + pairSixtyNineLower ^ 68) * (1 + pairSixtyNineLower ^ 69) =
      pairSixtyNineLower ^ 68 *
        (68 - 69 * pairSixtyNineLower - pairSixtyNineLower ^ 69) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyNine_lower_eq_witness :
    pairValue 68 pairSixtyNineLower = pairSixtyNineWitnessValue := by
  rw [pairValue_sixtyNine_eq_two_mul_sub_one
    (by norm_num [pairSixtyNineLower]) (by norm_num [pairSixtyNineLower])
    one_le_pairSixtyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyNineWitnessValue_le_sharpMenuConstant :
    pairSixtyNineWitnessValue ≤ sharpMenuConstant 2 69 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 69) (w := pairSixtyNineLower)
    (by norm_num) (by norm_num [pairSixtyNineLower]) (by norm_num [pairSixtyNineLower])
  have hsub : (69 : ℝ) - 1 = 68 := by norm_num
  rw [hsub, pairValue_sixtyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyNine_le_pairSixtyNineCap :
    sharpMenuConstant 2 69 ≤ pairSixtyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 69)]
  apply csSup_le (fixedPairValueSet_nonempty 69)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (69 : ℝ) - 1 = 68 := by norm_num
  rw [hsub]
  exact pairValue_sixtyNine_le_pairSixtyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-nine menus. -/
lemma universalMenuBound_two_sixtyNine_pairSixtyNineCap :
    UniversalMenuBound 2 69 pairSixtyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyNine_le_pairSixtyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyNine_pairSixtyNineCap :
    MenuMeanBound (Fin 2) 2 69 pairSixtyNineCap :=
  universalMenuBound_two_sixtyNine_pairSixtyNineCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-nine sharp constant. -/
theorem sharpMenuConstant_two_sixtyNine_bracket :
    pairSixtyNineWitnessValue ≤ sharpMenuConstant 2 69 ∧
      sharpMenuConstant 2 69 ≤ pairSixtyNineCap :=
  ⟨pairSixtyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyNine_le_pairSixtyNineCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyNineCompactWitness : ℝ :=
  11996692819894628897915147809730848116328235953849277856248969286230866591815456836831843956012165156 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyNineCompactCap : ℝ :=
  11996692819894628897915147809730848116328235953849277856248969286230866591815456836831843956012165157 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyNineCompactWitness_le_witness :
    pairSixtyNineCompactWitness ≤ pairSixtyNineWitnessValue := by
  norm_num [pairSixtyNineCompactWitness, pairSixtyNineWitnessValue, pairSixtyNineU,
    pairSixtyNineNum, pairSixtyNineDen, pairSixtyNineLower]

lemma pairSixtyNineCap_le_compactCap :
    pairSixtyNineCap ≤ pairSixtyNineCompactCap := by
  norm_num [pairSixtyNineCompactCap, pairSixtyNineCap, pairSixtyNineCapU,
    pairSixtyNineNum, pairSixtyNineDen, pairSixtyNineLower, pairSixtyNineUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyNine_compact_bracket :
    pairSixtyNineCompactWitness ≤ sharpMenuConstant 2 69 ∧
      sharpMenuConstant 2 69 ≤ pairSixtyNineCompactCap := by
  constructor
  · exact pairSixtyNineCompactWitness_le_witness.trans
      pairSixtyNineWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyNine_le_pairSixtyNineCap.trans
      pairSixtyNineCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyNine_compactCap :
    UniversalMenuBound 2 69 pairSixtyNineCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyNine_le_pairSixtyNineCap.trans
      pairSixtyNineCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyNine_compactCap :
    MenuMeanBound (Fin 2) 2 69 pairSixtyNineCompactCap :=
  universalMenuBound_two_sixtyNine_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSixtyNine_compact_bracket_width :
    pairSixtyNineCompactCap - pairSixtyNineCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyNineCompactCap, pairSixtyNineCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSixtyNine_compact_bracket_width_certificate :
    0 < pairSixtyNineCompactCap - pairSixtyNineCompactWitness ∧
      pairSixtyNineCompactCap - pairSixtyNineCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyNine_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyNineM4
