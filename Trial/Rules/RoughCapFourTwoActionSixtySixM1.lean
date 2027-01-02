import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-six bracket

At exponent sixty-six the fixed-pair scalar value is `pairValue 65 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 66*w^65 - 65*w^66) / ((1 + w^65) * (1 + w^66))`.
The derivative numerator is `w^64 * Q w`, where
`Q w = 4225*w^132 - 4356*w^131 - 262*w^66 - 4356*w + 4225`.
With `y = w + 1/w - 2`, the identity `Q w = w^66 * pairSixtySixShift y`
reduces the sign classification to a strictly increasing degree-sixty-six
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtySixM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-six two-action first coefficient. -/
noncomputable def pairSixtySixNum (w : ℝ) : ℝ := 1 + 66 * w ^65 - 65 * w ^66

/-- Denominator of the fixed exponent-sixty-six two-action first coefficient. -/
noncomputable def pairSixtySixDen (w : ℝ) : ℝ := (1 + w ^65) * (1 + w ^66)

/-- The first coefficient at `pairU 65 w`, as a rational function. -/
noncomputable def pairSixtySixU (w : ℝ) : ℝ := pairSixtySixNum w / pairSixtySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtySixCritical (w : ℝ) : ℝ :=
  4225 * w ^132 - 4356 * w ^131 - 262 * w ^66 - 4356 * w + 4225

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-six polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-524`. -/
noncomputable def pairSixtySixShift (y : ℝ) : ℝ :=
    4225 * y ^66 +
    553344 * y ^65 +
    35405370 * y ^64 +
    1475036420 * y ^63 +
    44994324375 * y ^62 +
    1071433935000 * y ^61 +
    20737199047994 * y ^60 +
    335377992257880 * y ^59 +
    4624387229874555 * y ^58 +
    55197683766425200 * y ^57 +
    577156300551208950 * y ^56 +
    5336930921989559256 * y ^55 +
    43980956180577669110 * y ^54 +
    325068071392872110160 * y ^53 +
    2166319026072320793300 * y ^52 +
    13075056010416216102000 * y ^51 +
    71741979608109620172363 * y ^50 +
    359004535601332022344800 * y ^49 +
    1642870825395713737373550 * y ^48 +
    6891069115641595615731000 * y ^47 +
    26546001560930741277638250 * y ^46 +
    94071164049994567609052880 * y ^45 +
    307082900842933779300800700 * y ^44 +
    924457185820385748808477200 * y ^43 +
    2568879461154018439172495750 * y ^42 +
    6593733125877889206777962400 * y ^41 +
    15641276936457478611221152236 * y ^40 +
    34301346601830192702816786480 * y ^39 +
    69553560885392264789449521180 * y ^38 +
    130405777220569895060532516000 * y ^37 +
    226034289503970939302299989000 * y ^36 +
    362088182397291990951651211872 * y ^35 +
    535810637554816273375145635215 * y ^34 +
    731966271906371452258290066240 * y ^33 +
    922379041282864041045993745350 * y ^32 +
    1071149854393003402505024994600 * y ^31 +
    1145044578266236132358149428438 * y ^30 +
    1125268372605632700514958768880 * y ^29 +
    1015075041186878346201857967780 * y ^28 +
    839085111877505449893108572400 * y ^27 +
    634367495296233251689052391750 * y ^26 +
    437682626998532834726339367264 * y ^25 +
    274917692520145858266778394700 * y ^24 +
    156778138100467405523218417200 * y ^23 +
    80924594652172011471624211500 * y ^22 +
    37679176345984851902131908000 * y ^21 +
    15764543371968444815012170920 * y ^20 +
    5901300830332132597524952800 * y ^19 +
    1966935693420886788069520050 * y ^18 +
    580526214086098990534968000 * y ^17 +
    150775558380695154486165300 * y ^16 +
    34215211679593044207579472 * y ^15 +
    6728579150372049832864860 * y ^14 +
    1135828031189297683073760 * y ^13 +
    162761953322981369929000 * y ^12 +
    19539930020505810396000 * y ^11 +
    1934453072030075229204 * y ^10 +
    154911156919325343680 * y ^9 +
    9796283010191157480 * y ^8 +
    474396271679959200 * y ^7 +
    16889695118496200 * y ^6 +
    417693631033536 * y ^5 +
    6590537656560 * y ^4 +
    57433879360 * y ^3 +
    200911425 * y ^2 +
    (-524)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtySixLower : ℝ :=
  964030717347530621367327252067474306278011496538983718267502282138082715047665866135175384564565358176689 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtySixUpper : ℝ :=
  964030717347530621367327252067474306278011496538983718267502282138082715047665866135175384564565358176690 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtySixDen w := by
  unfold pairSixtySixDen
  positivity

lemma pairSixtySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 65 w = pairSixtySixU w := by
  unfold pairU pairSixtySixU pairSixtySixNum pairSixtySixDen
  norm_num [Real.rpow_natCast]
  have h65 : (1 + w ^ 65 : ℝ) ≠ 0 := by positivity
  have h66 : (1 + w ^ 66 : ℝ) ≠ 0 := by positivity
  field_simp [h65, h66]
  ring

lemma hasDerivAt_pairSixtySixNum (w : ℝ) :
    HasDerivAt pairSixtySixNum (4290 * w ^ 64 - 4290 * w ^ 65) w := by
  unfold pairSixtySixNum
  convert (((hasDerivAt_pow 65 w).const_mul 66).sub
    ((hasDerivAt_pow 66 w).const_mul 65) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtySixDen (w : ℝ) :
    HasDerivAt pairSixtySixDen (w ^ 64 * (65 + 66 * w + 131 * w ^ 66)) w := by
  unfold pairSixtySixDen
  convert ((hasDerivAt_pow 65 w).add_const 1).mul
    ((hasDerivAt_pow 66 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtySixU
      (w ^ 64 * pairSixtySixCritical w / (pairSixtySixDen w) ^ 2) w := by
  have hD := (pairSixtySixDen_pos hw).ne'
  unfold pairSixtySixU
  convert (hasDerivAt_pairSixtySixNum w).div (hasDerivAt_pairSixtySixDen w) hD using 1
  unfold pairSixtySixCritical pairSixtySixNum pairSixtySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtySixU : ContinuousOn pairSixtySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtySixU hw.1).continuousAt.continuousWithinAt

lemma pairSixtySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtySixCritical w = w ^ 66 * pairSixtySixShift (pairSixtySixY w) := by
  unfold pairSixtySixCritical pairSixtySixShift pairSixtySixY
  field_simp [hw]
  ring

lemma pairSixtySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtySixY w = (1 - w) ^ 2 / w := by
  unfold pairSixtySixY
  field_simp [hw]
  ring

lemma pairSixtySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtySixY w := by
  rw [pairSixtySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtySixShift : StrictMonoOn pairSixtySixShift (Ici 0) := by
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
  unfold pairSixtySixShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66]

lemma strictAntiOn_pairSixtySixY : StrictAntiOn pairSixtySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtySixY a - pairSixtySixY b := by
    rw [show pairSixtySixY a - pairSixtySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtySixCritical r = 0) : pairSixtySixShift (pairSixtySixY r) = 0 := by
  have hmul : r ^ 66 * pairSixtySixShift (pairSixtySixY r) = 0 := by
    rw [← pairSixtySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 66 hr.ne')

lemma pairSixtySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtySixCritical r₀ = 0) : 0 < pairSixtySixCritical w := by
  have hy : pairSixtySixY r₀ < pairSixtySixY w :=
    strictAntiOn_pairSixtySixY hw hr₀ h
  have hs : pairSixtySixShift (pairSixtySixY r₀) <
      pairSixtySixShift (pairSixtySixY w) :=
    strictMonoOn_pairSixtySixShift (pairSixtySixY_nonneg hr₀.1)
      (pairSixtySixY_nonneg hw.1) hy
  rw [pairSixtySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 66) hs

lemma pairSixtySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtySixCritical r₀ = 0) : pairSixtySixCritical w < 0 := by
  have hy : pairSixtySixY w < pairSixtySixY r₀ :=
    strictAntiOn_pairSixtySixY hr₀ hw h
  have hs : pairSixtySixShift (pairSixtySixY w) <
      pairSixtySixShift (pairSixtySixY r₀) :=
    strictMonoOn_pairSixtySixShift (pairSixtySixY_nonneg hw.1)
      (pairSixtySixY_nonneg hr₀.1) hy
  rw [pairSixtySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 66) hs

lemma deriv_pairSixtySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtySixCritical r₀ = 0) : 0 < deriv pairSixtySixU w := by
  rw [(hasDerivAt_pairSixtySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 64)
      (pairSixtySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtySixDen_pos hw.1.le))

lemma deriv_pairSixtySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtySixCritical r₀ = 0) : deriv pairSixtySixU w < 0 := by
  rw [(hasDerivAt_pairSixtySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 64)
      (pairSixtySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtySixDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtySixCritical_root :
    ∃ r ∈ Ioo pairSixtySixLower pairSixtySixUpper, pairSixtySixCritical r = 0 := by
  have hcont : ContinuousOn pairSixtySixCritical (Icc pairSixtySixLower pairSixtySixUpper) := by
    unfold pairSixtySixCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtySixCritical pairSixtySixLower := by
    norm_num [pairSixtySixCritical, pairSixtySixLower]
  have hupneg : pairSixtySixCritical pairSixtySixUpper < 0 := by
    norm_num [pairSixtySixCritical, pairSixtySixUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtySixCritical pairSixtySixLower)
      (-pairSixtySixCritical pairSixtySixUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtySixLower, pairSixtySixUpper] : pairSixtySixLower ≤ pairSixtySixUpper)
    hcont.neg hzero
  have hroot : pairSixtySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtySixLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtySixUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtySixLower pairSixtySixUpper,
      pairSixtySixCritical r₀ = 0 ∧
      IsMaxOn pairSixtySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtySixU w < pairSixtySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtySixLower] : (0 : ℝ) < pairSixtySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtySixCapU : ℝ :=
  pairSixtySixNum pairSixtySixUpper / pairSixtySixDen pairSixtySixLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtySixWitnessValue : ℝ :=
  2 * pairSixtySixU pairSixtySixLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtySixCap : ℝ := 2 * pairSixtySixCapU - 1

lemma monotoneOn_pairSixtySixNum : MonotoneOn pairSixtySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtySixNum w).deriv]
    have hw64 : w ^ 65 = w ^ 64 * w := by rw [pow_succ]
    rw [hw64]
    have hfac : (4290 : ℝ) * w ^ 64 - 4290 * (w ^ 64 * w) =
        4290 * (w ^ 64 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 64) (sub_nonneg.mpr hw.2.le))

lemma pairSixtySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtySixDen a ≤ pairSixtySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtySixDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtySixLower pairSixtySixUpper,
      pairSixtySixCritical r₀ = 0 ∧
      IsMaxOn pairSixtySixU (Icc 0 1) r₀ ∧
      pairSixtySixWitnessValue < 2 * pairSixtySixU r₀ - 1 ∧
      2 * pairSixtySixU r₀ - 1 ≤ pairSixtySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtySixLower] : (0 : ℝ) ≤ pairSixtySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtySixUpper] : pairSixtySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtySixLower
      (by constructor <;> norm_num [pairSixtySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtySixWitnessValue]
    linarith
  · have hN : pairSixtySixNum r₀ ≤ pairSixtySixNum pairSixtySixUpper :=
      monotoneOn_pairSixtySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtySixUpper]) hr₀.2.le
    have hD : pairSixtySixDen pairSixtySixLower ≤ pairSixtySixDen r₀ :=
      pairSixtySixDen_mono (by norm_num [pairSixtySixLower]) hr₀.1.le
    have hDr : 0 < pairSixtySixDen r₀ := pairSixtySixDen_pos hr₀0
    have hDl : 0 < pairSixtySixDen pairSixtySixLower :=
      pairSixtySixDen_pos (by norm_num [pairSixtySixLower])
    have hU0 : (0 : ℝ) ≤ pairSixtySixUpper := by norm_num [pairSixtySixUpper]
    have hU1 : pairSixtySixUpper ≤ 1 := by norm_num [pairSixtySixUpper]
    have hNu : 0 ≤ pairSixtySixNum pairSixtySixUpper := by
      have hw65 : 0 ≤ pairSixtySixUpper ^ 65 := pow_nonneg hU0 65
      have hlin : 0 ≤ 66 - 65 * pairSixtySixUpper := by nlinarith
      have hprod : 0 ≤ pairSixtySixUpper ^ 65 * (66 - 65 * pairSixtySixUpper) :=
        mul_nonneg hw65 hlin
      have hid : pairSixtySixNum pairSixtySixUpper =
          1 + pairSixtySixUpper ^ 65 * (66 - 65 * pairSixtySixUpper) := by
        unfold pairSixtySixNum
        ring
      linarith

    have hvalue : pairSixtySixU r₀ ≤ pairSixtySixCapU := by
      unfold pairSixtySixU pairSixtySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtySixCap]
    linarith

lemma pairSixtySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtySixU w ≤ pairSixtySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtySix_maximizer_value_bounds
  have h := hmax hw
  change pairSixtySixU w ≤ pairSixtySixU r₀ at h
  dsimp [pairSixtySixCap] at hup
  dsimp [pairSixtySixCapU] at hup ⊢
  linarith

lemma one_le_pairSixtySixCap : (1 : ℝ) ≤ pairSixtySixCap := by
  norm_num [pairSixtySixCap, pairSixtySixCapU, pairSixtySixNum, pairSixtySixDen,
    pairSixtySixLower, pairSixtySixUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtySixU w) : pairValue 65 w = 2 * pairSixtySixU w - 1 := by
  have hlower := pairU_lower (s := 65) (w := w) (by norm_num) hw hw1
  rw [pairSixtySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtySixU w ≤ 1) : pairValue 65 w = 1 := by
  have hlower := pairU_lower (s := 65) (w := w) (by norm_num) hw hw1
  rw [pairSixtySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-six two-action scalar value is at most the cap. -/
lemma pairValue_sixtySix_le_pairSixtySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 65 w ≤ pairSixtySixCap := by
  have huCap : pairSixtySixU w ≤ pairSixtySixCapU :=
    pairSixtySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtySixU w
  · rw [pairValue_sixtySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtySixCap]
    linarith
  · rw [pairValue_sixtySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtySixCap

lemma one_le_pairSixtySixU_lower : 1 ≤ pairSixtySixU pairSixtySixLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtySixLower := by norm_num [pairSixtySixLower]
  have hLle : pairSixtySixLower ≤ 27 / 28 := by norm_num [pairSixtySixLower]
  have hL66 : pairSixtySixLower ^ 66 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 65 - 66 * pairSixtySixLower - pairSixtySixLower ^ 66 := by
    nlinarith [hLle, hL66]
  have hnon : 0 ≤ pairSixtySixLower ^ 65 *
      (65 - 66 * pairSixtySixLower - pairSixtySixLower ^ 66) :=
    mul_nonneg (pow_nonneg hL0 65) hpos
  have hden : 0 < pairSixtySixDen pairSixtySixLower := pairSixtySixDen_pos hL0
  rw [pairSixtySixU, le_div_iff₀ hden]
  unfold pairSixtySixNum pairSixtySixDen
  have hid : (1 + 66 * pairSixtySixLower ^ 65 - 65 * pairSixtySixLower ^ 66) -
      (1 + pairSixtySixLower ^ 65) * (1 + pairSixtySixLower ^ 66) =
      pairSixtySixLower ^ 65 *
        (65 - 66 * pairSixtySixLower - pairSixtySixLower ^ 66) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtySix_lower_eq_witness :
    pairValue 65 pairSixtySixLower = pairSixtySixWitnessValue := by
  rw [pairValue_sixtySix_eq_two_mul_sub_one
    (by norm_num [pairSixtySixLower]) (by norm_num [pairSixtySixLower])
    one_le_pairSixtySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtySixWitnessValue_le_sharpMenuConstant :
    pairSixtySixWitnessValue ≤ sharpMenuConstant 2 66 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 66) (w := pairSixtySixLower)
    (by norm_num) (by norm_num [pairSixtySixLower]) (by norm_num [pairSixtySixLower])
  have hsub : (66 : ℝ) - 1 = 65 := by norm_num
  rw [hsub, pairValue_sixtySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtySix_le_pairSixtySixCap :
    sharpMenuConstant 2 66 ≤ pairSixtySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 66)]
  apply csSup_le (fixedPairValueSet_nonempty 66)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (66 : ℝ) - 1 = 65 := by norm_num
  rw [hsub]
  exact pairValue_sixtySix_le_pairSixtySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-six menus. -/
lemma universalMenuBound_two_sixtySix_pairSixtySixCap :
    UniversalMenuBound 2 66 pairSixtySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtySix_le_pairSixtySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtySix_pairSixtySixCap :
    MenuMeanBound (Fin 2) 2 66 pairSixtySixCap :=
  universalMenuBound_two_sixtySix_pairSixtySixCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-six sharp constant. -/
theorem sharpMenuConstant_two_sixtySix_bracket :
    pairSixtySixWitnessValue ≤ sharpMenuConstant 2 66 ∧
      sharpMenuConstant 2 66 ≤ pairSixtySixCap :=
  ⟨pairSixtySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtySix_le_pairSixtySixCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtySixCompactWitness : ℝ :=
  11996684051072791286945520568039892053462121870523820773038865538306410298331262913529367223603045571 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtySixCompactCap : ℝ :=
  11996684051072791286945520568039892053462121870523820773038865538306410298331262913529367223603045572 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtySixCompactWitness_le_witness :
    pairSixtySixCompactWitness ≤ pairSixtySixWitnessValue := by
  norm_num [pairSixtySixCompactWitness, pairSixtySixWitnessValue, pairSixtySixU,
    pairSixtySixNum, pairSixtySixDen, pairSixtySixLower]

lemma pairSixtySixCap_le_compactCap :
    pairSixtySixCap ≤ pairSixtySixCompactCap := by
  norm_num [pairSixtySixCompactCap, pairSixtySixCap, pairSixtySixCapU,
    pairSixtySixNum, pairSixtySixDen, pairSixtySixLower, pairSixtySixUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtySix_compact_bracket :
    pairSixtySixCompactWitness ≤ sharpMenuConstant 2 66 ∧
      sharpMenuConstant 2 66 ≤ pairSixtySixCompactCap := by
  constructor
  · exact pairSixtySixCompactWitness_le_witness.trans
      pairSixtySixWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtySix_le_pairSixtySixCap.trans
      pairSixtySixCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtySix_compactCap :
    UniversalMenuBound 2 66 pairSixtySixCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtySix_le_pairSixtySixCap.trans
      pairSixtySixCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtySix_compactCap :
    MenuMeanBound (Fin 2) 2 66 pairSixtySixCompactCap :=
  universalMenuBound_two_sixtySix_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSixtySix_compact_bracket_width :
    pairSixtySixCompactCap - pairSixtySixCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtySixCompactCap, pairSixtySixCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtySix_compact_bracket_width_certificate :
    0 < pairSixtySixCompactCap - pairSixtySixCompactWitness ∧
      pairSixtySixCompactCap - pairSixtySixCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtySix_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtySixM1
