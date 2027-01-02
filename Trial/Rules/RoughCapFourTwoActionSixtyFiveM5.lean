import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-five bracket

At exponent sixty-five the fixed-pair scalar value is `pairValue 64 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 65*w^64 - 64*w^65) / ((1 + w^64) * (1 + w^65))`.
The derivative numerator is `w^63 * Q w`, where
`Q w = 4096*w^130 - 4225*w^129 - 258*w^65 - 4225*w + 4096`.
With `y = w + 1/w - 2`, the identity `Q w = w^65 * pairSixtyFiveShift y`
reduces the sign classification to a strictly increasing degree-sixty-five
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyFiveM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-five two-action first coefficient. -/
noncomputable def pairSixtyFiveNum (w : ℝ) : ℝ := 1 + 65 * w ^64 - 64 * w ^65

/-- Denominator of the fixed exponent-sixty-five two-action first coefficient. -/
noncomputable def pairSixtyFiveDen (w : ℝ) : ℝ := (1 + w ^64) * (1 + w ^65)

/-- The first coefficient at `pairU 64 w`, as a rational function. -/
noncomputable def pairSixtyFiveU (w : ℝ) : ℝ := pairSixtyFiveNum w / pairSixtyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyFiveCritical (w : ℝ) : ℝ :=
  4096 * w ^130 - 4225 * w ^129 - 258 * w ^65 - 4225 * w + 4096

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-five polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-516`. -/
noncomputable def pairSixtyFiveShift (y : ℝ) : ℝ :=
    4096 * y ^65 +
    528255 * y ^64 +
    33271680 * y ^63 +
    1363960000 * y ^62 +
    40924166400 * y ^61 +
    958151347296 * y ^60 +
    18225604517120 * y ^59 +
    289560156462720 * y ^58 +
    3920418647308800 * y ^57 +
    45926848806295600 * y ^56 +
    471076845766735104 * y ^55 +
    4270889733199040640 * y ^54 +
    34489449166211120640 * y ^53 +
    249658820013982075200 * y ^52 +
    1628513749841539392000 * y ^51 +
    9614859460731104116992 * y ^50 +
    51573293477282606515200 * y ^49 +
    252122934243339433474200 * y ^48 +
    1126345636847121154464000 * y ^47 +
    4608832016635000946064000 * y ^46 +
    17306281674860367262993920 * y ^45 +
    59732269092433825320596800 * y ^44 +
    189751542068031469438348800 * y ^43 +
    555397033802196489173088000 * y ^42 +
    1499120448962026295979392000 * y ^41 +
    3733934258252166996710670624 * y ^40 +
    8586025272034626165048875520 * y ^39 +
    18231889576903247865778878720 * y ^38 +
    35754269478769701269714304000 * y ^37 +
    64751529984204860335870531200 * y ^36 +
    108266800610819416693188891648 * y ^35 +
    167066620351610064929785244160 * y ^34 +
    237786792352994519156545320960 * y ^33 +
    311940355853700492252889857900 * y ^32 +
    376833171317922815768596396800 * y ^31 +
    418746793959545477080730654592 * y ^30 +
    427493328155462321182404549120 * y ^29 +
    400357871598674644466423901120 * y ^28 +
    343386868427713145351318745600 * y ^27 +
    269223432347171548870116768000 * y ^26 +
    192534078899244660027923506176 * y ^25 +
    125292121050125145424213432800 * y ^24 +
    73992748292042207678238988800 * y ^23 +
    39535679830068768963236256000 * y ^22 +
    19048002607204000732987776000 * y ^21 +
    8243552239451064761665265280 * y ^20 +
    3190964501720188284132787200 * y ^19 +
    1099441179728362168704115200 * y ^18 +
    335341536300589768232192000 * y ^17 +
    89984025126577260831438000 * y ^16 +
    21091951746124978876405248 * y ^15 +
    4283379556285885065936640 * y ^14 +
    746538448755581904983040 * y ^13 +
    110430112309715545776000 * y ^12 +
    13682923006725697254400 * y ^11 +
    1397876999065490151936 * y ^10 +
    115501904684689336320 * y ^9 +
    7535486106073481920 * y ^8 +
    376434468630604800 * y ^7 +
    13823864667225600 * y ^6 +
    352608721946624 * y ^5 +
    5737967389440 * y ^4 +
    51568957440 * y ^3 +
    186035200 * y ^2 +
    (-516)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyFiveLower : ℝ :=
  963483339577112803053942364744501972515729557763837458725346842370005190894497732301274574995258239629810 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyFiveUpper : ℝ :=
  963483339577112803053942364744501972515729557763837458725346842370005190894497732301274574995258239629811 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyFiveDen w := by
  unfold pairSixtyFiveDen
  positivity

lemma pairSixtyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 64 w = pairSixtyFiveU w := by
  unfold pairU pairSixtyFiveU pairSixtyFiveNum pairSixtyFiveDen
  norm_num [Real.rpow_natCast]
  have h64 : (1 + w ^ 64 : ℝ) ≠ 0 := by positivity
  have h65 : (1 + w ^ 65 : ℝ) ≠ 0 := by positivity
  field_simp [h64, h65]
  ring

lemma hasDerivAt_pairSixtyFiveNum (w : ℝ) :
    HasDerivAt pairSixtyFiveNum (4160 * w ^ 63 - 4160 * w ^ 64) w := by
  unfold pairSixtyFiveNum
  convert (((hasDerivAt_pow 64 w).const_mul 65).sub
    ((hasDerivAt_pow 65 w).const_mul 64) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyFiveDen (w : ℝ) :
    HasDerivAt pairSixtyFiveDen (w ^ 63 * (64 + 65 * w + 129 * w ^ 65)) w := by
  unfold pairSixtyFiveDen
  convert ((hasDerivAt_pow 64 w).add_const 1).mul
    ((hasDerivAt_pow 65 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyFiveU
      (w ^ 63 * pairSixtyFiveCritical w / (pairSixtyFiveDen w) ^ 2) w := by
  have hD := (pairSixtyFiveDen_pos hw).ne'
  unfold pairSixtyFiveU
  convert (hasDerivAt_pairSixtyFiveNum w).div (hasDerivAt_pairSixtyFiveDen w) hD using 1
  unfold pairSixtyFiveCritical pairSixtyFiveNum pairSixtyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyFiveU : ContinuousOn pairSixtyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyFiveCritical w = w ^ 65 * pairSixtyFiveShift (pairSixtyFiveY w) := by
  unfold pairSixtyFiveCritical pairSixtyFiveShift pairSixtyFiveY
  field_simp [hw]
  ring

lemma pairSixtyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyFiveY
  field_simp [hw]
  ring

lemma pairSixtyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyFiveY w := by
  rw [pairSixtyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyFiveShift : StrictMonoOn pairSixtyFiveShift (Ici 0) := by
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
  unfold pairSixtyFiveShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65]

lemma strictAntiOn_pairSixtyFiveY : StrictAntiOn pairSixtyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyFiveY a - pairSixtyFiveY b := by
    rw [show pairSixtyFiveY a - pairSixtyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyFiveCritical r = 0) : pairSixtyFiveShift (pairSixtyFiveY r) = 0 := by
  have hmul : r ^ 65 * pairSixtyFiveShift (pairSixtyFiveY r) = 0 := by
    rw [← pairSixtyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 65 hr.ne')

lemma pairSixtyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyFiveCritical r₀ = 0) : 0 < pairSixtyFiveCritical w := by
  have hy : pairSixtyFiveY r₀ < pairSixtyFiveY w :=
    strictAntiOn_pairSixtyFiveY hw hr₀ h
  have hs : pairSixtyFiveShift (pairSixtyFiveY r₀) <
      pairSixtyFiveShift (pairSixtyFiveY w) :=
    strictMonoOn_pairSixtyFiveShift (pairSixtyFiveY_nonneg hr₀.1)
      (pairSixtyFiveY_nonneg hw.1) hy
  rw [pairSixtyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 65) hs

lemma pairSixtyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyFiveCritical r₀ = 0) : pairSixtyFiveCritical w < 0 := by
  have hy : pairSixtyFiveY w < pairSixtyFiveY r₀ :=
    strictAntiOn_pairSixtyFiveY hr₀ hw h
  have hs : pairSixtyFiveShift (pairSixtyFiveY w) <
      pairSixtyFiveShift (pairSixtyFiveY r₀) :=
    strictMonoOn_pairSixtyFiveShift (pairSixtyFiveY_nonneg hw.1)
      (pairSixtyFiveY_nonneg hr₀.1) hy
  rw [pairSixtyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 65) hs

lemma deriv_pairSixtyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyFiveCritical r₀ = 0) : 0 < deriv pairSixtyFiveU w := by
  rw [(hasDerivAt_pairSixtyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 63)
      (pairSixtyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyFiveDen_pos hw.1.le))

lemma deriv_pairSixtyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyFiveCritical r₀ = 0) : deriv pairSixtyFiveU w < 0 := by
  rw [(hasDerivAt_pairSixtyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 63)
      (pairSixtyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyFiveCritical_root :
    ∃ r ∈ Ioo pairSixtyFiveLower pairSixtyFiveUpper, pairSixtyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyFiveCritical (Icc pairSixtyFiveLower pairSixtyFiveUpper) := by
    unfold pairSixtyFiveCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyFiveCritical pairSixtyFiveLower := by
    norm_num [pairSixtyFiveCritical, pairSixtyFiveLower]
  have hupneg : pairSixtyFiveCritical pairSixtyFiveUpper < 0 := by
    norm_num [pairSixtyFiveCritical, pairSixtyFiveUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyFiveCritical pairSixtyFiveLower)
      (-pairSixtyFiveCritical pairSixtyFiveUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyFiveLower, pairSixtyFiveUpper] : pairSixtyFiveLower ≤ pairSixtyFiveUpper)
    hcont.neg hzero
  have hroot : pairSixtyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyFiveLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyFiveUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyFiveLower pairSixtyFiveUpper,
      pairSixtyFiveCritical r₀ = 0 ∧
      IsMaxOn pairSixtyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyFiveU w < pairSixtyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyFiveLower] : (0 : ℝ) < pairSixtyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyFiveCapU : ℝ :=
  pairSixtyFiveNum pairSixtyFiveUpper / pairSixtyFiveDen pairSixtyFiveLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyFiveWitnessValue : ℝ :=
  2 * pairSixtyFiveU pairSixtyFiveLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyFiveCap : ℝ := 2 * pairSixtyFiveCapU - 1

lemma monotoneOn_pairSixtyFiveNum : MonotoneOn pairSixtyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyFiveNum w).deriv]
    have hw63 : w ^ 64 = w ^ 63 * w := by rw [pow_succ]
    rw [hw63]
    have hfac : (4160 : ℝ) * w ^ 63 - 4160 * (w ^ 63 * w) =
        4160 * (w ^ 63 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 63) (sub_nonneg.mpr hw.2.le))

lemma pairSixtyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyFiveDen a ≤ pairSixtyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyFiveDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyFiveLower pairSixtyFiveUpper,
      pairSixtyFiveCritical r₀ = 0 ∧
      IsMaxOn pairSixtyFiveU (Icc 0 1) r₀ ∧
      pairSixtyFiveWitnessValue < 2 * pairSixtyFiveU r₀ - 1 ∧
      2 * pairSixtyFiveU r₀ - 1 ≤ pairSixtyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyFiveLower] : (0 : ℝ) ≤ pairSixtyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyFiveUpper] : pairSixtyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyFiveLower
      (by constructor <;> norm_num [pairSixtyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyFiveWitnessValue]
    linarith
  · have hN : pairSixtyFiveNum r₀ ≤ pairSixtyFiveNum pairSixtyFiveUpper :=
      monotoneOn_pairSixtyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyFiveUpper]) hr₀.2.le
    have hD : pairSixtyFiveDen pairSixtyFiveLower ≤ pairSixtyFiveDen r₀ :=
      pairSixtyFiveDen_mono (by norm_num [pairSixtyFiveLower]) hr₀.1.le
    have hDr : 0 < pairSixtyFiveDen r₀ := pairSixtyFiveDen_pos hr₀0
    have hDl : 0 < pairSixtyFiveDen pairSixtyFiveLower :=
      pairSixtyFiveDen_pos (by norm_num [pairSixtyFiveLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyFiveUpper := by norm_num [pairSixtyFiveUpper]
    have hU1 : pairSixtyFiveUpper ≤ 1 := by norm_num [pairSixtyFiveUpper]
    have hNu : 0 ≤ pairSixtyFiveNum pairSixtyFiveUpper := by
      have hw64 : 0 ≤ pairSixtyFiveUpper ^ 64 := pow_nonneg hU0 64
      have hlin : 0 ≤ 65 - 64 * pairSixtyFiveUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyFiveUpper ^ 64 * (65 - 64 * pairSixtyFiveUpper) :=
        mul_nonneg hw64 hlin
      have hid : pairSixtyFiveNum pairSixtyFiveUpper =
          1 + pairSixtyFiveUpper ^ 64 * (65 - 64 * pairSixtyFiveUpper) := by
        unfold pairSixtyFiveNum
        ring
      linarith

    have hvalue : pairSixtyFiveU r₀ ≤ pairSixtyFiveCapU := by
      unfold pairSixtyFiveU pairSixtyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyFiveCap]
    linarith

lemma pairSixtyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyFiveU w ≤ pairSixtyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyFive_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyFiveU w ≤ pairSixtyFiveU r₀ at h
  dsimp [pairSixtyFiveCap] at hup
  dsimp [pairSixtyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyFiveCap : (1 : ℝ) ≤ pairSixtyFiveCap := by
  norm_num [pairSixtyFiveCap, pairSixtyFiveCapU, pairSixtyFiveNum, pairSixtyFiveDen,
    pairSixtyFiveLower, pairSixtyFiveUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyFiveU w) : pairValue 64 w = 2 * pairSixtyFiveU w - 1 := by
  have hlower := pairU_lower (s := 64) (w := w) (by norm_num) hw hw1
  rw [pairSixtyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyFiveU w ≤ 1) : pairValue 64 w = 1 := by
  have hlower := pairU_lower (s := 64) (w := w) (by norm_num) hw hw1
  rw [pairSixtyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-five two-action scalar value is at most the cap. -/
lemma pairValue_sixtyFive_le_pairSixtyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 64 w ≤ pairSixtyFiveCap := by
  have huCap : pairSixtyFiveU w ≤ pairSixtyFiveCapU :=
    pairSixtyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyFiveU w
  · rw [pairValue_sixtyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyFiveCap]
    linarith
  · rw [pairValue_sixtyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyFiveCap

lemma one_le_pairSixtyFiveU_lower : 1 ≤ pairSixtyFiveU pairSixtyFiveLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyFiveLower := by norm_num [pairSixtyFiveLower]
  have hLle : pairSixtyFiveLower ≤ 27 / 28 := by norm_num [pairSixtyFiveLower]
  have hL65 : pairSixtyFiveLower ^ 65 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 64 - 65 * pairSixtyFiveLower - pairSixtyFiveLower ^ 65 := by
    nlinarith [hLle, hL65]
  have hnon : 0 ≤ pairSixtyFiveLower ^ 64 *
      (64 - 65 * pairSixtyFiveLower - pairSixtyFiveLower ^ 65) :=
    mul_nonneg (pow_nonneg hL0 64) hpos
  have hden : 0 < pairSixtyFiveDen pairSixtyFiveLower := pairSixtyFiveDen_pos hL0
  rw [pairSixtyFiveU, le_div_iff₀ hden]
  unfold pairSixtyFiveNum pairSixtyFiveDen
  have hid : (1 + 65 * pairSixtyFiveLower ^ 64 - 64 * pairSixtyFiveLower ^ 65) -
      (1 + pairSixtyFiveLower ^ 64) * (1 + pairSixtyFiveLower ^ 65) =
      pairSixtyFiveLower ^ 64 *
        (64 - 65 * pairSixtyFiveLower - pairSixtyFiveLower ^ 65) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyFive_lower_eq_witness :
    pairValue 64 pairSixtyFiveLower = pairSixtyFiveWitnessValue := by
  rw [pairValue_sixtyFive_eq_two_mul_sub_one
    (by norm_num [pairSixtyFiveLower]) (by norm_num [pairSixtyFiveLower])
    one_le_pairSixtyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyFiveWitnessValue_le_sharpMenuConstant :
    pairSixtyFiveWitnessValue ≤ sharpMenuConstant 2 65 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 65) (w := pairSixtyFiveLower)
    (by norm_num) (by norm_num [pairSixtyFiveLower]) (by norm_num [pairSixtyFiveLower])
  have hsub : (65 : ℝ) - 1 = 64 := by norm_num
  rw [hsub, pairValue_sixtyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyFive_le_pairSixtyFiveCap :
    sharpMenuConstant 2 65 ≤ pairSixtyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 65)]
  apply csSup_le (fixedPairValueSet_nonempty 65)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (65 : ℝ) - 1 = 64 := by norm_num
  rw [hsub]
  exact pairValue_sixtyFive_le_pairSixtyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-five menus. -/
lemma universalMenuBound_two_sixtyFive_pairSixtyFiveCap :
    UniversalMenuBound 2 65 pairSixtyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyFive_le_pairSixtyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyFive_pairSixtyFiveCap :
    MenuMeanBound (Fin 2) 2 65 pairSixtyFiveCap :=
  universalMenuBound_two_sixtyFive_pairSixtyFiveCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-five sharp constant. -/
theorem sharpMenuConstant_two_sixtyFive_bracket :
    pairSixtyFiveWitnessValue ≤ sharpMenuConstant 2 65 ∧
      sharpMenuConstant 2 65 ≤ pairSixtyFiveCap :=
  ⟨pairSixtyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyFive_le_pairSixtyFiveCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyFiveCompactWitness : ℝ :=
  11996680852762994012774525747085266915395710604789497703314289316932329355085039968880508326969122477 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyFiveCompactCap : ℝ :=
  11996680852762994012774525747085266915395710604789497703314289316932329355085039968880508326969122478 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyFiveCompactWitness_le_witness :
    pairSixtyFiveCompactWitness ≤ pairSixtyFiveWitnessValue := by
  norm_num [pairSixtyFiveCompactWitness, pairSixtyFiveWitnessValue, pairSixtyFiveU,
    pairSixtyFiveNum, pairSixtyFiveDen, pairSixtyFiveLower]

lemma pairSixtyFiveCap_le_compactCap :
    pairSixtyFiveCap ≤ pairSixtyFiveCompactCap := by
  norm_num [pairSixtyFiveCompactCap, pairSixtyFiveCap, pairSixtyFiveCapU,
    pairSixtyFiveNum, pairSixtyFiveDen, pairSixtyFiveLower, pairSixtyFiveUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyFive_compact_bracket :
    pairSixtyFiveCompactWitness ≤ sharpMenuConstant 2 65 ∧
      sharpMenuConstant 2 65 ≤ pairSixtyFiveCompactCap := by
  constructor
  · exact pairSixtyFiveCompactWitness_le_witness.trans
      pairSixtyFiveWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyFive_le_pairSixtyFiveCap.trans
      pairSixtyFiveCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyFive_compactCap :
    UniversalMenuBound 2 65 pairSixtyFiveCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyFive_le_pairSixtyFiveCap.trans
      pairSixtyFiveCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyFive_compactCap :
    MenuMeanBound (Fin 2) 2 65 pairSixtyFiveCompactCap :=
  universalMenuBound_two_sixtyFive_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSixtyFive_compact_bracket_width :
    pairSixtyFiveCompactCap - pairSixtyFiveCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyFiveCompactCap, pairSixtyFiveCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtyFive_compact_bracket_width_certificate :
    0 < pairSixtyFiveCompactCap - pairSixtyFiveCompactWitness ∧
      pairSixtyFiveCompactCap - pairSixtyFiveCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyFive_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyFiveM5
