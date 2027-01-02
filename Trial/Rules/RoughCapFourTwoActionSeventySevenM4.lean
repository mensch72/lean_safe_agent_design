import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-seven bracket

At exponent seventy-seven the fixed-pair scalar value is `pairValue 76 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 77*w^76 - 76*w^77) / ((1 + w^76) * (1 + w^77))`.
The derivative numerator is `w^75 * Q w`, where
`Q w = 5776*w^154 - 5929*w^153 - 306*w^77 - 5929*w + 5776`.
With `y = w + 1/w - 2`, the identity `Q w = w^77 * pairSeventySevenShift y`
reduces the sign classification to a strictly increasing degree-seventy-seven
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventySevenM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-seven two-action first coefficient. -/
noncomputable def pairSeventySevenNum (w : ℝ) : ℝ := 1 + 77 * w ^76 - 76 * w ^77

/-- Denominator of the fixed exponent-seventy-seven two-action first coefficient. -/
noncomputable def pairSeventySevenDen (w : ℝ) : ℝ := (1 + w ^76) * (1 + w ^77)

/-- The first coefficient at `pairU 76 w`, as a rational function. -/
noncomputable def pairSeventySevenU (w : ℝ) : ℝ := pairSeventySevenNum w / pairSeventySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventySevenCritical (w : ℝ) : ℝ :=
  5776 * w ^154 - 5929 * w ^153 - 306 * w ^77 - 5929 * w + 5776

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-seven polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-612`. -/
noncomputable def pairSeventySevenShift (y : ℝ) : ℝ :=
    5776 * y ^77 +
    883575 * y ^76 +
    66256344 * y ^75 +
    3246262404 * y ^74 +
    116876190816 * y ^73 +
    3297167720154 * y ^72 +
    75894564826080 * y ^71 +
    1465609552829136 * y ^70 +
    24230532347173152 * y ^69 +
    348275959799710943 * y ^68 +
    4404831197650534728 * y ^67 +
    49496455634717620620 * y ^66 +
    498064498031227260672 * y ^65 +
    4517600642298866012814 * y ^64 +
    37138967964852955888896 * y ^63 +
    278021376595235136124800 * y ^62 +
    1902768054847968602448000 * y ^61 +
    11946590682773046698752200 * y ^60 +
    69014746928227301372494400 * y ^59 +
    367788572860694591899893600 * y ^58 +
    1812114334981224692869651200 * y ^57 +
    8270853480452145866477766000 * y ^56 +
    35029055108983522681539244800 * y ^55 +
    137866429147192859893705833600 * y ^54 +
    504885132804945857250052166400 * y ^53 +
    1722283340949948419175763889505 * y ^52 +
    5477695973995512958934805639000 * y ^51 +
    16255908126284461790972204685220 * y ^50 +
    45042609572072164682623858113216 * y ^49 +
    116589191635553079122821958284314 * y ^48 +
    282024434497764099369234088332096 * y ^47 +
    637720968242449469172412790615520 * y ^46 +
    1348232309627723978765515121978064 * y ^45 +
    2665126574868439910503939241637423 * y ^44 +
    4925776709710978342677595276569432 * y ^43 +
    8510922043511341629677747494180932 * y ^42 +
    13744272690654129627802852599872480 * y ^41 +
    20737936330624792815277232827153818 * y ^40 +
    29222688430222673487748519836702816 * y ^39 +
    38437414283335363234808648667943824 * y ^38 +
    47161907503829326332113936299103520 * y ^37 +
    53939834081911843844444335172712825 * y ^36 +
    57456485151124187993596745772500280 * y ^35 +
    56945586172352221889686514790939060 * y ^34 +
    52456661480776752936419088915008640 * y ^33 +
    44857326455301571328538931550970930 * y ^32 +
    35560827673207049769304827308630400 * y ^31 +
    26095547019550400137814899301190720 * y ^30 +
    17696980162683604691161828261727040 * y ^29 +
    11070782709698530513725660982691460 * y ^28 +
    6375751739609193265294145497978656 * y ^27 +
    3372852430788733461477805210868400 * y ^26 +
    1634998564469469210633201417070464 * y ^25 +
    724309505564894575622491351037112 * y ^24 +
    292367551360601567830442026827648 * y ^23 +
    107178423491696324452600058240832 * y ^22 +
    35553260615451547419931150535040 * y ^21 +
    10628943538161035530750250212038 * y ^20 +
    2850900129444664033847234940816 * y ^19 +
    682596214428680928567301854744 * y ^18 +
    145067886178391392788496788864 * y ^17 +
    27190535063060485796400580860 * y ^16 +
    4462036523168900233255479936 * y ^15 +
    635747456248932497330807232 * y ^14 +
    77888679276824703108592848 * y ^13 +
    8113404091335906573811755 * y ^12 +
    709065428329916789959800 * y ^11 +
    51167893977712495880820 * y ^10 +
    2990203723418800220640 * y ^9 +
    138134411136194575410 * y ^8 +
    4890915958596513120 * y ^7 +
    127411356988515600 * y ^6 +
    2307036916664480 * y ^5 +
    26665238334735 * y ^4 +
    170287757640 * y ^3 +
    436635276 * y ^2 +
    (-612)

noncomputable def pairSeventySevenLower : ℝ :=
  969122172449606014331346162235010140868966303818040477597991989447814919397501157467158036481595482967479 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventySevenUpper : ℝ :=
  969122172449606014331346162235010140868966303818040477597991989447814919397501157467158036481595482967480 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventySevenDen w := by
  unfold pairSeventySevenDen
  positivity

lemma pairSeventySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 76 w = pairSeventySevenU w := by
  unfold pairU pairSeventySevenU pairSeventySevenNum pairSeventySevenDen
  norm_num [Real.rpow_natCast]
  have h76 : (1 + w ^ 76 : ℝ) ≠ 0 := by positivity
  have h77 : (1 + w ^ 77 : ℝ) ≠ 0 := by positivity
  field_simp [h76, h77]
  ring

lemma hasDerivAt_pairSeventySevenNum (w : ℝ) :
    HasDerivAt pairSeventySevenNum (5852 * w ^ 75 - 5852 * w ^ 76) w := by
  unfold pairSeventySevenNum
  convert (((hasDerivAt_pow 76 w).const_mul 77).sub
    ((hasDerivAt_pow 77 w).const_mul 76) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventySevenDen (w : ℝ) :
    HasDerivAt pairSeventySevenDen (w ^ 75 * (76 + 77 * w + 153 * w ^ 77)) w := by
  unfold pairSeventySevenDen
  convert ((hasDerivAt_pow 76 w).add_const 1).mul
    ((hasDerivAt_pow 77 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventySevenU
      (w ^ 75 * pairSeventySevenCritical w / (pairSeventySevenDen w) ^ 2) w := by
  have hD := (pairSeventySevenDen_pos hw).ne'
  unfold pairSeventySevenU
  convert (hasDerivAt_pairSeventySevenNum w).div (hasDerivAt_pairSeventySevenDen w) hD using 1
  unfold pairSeventySevenCritical pairSeventySevenNum pairSeventySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventySevenU : ContinuousOn pairSeventySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventySevenU hw.1).continuousAt.continuousWithinAt

lemma pairSeventySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventySevenCritical w = w ^ 77 * pairSeventySevenShift (pairSeventySevenY w) := by
  unfold pairSeventySevenCritical pairSeventySevenShift pairSeventySevenY
  field_simp [hw]
  ring

lemma pairSeventySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventySevenY w = (1 - w) ^ 2 / w := by
  unfold pairSeventySevenY
  field_simp [hw]
  ring

lemma pairSeventySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventySevenY w := by
  rw [pairSeventySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventySevenShift : StrictMonoOn pairSeventySevenShift (Ici 0) := by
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
  unfold pairSeventySevenShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77]

lemma strictAntiOn_pairSeventySevenY : StrictAntiOn pairSeventySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventySevenY a - pairSeventySevenY b := by
    rw [show pairSeventySevenY a - pairSeventySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventySevenCritical r = 0) : pairSeventySevenShift (pairSeventySevenY r) = 0 := by
  have hmul : r ^ 77 * pairSeventySevenShift (pairSeventySevenY r) = 0 := by
    rw [← pairSeventySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 77 hr.ne')

lemma pairSeventySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventySevenCritical r₀ = 0) : 0 < pairSeventySevenCritical w := by
  have hy : pairSeventySevenY r₀ < pairSeventySevenY w :=
    strictAntiOn_pairSeventySevenY hw hr₀ h
  have hs : pairSeventySevenShift (pairSeventySevenY r₀) <
      pairSeventySevenShift (pairSeventySevenY w) :=
    strictMonoOn_pairSeventySevenShift (pairSeventySevenY_nonneg hr₀.1)
      (pairSeventySevenY_nonneg hw.1) hy
  rw [pairSeventySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 77) hs

lemma pairSeventySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventySevenCritical r₀ = 0) : pairSeventySevenCritical w < 0 := by
  have hy : pairSeventySevenY w < pairSeventySevenY r₀ :=
    strictAntiOn_pairSeventySevenY hr₀ hw h
  have hs : pairSeventySevenShift (pairSeventySevenY w) <
      pairSeventySevenShift (pairSeventySevenY r₀) :=
    strictMonoOn_pairSeventySevenShift (pairSeventySevenY_nonneg hw.1)
      (pairSeventySevenY_nonneg hr₀.1) hy
  rw [pairSeventySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 77) hs

lemma deriv_pairSeventySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventySevenCritical r₀ = 0) : 0 < deriv pairSeventySevenU w := by
  rw [(hasDerivAt_pairSeventySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 75)
      (pairSeventySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventySevenDen_pos hw.1.le))

lemma deriv_pairSeventySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventySevenCritical r₀ = 0) : deriv pairSeventySevenU w < 0 := by
  rw [(hasDerivAt_pairSeventySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 75)
      (pairSeventySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventySevenCritical_root :
    ∃ r ∈ Ioo pairSeventySevenLower pairSeventySevenUpper, pairSeventySevenCritical r = 0 := by
  have hcont : ContinuousOn pairSeventySevenCritical (Icc pairSeventySevenLower pairSeventySevenUpper) := by
    unfold pairSeventySevenCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventySevenCritical pairSeventySevenLower := by
    norm_num [pairSeventySevenCritical, pairSeventySevenLower]
  have hupneg : pairSeventySevenCritical pairSeventySevenUpper < 0 := by
    norm_num [pairSeventySevenCritical, pairSeventySevenUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventySevenCritical pairSeventySevenLower)
      (-pairSeventySevenCritical pairSeventySevenUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventySevenLower, pairSeventySevenUpper] : pairSeventySevenLower ≤ pairSeventySevenUpper)
    hcont.neg hzero
  have hroot : pairSeventySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventySevenLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventySevenUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventySevenLower pairSeventySevenUpper,
      pairSeventySevenCritical r₀ = 0 ∧
      IsMaxOn pairSeventySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventySevenU w < pairSeventySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventySevenLower] : (0 : ℝ) < pairSeventySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventySevenCapU : ℝ :=
  pairSeventySevenNum pairSeventySevenUpper / pairSeventySevenDen pairSeventySevenLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventySevenWitnessValue : ℝ :=
  2 * pairSeventySevenU pairSeventySevenLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventySevenCap : ℝ := 2 * pairSeventySevenCapU - 1

lemma monotoneOn_pairSeventySevenNum : MonotoneOn pairSeventySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventySevenNum w).deriv]
    have hw76 : w ^ 76 = w ^ 75 * w := by rw [pow_succ]
    rw [hw76]
    have hfac : (5852 : ℝ) * w ^ 75 - 5852 * (w ^ 75 * w) =
        5852 * (w ^ 75 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 75) (sub_nonneg.mpr hw.2.le))

lemma pairSeventySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventySevenDen a ≤ pairSeventySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventySevenDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventySevenLower pairSeventySevenUpper,
      pairSeventySevenCritical r₀ = 0 ∧
      IsMaxOn pairSeventySevenU (Icc 0 1) r₀ ∧
      pairSeventySevenWitnessValue < 2 * pairSeventySevenU r₀ - 1 ∧
      2 * pairSeventySevenU r₀ - 1 ≤ pairSeventySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventySevenLower] : (0 : ℝ) ≤ pairSeventySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventySevenUpper] : pairSeventySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventySevenLower
      (by constructor <;> norm_num [pairSeventySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventySevenWitnessValue]
    linarith
  · have hN : pairSeventySevenNum r₀ ≤ pairSeventySevenNum pairSeventySevenUpper :=
      monotoneOn_pairSeventySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventySevenUpper]) hr₀.2.le
    have hD : pairSeventySevenDen pairSeventySevenLower ≤ pairSeventySevenDen r₀ :=
      pairSeventySevenDen_mono (by norm_num [pairSeventySevenLower]) hr₀.1.le
    have hDr : 0 < pairSeventySevenDen r₀ := pairSeventySevenDen_pos hr₀0
    have hDl : 0 < pairSeventySevenDen pairSeventySevenLower :=
      pairSeventySevenDen_pos (by norm_num [pairSeventySevenLower])
    have hU0 : (0 : ℝ) ≤ pairSeventySevenUpper := by norm_num [pairSeventySevenUpper]
    have hU1 : pairSeventySevenUpper ≤ 1 := by norm_num [pairSeventySevenUpper]
    have hNu : 0 ≤ pairSeventySevenNum pairSeventySevenUpper := by
      have hw76 : 0 ≤ pairSeventySevenUpper ^ 76 := pow_nonneg hU0 76
      have hlin : 0 ≤ 77 - 76 * pairSeventySevenUpper := by nlinarith
      have hprod : 0 ≤ pairSeventySevenUpper ^ 76 * (77 - 76 * pairSeventySevenUpper) :=
        mul_nonneg hw76 hlin
      have hid : pairSeventySevenNum pairSeventySevenUpper =
          1 + pairSeventySevenUpper ^ 76 * (77 - 76 * pairSeventySevenUpper) := by
        unfold pairSeventySevenNum
        ring
      linarith

    have hvalue : pairSeventySevenU r₀ ≤ pairSeventySevenCapU := by
      unfold pairSeventySevenU pairSeventySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventySevenCap]
    linarith

lemma pairSeventySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventySevenU w ≤ pairSeventySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventySeven_maximizer_value_bounds
  have h := hmax hw
  change pairSeventySevenU w ≤ pairSeventySevenU r₀ at h
  dsimp [pairSeventySevenCap] at hup
  dsimp [pairSeventySevenCapU] at hup ⊢
  linarith

lemma one_le_pairSeventySevenCap : (1 : ℝ) ≤ pairSeventySevenCap := by
  norm_num [pairSeventySevenCap, pairSeventySevenCapU, pairSeventySevenNum, pairSeventySevenDen,
    pairSeventySevenLower, pairSeventySevenUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventySevenU w) : pairValue 76 w = 2 * pairSeventySevenU w - 1 := by
  have hlower := pairU_lower (s := 76) (w := w) (by norm_num) hw hw1
  rw [pairSeventySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventySevenU w ≤ 1) : pairValue 76 w = 1 := by
  have hlower := pairU_lower (s := 76) (w := w) (by norm_num) hw hw1
  rw [pairSeventySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-seven two-action scalar value is at most the cap. -/
lemma pairValue_seventySeven_le_pairSeventySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 76 w ≤ pairSeventySevenCap := by
  have huCap : pairSeventySevenU w ≤ pairSeventySevenCapU :=
    pairSeventySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventySevenU w
  · rw [pairValue_seventySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventySevenCap]
    linarith
  · rw [pairValue_seventySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventySevenCap

lemma one_le_pairSeventySevenU_lower : 1 ≤ pairSeventySevenU pairSeventySevenLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventySevenLower := by norm_num [pairSeventySevenLower]
  have hLle : pairSeventySevenLower ≤ 97 / 100 := by norm_num [pairSeventySevenLower]
  have hL77 : pairSeventySevenLower ^ 77 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 76 - 77 * pairSeventySevenLower - pairSeventySevenLower ^ 77 := by
    nlinarith [hLle, hL77]
  have hnon : 0 ≤ pairSeventySevenLower ^ 76 *
      (76 - 77 * pairSeventySevenLower - pairSeventySevenLower ^ 77) :=
    mul_nonneg (pow_nonneg hL0 76) hpos
  have hden : 0 < pairSeventySevenDen pairSeventySevenLower := pairSeventySevenDen_pos hL0
  rw [pairSeventySevenU, le_div_iff₀ hden]
  unfold pairSeventySevenNum pairSeventySevenDen
  have hid : (1 + 77 * pairSeventySevenLower ^ 76 - 76 * pairSeventySevenLower ^ 77) -
      (1 + pairSeventySevenLower ^ 76) * (1 + pairSeventySevenLower ^ 77) =
      pairSeventySevenLower ^ 76 *
        (76 - 77 * pairSeventySevenLower - pairSeventySevenLower ^ 77) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventySeven_lower_eq_witness :
    pairValue 76 pairSeventySevenLower = pairSeventySevenWitnessValue := by
  rw [pairValue_seventySeven_eq_two_mul_sub_one
    (by norm_num [pairSeventySevenLower]) (by norm_num [pairSeventySevenLower])
    one_le_pairSeventySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventySevenWitnessValue_le_sharpMenuConstant :
    pairSeventySevenWitnessValue ≤ sharpMenuConstant 2 77 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 77) (w := pairSeventySevenLower)
    (by norm_num) (by norm_num [pairSeventySevenLower]) (by norm_num [pairSeventySevenLower])
  have hsub : (77 : ℝ) - 1 = 76 := by norm_num
  rw [hsub, pairValue_seventySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventySeven_le_pairSeventySevenCap :
    sharpMenuConstant 2 77 ≤ pairSeventySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 77)]
  apply csSup_le (fixedPairValueSet_nonempty 77)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (77 : ℝ) - 1 = 76 := by norm_num
  rw [hsub]
  exact pairValue_seventySeven_le_pairSeventySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-seven menus. -/
lemma universalMenuBound_two_seventySeven_pairSeventySevenCap :
    UniversalMenuBound 2 77 pairSeventySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventySeven_le_pairSeventySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventySeven_pairSeventySevenCap :
    MenuMeanBound (Fin 2) 2 77 pairSeventySevenCap :=
  universalMenuBound_two_seventySeven_pairSeventySevenCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-seven sharp constant. -/
theorem sharpMenuConstant_two_seventySeven_bracket :
    pairSeventySevenWitnessValue ≤ sharpMenuConstant 2 77 ∧
      sharpMenuConstant 2 77 ≤ pairSeventySevenCap :=
  ⟨pairSeventySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventySeven_le_pairSeventySevenCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventySevenCompactWitness : ℝ :=
  11996711369398466753875586317034293820601752487883170056346861388230513513363723956047704947837638889 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventySevenCompactCap : ℝ :=
  11996711369398466753875586317034293820601752487883170056346861388230513513363723956047704947837638890 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventySevenCompactWitness_le_witness :
    pairSeventySevenCompactWitness ≤ pairSeventySevenWitnessValue := by
  norm_num [pairSeventySevenCompactWitness, pairSeventySevenWitnessValue, pairSeventySevenU,
    pairSeventySevenNum, pairSeventySevenDen, pairSeventySevenLower]

lemma pairSeventySevenCap_le_compactCap :
    pairSeventySevenCap ≤ pairSeventySevenCompactCap := by
  norm_num [pairSeventySevenCompactCap, pairSeventySevenCap, pairSeventySevenCapU,
    pairSeventySevenNum, pairSeventySevenDen, pairSeventySevenLower, pairSeventySevenUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventySeven_compact_bracket :
    pairSeventySevenCompactWitness ≤ sharpMenuConstant 2 77 ∧
      sharpMenuConstant 2 77 ≤ pairSeventySevenCompactCap := by
  constructor
  · exact pairSeventySevenCompactWitness_le_witness.trans
      pairSeventySevenWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventySeven_le_pairSeventySevenCap.trans
      pairSeventySevenCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventySeven_compactCap :
    UniversalMenuBound 2 77 pairSeventySevenCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventySeven_le_pairSeventySevenCap.trans
      pairSeventySevenCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventySeven_compactCap :
    MenuMeanBound (Fin 2) 2 77 pairSeventySevenCompactCap :=
  universalMenuBound_two_seventySeven_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventySeven_compact_bracket_width :
    pairSeventySevenCompactCap - pairSeventySevenCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventySevenCompactCap, pairSeventySevenCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventySeven_compact_bracket_width_certificate :
    0 < pairSeventySevenCompactCap - pairSeventySevenCompactWitness ∧
      pairSeventySevenCompactCap - pairSeventySevenCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventySeven_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventySevenM4
