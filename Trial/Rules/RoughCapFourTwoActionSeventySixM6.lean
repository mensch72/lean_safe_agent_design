import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-six bracket

At exponent seventy-six the fixed-pair scalar value is `pairValue 75 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 76*w^75 - 75*w^76) / ((1 + w^75) * (1 + w^76))`.
The derivative numerator is `w^74 * Q w`, where
`Q w = 5625*w^152 - 5776*w^151 - 302*w^76 - 5776*w + 5625`.
With `y = w + 1/w - 2`, the identity `Q w = w^76 * pairSeventySixShift y`
reduces the sign classification to a strictly increasing degree-seventy-six
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventySixM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-six two-action first coefficient. -/
noncomputable def pairSeventySixNum (w : ℝ) : ℝ := 1 + 76 * w ^75 - 75 * w ^76

/-- Denominator of the fixed exponent-seventy-six two-action first coefficient. -/
noncomputable def pairSeventySixDen (w : ℝ) : ℝ := (1 + w ^75) * (1 + w ^76)

/-- The first coefficient at `pairU 75 w`, as a rational function. -/
noncomputable def pairSeventySixU (w : ℝ) : ℝ := pairSeventySixNum w / pairSeventySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventySixCritical (w : ℝ) : ℝ :=
  5625 * w ^152 - 5776 * w ^151 - 302 * w ^76 - 5776 * w + 5625

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-six polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-604`. -/
noncomputable def pairSeventySixShift (y : ℝ) : ℝ :=
    5625 * y ^76 +
    849224 * y ^75 +
    62831100 * y ^74 +
    3036549600 * y ^73 +
    107807695750 * y ^72 +
    2998231236000 * y ^71 +
    68014949436720 * y ^70 +
    1294036437350800 * y ^69 +
    21071042565625425 * y ^68 +
    298192681420623000 * y ^67 +
    3711963764647456500 * y ^66 +
    41038818728972670720 * y ^65 +
    406155597790644824850 * y ^64 +
    3621886488085972473600 * y ^63 +
    29262062661278533200000 * y ^62 +
    215190443447357853600000 * y ^61 +
    1446156159290307881603000 * y ^60 +
    8911804715484922842360000 * y ^59 +
    50507543473721200641060000 * y ^58 +
    263935443609283176130400000 * y ^57 +
    1274542674152216624319450000 * y ^56 +
    5698542686335393153320864000 * y ^55 +
    23629400731380682060533040000 * y ^54 +
    91001784584543096405602890000 * y ^53 +
    325909442406901106732740059375 * y ^52 +
    1086567677268199394746688925000 * y ^51 +
    3375367325228507803503625082844 * y ^50 +
    9777232541807395875849868574400 * y ^49 +
    26424527617437281892445533182150 * y ^48 +
    66665972036535177342161998488000 * y ^47 +
    157059089348739809645664801684000 * y ^46 +
    345612560485164792112032566706880 * y ^45 +
    710462030939083444823979283749825 * y ^44 +
    1364355938011515389508248746720200 * y ^43 +
    2447455757747559657817503602429500 * y ^42 +
    4100363220717526356915447582876000 * y ^41 +
    6413948598841948021996761539692230 * y ^40 +
    9363861202282539038812550919578400 * y ^39 +
    12752530851455092725976286926988400 * y ^38 +
    16191585800407045263899206003230000 * y ^37 +
    19152547092611111411695588582524375 * y ^36 +
    21088792556683890099740176498900200 * y ^35 +
    21595242243015478394094433300951500 * y ^34 +
    20544029161731740049277109726544000 * y ^33 +
    18135025742212086535905392566728750 * y ^32 +
    14834738038668925322128330864080000 * y ^31 +
    11228739810939478202073092287857600 * y ^30 +
    7851689500397321232783205228656000 * y ^29 +
    5062828740352416261274087386733500 * y ^28 +
    3004396762611870631236412475580000 * y ^27 +
    1637201739260314879398060263730000 * y ^26 +
    817291108238749187795511683654016 * y ^25 +
    372752800029570680622548266105800 * y ^24 +
    154864868921227269095263058908800 * y ^23 +
    58419034433733810506882269176000 * y ^22 +
    19936654608337728982507441068000 * y ^21 +
    6130521292063851662121038128410 * y ^20 +
    1690978938342595967391198116400 * y ^19 +
    416283304332640473083100743400 * y ^18 +
    90947498974229831563519344000 * y ^17 +
    17521135619691942138438994500 * y ^16 +
    2954869841970633787718770560 * y ^15 +
    432604695188317042136116800 * y ^14 +
    54453737855872075233916800 * y ^13 +
    5827110657170218778773125 * y ^12 +
    523103770167175274985000 * y ^11 +
    38771220612390638028300 * y ^10 +
    2326946826614300316000 * y ^9 +
    110389796744503704750 * y ^8 +
    4013566310965140000 * y ^7 +
    107358769634870000 * y ^6 +
    1995965858000400 * y ^5 +
    23686303694625 * y ^4 +
    155301839000 * y ^3 +
    408832500 * y ^2 +
    (-604)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventySixLower : ℝ :=
  968719646709704173578154226299900046337355927624412706248664350993450162475371246587348101704150074962789 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventySixUpper : ℝ :=
  968719646709704173578154226299900046337355927624412706248664350993450162475371246587348101704150074962790 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventySixDen w := by
  unfold pairSeventySixDen
  positivity

lemma pairSeventySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 75 w = pairSeventySixU w := by
  unfold pairU pairSeventySixU pairSeventySixNum pairSeventySixDen
  norm_num [Real.rpow_natCast]
  have h75 : (1 + w ^ 75 : ℝ) ≠ 0 := by positivity
  have h76 : (1 + w ^ 76 : ℝ) ≠ 0 := by positivity
  field_simp [h75, h76]
  ring

lemma hasDerivAt_pairSeventySixNum (w : ℝ) :
    HasDerivAt pairSeventySixNum (5700 * w ^ 74 - 5700 * w ^ 75) w := by
  unfold pairSeventySixNum
  convert (((hasDerivAt_pow 75 w).const_mul 76).sub
    ((hasDerivAt_pow 76 w).const_mul 75) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventySixDen (w : ℝ) :
    HasDerivAt pairSeventySixDen (w ^ 74 * (75 + 76 * w + 151 * w ^ 76)) w := by
  unfold pairSeventySixDen
  convert ((hasDerivAt_pow 75 w).add_const 1).mul
    ((hasDerivAt_pow 76 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventySixU
      (w ^ 74 * pairSeventySixCritical w / (pairSeventySixDen w) ^ 2) w := by
  have hD := (pairSeventySixDen_pos hw).ne'
  unfold pairSeventySixU
  convert (hasDerivAt_pairSeventySixNum w).div (hasDerivAt_pairSeventySixDen w) hD using 1
  unfold pairSeventySixCritical pairSeventySixNum pairSeventySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventySixU : ContinuousOn pairSeventySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventySixU hw.1).continuousAt.continuousWithinAt

lemma pairSeventySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventySixCritical w = w ^ 76 * pairSeventySixShift (pairSeventySixY w) := by
  unfold pairSeventySixCritical pairSeventySixShift pairSeventySixY
  field_simp [hw]
  ring

lemma pairSeventySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventySixY w = (1 - w) ^ 2 / w := by
  unfold pairSeventySixY
  field_simp [hw]
  ring

lemma pairSeventySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventySixY w := by
  rw [pairSeventySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventySixShift : StrictMonoOn pairSeventySixShift (Ici 0) := by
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
  unfold pairSeventySixShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76]

lemma strictAntiOn_pairSeventySixY : StrictAntiOn pairSeventySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventySixY a - pairSeventySixY b := by
    rw [show pairSeventySixY a - pairSeventySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventySixCritical r = 0) : pairSeventySixShift (pairSeventySixY r) = 0 := by
  have hmul : r ^ 76 * pairSeventySixShift (pairSeventySixY r) = 0 := by
    rw [← pairSeventySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 76 hr.ne')

lemma pairSeventySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventySixCritical r₀ = 0) : 0 < pairSeventySixCritical w := by
  have hy : pairSeventySixY r₀ < pairSeventySixY w :=
    strictAntiOn_pairSeventySixY hw hr₀ h
  have hs : pairSeventySixShift (pairSeventySixY r₀) <
      pairSeventySixShift (pairSeventySixY w) :=
    strictMonoOn_pairSeventySixShift (pairSeventySixY_nonneg hr₀.1)
      (pairSeventySixY_nonneg hw.1) hy
  rw [pairSeventySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 76) hs

lemma pairSeventySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventySixCritical r₀ = 0) : pairSeventySixCritical w < 0 := by
  have hy : pairSeventySixY w < pairSeventySixY r₀ :=
    strictAntiOn_pairSeventySixY hr₀ hw h
  have hs : pairSeventySixShift (pairSeventySixY w) <
      pairSeventySixShift (pairSeventySixY r₀) :=
    strictMonoOn_pairSeventySixShift (pairSeventySixY_nonneg hw.1)
      (pairSeventySixY_nonneg hr₀.1) hy
  rw [pairSeventySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 76) hs

lemma deriv_pairSeventySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventySixCritical r₀ = 0) : 0 < deriv pairSeventySixU w := by
  rw [(hasDerivAt_pairSeventySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 74)
      (pairSeventySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventySixDen_pos hw.1.le))

lemma deriv_pairSeventySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventySixCritical r₀ = 0) : deriv pairSeventySixU w < 0 := by
  rw [(hasDerivAt_pairSeventySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 74)
      (pairSeventySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventySixDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventySixCritical_root :
    ∃ r ∈ Ioo pairSeventySixLower pairSeventySixUpper, pairSeventySixCritical r = 0 := by
  have hcont : ContinuousOn pairSeventySixCritical (Icc pairSeventySixLower pairSeventySixUpper) := by
    unfold pairSeventySixCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventySixCritical pairSeventySixLower := by
    norm_num [pairSeventySixCritical, pairSeventySixLower]
  have hupneg : pairSeventySixCritical pairSeventySixUpper < 0 := by
    norm_num [pairSeventySixCritical, pairSeventySixUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventySixCritical pairSeventySixLower)
      (-pairSeventySixCritical pairSeventySixUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventySixLower, pairSeventySixUpper] : pairSeventySixLower ≤ pairSeventySixUpper)
    hcont.neg hzero
  have hroot : pairSeventySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventySixLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventySixUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventySixLower pairSeventySixUpper,
      pairSeventySixCritical r₀ = 0 ∧
      IsMaxOn pairSeventySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventySixU w < pairSeventySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventySixLower] : (0 : ℝ) < pairSeventySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventySixCapU : ℝ :=
  pairSeventySixNum pairSeventySixUpper / pairSeventySixDen pairSeventySixLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventySixWitnessValue : ℝ :=
  2 * pairSeventySixU pairSeventySixLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventySixCap : ℝ := 2 * pairSeventySixCapU - 1

lemma monotoneOn_pairSeventySixNum : MonotoneOn pairSeventySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventySixNum w).deriv]
    have hw75 : w ^ 75 = w ^ 74 * w := by rw [pow_succ]
    rw [hw75]
    have hfac : (5700 : ℝ) * w ^ 74 - 5700 * (w ^ 74 * w) =
        5700 * (w ^ 74 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 74) (sub_nonneg.mpr hw.2.le))

lemma pairSeventySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventySixDen a ≤ pairSeventySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventySixDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventySixLower pairSeventySixUpper,
      pairSeventySixCritical r₀ = 0 ∧
      IsMaxOn pairSeventySixU (Icc 0 1) r₀ ∧
      pairSeventySixWitnessValue < 2 * pairSeventySixU r₀ - 1 ∧
      2 * pairSeventySixU r₀ - 1 ≤ pairSeventySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventySixLower] : (0 : ℝ) ≤ pairSeventySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventySixUpper] : pairSeventySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventySixLower
      (by constructor <;> norm_num [pairSeventySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventySixWitnessValue]
    linarith
  · have hN : pairSeventySixNum r₀ ≤ pairSeventySixNum pairSeventySixUpper :=
      monotoneOn_pairSeventySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventySixUpper]) hr₀.2.le
    have hD : pairSeventySixDen pairSeventySixLower ≤ pairSeventySixDen r₀ :=
      pairSeventySixDen_mono (by norm_num [pairSeventySixLower]) hr₀.1.le
    have hDr : 0 < pairSeventySixDen r₀ := pairSeventySixDen_pos hr₀0
    have hDl : 0 < pairSeventySixDen pairSeventySixLower :=
      pairSeventySixDen_pos (by norm_num [pairSeventySixLower])
    have hU0 : (0 : ℝ) ≤ pairSeventySixUpper := by norm_num [pairSeventySixUpper]
    have hU1 : pairSeventySixUpper ≤ 1 := by norm_num [pairSeventySixUpper]
    have hNu : 0 ≤ pairSeventySixNum pairSeventySixUpper := by
      have hw75 : 0 ≤ pairSeventySixUpper ^ 75 := pow_nonneg hU0 75
      have hlin : 0 ≤ 76 - 75 * pairSeventySixUpper := by nlinarith
      have hprod : 0 ≤ pairSeventySixUpper ^ 75 * (76 - 75 * pairSeventySixUpper) :=
        mul_nonneg hw75 hlin
      have hid : pairSeventySixNum pairSeventySixUpper =
          1 + pairSeventySixUpper ^ 75 * (76 - 75 * pairSeventySixUpper) := by
        unfold pairSeventySixNum
        ring
      linarith

    have hvalue : pairSeventySixU r₀ ≤ pairSeventySixCapU := by
      unfold pairSeventySixU pairSeventySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventySixCap]
    linarith

lemma pairSeventySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventySixU w ≤ pairSeventySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventySix_maximizer_value_bounds
  have h := hmax hw
  change pairSeventySixU w ≤ pairSeventySixU r₀ at h
  dsimp [pairSeventySixCap] at hup
  dsimp [pairSeventySixCapU] at hup ⊢
  linarith

lemma one_le_pairSeventySixCap : (1 : ℝ) ≤ pairSeventySixCap := by
  norm_num [pairSeventySixCap, pairSeventySixCapU, pairSeventySixNum, pairSeventySixDen,
    pairSeventySixLower, pairSeventySixUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventySixU w) : pairValue 75 w = 2 * pairSeventySixU w - 1 := by
  have hlower := pairU_lower (s := 75) (w := w) (by norm_num) hw hw1
  rw [pairSeventySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventySixU w ≤ 1) : pairValue 75 w = 1 := by
  have hlower := pairU_lower (s := 75) (w := w) (by norm_num) hw hw1
  rw [pairSeventySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-six two-action scalar value is at most the cap. -/
lemma pairValue_seventySix_le_pairSeventySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 75 w ≤ pairSeventySixCap := by
  have huCap : pairSeventySixU w ≤ pairSeventySixCapU :=
    pairSeventySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventySixU w
  · rw [pairValue_seventySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventySixCap]
    linarith
  · rw [pairValue_seventySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventySixCap

lemma one_le_pairSeventySixU_lower : 1 ≤ pairSeventySixU pairSeventySixLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventySixLower := by norm_num [pairSeventySixLower]
  have hLle : pairSeventySixLower ≤ 97 / 100 := by norm_num [pairSeventySixLower]
  have hL76 : pairSeventySixLower ^ 76 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 75 - 76 * pairSeventySixLower - pairSeventySixLower ^ 76 := by
    nlinarith [hLle, hL76]
  have hnon : 0 ≤ pairSeventySixLower ^ 75 *
      (75 - 76 * pairSeventySixLower - pairSeventySixLower ^ 76) :=
    mul_nonneg (pow_nonneg hL0 75) hpos
  have hden : 0 < pairSeventySixDen pairSeventySixLower := pairSeventySixDen_pos hL0
  rw [pairSeventySixU, le_div_iff₀ hden]
  unfold pairSeventySixNum pairSeventySixDen
  have hid : (1 + 76 * pairSeventySixLower ^ 75 - 75 * pairSeventySixLower ^ 76) -
      (1 + pairSeventySixLower ^ 75) * (1 + pairSeventySixLower ^ 76) =
      pairSeventySixLower ^ 75 *
        (75 - 76 * pairSeventySixLower - pairSeventySixLower ^ 76) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventySix_lower_eq_witness :
    pairValue 75 pairSeventySixLower = pairSeventySixWitnessValue := by
  rw [pairValue_seventySix_eq_two_mul_sub_one
    (by norm_num [pairSeventySixLower]) (by norm_num [pairSeventySixLower])
    one_le_pairSeventySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventySixWitnessValue_le_sharpMenuConstant :
    pairSeventySixWitnessValue ≤ sharpMenuConstant 2 76 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 76) (w := pairSeventySixLower)
    (by norm_num) (by norm_num [pairSeventySixLower]) (by norm_num [pairSeventySixLower])
  have hsub : (76 : ℝ) - 1 = 75 := by norm_num
  rw [hsub, pairValue_seventySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventySix_le_pairSeventySixCap :
    sharpMenuConstant 2 76 ≤ pairSeventySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 76)]
  apply csSup_le (fixedPairValueSet_nonempty 76)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (76 : ℝ) - 1 = 75 := by norm_num
  rw [hsub]
  exact pairValue_seventySix_le_pairSeventySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-six menus. -/
lemma universalMenuBound_two_seventySix_pairSeventySixCap :
    UniversalMenuBound 2 76 pairSeventySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventySix_le_pairSeventySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventySix_pairSeventySixCap :
    MenuMeanBound (Fin 2) 2 76 pairSeventySixCap :=
  universalMenuBound_two_seventySix_pairSeventySixCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-six sharp constant. -/
theorem sharpMenuConstant_two_seventySix_bracket :
    pairSeventySixWitnessValue ≤ sharpMenuConstant 2 76 ∧
      sharpMenuConstant 2 76 ≤ pairSeventySixCap :=
  ⟨pairSeventySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventySix_le_pairSeventySixCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventySixCompactWitness : ℝ :=
  11996709368593467856693373324962353259216437401616344212032448987710271724181754890695140936416515068 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventySixCompactCap : ℝ :=
  11996709368593467856693373324962353259216437401616344212032448987710271724181754890695140936416515069 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventySixCompactWitness_le_witness :
    pairSeventySixCompactWitness ≤ pairSeventySixWitnessValue := by
  norm_num [pairSeventySixCompactWitness, pairSeventySixWitnessValue, pairSeventySixU,
    pairSeventySixNum, pairSeventySixDen, pairSeventySixLower]

lemma pairSeventySixCap_le_compactCap :
    pairSeventySixCap ≤ pairSeventySixCompactCap := by
  norm_num [pairSeventySixCompactCap, pairSeventySixCap, pairSeventySixCapU,
    pairSeventySixNum, pairSeventySixDen, pairSeventySixLower, pairSeventySixUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventySix_compact_bracket :
    pairSeventySixCompactWitness ≤ sharpMenuConstant 2 76 ∧
      sharpMenuConstant 2 76 ≤ pairSeventySixCompactCap := by
  constructor
  · exact pairSeventySixCompactWitness_le_witness.trans
      pairSeventySixWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventySix_le_pairSeventySixCap.trans
      pairSeventySixCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventySix_compactCap :
    UniversalMenuBound 2 76 pairSeventySixCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventySix_le_pairSeventySixCap.trans
      pairSeventySixCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventySix_compactCap :
    MenuMeanBound (Fin 2) 2 76 pairSeventySixCompactCap :=
  universalMenuBound_two_seventySix_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventySix_compact_bracket_width :
    pairSeventySixCompactCap - pairSeventySixCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventySixCompactCap, pairSeventySixCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventySix_compact_bracket_width_certificate :
    0 < pairSeventySixCompactCap - pairSeventySixCompactWitness ∧
      pairSeventySixCompactCap - pairSeventySixCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventySix_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventySixM6
