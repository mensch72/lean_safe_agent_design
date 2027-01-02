import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-seventy-eight bracket

At exponent seventy-eight the fixed-pair scalar value is `pairValue 77 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 78*w^77 - 77*w^78) / ((1 + w^77) * (1 + w^78))`.
The derivative numerator is `w^76 * Q w`, where
`Q w = 5929*w^156 - 6084*w^155 - 310*w^78 - 6084*w + 5929`.
With `y = w + 1/w - 2`, the identity `Q w = w^78 * pairSeventyEightShift y`
reduces the sign classification to a strictly increasing degree-seventy-eight
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyEightM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-eight two-action first coefficient. -/
noncomputable def pairSeventyEightNum (w : ℝ) : ℝ := 1 + 78 * w ^77 - 77 * w ^78

/-- Denominator of the fixed exponent-seventy-eight two-action first coefficient. -/
noncomputable def pairSeventyEightDen (w : ℝ) : ℝ := (1 + w ^77) * (1 + w ^78)

/-- The first coefficient at `pairU 77 w`, as a rational function. -/
noncomputable def pairSeventyEightU (w : ℝ) : ℝ := pairSeventyEightNum w / pairSeventyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyEightCritical (w : ℝ) : ℝ :=
  5929 * w ^156 - 6084 * w ^155 - 310 * w ^78 - 6084 * w + 5929

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-eight polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-620`. -/
noncomputable def pairSeventyEightShift (y : ℝ) : ℝ :=
    5929 * y ^78 +
    918840 * y ^77 +
    69819750 * y ^76 +
    3467403940 * y ^75 +
    126571570125 * y ^74 +
    3621292378704 * y ^73 +
    84561520253210 * y ^72 +
    1657109654600400 * y ^71 +
    27810092514628710 * y ^70 +
    405891284745746800 * y ^69 +
    5214435113286074676 * y ^68 +
    59537953159161897420 * y ^67 +
    608979224748957378225 * y ^66 +
    5616718062163298133120 * y ^65 +
    46970925150837022785450 * y ^64 +
    357828271153623672175488 * y ^63 +
    2493208339455528712017000 * y ^62 +
    15943320445002609498840000 * y ^61 +
    93849435578119645606182000 * y ^60 +
    509851081775868547494780000 * y ^59 +
    2562089591282666325048768600 * y ^58 +
    11932713676428652797818128000 * y ^57 +
    51596810412108587990565630000 * y ^56 +
    207440313452749036762069968000 * y ^55 +
    776447177397384968377112210000 * y ^54 +
    2708716553057865870057632814720 * y ^53 +
    8815815656462068275657160879200 * y ^52 +
    26789163861661922251962913982500 * y ^51 +
    76058022154326293751104471611575 * y ^50 +
    201863052666554152511225299140000 * y ^49 +
    501048768869268874262612564446486 * y ^48 +
    1163459934886286880524781494435040 * y ^47 +
    2527911274881342766490167639270725 * y ^46 +
    5139932773116357411306784086454040 * y ^45 +
    9780058365252060498389068606627950 * y ^44 +
    17413052754504598878062025407521764 * y ^43 +
    29005302349009455614156605058069605 * y ^42 +
    45188422282447275407952772636640400 * y ^41 +
    65820504561406755100794367511527530 * y ^40 +
    89593123713229988806177737545446800 * y ^39 +
    113899102619001113114910922155745302 * y ^38 +
    135147254261174689259617442241490800 * y ^37 +
    149554545132510994628903110248388500 * y ^36 +
    154210823329327663469746035750189300 * y ^35 +
    148020325254501711955261000133826375 * y ^34 +
    132110065867795002077633374542459840 * y ^33 +
    109501630807227620950740816217102950 * y ^32 +
    84174211739255274855751348087272000 * y ^31 +
    59917310456503375101434945194157700 * y ^30 +
    39428809185987907400144940233724000 * y ^29 +
    23942138541222126464977807177841304 * y ^28 +
    13388123948250571806850335168437040 * y ^27 +
    6878843773319127454329734311639500 * y ^26 +
    3239546048717838136982456007896640 * y ^25 +
    1394606556695775111683790154359000 * y ^24 +
    547170850766203243818892276214592 * y ^23 +
    195014404456962932972642391832680 * y ^22 +
    62906799862338477006161561275200 * y ^21 +
    18291723052754979476427248149680 * y ^20 +
    4772818013319207401297921573400 * y ^19 +
    1111889826065844983487552840618 * y ^18 +
    229956491654398273119155760960 * y ^17 +
    41950309514216126177109255300 * y ^16 +
    6701241068937584084974618560 * y ^15 +
    929540773274186567909425725 * y ^14 +
    110884863841465095911562264 * y ^13 +
    11247684378425766595273950 * y ^12 +
    957308772802982478196500 * y ^11 +
    67283466486051405414825 * y ^10 +
    3829939297412205978000 * y ^9 +
    172347268383549269010 * y ^8 +
    5944717506762262800 * y ^7 +
    150872739043776750 * y ^6 +
    2661570538426800 * y ^5 +
    29972641198500 * y ^4 +
    186496434124 * y ^3 +
    465930465 * y ^2 +
    (-620)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyEightLower : ℝ :=
  969514470829589160321846779385148759617632421360867697566444507434977987376346076379160110113027235832892 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyEightUpper : ℝ :=
  969514470829589160321846779385148759617632421360867697566444507434977987376346076379160110113027235832893 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyEightDen w := by
  unfold pairSeventyEightDen
  positivity

lemma pairSeventyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 77 w = pairSeventyEightU w := by
  unfold pairU pairSeventyEightU pairSeventyEightNum pairSeventyEightDen
  norm_num [Real.rpow_natCast]
  have h77 : (1 + w ^ 77 : ℝ) ≠ 0 := by positivity
  have h78 : (1 + w ^ 78 : ℝ) ≠ 0 := by positivity
  field_simp [h77, h78]
  ring

lemma hasDerivAt_pairSeventyEightNum (w : ℝ) :
    HasDerivAt pairSeventyEightNum (6006 * w ^ 76 - 6006 * w ^ 77) w := by
  unfold pairSeventyEightNum
  convert (((hasDerivAt_pow 77 w).const_mul 78).sub
    ((hasDerivAt_pow 78 w).const_mul 77) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyEightDen (w : ℝ) :
    HasDerivAt pairSeventyEightDen (w ^ 76 * (77 + 78 * w + 155 * w ^ 78)) w := by
  unfold pairSeventyEightDen
  convert ((hasDerivAt_pow 77 w).add_const 1).mul
    ((hasDerivAt_pow 78 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyEightU
      (w ^ 76 * pairSeventyEightCritical w / (pairSeventyEightDen w) ^ 2) w := by
  have hD := (pairSeventyEightDen_pos hw).ne'
  unfold pairSeventyEightU
  convert (hasDerivAt_pairSeventyEightNum w).div (hasDerivAt_pairSeventyEightDen w) hD using 1
  unfold pairSeventyEightCritical pairSeventyEightNum pairSeventyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyEightU : ContinuousOn pairSeventyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyEightU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyEightCritical w = w ^ 78 * pairSeventyEightShift (pairSeventyEightY w) := by
  unfold pairSeventyEightCritical pairSeventyEightShift pairSeventyEightY
  field_simp [hw]
  ring

lemma pairSeventyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyEightY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyEightY
  field_simp [hw]
  ring

lemma pairSeventyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyEightY w := by
  rw [pairSeventyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyEightShift : StrictMonoOn pairSeventyEightShift (Ici 0) := by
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
  unfold pairSeventyEightShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78]

lemma strictAntiOn_pairSeventyEightY : StrictAntiOn pairSeventyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyEightY a - pairSeventyEightY b := by
    rw [show pairSeventyEightY a - pairSeventyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyEightCritical r = 0) : pairSeventyEightShift (pairSeventyEightY r) = 0 := by
  have hmul : r ^ 78 * pairSeventyEightShift (pairSeventyEightY r) = 0 := by
    rw [← pairSeventyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 78 hr.ne')

lemma pairSeventyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyEightCritical r₀ = 0) : 0 < pairSeventyEightCritical w := by
  have hy : pairSeventyEightY r₀ < pairSeventyEightY w :=
    strictAntiOn_pairSeventyEightY hw hr₀ h
  have hs : pairSeventyEightShift (pairSeventyEightY r₀) <
      pairSeventyEightShift (pairSeventyEightY w) :=
    strictMonoOn_pairSeventyEightShift (pairSeventyEightY_nonneg hr₀.1)
      (pairSeventyEightY_nonneg hw.1) hy
  rw [pairSeventyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 78) hs

lemma pairSeventyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyEightCritical r₀ = 0) : pairSeventyEightCritical w < 0 := by
  have hy : pairSeventyEightY w < pairSeventyEightY r₀ :=
    strictAntiOn_pairSeventyEightY hr₀ hw h
  have hs : pairSeventyEightShift (pairSeventyEightY w) <
      pairSeventyEightShift (pairSeventyEightY r₀) :=
    strictMonoOn_pairSeventyEightShift (pairSeventyEightY_nonneg hw.1)
      (pairSeventyEightY_nonneg hr₀.1) hy
  rw [pairSeventyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 78) hs

lemma deriv_pairSeventyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyEightCritical r₀ = 0) : 0 < deriv pairSeventyEightU w := by
  rw [(hasDerivAt_pairSeventyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 76)
      (pairSeventyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyEightDen_pos hw.1.le))

lemma deriv_pairSeventyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyEightCritical r₀ = 0) : deriv pairSeventyEightU w < 0 := by
  rw [(hasDerivAt_pairSeventyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 76)
      (pairSeventyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyEightCritical_root :
    ∃ r ∈ Ioo pairSeventyEightLower pairSeventyEightUpper, pairSeventyEightCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyEightCritical (Icc pairSeventyEightLower pairSeventyEightUpper) := by
    unfold pairSeventyEightCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyEightCritical pairSeventyEightLower := by
    norm_num [pairSeventyEightCritical, pairSeventyEightLower]
  have hupneg : pairSeventyEightCritical pairSeventyEightUpper < 0 := by
    norm_num [pairSeventyEightCritical, pairSeventyEightUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyEightCritical pairSeventyEightLower)
      (-pairSeventyEightCritical pairSeventyEightUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyEightLower, pairSeventyEightUpper] : pairSeventyEightLower ≤ pairSeventyEightUpper)
    hcont.neg hzero
  have hroot : pairSeventyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyEightLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyEightUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyEightLower pairSeventyEightUpper,
      pairSeventyEightCritical r₀ = 0 ∧
      IsMaxOn pairSeventyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyEightU w < pairSeventyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyEightLower] : (0 : ℝ) < pairSeventyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyEightCapU : ℝ :=
  pairSeventyEightNum pairSeventyEightUpper / pairSeventyEightDen pairSeventyEightLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyEightWitnessValue : ℝ :=
  2 * pairSeventyEightU pairSeventyEightLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyEightCap : ℝ := 2 * pairSeventyEightCapU - 1

lemma monotoneOn_pairSeventyEightNum : MonotoneOn pairSeventyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyEightNum w).deriv]
    have hw77 : w ^ 77 = w ^ 76 * w := by rw [pow_succ]
    rw [hw77]
    have hfac : (6006 : ℝ) * w ^ 76 - 6006 * (w ^ 76 * w) =
        6006 * (w ^ 76 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 76) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyEightDen a ≤ pairSeventyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyEightDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyEightLower pairSeventyEightUpper,
      pairSeventyEightCritical r₀ = 0 ∧
      IsMaxOn pairSeventyEightU (Icc 0 1) r₀ ∧
      pairSeventyEightWitnessValue < 2 * pairSeventyEightU r₀ - 1 ∧
      2 * pairSeventyEightU r₀ - 1 ≤ pairSeventyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyEightLower] : (0 : ℝ) ≤ pairSeventyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyEightUpper] : pairSeventyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyEightLower
      (by constructor <;> norm_num [pairSeventyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyEightWitnessValue]
    linarith
  · have hN : pairSeventyEightNum r₀ ≤ pairSeventyEightNum pairSeventyEightUpper :=
      monotoneOn_pairSeventyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyEightUpper]) hr₀.2.le
    have hD : pairSeventyEightDen pairSeventyEightLower ≤ pairSeventyEightDen r₀ :=
      pairSeventyEightDen_mono (by norm_num [pairSeventyEightLower]) hr₀.1.le
    have hDr : 0 < pairSeventyEightDen r₀ := pairSeventyEightDen_pos hr₀0
    have hDl : 0 < pairSeventyEightDen pairSeventyEightLower :=
      pairSeventyEightDen_pos (by norm_num [pairSeventyEightLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyEightUpper := by norm_num [pairSeventyEightUpper]
    have hU1 : pairSeventyEightUpper ≤ 1 := by norm_num [pairSeventyEightUpper]
    have hNu : 0 ≤ pairSeventyEightNum pairSeventyEightUpper := by
      have hw77 : 0 ≤ pairSeventyEightUpper ^ 77 := pow_nonneg hU0 77
      have hlin : 0 ≤ 78 - 77 * pairSeventyEightUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyEightUpper ^ 77 * (78 - 77 * pairSeventyEightUpper) :=
        mul_nonneg hw77 hlin
      have hid : pairSeventyEightNum pairSeventyEightUpper =
          1 + pairSeventyEightUpper ^ 77 * (78 - 77 * pairSeventyEightUpper) := by
        unfold pairSeventyEightNum
        ring
      linarith

    have hvalue : pairSeventyEightU r₀ ≤ pairSeventyEightCapU := by
      unfold pairSeventyEightU pairSeventyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyEightCap]
    linarith

lemma pairSeventyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyEightU w ≤ pairSeventyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyEight_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyEightU w ≤ pairSeventyEightU r₀ at h
  dsimp [pairSeventyEightCap] at hup
  dsimp [pairSeventyEightCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyEightCap : (1 : ℝ) ≤ pairSeventyEightCap := by
  norm_num [pairSeventyEightCap, pairSeventyEightCapU, pairSeventyEightNum, pairSeventyEightDen,
    pairSeventyEightLower, pairSeventyEightUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyEightU w) : pairValue 77 w = 2 * pairSeventyEightU w - 1 := by
  have hlower := pairU_lower (s := 77) (w := w) (by norm_num) hw hw1
  rw [pairSeventyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyEightU w ≤ 1) : pairValue 77 w = 1 := by
  have hlower := pairU_lower (s := 77) (w := w) (by norm_num) hw hw1
  rw [pairSeventyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-eight two-action scalar value is at most the cap. -/
lemma pairValue_seventyEight_le_pairSeventyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 77 w ≤ pairSeventyEightCap := by
  have huCap : pairSeventyEightU w ≤ pairSeventyEightCapU :=
    pairSeventyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyEightU w
  · rw [pairValue_seventyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyEightCap]
    linarith
  · rw [pairValue_seventyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyEightCap

lemma one_le_pairSeventyEightU_lower : 1 ≤ pairSeventyEightU pairSeventyEightLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyEightLower := by norm_num [pairSeventyEightLower]
  have hLle : pairSeventyEightLower ≤ 97 / 100 := by norm_num [pairSeventyEightLower]
  have hL78 : pairSeventyEightLower ^ 78 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 77 - 78 * pairSeventyEightLower - pairSeventyEightLower ^ 78 := by
    nlinarith [hLle, hL78]
  have hnon : 0 ≤ pairSeventyEightLower ^ 77 *
      (77 - 78 * pairSeventyEightLower - pairSeventyEightLower ^ 78) :=
    mul_nonneg (pow_nonneg hL0 77) hpos
  have hden : 0 < pairSeventyEightDen pairSeventyEightLower := pairSeventyEightDen_pos hL0
  rw [pairSeventyEightU, le_div_iff₀ hden]
  unfold pairSeventyEightNum pairSeventyEightDen
  have hid : (1 + 78 * pairSeventyEightLower ^ 77 - 77 * pairSeventyEightLower ^ 78) -
      (1 + pairSeventyEightLower ^ 77) * (1 + pairSeventyEightLower ^ 78) =
      pairSeventyEightLower ^ 77 *
        (77 - 78 * pairSeventyEightLower - pairSeventyEightLower ^ 78) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyEight_lower_eq_witness :
    pairValue 77 pairSeventyEightLower = pairSeventyEightWitnessValue := by
  rw [pairValue_seventyEight_eq_two_mul_sub_one
    (by norm_num [pairSeventyEightLower]) (by norm_num [pairSeventyEightLower])
    one_le_pairSeventyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyEightWitnessValue_le_sharpMenuConstant :
    pairSeventyEightWitnessValue ≤ sharpMenuConstant 2 78 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 78) (w := pairSeventyEightLower)
    (by norm_num) (by norm_num [pairSeventyEightLower]) (by norm_num [pairSeventyEightLower])
  have hsub : (78 : ℝ) - 1 = 77 := by norm_num
  rw [hsub, pairValue_seventyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyEight_le_pairSeventyEightCap :
    sharpMenuConstant 2 78 ≤ pairSeventyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 78)]
  apply csSup_le (fixedPairValueSet_nonempty 78)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (78 : ℝ) - 1 = 77 := by norm_num
  rw [hsub]
  exact pairValue_seventyEight_le_pairSeventyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-eight menus. -/
lemma universalMenuBound_two_seventyEight_pairSeventyEightCap :
    UniversalMenuBound 2 78 pairSeventyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyEight_le_pairSeventyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyEight_pairSeventyEightCap :
    MenuMeanBound (Fin 2) 2 78 pairSeventyEightCap :=
  universalMenuBound_two_seventyEight_pairSeventyEightCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-eight sharp constant. -/
theorem sharpMenuConstant_two_seventyEight_bracket :
    pairSeventyEightWitnessValue ≤ sharpMenuConstant 2 78 ∧
      sharpMenuConstant 2 78 ≤ pairSeventyEightCap :=
  ⟨pairSeventyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyEight_le_pairSeventyEightCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyEightCompactWitness : ℝ :=
  11996713293253335021309346575978081068560794586831911002340473690040686958769247574369211487380691444 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyEightCompactCap : ℝ :=
  11996713293253335021309346575978081068560794586831911002340473690040686958769247574369211487380691445 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyEightCompactWitness_le_witness :
    pairSeventyEightCompactWitness ≤ pairSeventyEightWitnessValue := by
  norm_num [pairSeventyEightCompactWitness, pairSeventyEightWitnessValue, pairSeventyEightU,
    pairSeventyEightNum, pairSeventyEightDen, pairSeventyEightLower]

lemma pairSeventyEightCap_le_compactCap :
    pairSeventyEightCap ≤ pairSeventyEightCompactCap := by
  norm_num [pairSeventyEightCompactCap, pairSeventyEightCap, pairSeventyEightCapU,
    pairSeventyEightNum, pairSeventyEightDen, pairSeventyEightLower, pairSeventyEightUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyEight_compact_bracket :
    pairSeventyEightCompactWitness ≤ sharpMenuConstant 2 78 ∧
      sharpMenuConstant 2 78 ≤ pairSeventyEightCompactCap := by
  constructor
  · exact pairSeventyEightCompactWitness_le_witness.trans
      pairSeventyEightWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyEight_le_pairSeventyEightCap.trans
      pairSeventyEightCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyEight_compactCap :
    UniversalMenuBound 2 78 pairSeventyEightCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyEight_le_pairSeventyEightCap.trans
      pairSeventyEightCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyEight_compactCap :
    MenuMeanBound (Fin 2) 2 78 pairSeventyEightCompactCap :=
  universalMenuBound_two_seventyEight_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyEight_compact_bracket_width :
    pairSeventyEightCompactCap - pairSeventyEightCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyEightCompactCap, pairSeventyEightCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyEight_compact_bracket_width_certificate :
    0 < pairSeventyEightCompactCap - pairSeventyEightCompactWitness ∧
      pairSeventyEightCompactCap - pairSeventyEightCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyEight_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyEightM10
