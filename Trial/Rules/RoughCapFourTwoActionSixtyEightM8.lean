import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-eight bracket

At exponent sixty-eight the fixed-pair scalar value is `pairValue 67 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 68*w^67 - 67*w^68) / ((1 + w^67) * (1 + w^68))`.
The derivative numerator is `w^66 * Q w`, where
`Q w = 4489*w^136 - 4624*w^135 - 270*w^68 - 4624*w + 4489`.
With `y = w + 1/w - 2`, the identity `Q w = w^68 * pairSixtyEightShift y`
reduces the sign classification to a strictly increasing degree-sixty-eight
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyEightM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-eight two-action first coefficient. -/
noncomputable def pairSixtyEightNum (w : ℝ) : ℝ := 1 + 68 * w ^67 - 67 * w ^68

/-- Denominator of the fixed exponent-sixty-eight two-action first coefficient. -/
noncomputable def pairSixtyEightDen (w : ℝ) : ℝ := (1 + w ^67) * (1 + w ^68)

/-- The first coefficient at `pairU 67 w`, as a rational function. -/
noncomputable def pairSixtyEightU (w : ℝ) : ℝ := pairSixtyEightNum w / pairSixtyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyEightCritical (w : ℝ) : ℝ :=
  4489 * w ^136 - 4624 * w ^135 - 270 * w ^68 - 4624 * w + 4489

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-eight polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-540`. -/
noncomputable def pairSixtyEightShift (y : ℝ) : ℝ :=
    4489 * y ^68 +
    605880 * y ^67 +
    39978900 * y ^66 +
    1718887680 * y ^65 +
    54151420050 * y ^64 +
    1332788767488 * y ^63 +
    26683270992000 * y ^62 +
    446765130090000 * y ^61 +
    6383098165566375 * y ^60 +
    79017385954155000 * y ^59 +
    857684134310822676 * y ^58 +
    8241039714147720480 * y ^57 +
    70640474349966142050 * y ^56 +
    543653884723307006880 * y ^55 +
    3776681688367658223600 * y ^54 +
    23788819148012434365408 * y ^53 +
    136385417471177057599755 * y ^52 +
    714015107594495259813000 * y ^51 +
    3422919261951434170589580 * y ^50 +
    15061402582311581149896000 * y ^49 +
    60952568555528377258268430 * y ^48 +
    227259830075323635572875200 * y ^47 +
    781784467394203758421188000 * y ^46 +
    2484337307497136387871775200 * y ^45 +
    7300029849348541889116464750 * y ^44 +
    19850648609875030372339767216 * y ^43 +
    49983515600242340902089858120 * y ^42 +
    116593084668235672243758737600 * y ^41 +
    252019688470380774922219424820 * y ^40 +
    504855015456739293206214379200 * y ^39 +
    937258907642669333457572028192 * y ^38 +
    1612278920329586775077910436800 * y ^37 +
    2569053191298501311050267380375 * y ^36 +
    3790187565344282453705329537800 * y ^35 +
    5174192298813124638529004719500 * y ^34 +
    6531219425355524392211434251648 * y ^33 +
    7615976355376956973556736120990 * y ^32 +
    8195545610967356862813575798400 * y ^31 +
    8128694623979722969792614997440 * y ^30 +
    7420757912695900942803602992800 * y ^29 +
    6225485834615239755230594082174 * y ^28 +
    4790952215456653016576005440240 * y ^27 +
    3375405008231158408523506137000 * y ^26 +
    2172272780221403138379212523840 * y ^25 +
    1273805061245796566430118066500 * y ^24 +
    678706310249612186635100589120 * y ^23 +
    327567652291053889872405544800 * y ^22 +
    142709311535109597411483672000 * y ^21 +
    55904732456964988123909516050 * y ^20 +
    19606385824089836716201374000 * y ^19 +
    6125906326371180093995362632 * y ^18 +
    1695752616296520441244391040 * y ^17 +
    413280765353777210179319700 * y ^16 +
    88044842295340664135149440 * y ^15 +
    16261466561504717998702400 * y ^14 +
    2579091339964524504969024 * y ^13 +
    347357276234673564845700 * y ^12 +
    39206072155060689444000 * y ^11 +
    3650220510988409017200 * y ^10 +
    274969530017959248000 * y ^9 +
    16360687036068575256 * y ^8 +
    745597485028759680 * y ^7 +
    24985038716164800 * y ^6 +
    581662276990080 * y ^5 +
    8640449757225 * y ^4 +
    70895998008 * y ^3 +
    233517780 * y ^2 +
    (-540)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyEightLower : ℝ :=
  965077679550827293196955712833825262249207762077369710796322918624244116156009635991116713496746098240950 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyEightUpper : ℝ :=
  965077679550827293196955712833825262249207762077369710796322918624244116156009635991116713496746098240951 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyEightDen w := by
  unfold pairSixtyEightDen
  positivity

lemma pairSixtyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 67 w = pairSixtyEightU w := by
  unfold pairU pairSixtyEightU pairSixtyEightNum pairSixtyEightDen
  norm_num [Real.rpow_natCast]
  have h67 : (1 + w ^ 67 : ℝ) ≠ 0 := by positivity
  have h68 : (1 + w ^ 68 : ℝ) ≠ 0 := by positivity
  field_simp [h67, h68]
  ring

lemma hasDerivAt_pairSixtyEightNum (w : ℝ) :
    HasDerivAt pairSixtyEightNum (4556 * w ^ 66 - 4556 * w ^ 67) w := by
  unfold pairSixtyEightNum
  convert (((hasDerivAt_pow 67 w).const_mul 68).sub
    ((hasDerivAt_pow 68 w).const_mul 67) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyEightDen (w : ℝ) :
    HasDerivAt pairSixtyEightDen (w ^ 66 * (67 + 68 * w + 135 * w ^ 68)) w := by
  unfold pairSixtyEightDen
  convert ((hasDerivAt_pow 67 w).add_const 1).mul
    ((hasDerivAt_pow 68 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyEightU
      (w ^ 66 * pairSixtyEightCritical w / (pairSixtyEightDen w) ^ 2) w := by
  have hD := (pairSixtyEightDen_pos hw).ne'
  unfold pairSixtyEightU
  convert (hasDerivAt_pairSixtyEightNum w).div (hasDerivAt_pairSixtyEightDen w) hD using 1
  unfold pairSixtyEightCritical pairSixtyEightNum pairSixtyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyEightU : ContinuousOn pairSixtyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyEightU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyEightCritical w = w ^ 68 * pairSixtyEightShift (pairSixtyEightY w) := by
  unfold pairSixtyEightCritical pairSixtyEightShift pairSixtyEightY
  field_simp [hw]
  ring

lemma pairSixtyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyEightY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyEightY
  field_simp [hw]
  ring

lemma pairSixtyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyEightY w := by
  rw [pairSixtyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyEightShift : StrictMonoOn pairSixtyEightShift (Ici 0) := by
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
  unfold pairSixtyEightShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68]

lemma strictAntiOn_pairSixtyEightY : StrictAntiOn pairSixtyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyEightY a - pairSixtyEightY b := by
    rw [show pairSixtyEightY a - pairSixtyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyEightCritical r = 0) : pairSixtyEightShift (pairSixtyEightY r) = 0 := by
  have hmul : r ^ 68 * pairSixtyEightShift (pairSixtyEightY r) = 0 := by
    rw [← pairSixtyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 68 hr.ne')

lemma pairSixtyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyEightCritical r₀ = 0) : 0 < pairSixtyEightCritical w := by
  have hy : pairSixtyEightY r₀ < pairSixtyEightY w :=
    strictAntiOn_pairSixtyEightY hw hr₀ h
  have hs : pairSixtyEightShift (pairSixtyEightY r₀) <
      pairSixtyEightShift (pairSixtyEightY w) :=
    strictMonoOn_pairSixtyEightShift (pairSixtyEightY_nonneg hr₀.1)
      (pairSixtyEightY_nonneg hw.1) hy
  rw [pairSixtyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 68) hs

lemma pairSixtyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyEightCritical r₀ = 0) : pairSixtyEightCritical w < 0 := by
  have hy : pairSixtyEightY w < pairSixtyEightY r₀ :=
    strictAntiOn_pairSixtyEightY hr₀ hw h
  have hs : pairSixtyEightShift (pairSixtyEightY w) <
      pairSixtyEightShift (pairSixtyEightY r₀) :=
    strictMonoOn_pairSixtyEightShift (pairSixtyEightY_nonneg hw.1)
      (pairSixtyEightY_nonneg hr₀.1) hy
  rw [pairSixtyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 68) hs

lemma deriv_pairSixtyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyEightCritical r₀ = 0) : 0 < deriv pairSixtyEightU w := by
  rw [(hasDerivAt_pairSixtyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 66)
      (pairSixtyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyEightDen_pos hw.1.le))

lemma deriv_pairSixtyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyEightCritical r₀ = 0) : deriv pairSixtyEightU w < 0 := by
  rw [(hasDerivAt_pairSixtyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 66)
      (pairSixtyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyEightCritical_root :
    ∃ r ∈ Ioo pairSixtyEightLower pairSixtyEightUpper, pairSixtyEightCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyEightCritical (Icc pairSixtyEightLower pairSixtyEightUpper) := by
    unfold pairSixtyEightCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyEightCritical pairSixtyEightLower := by
    norm_num [pairSixtyEightCritical, pairSixtyEightLower]
  have hupneg : pairSixtyEightCritical pairSixtyEightUpper < 0 := by
    norm_num [pairSixtyEightCritical, pairSixtyEightUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyEightCritical pairSixtyEightLower)
      (-pairSixtyEightCritical pairSixtyEightUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyEightLower, pairSixtyEightUpper] : pairSixtyEightLower ≤ pairSixtyEightUpper)
    hcont.neg hzero
  have hroot : pairSixtyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyEightLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyEightUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyEightLower pairSixtyEightUpper,
      pairSixtyEightCritical r₀ = 0 ∧
      IsMaxOn pairSixtyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyEightU w < pairSixtyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyEightLower] : (0 : ℝ) < pairSixtyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyEightCapU : ℝ :=
  pairSixtyEightNum pairSixtyEightUpper / pairSixtyEightDen pairSixtyEightLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyEightWitnessValue : ℝ :=
  2 * pairSixtyEightU pairSixtyEightLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyEightCap : ℝ := 2 * pairSixtyEightCapU - 1

lemma monotoneOn_pairSixtyEightNum : MonotoneOn pairSixtyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyEightNum w).deriv]
    have hw66 : w ^ 67 = w ^ 66 * w := by rw [pow_succ]
    rw [hw66]
    have hfac : (4556 : ℝ) * w ^ 66 - 4556 * (w ^ 66 * w) =
        4556 * (w ^ 66 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 66) (sub_nonneg.mpr hw.2.le))

lemma pairSixtyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyEightDen a ≤ pairSixtyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyEightDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyEightLower pairSixtyEightUpper,
      pairSixtyEightCritical r₀ = 0 ∧
      IsMaxOn pairSixtyEightU (Icc 0 1) r₀ ∧
      pairSixtyEightWitnessValue < 2 * pairSixtyEightU r₀ - 1 ∧
      2 * pairSixtyEightU r₀ - 1 ≤ pairSixtyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyEightLower] : (0 : ℝ) ≤ pairSixtyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyEightUpper] : pairSixtyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyEightLower
      (by constructor <;> norm_num [pairSixtyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyEightWitnessValue]
    linarith
  · have hN : pairSixtyEightNum r₀ ≤ pairSixtyEightNum pairSixtyEightUpper :=
      monotoneOn_pairSixtyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyEightUpper]) hr₀.2.le
    have hD : pairSixtyEightDen pairSixtyEightLower ≤ pairSixtyEightDen r₀ :=
      pairSixtyEightDen_mono (by norm_num [pairSixtyEightLower]) hr₀.1.le
    have hDr : 0 < pairSixtyEightDen r₀ := pairSixtyEightDen_pos hr₀0
    have hDl : 0 < pairSixtyEightDen pairSixtyEightLower :=
      pairSixtyEightDen_pos (by norm_num [pairSixtyEightLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyEightUpper := by norm_num [pairSixtyEightUpper]
    have hU1 : pairSixtyEightUpper ≤ 1 := by norm_num [pairSixtyEightUpper]
    have hNu : 0 ≤ pairSixtyEightNum pairSixtyEightUpper := by
      have hw67 : 0 ≤ pairSixtyEightUpper ^ 67 := pow_nonneg hU0 67
      have hlin : 0 ≤ 68 - 67 * pairSixtyEightUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyEightUpper ^ 67 * (68 - 67 * pairSixtyEightUpper) :=
        mul_nonneg hw67 hlin
      have hid : pairSixtyEightNum pairSixtyEightUpper =
          1 + pairSixtyEightUpper ^ 67 * (68 - 67 * pairSixtyEightUpper) := by
        unfold pairSixtyEightNum
        ring
      linarith

    have hvalue : pairSixtyEightU r₀ ≤ pairSixtyEightCapU := by
      unfold pairSixtyEightU pairSixtyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyEightCap]
    linarith

lemma pairSixtyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyEightU w ≤ pairSixtyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyEight_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyEightU w ≤ pairSixtyEightU r₀ at h
  dsimp [pairSixtyEightCap] at hup
  dsimp [pairSixtyEightCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyEightCap : (1 : ℝ) ≤ pairSixtyEightCap := by
  norm_num [pairSixtyEightCap, pairSixtyEightCapU, pairSixtyEightNum, pairSixtyEightDen,
    pairSixtyEightLower, pairSixtyEightUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyEightU w) : pairValue 67 w = 2 * pairSixtyEightU w - 1 := by
  have hlower := pairU_lower (s := 67) (w := w) (by norm_num) hw hw1
  rw [pairSixtyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyEightU w ≤ 1) : pairValue 67 w = 1 := by
  have hlower := pairU_lower (s := 67) (w := w) (by norm_num) hw hw1
  rw [pairSixtyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-eight two-action scalar value is at most the cap. -/
lemma pairValue_sixtyEight_le_pairSixtyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 67 w ≤ pairSixtyEightCap := by
  have huCap : pairSixtyEightU w ≤ pairSixtyEightCapU :=
    pairSixtyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyEightU w
  · rw [pairValue_sixtyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyEightCap]
    linarith
  · rw [pairValue_sixtyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyEightCap

lemma one_le_pairSixtyEightU_lower : 1 ≤ pairSixtyEightU pairSixtyEightLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyEightLower := by norm_num [pairSixtyEightLower]
  have hLle : pairSixtyEightLower ≤ 28 / 29 := by norm_num [pairSixtyEightLower]
  have hL68 : pairSixtyEightLower ^ 68 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 67 - 68 * pairSixtyEightLower - pairSixtyEightLower ^ 68 := by
    nlinarith [hLle, hL68]
  have hnon : 0 ≤ pairSixtyEightLower ^ 67 *
      (67 - 68 * pairSixtyEightLower - pairSixtyEightLower ^ 68) :=
    mul_nonneg (pow_nonneg hL0 67) hpos
  have hden : 0 < pairSixtyEightDen pairSixtyEightLower := pairSixtyEightDen_pos hL0
  rw [pairSixtyEightU, le_div_iff₀ hden]
  unfold pairSixtyEightNum pairSixtyEightDen
  have hid : (1 + 68 * pairSixtyEightLower ^ 67 - 67 * pairSixtyEightLower ^ 68) -
      (1 + pairSixtyEightLower ^ 67) * (1 + pairSixtyEightLower ^ 68) =
      pairSixtyEightLower ^ 67 *
        (67 - 68 * pairSixtyEightLower - pairSixtyEightLower ^ 68) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyEight_lower_eq_witness :
    pairValue 67 pairSixtyEightLower = pairSixtyEightWitnessValue := by
  rw [pairValue_sixtyEight_eq_two_mul_sub_one
    (by norm_num [pairSixtyEightLower]) (by norm_num [pairSixtyEightLower])
    one_le_pairSixtyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyEightWitnessValue_le_sharpMenuConstant :
    pairSixtyEightWitnessValue ≤ sharpMenuConstant 2 68 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 68) (w := pairSixtyEightLower)
    (by norm_num) (by norm_num [pairSixtyEightLower]) (by norm_num [pairSixtyEightLower])
  have hsub : (68 : ℝ) - 1 = 67 := by norm_num
  rw [hsub, pairValue_sixtyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyEight_le_pairSixtyEightCap :
    sharpMenuConstant 2 68 ≤ pairSixtyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 68)]
  apply csSup_le (fixedPairValueSet_nonempty 68)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (68 : ℝ) - 1 = 67 := by norm_num
  rw [hsub]
  exact pairValue_sixtyEight_le_pairSixtyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-eight menus. -/
lemma universalMenuBound_two_sixtyEight_pairSixtyEightCap :
    UniversalMenuBound 2 68 pairSixtyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyEight_le_pairSixtyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyEight_pairSixtyEightCap :
    MenuMeanBound (Fin 2) 2 68 pairSixtyEightCap :=
  universalMenuBound_two_sixtyEight_pairSixtyEightCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-eight sharp constant. -/
theorem sharpMenuConstant_two_sixtyEight_bracket :
    pairSixtyEightWitnessValue ≤ sharpMenuConstant 2 68 ∧
      sharpMenuConstant 2 68 ≤ pairSixtyEightCap :=
  ⟨pairSixtyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyEight_le_pairSixtyEightCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyEightCompactWitness : ℝ :=
  11996690026521047240381502004148968110046325920445943283904385119985079568662425155828171243662577051 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyEightCompactCap : ℝ :=
  11996690026521047240381502004148968110046325920445943283904385119985079568662425155828171243662577052 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyEightCompactWitness_le_witness :
    pairSixtyEightCompactWitness ≤ pairSixtyEightWitnessValue := by
  norm_num [pairSixtyEightCompactWitness, pairSixtyEightWitnessValue, pairSixtyEightU,
    pairSixtyEightNum, pairSixtyEightDen, pairSixtyEightLower]

lemma pairSixtyEightCap_le_compactCap :
    pairSixtyEightCap ≤ pairSixtyEightCompactCap := by
  norm_num [pairSixtyEightCompactCap, pairSixtyEightCap, pairSixtyEightCapU,
    pairSixtyEightNum, pairSixtyEightDen, pairSixtyEightLower, pairSixtyEightUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyEight_compact_bracket :
    pairSixtyEightCompactWitness ≤ sharpMenuConstant 2 68 ∧
      sharpMenuConstant 2 68 ≤ pairSixtyEightCompactCap := by
  constructor
  · exact pairSixtyEightCompactWitness_le_witness.trans
      pairSixtyEightWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyEight_le_pairSixtyEightCap.trans
      pairSixtyEightCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyEight_compactCap :
    UniversalMenuBound 2 68 pairSixtyEightCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyEight_le_pairSixtyEightCap.trans
      pairSixtyEightCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyEight_compactCap :
    MenuMeanBound (Fin 2) 2 68 pairSixtyEightCompactCap :=
  universalMenuBound_two_sixtyEight_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSixtyEight_compact_bracket_width :
    pairSixtyEightCompactCap - pairSixtyEightCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyEightCompactCap, pairSixtyEightCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtyEight_compact_bracket_width_certificate :
    0 < pairSixtyEightCompactCap - pairSixtyEightCompactWitness ∧
      pairSixtyEightCompactCap - pairSixtyEightCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyEight_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyEightM8
