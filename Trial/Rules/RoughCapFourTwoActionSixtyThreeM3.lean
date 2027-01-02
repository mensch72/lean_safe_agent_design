import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-three bracket

At exponent sixty-three the fixed-pair scalar value is `pairValue 62 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 63*w^62 - 62*w^63) / ((1 + w^62) * (1 + w^63))`.
The derivative numerator is `w^61 * Q w`, where
`Q w = 3844*w^126 - 3969*w^125 - 250*w^63 - 3969*w + 3844`.
With `y = w + 1/w - 2`, the identity `Q w = w^63 * pairSixtyThreeShift y`
reduces the sign classification to a strictly increasing degree-sixty-three
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `25 * 10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyThreeM3

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-three two-action first coefficient. -/
noncomputable def pairSixtyThreeNum (w : ℝ) : ℝ := 1 + 63 * w ^62 - 62 * w ^63

/-- Denominator of the fixed exponent-sixty-three two-action first coefficient. -/
noncomputable def pairSixtyThreeDen (w : ℝ) : ℝ := (1 + w ^62) * (1 + w ^63)

/-- The first coefficient at `pairU 62 w`, as a rational function. -/
noncomputable def pairSixtyThreeU (w : ℝ) : ℝ := pairSixtyThreeNum w / pairSixtyThreeDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyThreeCritical (w : ℝ) : ℝ :=
  3844 * w ^126 - 3969 * w ^125 - 250 * w ^63 - 3969 * w + 3844

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-three polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-500`. -/
noncomputable def pairSixtyThreeShift (y : ℝ) : ℝ :=
    3844 * y ^63 +
    480375 * y ^62 +
    29295000 * y ^61 +
    1161872250 * y ^60 +
    33699015000 * y ^59 +
    762045122475 * y ^58 +
    13987866438000 * y ^57 +
    214254221073750 * y ^56 +
    2793994905303000 * y ^55 +
    31493897092253750 * y ^54 +
    310501405898283600 * y ^53 +
    2702887882315708500 * y ^52 +
    20933349959053350000 * y ^51 +
    145152653744920507875 * y ^50 +
    905845888944740700000 * y ^49 +
    5110045933769054790750 * y ^48 +
    26153699860125827955000 * y ^47 +
    121822061049243386606250 * y ^46 +
    517772573953936631330000 * y ^45 +
    2012462846968430011837500 * y ^44 +
    7166239793669907056106000 * y ^43 +
    23414810402067066149763750 * y ^42 +
    70285259562659714204100000 * y ^41 +
    194016976412960859420307500 * y ^40 +
    492882257080230599965950000 * y ^39 +
    1152939799293505309322456220 * y ^38 +
    2484126575684362223828388000 * y ^37 +
    4930648060643343890770485000 * y ^36 +
    9015212267244880233189948000 * y ^35 +
    15180597989310360255748666875 * y ^34 +
    23532267326502243938395636800 * y ^33 +
    33561644558076671042459202750 * y ^32 +
    44003821168758174311653065000 * y ^31 +
    52989142491733191064487097750 * y ^30 +
    58536921335851301722042230000 * y ^29 +
    59241753653976858212164779300 * y ^28 +
    54839779356943482748764918000 * y ^27 +
    46349770990707170084508243750 * y ^26 +
    35693529631173986225514588000 * y ^25 +
    24986712317589123978927487500 * y ^24 +
    15858574242283675208722878000 * y ^23 +
    9098461386232596364206307500 * y ^22 +
    4702972145111622632319300000 * y ^21 +
    2181960332441322593366745000 * y ^20 +
    904800137854455939833100000 * y ^19 +
    333742791589463053609425250 * y ^18 +
    108910205549606254018680000 * y ^17 +
    31249296907390092320212500 * y ^16 +
    7828106700033073631730000 * y ^15 +
    1698171834766266356737500 * y ^14 +
    316016715589734736170720 * y ^13 +
    49892234509508111721000 * y ^12 +
    6595582299369785820000 * y ^11 +
    718669580733217228500 * y ^10 +
    63315235768532440000 * y ^9 +
    4403286851175210600 * y ^8 +
    234425209468068000 * y ^7 +
    9172985062605000 * y ^6 +
    249271030008000 * y ^5 +
    4320953910000 * y ^4 +
    41362977600 * y ^3 +
    158925375 * y ^2 +
    (-500)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyThreeLower : ℝ :=
  9623370407186037286508289200603633033715160624442106378226807009266300083671293547208114796162092258 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyThreeUpper : ℝ :=
  9623370407186037286508289200603633033715160624442106378226807009266300083671293547208114796162092259 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyThreeDen w := by
  unfold pairSixtyThreeDen
  positivity

lemma pairSixtyThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 62 w = pairSixtyThreeU w := by
  unfold pairU pairSixtyThreeU pairSixtyThreeNum pairSixtyThreeDen
  norm_num [Real.rpow_natCast]
  have h62 : (1 + w ^ 62 : ℝ) ≠ 0 := by positivity
  have h63 : (1 + w ^ 63 : ℝ) ≠ 0 := by positivity
  field_simp [h62, h63]
  ring

lemma hasDerivAt_pairSixtyThreeNum (w : ℝ) :
    HasDerivAt pairSixtyThreeNum (3906 * w ^ 61 - 3906 * w ^ 62) w := by
  unfold pairSixtyThreeNum
  convert (((hasDerivAt_pow 62 w).const_mul 63).sub
    ((hasDerivAt_pow 63 w).const_mul 62) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyThreeDen (w : ℝ) :
    HasDerivAt pairSixtyThreeDen (w ^ 61 * (62 + 63 * w + 125 * w ^ 63)) w := by
  unfold pairSixtyThreeDen
  convert ((hasDerivAt_pow 62 w).add_const 1).mul
    ((hasDerivAt_pow 63 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyThreeU
      (w ^ 61 * pairSixtyThreeCritical w / (pairSixtyThreeDen w) ^ 2) w := by
  have hD := (pairSixtyThreeDen_pos hw).ne'
  unfold pairSixtyThreeU
  convert (hasDerivAt_pairSixtyThreeNum w).div (hasDerivAt_pairSixtyThreeDen w) hD using 1
  unfold pairSixtyThreeCritical pairSixtyThreeNum pairSixtyThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyThreeU : ContinuousOn pairSixtyThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyThreeU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyThreeCritical w = w ^ 63 * pairSixtyThreeShift (pairSixtyThreeY w) := by
  unfold pairSixtyThreeCritical pairSixtyThreeShift pairSixtyThreeY
  field_simp [hw]
  ring

lemma pairSixtyThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyThreeY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyThreeY
  field_simp [hw]
  ring

lemma pairSixtyThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyThreeY w := by
  rw [pairSixtyThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyThreeShift : StrictMonoOn pairSixtyThreeShift (Ici 0) := by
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
  unfold pairSixtyThreeShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63]

lemma strictAntiOn_pairSixtyThreeY : StrictAntiOn pairSixtyThreeY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyThreeY a - pairSixtyThreeY b := by
    rw [show pairSixtyThreeY a - pairSixtyThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyThreeCritical r = 0) : pairSixtyThreeShift (pairSixtyThreeY r) = 0 := by
  have hmul : r ^ 63 * pairSixtyThreeShift (pairSixtyThreeY r) = 0 := by
    rw [← pairSixtyThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 63 hr.ne')

lemma pairSixtyThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyThreeCritical r₀ = 0) : 0 < pairSixtyThreeCritical w := by
  have hy : pairSixtyThreeY r₀ < pairSixtyThreeY w :=
    strictAntiOn_pairSixtyThreeY hw hr₀ h
  have hs : pairSixtyThreeShift (pairSixtyThreeY r₀) <
      pairSixtyThreeShift (pairSixtyThreeY w) :=
    strictMonoOn_pairSixtyThreeShift (pairSixtyThreeY_nonneg hr₀.1)
      (pairSixtyThreeY_nonneg hw.1) hy
  rw [pairSixtyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 63) hs

lemma pairSixtyThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyThreeCritical r₀ = 0) : pairSixtyThreeCritical w < 0 := by
  have hy : pairSixtyThreeY w < pairSixtyThreeY r₀ :=
    strictAntiOn_pairSixtyThreeY hr₀ hw h
  have hs : pairSixtyThreeShift (pairSixtyThreeY w) <
      pairSixtyThreeShift (pairSixtyThreeY r₀) :=
    strictMonoOn_pairSixtyThreeShift (pairSixtyThreeY_nonneg hw.1)
      (pairSixtyThreeY_nonneg hr₀.1) hy
  rw [pairSixtyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 63) hs

lemma deriv_pairSixtyThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyThreeCritical r₀ = 0) : 0 < deriv pairSixtyThreeU w := by
  rw [(hasDerivAt_pairSixtyThreeU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 61)
      (pairSixtyThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyThreeDen_pos hw.1.le))

lemma deriv_pairSixtyThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyThreeCritical r₀ = 0) : deriv pairSixtyThreeU w < 0 := by
  rw [(hasDerivAt_pairSixtyThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 61)
      (pairSixtyThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyThreeCritical_root :
    ∃ r ∈ Ioo pairSixtyThreeLower pairSixtyThreeUpper, pairSixtyThreeCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyThreeCritical (Icc pairSixtyThreeLower pairSixtyThreeUpper) := by
    unfold pairSixtyThreeCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyThreeCritical pairSixtyThreeLower := by
    norm_num [pairSixtyThreeCritical, pairSixtyThreeLower]
  have hupneg : pairSixtyThreeCritical pairSixtyThreeUpper < 0 := by
    norm_num [pairSixtyThreeCritical, pairSixtyThreeUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyThreeCritical pairSixtyThreeLower)
      (-pairSixtyThreeCritical pairSixtyThreeUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyThreeLower, pairSixtyThreeUpper] : pairSixtyThreeLower ≤ pairSixtyThreeUpper)
    hcont.neg hzero
  have hroot : pairSixtyThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyThreeLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyThreeUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyThreeLower pairSixtyThreeUpper,
      pairSixtyThreeCritical r₀ = 0 ∧
      IsMaxOn pairSixtyThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyThreeU w < pairSixtyThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyThreeLower] : (0 : ℝ) < pairSixtyThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyThreeCapU : ℝ :=
  pairSixtyThreeNum pairSixtyThreeUpper / pairSixtyThreeDen pairSixtyThreeLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyThreeWitnessValue : ℝ :=
  2 * pairSixtyThreeU pairSixtyThreeLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyThreeCap : ℝ := 2 * pairSixtyThreeCapU - 1

lemma monotoneOn_pairSixtyThreeNum : MonotoneOn pairSixtyThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyThreeNum w).deriv]
    have hw62 : w ^ 62 = w ^ 61 * w := by rw [pow_succ]
    rw [hw62]
    have hfac : (3906 : ℝ) * w ^ 61 - 3906 * (w ^ 61 * w) =
        3906 * (w ^ 61 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 61) (sub_nonneg.mpr hw.2.le))

lemma pairSixtyThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyThreeDen a ≤ pairSixtyThreeDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyThreeDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyThreeLower pairSixtyThreeUpper,
      pairSixtyThreeCritical r₀ = 0 ∧
      IsMaxOn pairSixtyThreeU (Icc 0 1) r₀ ∧
      pairSixtyThreeWitnessValue < 2 * pairSixtyThreeU r₀ - 1 ∧
      2 * pairSixtyThreeU r₀ - 1 ≤ pairSixtyThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyThreeLower] : (0 : ℝ) ≤ pairSixtyThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyThreeUpper] : pairSixtyThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyThreeLower
      (by constructor <;> norm_num [pairSixtyThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyThreeWitnessValue]
    linarith
  · have hN : pairSixtyThreeNum r₀ ≤ pairSixtyThreeNum pairSixtyThreeUpper :=
      monotoneOn_pairSixtyThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyThreeUpper]) hr₀.2.le
    have hD : pairSixtyThreeDen pairSixtyThreeLower ≤ pairSixtyThreeDen r₀ :=
      pairSixtyThreeDen_mono (by norm_num [pairSixtyThreeLower]) hr₀.1.le
    have hDr : 0 < pairSixtyThreeDen r₀ := pairSixtyThreeDen_pos hr₀0
    have hDl : 0 < pairSixtyThreeDen pairSixtyThreeLower :=
      pairSixtyThreeDen_pos (by norm_num [pairSixtyThreeLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyThreeUpper := by norm_num [pairSixtyThreeUpper]
    have hU1 : pairSixtyThreeUpper ≤ 1 := by norm_num [pairSixtyThreeUpper]
    have hNu : 0 ≤ pairSixtyThreeNum pairSixtyThreeUpper := by
      have hw62 : 0 ≤ pairSixtyThreeUpper ^ 62 := pow_nonneg hU0 62
      have hlin : 0 ≤ 63 - 62 * pairSixtyThreeUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyThreeUpper ^ 62 * (63 - 62 * pairSixtyThreeUpper) :=
        mul_nonneg hw62 hlin
      have hid : pairSixtyThreeNum pairSixtyThreeUpper =
          1 + pairSixtyThreeUpper ^ 62 * (63 - 62 * pairSixtyThreeUpper) := by
        unfold pairSixtyThreeNum
        ring
      linarith

    have hvalue : pairSixtyThreeU r₀ ≤ pairSixtyThreeCapU := by
      unfold pairSixtyThreeU pairSixtyThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyThreeCap]
    linarith

lemma pairSixtyThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyThreeU w ≤ pairSixtyThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyThree_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyThreeU w ≤ pairSixtyThreeU r₀ at h
  dsimp [pairSixtyThreeCap] at hup
  dsimp [pairSixtyThreeCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyThreeCap : (1 : ℝ) ≤ pairSixtyThreeCap := by
  norm_num [pairSixtyThreeCap, pairSixtyThreeCapU, pairSixtyThreeNum, pairSixtyThreeDen,
    pairSixtyThreeLower, pairSixtyThreeUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyThree_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyThreeU w) : pairValue 62 w = 2 * pairSixtyThreeU w - 1 := by
  have hlower := pairU_lower (s := 62) (w := w) (by norm_num) hw hw1
  rw [pairSixtyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyThree_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyThreeU w ≤ 1) : pairValue 62 w = 1 := by
  have hlower := pairU_lower (s := 62) (w := w) (by norm_num) hw hw1
  rw [pairSixtyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-three two-action scalar value is at most the cap. -/
lemma pairValue_sixtyThree_le_pairSixtyThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 62 w ≤ pairSixtyThreeCap := by
  have huCap : pairSixtyThreeU w ≤ pairSixtyThreeCapU :=
    pairSixtyThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyThreeU w
  · rw [pairValue_sixtyThree_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyThreeCap]
    linarith
  · rw [pairValue_sixtyThree_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyThreeCap

lemma one_le_pairSixtyThreeU_lower : 1 ≤ pairSixtyThreeU pairSixtyThreeLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyThreeLower := by norm_num [pairSixtyThreeLower]
  have hLle : pairSixtyThreeLower ≤ 26 / 27 := by norm_num [pairSixtyThreeLower]
  have hL63 : pairSixtyThreeLower ^ 63 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 62 - 63 * pairSixtyThreeLower - pairSixtyThreeLower ^ 63 := by
    nlinarith [hLle, hL63]
  have hnon : 0 ≤ pairSixtyThreeLower ^ 62 *
      (62 - 63 * pairSixtyThreeLower - pairSixtyThreeLower ^ 63) :=
    mul_nonneg (pow_nonneg hL0 62) hpos
  have hden : 0 < pairSixtyThreeDen pairSixtyThreeLower := pairSixtyThreeDen_pos hL0
  rw [pairSixtyThreeU, le_div_iff₀ hden]
  unfold pairSixtyThreeNum pairSixtyThreeDen
  have hid : (1 + 63 * pairSixtyThreeLower ^ 62 - 62 * pairSixtyThreeLower ^ 63) -
      (1 + pairSixtyThreeLower ^ 62) * (1 + pairSixtyThreeLower ^ 63) =
      pairSixtyThreeLower ^ 62 *
        (62 - 63 * pairSixtyThreeLower - pairSixtyThreeLower ^ 63) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyThree_lower_eq_witness :
    pairValue 62 pairSixtyThreeLower = pairSixtyThreeWitnessValue := by
  rw [pairValue_sixtyThree_eq_two_mul_sub_one
    (by norm_num [pairSixtyThreeLower]) (by norm_num [pairSixtyThreeLower])
    one_le_pairSixtyThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyThreeWitnessValue_le_sharpMenuConstant :
    pairSixtyThreeWitnessValue ≤ sharpMenuConstant 2 63 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 63) (w := pairSixtyThreeLower)
    (by norm_num) (by norm_num [pairSixtyThreeLower]) (by norm_num [pairSixtyThreeLower])
  have hsub : (63 : ℝ) - 1 = 62 := by norm_num
  rw [hsub, pairValue_sixtyThree_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyThree_le_pairSixtyThreeCap :
    sharpMenuConstant 2 63 ≤ pairSixtyThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 63)]
  apply csSup_le (fixedPairValueSet_nonempty 63)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (63 : ℝ) - 1 = 62 := by norm_num
  rw [hsub]
  exact pairValue_sixtyThree_le_pairSixtyThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-three menus. -/
lemma universalMenuBound_two_sixtyThree_pairSixtyThreeCap :
    UniversalMenuBound 2 63 pairSixtyThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyThree_le_pairSixtyThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyThree_pairSixtyThreeCap :
    MenuMeanBound (Fin 2) 2 63 pairSixtyThreeCap :=
  universalMenuBound_two_sixtyThree_pairSixtyThreeCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-three sharp constant. -/
theorem sharpMenuConstant_two_sixtyThree_bracket :
    pairSixtyThreeWitnessValue ≤ sharpMenuConstant 2 63 ∧
      sharpMenuConstant 2 63 ≤ pairSixtyThreeCap :=
  ⟨pairSixtyThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyThree_le_pairSixtyThreeCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyThreeCompactWitness : ℝ :=
  11996673989451904321321304405181918268784126799687516802852709914477726004209136629042060769421897706 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyThreeCompactCap : ℝ :=
  11996673989451904321321304405181918268784126799687516802852709914477726004209136629042060769421897731 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyThreeCompactWitness_le_witness :
    pairSixtyThreeCompactWitness ≤ pairSixtyThreeWitnessValue := by
  norm_num [pairSixtyThreeCompactWitness, pairSixtyThreeWitnessValue, pairSixtyThreeU,
    pairSixtyThreeNum, pairSixtyThreeDen, pairSixtyThreeLower]

lemma pairSixtyThreeCap_le_compactCap :
    pairSixtyThreeCap ≤ pairSixtyThreeCompactCap := by
  norm_num [pairSixtyThreeCompactCap, pairSixtyThreeCap, pairSixtyThreeCapU,
    pairSixtyThreeNum, pairSixtyThreeDen, pairSixtyThreeLower, pairSixtyThreeUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyThree_compact_bracket :
    pairSixtyThreeCompactWitness ≤ sharpMenuConstant 2 63 ∧
      sharpMenuConstant 2 63 ≤ pairSixtyThreeCompactCap := by
  constructor
  · exact pairSixtyThreeCompactWitness_le_witness.trans
      pairSixtyThreeWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyThree_le_pairSixtyThreeCap.trans
      pairSixtyThreeCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyThree_compactCap :
    UniversalMenuBound 2 63 pairSixtyThreeCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyThree_le_pairSixtyThreeCap.trans
      pairSixtyThreeCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyThree_compactCap :
    MenuMeanBound (Fin 2) 2 63 pairSixtyThreeCompactCap :=
  universalMenuBound_two_sixtyThree_compactCap (Fin 2)

/-- The compact rational bracket has width `25 * 10⁻^100`. -/
lemma pairSixtyThree_compact_bracket_width :
    pairSixtyThreeCompactCap - pairSixtyThreeCompactWitness =
      25 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyThreeCompactCap, pairSixtyThreeCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtyThree_compact_bracket_width_certificate :
    0 < pairSixtyThreeCompactCap - pairSixtyThreeCompactWitness ∧
      pairSixtyThreeCompactCap - pairSixtyThreeCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyThree_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyThreeM3
