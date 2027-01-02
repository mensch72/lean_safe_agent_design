import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-four bracket

At exponent sixty-four the fixed-pair scalar value is `pairValue 63 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 64*w^63 - 63*w^64) / ((1 + w^63) * (1 + w^64))`.
The derivative numerator is `w^62 * Q w`, where
`Q w = 3969*w^128 - 4096*w^127 - 254*w^64 - 4096*w + 3969`.
With `y = w + 1/w - 2`, the identity `Q w = w^64 * pairSixtyFourShift y`
reduces the sign classification to a strictly increasing degree-sixty-four
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `25 * 10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyFourM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-four two-action first coefficient. -/
noncomputable def pairSixtyFourNum (w : ℝ) : ℝ := 1 + 64 * w ^63 - 63 * w ^64

/-- Denominator of the fixed exponent-sixty-four two-action first coefficient. -/
noncomputable def pairSixtyFourDen (w : ℝ) : ℝ := (1 + w ^63) * (1 + w ^64)

/-- The first coefficient at `pairU 63 w`, as a rational function. -/
noncomputable def pairSixtyFourU (w : ℝ) : ℝ := pairSixtyFourNum w / pairSixtyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyFourCritical (w : ℝ) : ℝ :=
  3969 * w ^128 - 4096 * w ^127 - 254 * w ^64 - 4096 * w + 3969

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-four polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-508`. -/
noncomputable def pairSixtyFourShift (y : ℝ) : ℝ :=
    3969 * y ^64 +
    503936 * y ^63 +
    31235904 * y ^62 +
    1259677440 * y ^61 +
    37165519776 * y ^60 +
    855292306176 * y ^59 +
    15984265175424 * y ^58 +
    249391926830592 * y ^57 +
    3314388394334160 * y ^56 +
    38093506796636928 * y ^55 +
    383147843685642112 * y ^54 +
    3404479461832770048 * y ^53 +
    26929831060759967424 * y ^52 +
    190834028156744179200 * y ^51 +
    1217858858981898206976 * y ^50 +
    7030205658262852623360 * y ^49 +
    36845079584389004091240 * y ^48 +
    175870381013117248792320 * y ^47 +
    766583002999935674582400 * y ^46 +
    3058096682359544125780480 * y ^45 +
    11186281226689653602831040 * y ^44 +
    37578836801902583581954560 * y ^43 +
    116086922056258743819290880 * y ^42 +
    330107684385445779389875200 * y ^41 +
    864789991381847732621303520 * y ^40 +
    2088365654401855721129534976 * y ^39 +
    4650667339284174270061004544 * y ^38 +
    9552722102313439041206387712 * y ^37 +
    18098977552152496387695323520 * y ^36 +
    31625083848240887625942985728 * y ^35 +
    50947262124227967239731680768 * y ^34 +
    75632364365585734357842143232 * y ^33 +
    103395848447566270685129796756 * y ^32 +
    130059293985333251201860404480 * y ^31 +
    150375745790885308088948402304 * y ^30 +
    159619232413713340520203101696 * y ^29 +
    155328056032104485015637201984 * y ^28 +
    138345798321109188744880737792 * y ^27 +
    112571553812893627515537196800 * y ^26 +
    83507625373928363684253047808 * y ^25 +
    56341650979655930239555307040 * y ^24 +
    34481107073198884431793743360 * y ^23 +
    19084463005754462773746804480 * y ^22 +
    9520593789718779615021081600 * y ^21 +
    4264715054929066695567630720 * y ^20 +
    1708075862821397700920540160 * y ^19 +
    608731873220567898959306240 * y ^18 +
    191990528224759837969643520 * y ^17 +
    53256866264878495401982800 * y ^16 +
    12901297029245291193838080 * y ^15 +
    2707118170700635313586432 * y ^14 +
    487397317706520670891008 * y ^13 +
    74463479094051769163904 * y ^12 +
    9527569528514342538240 * y ^11 +
    1004962813281649829376 * y ^10 +
    85720733792823105536 * y ^9 +
    5772567020379372864 * y ^8 +
    297618922640397312 * y ^7 +
    11279077944476160 * y ^6 +
    296877026654208 * y ^5 +
    4984875447552 * y ^4 +
    46225041408 * y ^3 +
    172053504 * y ^2 +
    (-508)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyFourLower : ℝ :=
  9629190461478229489888853836868035284768547857554139053155019640137115957396292489205557016864884197 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyFourUpper : ℝ :=
  9629190461478229489888853836868035284768547857554139053155019640137115957396292489205557016864884198 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyFourDen w := by
  unfold pairSixtyFourDen
  positivity

lemma pairSixtyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 63 w = pairSixtyFourU w := by
  unfold pairU pairSixtyFourU pairSixtyFourNum pairSixtyFourDen
  norm_num [Real.rpow_natCast]
  have h62 : (1 + w ^ 63 : ℝ) ≠ 0 := by positivity
  have h63 : (1 + w ^ 64 : ℝ) ≠ 0 := by positivity
  field_simp [h62, h63]
  ring

lemma hasDerivAt_pairSixtyFourNum (w : ℝ) :
    HasDerivAt pairSixtyFourNum (4032 * w ^ 62 - 4032 * w ^ 63) w := by
  unfold pairSixtyFourNum
  convert (((hasDerivAt_pow 63 w).const_mul 64).sub
    ((hasDerivAt_pow 64 w).const_mul 63) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyFourDen (w : ℝ) :
    HasDerivAt pairSixtyFourDen (w ^ 62 * (63 + 64 * w + 127 * w ^ 64)) w := by
  unfold pairSixtyFourDen
  convert ((hasDerivAt_pow 63 w).add_const 1).mul
    ((hasDerivAt_pow 64 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyFourU
      (w ^ 62 * pairSixtyFourCritical w / (pairSixtyFourDen w) ^ 2) w := by
  have hD := (pairSixtyFourDen_pos hw).ne'
  unfold pairSixtyFourU
  convert (hasDerivAt_pairSixtyFourNum w).div (hasDerivAt_pairSixtyFourDen w) hD using 1
  unfold pairSixtyFourCritical pairSixtyFourNum pairSixtyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyFourU : ContinuousOn pairSixtyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyFourU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyFourCritical w = w ^ 64 * pairSixtyFourShift (pairSixtyFourY w) := by
  unfold pairSixtyFourCritical pairSixtyFourShift pairSixtyFourY
  field_simp [hw]
  ring

lemma pairSixtyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyFourY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyFourY
  field_simp [hw]
  ring

lemma pairSixtyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyFourY w := by
  rw [pairSixtyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyFourShift : StrictMonoOn pairSixtyFourShift (Ici 0) := by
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
  unfold pairSixtyFourShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64]

lemma strictAntiOn_pairSixtyFourY : StrictAntiOn pairSixtyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyFourY a - pairSixtyFourY b := by
    rw [show pairSixtyFourY a - pairSixtyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyFourCritical r = 0) : pairSixtyFourShift (pairSixtyFourY r) = 0 := by
  have hmul : r ^ 64 * pairSixtyFourShift (pairSixtyFourY r) = 0 := by
    rw [← pairSixtyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 64 hr.ne')

lemma pairSixtyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyFourCritical r₀ = 0) : 0 < pairSixtyFourCritical w := by
  have hy : pairSixtyFourY r₀ < pairSixtyFourY w :=
    strictAntiOn_pairSixtyFourY hw hr₀ h
  have hs : pairSixtyFourShift (pairSixtyFourY r₀) <
      pairSixtyFourShift (pairSixtyFourY w) :=
    strictMonoOn_pairSixtyFourShift (pairSixtyFourY_nonneg hr₀.1)
      (pairSixtyFourY_nonneg hw.1) hy
  rw [pairSixtyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 64) hs

lemma pairSixtyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyFourCritical r₀ = 0) : pairSixtyFourCritical w < 0 := by
  have hy : pairSixtyFourY w < pairSixtyFourY r₀ :=
    strictAntiOn_pairSixtyFourY hr₀ hw h
  have hs : pairSixtyFourShift (pairSixtyFourY w) <
      pairSixtyFourShift (pairSixtyFourY r₀) :=
    strictMonoOn_pairSixtyFourShift (pairSixtyFourY_nonneg hw.1)
      (pairSixtyFourY_nonneg hr₀.1) hy
  rw [pairSixtyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 64) hs

lemma deriv_pairSixtyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyFourCritical r₀ = 0) : 0 < deriv pairSixtyFourU w := by
  rw [(hasDerivAt_pairSixtyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 62)
      (pairSixtyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyFourDen_pos hw.1.le))

lemma deriv_pairSixtyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyFourCritical r₀ = 0) : deriv pairSixtyFourU w < 0 := by
  rw [(hasDerivAt_pairSixtyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 62)
      (pairSixtyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyFourCritical_root :
    ∃ r ∈ Ioo pairSixtyFourLower pairSixtyFourUpper, pairSixtyFourCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyFourCritical (Icc pairSixtyFourLower pairSixtyFourUpper) := by
    unfold pairSixtyFourCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyFourCritical pairSixtyFourLower := by
    norm_num [pairSixtyFourCritical, pairSixtyFourLower]
  have hupneg : pairSixtyFourCritical pairSixtyFourUpper < 0 := by
    norm_num [pairSixtyFourCritical, pairSixtyFourUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyFourCritical pairSixtyFourLower)
      (-pairSixtyFourCritical pairSixtyFourUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyFourLower, pairSixtyFourUpper] : pairSixtyFourLower ≤ pairSixtyFourUpper)
    hcont.neg hzero
  have hroot : pairSixtyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyFourLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyFourUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyFourLower pairSixtyFourUpper,
      pairSixtyFourCritical r₀ = 0 ∧
      IsMaxOn pairSixtyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyFourU w < pairSixtyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyFourLower] : (0 : ℝ) < pairSixtyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyFourCapU : ℝ :=
  pairSixtyFourNum pairSixtyFourUpper / pairSixtyFourDen pairSixtyFourLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyFourWitnessValue : ℝ :=
  2 * pairSixtyFourU pairSixtyFourLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyFourCap : ℝ := 2 * pairSixtyFourCapU - 1

lemma monotoneOn_pairSixtyFourNum : MonotoneOn pairSixtyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyFourNum w).deriv]
    have hw62 : w ^ 63 = w ^ 62 * w := by rw [pow_succ]
    rw [hw62]
    have hfac : (4032 : ℝ) * w ^ 62 - 4032 * (w ^ 62 * w) =
        4032 * (w ^ 62 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 62) (sub_nonneg.mpr hw.2.le))

lemma pairSixtyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyFourDen a ≤ pairSixtyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyFourDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyFourLower pairSixtyFourUpper,
      pairSixtyFourCritical r₀ = 0 ∧
      IsMaxOn pairSixtyFourU (Icc 0 1) r₀ ∧
      pairSixtyFourWitnessValue < 2 * pairSixtyFourU r₀ - 1 ∧
      2 * pairSixtyFourU r₀ - 1 ≤ pairSixtyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyFourLower] : (0 : ℝ) ≤ pairSixtyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyFourUpper] : pairSixtyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyFourLower
      (by constructor <;> norm_num [pairSixtyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyFourWitnessValue]
    linarith
  · have hN : pairSixtyFourNum r₀ ≤ pairSixtyFourNum pairSixtyFourUpper :=
      monotoneOn_pairSixtyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyFourUpper]) hr₀.2.le
    have hD : pairSixtyFourDen pairSixtyFourLower ≤ pairSixtyFourDen r₀ :=
      pairSixtyFourDen_mono (by norm_num [pairSixtyFourLower]) hr₀.1.le
    have hDr : 0 < pairSixtyFourDen r₀ := pairSixtyFourDen_pos hr₀0
    have hDl : 0 < pairSixtyFourDen pairSixtyFourLower :=
      pairSixtyFourDen_pos (by norm_num [pairSixtyFourLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyFourUpper := by norm_num [pairSixtyFourUpper]
    have hU1 : pairSixtyFourUpper ≤ 1 := by norm_num [pairSixtyFourUpper]
    have hNu : 0 ≤ pairSixtyFourNum pairSixtyFourUpper := by
      have hw62 : 0 ≤ pairSixtyFourUpper ^ 63 := pow_nonneg hU0 63
      have hlin : 0 ≤ 64 - 63 * pairSixtyFourUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyFourUpper ^ 63 * (64 - 63 * pairSixtyFourUpper) :=
        mul_nonneg hw62 hlin
      have hid : pairSixtyFourNum pairSixtyFourUpper =
          1 + pairSixtyFourUpper ^ 63 * (64 - 63 * pairSixtyFourUpper) := by
        unfold pairSixtyFourNum
        ring
      linarith

    have hvalue : pairSixtyFourU r₀ ≤ pairSixtyFourCapU := by
      unfold pairSixtyFourU pairSixtyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyFourCap]
    linarith

lemma pairSixtyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyFourU w ≤ pairSixtyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyFour_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyFourU w ≤ pairSixtyFourU r₀ at h
  dsimp [pairSixtyFourCap] at hup
  dsimp [pairSixtyFourCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyFourCap : (1 : ℝ) ≤ pairSixtyFourCap := by
  norm_num [pairSixtyFourCap, pairSixtyFourCapU, pairSixtyFourNum, pairSixtyFourDen,
    pairSixtyFourLower, pairSixtyFourUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyFourU w) : pairValue 63 w = 2 * pairSixtyFourU w - 1 := by
  have hlower := pairU_lower (s := 63) (w := w) (by norm_num) hw hw1
  rw [pairSixtyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyFourU w ≤ 1) : pairValue 63 w = 1 := by
  have hlower := pairU_lower (s := 63) (w := w) (by norm_num) hw hw1
  rw [pairSixtyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-four two-action scalar value is at most the cap. -/
lemma pairValue_sixtyFour_le_pairSixtyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 63 w ≤ pairSixtyFourCap := by
  have huCap : pairSixtyFourU w ≤ pairSixtyFourCapU :=
    pairSixtyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyFourU w
  · rw [pairValue_sixtyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyFourCap]
    linarith
  · rw [pairValue_sixtyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyFourCap

lemma one_le_pairSixtyFourU_lower : 1 ≤ pairSixtyFourU pairSixtyFourLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyFourLower := by norm_num [pairSixtyFourLower]
  have hLle : pairSixtyFourLower ≤ 26 / 27 := by norm_num [pairSixtyFourLower]
  have hL63 : pairSixtyFourLower ^ 64 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 63 - 64 * pairSixtyFourLower - pairSixtyFourLower ^ 64 := by
    nlinarith [hLle, hL63]
  have hnon : 0 ≤ pairSixtyFourLower ^ 63 *
      (63 - 64 * pairSixtyFourLower - pairSixtyFourLower ^ 64) :=
    mul_nonneg (pow_nonneg hL0 63) hpos
  have hden : 0 < pairSixtyFourDen pairSixtyFourLower := pairSixtyFourDen_pos hL0
  rw [pairSixtyFourU, le_div_iff₀ hden]
  unfold pairSixtyFourNum pairSixtyFourDen
  have hid : (1 + 64 * pairSixtyFourLower ^ 63 - 63 * pairSixtyFourLower ^ 64) -
      (1 + pairSixtyFourLower ^ 63) * (1 + pairSixtyFourLower ^ 64) =
      pairSixtyFourLower ^ 63 *
        (63 - 64 * pairSixtyFourLower - pairSixtyFourLower ^ 64) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyFour_lower_eq_witness :
    pairValue 63 pairSixtyFourLower = pairSixtyFourWitnessValue := by
  rw [pairValue_sixtyFour_eq_two_mul_sub_one
    (by norm_num [pairSixtyFourLower]) (by norm_num [pairSixtyFourLower])
    one_le_pairSixtyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyFourWitnessValue_le_sharpMenuConstant :
    pairSixtyFourWitnessValue ≤ sharpMenuConstant 2 64 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 64) (w := pairSixtyFourLower)
    (by norm_num) (by norm_num [pairSixtyFourLower]) (by norm_num [pairSixtyFourLower])
  have hsub : (64 : ℝ) - 1 = 63 := by norm_num
  rw [hsub, pairValue_sixtyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyFour_le_pairSixtyFourCap :
    sharpMenuConstant 2 64 ≤ pairSixtyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 64)]
  apply csSup_le (fixedPairValueSet_nonempty 64)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (64 : ℝ) - 1 = 63 := by norm_num
  rw [hsub]
  exact pairValue_sixtyFour_le_pairSixtyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-four menus. -/
lemma universalMenuBound_two_sixtyFour_pairSixtyFourCap :
    UniversalMenuBound 2 64 pairSixtyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyFour_le_pairSixtyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyFour_pairSixtyFourCap :
    MenuMeanBound (Fin 2) 2 64 pairSixtyFourCap :=
  universalMenuBound_two_sixtyFour_pairSixtyFourCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-four sharp constant. -/
theorem sharpMenuConstant_two_sixtyFour_bracket :
    pairSixtyFourWitnessValue ≤ sharpMenuConstant 2 64 ∧
      sharpMenuConstant 2 64 ≤ pairSixtyFourCap :=
  ⟨pairSixtyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyFour_le_pairSixtyFourCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyFourCompactWitness : ℝ :=
  11996677502164086999443356786352508227520397035235384833005895270128863121738478113522460951838026014 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyFourCompactCap : ℝ :=
  11996677502164086999443356786352508227520397035235384833005895270128863121738478113522460951838026039 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyFourCompactWitness_le_witness :
    pairSixtyFourCompactWitness ≤ pairSixtyFourWitnessValue := by
  norm_num [pairSixtyFourCompactWitness, pairSixtyFourWitnessValue, pairSixtyFourU,
    pairSixtyFourNum, pairSixtyFourDen, pairSixtyFourLower]

lemma pairSixtyFourCap_le_compactCap :
    pairSixtyFourCap ≤ pairSixtyFourCompactCap := by
  norm_num [pairSixtyFourCompactCap, pairSixtyFourCap, pairSixtyFourCapU,
    pairSixtyFourNum, pairSixtyFourDen, pairSixtyFourLower, pairSixtyFourUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyFour_compact_bracket :
    pairSixtyFourCompactWitness ≤ sharpMenuConstant 2 64 ∧
      sharpMenuConstant 2 64 ≤ pairSixtyFourCompactCap := by
  constructor
  · exact pairSixtyFourCompactWitness_le_witness.trans
      pairSixtyFourWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyFour_le_pairSixtyFourCap.trans
      pairSixtyFourCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyFour_compactCap :
    UniversalMenuBound 2 64 pairSixtyFourCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyFour_le_pairSixtyFourCap.trans
      pairSixtyFourCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyFour_compactCap :
    MenuMeanBound (Fin 2) 2 64 pairSixtyFourCompactCap :=
  universalMenuBound_two_sixtyFour_compactCap (Fin 2)

/-- The compact rational bracket has width `25 * 10⁻^100`. -/
lemma pairSixtyFour_compact_bracket_width :
    pairSixtyFourCompactCap - pairSixtyFourCompactWitness =
      25 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyFourCompactCap, pairSixtyFourCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtyFour_compact_bracket_width_certificate :
    0 < pairSixtyFourCompactCap - pairSixtyFourCompactWitness ∧
      pairSixtyFourCompactCap - pairSixtyFourCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyFour_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyFourM9
