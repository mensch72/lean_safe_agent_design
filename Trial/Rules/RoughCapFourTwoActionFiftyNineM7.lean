import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-nine bracket

At exponent fifty-nine the fixed-pair scalar value is `pairValue 58 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 59*w^58 - 58*w^59) / ((1 + w^58) * (1 + w^59))`.
The derivative numerator is `w^57 * Q w`, where
`Q w = 3364*w^118 - 3481*w^117 - 234*w^59 - 3481*w + 3364`.
With `y = w + 1/w - 2`, the identity `Q w = w^59 * pairFiftyNineShift y`
reduces the sign classification to a strictly increasing degree-fifty-nine polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `23 * 10^-92`.
-/




namespace SafeAgents.Rough.Cap4.TwoActionFiftyNineM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-nine two-action first coefficient. -/
noncomputable def pairFiftyNineNum (w : ℝ) : ℝ := 1 + 59 * w ^58 - 58 * w ^59

/-- Denominator of the fixed exponent-fifty-nine two-action first coefficient. -/
noncomputable def pairFiftyNineDen (w : ℝ) : ℝ := (1 + w ^58) * (1 + w ^59)

/-- The first coefficient at `pairU 58 w`, as a rational function. -/
noncomputable def pairFiftyNineU (w : ℝ) : ℝ := pairFiftyNineNum w / pairFiftyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyNineCritical (w : ℝ) : ℝ :=
  3364 * w ^118 - 3481 * w ^117 - 234 * w ^59 - 3481 * w + 3364

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-nine polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-468`. -/
noncomputable def pairFiftyNineShift (y : ℝ) : ℝ :=
    3364 * y ^59 +
    393471 * y ^58 +
    22420944 * y ^57 +
    829441470 * y ^56 +
    22398523056 * y ^55 +
    470687481693 * y ^54 +
    8012968326792 * y ^53 +
    113596433849574 * y ^52 +
    1368102400832700 * y ^51 +
    14210192504846611 * y ^50 +
    128794268134715040 * y ^49 +
    1028140378533523710 * y ^48 +
    7283442276298275360 * y ^47 +
    46070770470044033700 * y ^46 +
    261534867876547705440 * y ^45 +
    1338093501822925225560 * y ^44 +
    6191956045621765659240 * y ^43 +
    25991472639121840136286 * y ^42 +
    99210285642307886140640 * y ^41 +
    345048791248820491542684 * y ^40 +
    1095254000876509770669984 * y ^39 +
    3177077258025007234986231 * y ^38 +
    8430573559378397576867640 * y ^37 +
    20479604055808326008047650 * y ^36 +
    45564759622784607357997260 * y ^35 +
    92871701231146273232623827 * y ^34 +
    173415700528846505637064128 * y ^33 +
    296586342764034166469562222 * y ^32 +
    464390359094102065657306560 * y ^31 +
    665274370490111368301489928 * y ^30 +
    871211462583958763721015744 * y ^29 +
    1041770410100328570990050736 * y ^28 +
    1135960980948179629151460552 * y ^27 +
    1127733491325927578890373550 * y ^26 +
    1017405829282957314545917728 * y ^25 +
    832328955866646990050268060 * y ^24 +
    615944276518957228636233440 * y ^23 +
    411165505225415705295102390 * y ^22 +
    246795830045520927133762800 * y ^21 +
    132719690457418699769271060 * y ^20 +
    63683679221536518959691240 * y ^19 +
    27138912080180535518730210 * y ^18 +
    10217002194891495724698432 * y ^17 +
    3377438461266967965247380 * y ^16 +
    973554698009042156524608 * y ^15 +
    242744789119979426593768 * y ^14 +
    51867274174394775026112 * y ^13 +
    9393389319830867310960 * y ^12 +
    1423240806034979895600 * y ^11 +
    177606100585037407140 * y ^10 +
    17907878798624003904 * y ^9 +
    1424490358981454856 * y ^8 +
    86697638078330304 * y ^7 +
    3876515853541695 * y ^6 +
    120329239898296 * y ^5 +
    2381883780978 * y ^4 +
    26031516732 * y ^3 +
    114173319 * y ^2 +
    (-468)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyNineLower : ℝ :=
  47990705286532201422852822299560845510644302428031771234717601159565303295542443645848160509 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyNineUpper : ℝ :=
  95981410573064402845705644599121691021288604856063542469435202319130606591084887291696321019 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyNineDen w := by
  unfold pairFiftyNineDen
  positivity

lemma pairFiftyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 58 w = pairFiftyNineU w := by
  unfold pairU pairFiftyNineU pairFiftyNineNum pairFiftyNineDen
  norm_num [Real.rpow_natCast]
  have h58 : (1 + w ^ 58 : ℝ) ≠ 0 := by positivity
  have h59 : (1 + w ^ 59 : ℝ) ≠ 0 := by positivity
  field_simp [h58, h59]
  ring

lemma hasDerivAt_pairFiftyNineNum (w : ℝ) :
    HasDerivAt pairFiftyNineNum (3422 * w ^ 57 - 3422 * w ^ 58) w := by
  unfold pairFiftyNineNum
  convert (((hasDerivAt_pow 58 w).const_mul 59).sub
    ((hasDerivAt_pow 59 w).const_mul 58) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyNineDen (w : ℝ) :
    HasDerivAt pairFiftyNineDen (w ^ 57 * (58 + 59 * w + 117 * w ^ 59)) w := by
  unfold pairFiftyNineDen
  convert ((hasDerivAt_pow 58 w).add_const 1).mul
    ((hasDerivAt_pow 59 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyNineU
      (w ^ 57 * pairFiftyNineCritical w / (pairFiftyNineDen w) ^ 2) w := by
  have hD := (pairFiftyNineDen_pos hw).ne'
  unfold pairFiftyNineU
  convert (hasDerivAt_pairFiftyNineNum w).div (hasDerivAt_pairFiftyNineDen w) hD using 1
  unfold pairFiftyNineCritical pairFiftyNineNum pairFiftyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyNineU : ContinuousOn pairFiftyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyNineU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyNineCritical w = w ^ 59 * pairFiftyNineShift (pairFiftyNineY w) := by
  unfold pairFiftyNineCritical pairFiftyNineShift pairFiftyNineY
  field_simp [hw]
  ring

lemma pairFiftyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyNineY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyNineY
  field_simp [hw]
  ring

lemma pairFiftyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyNineY w := by
  rw [pairFiftyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyNineShift : StrictMonoOn pairFiftyNineShift (Ici 0) := by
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
  unfold pairFiftyNineShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59]

lemma strictAntiOn_pairFiftyNineY : StrictAntiOn pairFiftyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyNineY a - pairFiftyNineY b := by
    rw [show pairFiftyNineY a - pairFiftyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyNineCritical r = 0) : pairFiftyNineShift (pairFiftyNineY r) = 0 := by
  have hmul : r ^ 59 * pairFiftyNineShift (pairFiftyNineY r) = 0 := by
    rw [← pairFiftyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 59 hr.ne')

lemma pairFiftyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyNineCritical r₀ = 0) : 0 < pairFiftyNineCritical w := by
  have hy : pairFiftyNineY r₀ < pairFiftyNineY w :=
    strictAntiOn_pairFiftyNineY hw hr₀ h
  have hs : pairFiftyNineShift (pairFiftyNineY r₀) <
      pairFiftyNineShift (pairFiftyNineY w) :=
    strictMonoOn_pairFiftyNineShift (pairFiftyNineY_nonneg hr₀.1)
      (pairFiftyNineY_nonneg hw.1) hy
  rw [pairFiftyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 59) hs

lemma pairFiftyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyNineCritical r₀ = 0) : pairFiftyNineCritical w < 0 := by
  have hy : pairFiftyNineY w < pairFiftyNineY r₀ :=
    strictAntiOn_pairFiftyNineY hr₀ hw h
  have hs : pairFiftyNineShift (pairFiftyNineY w) <
      pairFiftyNineShift (pairFiftyNineY r₀) :=
    strictMonoOn_pairFiftyNineShift (pairFiftyNineY_nonneg hw.1)
      (pairFiftyNineY_nonneg hr₀.1) hy
  rw [pairFiftyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 59) hs

lemma deriv_pairFiftyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyNineCritical r₀ = 0) : 0 < deriv pairFiftyNineU w := by
  rw [(hasDerivAt_pairFiftyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 57)
      (pairFiftyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyNineDen_pos hw.1.le))

lemma deriv_pairFiftyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyNineCritical r₀ = 0) : deriv pairFiftyNineU w < 0 := by
  rw [(hasDerivAt_pairFiftyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 57)
      (pairFiftyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyNineCritical_root :
    ∃ r ∈ Ioo pairFiftyNineLower pairFiftyNineUpper, pairFiftyNineCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyNineCritical (Icc pairFiftyNineLower pairFiftyNineUpper) := by
    unfold pairFiftyNineCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyNineCritical pairFiftyNineLower := by
    norm_num [pairFiftyNineCritical, pairFiftyNineLower]
  have hupneg : pairFiftyNineCritical pairFiftyNineUpper < 0 := by
    norm_num [pairFiftyNineCritical, pairFiftyNineUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyNineCritical pairFiftyNineLower)
      (-pairFiftyNineCritical pairFiftyNineUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyNineLower, pairFiftyNineUpper] : pairFiftyNineLower ≤ pairFiftyNineUpper)
    hcont.neg hzero
  have hroot : pairFiftyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyNineLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyNineUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyNineLower pairFiftyNineUpper,
      pairFiftyNineCritical r₀ = 0 ∧
      IsMaxOn pairFiftyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyNineU w < pairFiftyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyNineLower] : (0 : ℝ) < pairFiftyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyNineCapU : ℝ :=
  pairFiftyNineNum pairFiftyNineUpper / pairFiftyNineDen pairFiftyNineLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyNineWitnessValue : ℝ :=
  2 * pairFiftyNineU pairFiftyNineLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyNineCap : ℝ := 2 * pairFiftyNineCapU - 1

lemma monotoneOn_pairFiftyNineNum : MonotoneOn pairFiftyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyNineNum w).deriv]
    have hw58 : w ^ 58 = w ^ 57 * w := by rw [pow_succ]
    rw [hw58]
    have h := mul_nonneg (pow_nonneg hw.1.le 57) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyNineDen a ≤ pairFiftyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyNineDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyNineLower pairFiftyNineUpper,
      pairFiftyNineCritical r₀ = 0 ∧
      IsMaxOn pairFiftyNineU (Icc 0 1) r₀ ∧
      pairFiftyNineWitnessValue < 2 * pairFiftyNineU r₀ - 1 ∧
      2 * pairFiftyNineU r₀ - 1 ≤ pairFiftyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyNineLower] : (0 : ℝ) ≤ pairFiftyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyNineUpper] : pairFiftyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyNineLower
      (by constructor <;> norm_num [pairFiftyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyNineWitnessValue]
    linarith
  · have hN : pairFiftyNineNum r₀ ≤ pairFiftyNineNum pairFiftyNineUpper :=
      monotoneOn_pairFiftyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyNineUpper]) hr₀.2.le
    have hD : pairFiftyNineDen pairFiftyNineLower ≤ pairFiftyNineDen r₀ :=
      pairFiftyNineDen_mono (by norm_num [pairFiftyNineLower]) hr₀.1.le
    have hDr : 0 < pairFiftyNineDen r₀ := pairFiftyNineDen_pos hr₀0
    have hDl : 0 < pairFiftyNineDen pairFiftyNineLower :=
      pairFiftyNineDen_pos (by norm_num [pairFiftyNineLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyNineUpper := by norm_num [pairFiftyNineUpper]
    have hU1 : pairFiftyNineUpper ≤ 1 := by norm_num [pairFiftyNineUpper]
    have hNu : 0 ≤ pairFiftyNineNum pairFiftyNineUpper := by
      have hw58 : 0 ≤ pairFiftyNineUpper ^ 58 := pow_nonneg hU0 58
      have hlin : 0 ≤ 59 - 58 * pairFiftyNineUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyNineUpper ^ 58 * (59 - 58 * pairFiftyNineUpper) :=
        mul_nonneg hw58 hlin
      have hid : pairFiftyNineNum pairFiftyNineUpper =
          1 + pairFiftyNineUpper ^ 58 * (59 - 58 * pairFiftyNineUpper) := by
        unfold pairFiftyNineNum
        ring
      linarith

    have hvalue : pairFiftyNineU r₀ ≤ pairFiftyNineCapU := by
      unfold pairFiftyNineU pairFiftyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyNineCap]
    linarith

lemma pairFiftyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyNineU w ≤ pairFiftyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyNine_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyNineU w ≤ pairFiftyNineU r₀ at h
  dsimp [pairFiftyNineCap] at hup
  dsimp [pairFiftyNineCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyNineCap : (1 : ℝ) ≤ pairFiftyNineCap := by
  norm_num [pairFiftyNineCap, pairFiftyNineCapU, pairFiftyNineNum, pairFiftyNineDen,
    pairFiftyNineLower, pairFiftyNineUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyNineU w) : pairValue 58 w = 2 * pairFiftyNineU w - 1 := by
  have hlower := pairU_lower (s := 58) (w := w) (by norm_num) hw hw1
  rw [pairFiftyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyNineU w ≤ 1) : pairValue 58 w = 1 := by
  have hlower := pairU_lower (s := 58) (w := w) (by norm_num) hw hw1
  rw [pairFiftyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-nine two-action scalar value is at most the cap. -/
lemma pairValue_fiftyNine_le_pairFiftyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 58 w ≤ pairFiftyNineCap := by
  have huCap : pairFiftyNineU w ≤ pairFiftyNineCapU :=
    pairFiftyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyNineU w
  · rw [pairValue_fiftyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyNineCap]
    linarith
  · rw [pairValue_fiftyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyNineCap

lemma one_le_pairFiftyNineU_lower : 1 ≤ pairFiftyNineU pairFiftyNineLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyNineLower := by norm_num [pairFiftyNineLower]
  have hLle : pairFiftyNineLower ≤ 24 / 25 := by norm_num [pairFiftyNineLower]
  have hL59 : pairFiftyNineLower ^ 59 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 58 - 59 * pairFiftyNineLower - pairFiftyNineLower ^ 59 := by
    nlinarith [hLle, hL59]
  have hnon : 0 ≤ pairFiftyNineLower ^ 58 *
      (58 - 59 * pairFiftyNineLower - pairFiftyNineLower ^ 59) :=
    mul_nonneg (pow_nonneg hL0 58) hpos
  have hden : 0 < pairFiftyNineDen pairFiftyNineLower := pairFiftyNineDen_pos hL0
  rw [pairFiftyNineU, le_div_iff₀ hden]
  unfold pairFiftyNineNum pairFiftyNineDen
  have hid : (1 + 59 * pairFiftyNineLower ^ 58 - 58 * pairFiftyNineLower ^ 59) -
      (1 + pairFiftyNineLower ^ 58) * (1 + pairFiftyNineLower ^ 59) =
      pairFiftyNineLower ^ 58 *
        (58 - 59 * pairFiftyNineLower - pairFiftyNineLower ^ 59) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyNine_lower_eq_witness :
    pairValue 58 pairFiftyNineLower = pairFiftyNineWitnessValue := by
  rw [pairValue_fiftyNine_eq_two_mul_sub_one
    (by norm_num [pairFiftyNineLower]) (by norm_num [pairFiftyNineLower])
    one_le_pairFiftyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyNineWitnessValue_le_sharpMenuConstant :
    pairFiftyNineWitnessValue ≤ sharpMenuConstant 2 59 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 59) (w := pairFiftyNineLower)
    (by norm_num) (by norm_num [pairFiftyNineLower]) (by norm_num [pairFiftyNineLower])
  have hsub : (59 : ℝ) - 1 = 58 := by norm_num
  rw [hsub, pairValue_fiftyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyNine_le_pairFiftyNineCap :
    sharpMenuConstant 2 59 ≤ pairFiftyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 59)]
  apply csSup_le (fixedPairValueSet_nonempty 59)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (59 : ℝ) - 1 = 58 := by norm_num
  rw [hsub]
  exact pairValue_fiftyNine_le_pairFiftyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-nine menus. -/
lemma universalMenuBound_two_fiftyNine_pairFiftyNineCap :
    UniversalMenuBound 2 59 pairFiftyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyNine_le_pairFiftyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyNine_pairFiftyNineCap :
    MenuMeanBound (Fin 2) 2 59 pairFiftyNineCap :=
  universalMenuBound_two_fiftyNine_pairFiftyNineCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-nine sharp constant. -/
theorem sharpMenuConstant_two_fiftyNine_bracket :
    pairFiftyNineWitnessValue ≤ sharpMenuConstant 2 59 ∧
      sharpMenuConstant 2 59 ≤ pairFiftyNineCap :=
  ⟨pairFiftyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyNine_le_pairFiftyNineCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyNineCompactWitness : ℝ :=
  119966580910475482473979026239161385680188931999332402692413666971369108929090838769699698877 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyNineCompactCap : ℝ :=
  1199665809104754824739790262391613856801889319993324026924136669713691089290908387696996989 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyNineCompactWitness_le_witness :
    pairFiftyNineCompactWitness ≤ pairFiftyNineWitnessValue := by
  norm_num [pairFiftyNineCompactWitness, pairFiftyNineWitnessValue, pairFiftyNineU,
    pairFiftyNineNum, pairFiftyNineDen, pairFiftyNineLower]

lemma pairFiftyNineCap_le_compactCap :
    pairFiftyNineCap ≤ pairFiftyNineCompactCap := by
  norm_num [pairFiftyNineCompactCap, pairFiftyNineCap, pairFiftyNineCapU,
    pairFiftyNineNum, pairFiftyNineDen, pairFiftyNineLower, pairFiftyNineUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyNine_compact_bracket :
    pairFiftyNineCompactWitness ≤ sharpMenuConstant 2 59 ∧
      sharpMenuConstant 2 59 ≤ pairFiftyNineCompactCap := by
  constructor
  · exact pairFiftyNineCompactWitness_le_witness.trans
      pairFiftyNineWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyNine_le_pairFiftyNineCap.trans
      pairFiftyNineCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyNine_compactCap :
    UniversalMenuBound 2 59 pairFiftyNineCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyNine_le_pairFiftyNineCap.trans
      pairFiftyNineCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyNine_compactCap :
    MenuMeanBound (Fin 2) 2 59 pairFiftyNineCompactCap :=
  universalMenuBound_two_fiftyNine_compactCap (Fin 2)

/-- The compact rational bracket has width `23 * 10⁻^92`. -/
lemma pairFiftyNine_compact_bracket_width :
    pairFiftyNineCompactCap - pairFiftyNineCompactWitness =
      23 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyNineCompactCap, pairFiftyNineCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^89`. -/
lemma pairFiftyNine_compact_bracket_width_certificate_1e89 :
    0 < pairFiftyNineCompactCap - pairFiftyNineCompactWitness ∧
      pairFiftyNineCompactCap - pairFiftyNineCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyNine_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyNineM7
