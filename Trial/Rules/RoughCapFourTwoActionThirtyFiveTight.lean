import Trial.Rules.RoughCapFourTwoActionThirtyFourTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-five bracket

At exponent thirty-five the fixed-pair scalar value is `pairValue 34 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 35*w^34 - 34*w^35) / ((1 + w^34) * (1 + w^35))`.
The derivative numerator is `w^33 * Q w`, where
`Q w = 1156*w^70 - 1225*w^69 - 138*w^35 - 1225*w + 1156`.
With `y = w + 1/w - 2`, the identity `Q w = w^35 * pairThirtyFiveShift y`
reduces the sign classification to a strictly increasing degree-thirty-five
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-35`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtyFiveM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-five two-action first coefficient. -/
noncomputable def pairThirtyFiveNum (w : ℝ) : ℝ := 1 + 35 * w ^ 34 - 34 * w ^ 35

/-- Denominator of the fixed exponent-thirty-five two-action first coefficient. -/
noncomputable def pairThirtyFiveDen (w : ℝ) : ℝ := (1 + w ^ 34) * (1 + w ^ 35)

/-- The first coefficient at `pairU 34 w`, as a rational function. -/
noncomputable def pairThirtyFiveU (w : ℝ) : ℝ := pairThirtyFiveNum w / pairThirtyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyFiveCritical (w : ℝ) : ℝ :=
  1156 * w ^ 70 - 1225 * w ^ 69 - 138 * w ^ 35 - 1225 * w + 1156

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-five polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyFiveShift (y : ℝ) : ℝ :=
  1156 * y ^35 +
    79695 * y ^34 +
    2627520 * y ^33 +
    55150550 * y ^32 +
    827668800 * y ^31 +
    9455943609 * y ^30 +
    85502018840 * y ^29 +
    628051448790 * y ^28 +
    3817119005700 * y ^27 +
    19452625702125 * y ^26 +
    83940387843312 * y ^25 +
    308910714143850 * y ^24 +
    974564999007600 * y ^23 +
    2645126155523250 * y ^22 +
    6189955085034000 * y ^21 +
    12501416695811260 * y ^20 +
    21787473983265900 * y ^19 +
    32727765406487025 * y ^18 +
    42278082186004000 * y ^17 +
    46811850209897850 * y ^16 +
    44226052769732064 * y ^15 +
    35444774434925570 * y ^14 +
    23921662972299120 * y ^13 +
    13471951028035500 * y ^12 +
    6259694417067000 * y ^11 +
    2366164489651326 * y ^10 +
    714881738077920 * y ^9 +
    168791521490620 * y ^8 +
    30246365224800 * y ^7 +
    3954625338300 * y ^6 +
    356930286944 * y ^5 +
    20452287240 * y ^4 +
    644891940 * y ^3 +
    8142575 * y ^2 +
    (-276)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyFiveLower : ℝ :=
  9328121318656399746384151578931616069 / 10000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyFiveUpper : ℝ :=
  9328121318656399746384151578931616070 / 10000000000000000000000000000000000000

lemma pairThirtyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyFiveDen w := by
  unfold pairThirtyFiveDen
  positivity

lemma pairThirtyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 34 w = pairThirtyFiveU w := by
  unfold pairU pairThirtyFiveU pairThirtyFiveNum pairThirtyFiveDen
  norm_num [Real.rpow_natCast]
  have h₄₃ : (1 + w ^ 34 : ℝ) ≠ 0 := by positivity
  have h₄₄ : (1 + w ^ 35 : ℝ) ≠ 0 := by positivity
  field_simp [h₄₃, h₄₄]
  ring

lemma hasDerivAt_pairThirtyFiveNum (w : ℝ) :
    HasDerivAt pairThirtyFiveNum (1190 * w ^ 33 - 1190 * w ^ 34) w := by
  unfold pairThirtyFiveNum
  convert (((hasDerivAt_pow 34 w).const_mul 35).sub
    ((hasDerivAt_pow 35 w).const_mul 34) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyFiveDen (w : ℝ) :
    HasDerivAt pairThirtyFiveDen (w ^ 33 * (34 + 35 * w + 69 * w ^ 35)) w := by
  unfold pairThirtyFiveDen
  convert ((hasDerivAt_pow 34 w).add_const 1).mul
    ((hasDerivAt_pow 35 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyFiveU (w ^ 33 * pairThirtyFiveCritical w / (pairThirtyFiveDen w) ^ 2) w := by
  have hD := (pairThirtyFiveDen_pos hw).ne'
  unfold pairThirtyFiveU
  convert (hasDerivAt_pairThirtyFiveNum w).div (hasDerivAt_pairThirtyFiveDen w) hD using 1
  unfold pairThirtyFiveCritical pairThirtyFiveNum pairThirtyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyFiveU : ContinuousOn pairThirtyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyFiveCritical w = w ^ 35 * pairThirtyFiveShift (pairThirtyFiveY w) := by
  unfold pairThirtyFiveCritical pairThirtyFiveShift pairThirtyFiveY
  field_simp [hw]
  ring

lemma pairThirtyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyFiveY
  field_simp [hw]
  ring

lemma pairThirtyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyFiveY w := by
  rw [pairThirtyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyFiveShift : StrictMonoOn pairThirtyFiveShift (Ici 0) := by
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
  unfold pairThirtyFiveShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyFiveY : StrictAntiOn pairThirtyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyFiveY a - pairThirtyFiveY b := by
    rw [show pairThirtyFiveY a - pairThirtyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyFiveCritical r = 0) : pairThirtyFiveShift (pairThirtyFiveY r) = 0 := by
  have hmul : r ^ 35 * pairThirtyFiveShift (pairThirtyFiveY r) = 0 := by
    rw [← pairThirtyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 35 hr.ne')

lemma pairThirtyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyFiveCritical r₀ = 0) : 0 < pairThirtyFiveCritical w := by
  have hy : pairThirtyFiveY r₀ < pairThirtyFiveY w :=
    strictAntiOn_pairThirtyFiveY hw hr₀ h
  have hs : pairThirtyFiveShift (pairThirtyFiveY r₀) < pairThirtyFiveShift (pairThirtyFiveY w) :=
    strictMonoOn_pairThirtyFiveShift (pairThirtyFiveY_nonneg hr₀.1) (pairThirtyFiveY_nonneg hw.1) hy
  rw [pairThirtyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 35) hs

lemma pairThirtyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyFiveCritical r₀ = 0) : pairThirtyFiveCritical w < 0 := by
  have hy : pairThirtyFiveY w < pairThirtyFiveY r₀ :=
    strictAntiOn_pairThirtyFiveY hr₀ hw h
  have hs : pairThirtyFiveShift (pairThirtyFiveY w) < pairThirtyFiveShift (pairThirtyFiveY r₀) :=
    strictMonoOn_pairThirtyFiveShift (pairThirtyFiveY_nonneg hw.1) (pairThirtyFiveY_nonneg hr₀.1) hy
  rw [pairThirtyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 35) hs

lemma deriv_pairThirtyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyFiveCritical r₀ = 0) : 0 < deriv pairThirtyFiveU w := by
  rw [(hasDerivAt_pairThirtyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 33)
      (pairThirtyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyFiveDen_pos hw.1.le))

lemma deriv_pairThirtyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyFiveCritical r₀ = 0) : deriv pairThirtyFiveU w < 0 := by
  rw [(hasDerivAt_pairThirtyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 33)
      (pairThirtyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyFiveCritical_root :
    ∃ r ∈ Ioo pairThirtyFiveLower pairThirtyFiveUpper, pairThirtyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyFiveCritical (Icc pairThirtyFiveLower pairThirtyFiveUpper) := by
    unfold pairThirtyFiveCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyFiveCritical pairThirtyFiveLower)
      (-pairThirtyFiveCritical pairThirtyFiveUpper) := by
    constructor <;> norm_num [pairThirtyFiveCritical, pairThirtyFiveLower, pairThirtyFiveUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyFiveLower, pairThirtyFiveUpper] : pairThirtyFiveLower ≤ pairThirtyFiveUpper)
    hcont.neg hzero
  have hroot : pairThirtyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyFiveCritical pairThirtyFiveLower ≠ 0 := by
    norm_num [pairThirtyFiveCritical, pairThirtyFiveLower]
  have hupne : pairThirtyFiveCritical pairThirtyFiveUpper ≠ 0 := by
    norm_num [pairThirtyFiveCritical, pairThirtyFiveUpper]
  have hrlow : r ≠ pairThirtyFiveLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyFiveUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyFiveLower pairThirtyFiveUpper,
      pairThirtyFiveCritical r₀ = 0 ∧
      IsMaxOn pairThirtyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyFiveU w < pairThirtyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyFiveLower] : (0 : ℝ) < pairThirtyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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

/-- Exact rational upper value for the first coefficient at the maximizer. -/
noncomputable def pairThirtyFiveCapU : ℝ :=
  pairThirtyFiveNum pairThirtyFiveUpper / pairThirtyFiveDen pairThirtyFiveLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyFiveWitnessValue : ℝ := 2 * pairThirtyFiveU pairThirtyFiveLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyFiveCap : ℝ := 2 * pairThirtyFiveCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyFiveWitnessValueFrac : ℝ :=
  203916714146202603320036428207552723003530110815654185633655324683407636429216375895141537137305790475132442148967234406130613545065023635009828066425670970051129825987315420446312875867150802328649501835244277875522078542223134389109344177889991839898061795138572418763634703144832658268758456504365655671528634840152231251678786405970656786271330035110139304458560677350343253579786088189664854242461276694493533685896771919625385676321576882985103178366925782455792297335566836387634149880075828193826818775734074536444975351660456218636119333779856516151792592068045381245069204642319899017281917427085381320290671573619903144708559902070423473765559909579241369901295708949941889140969070878997212242067525828440129687481060412074962719005362510314979249307750415578140537874604995291683295929441997498675942525480688926630787554306451634985179841172537751487635744911093129665975195768546169186629265510974638354706840255660205656969378435089008805637947799284425016389816545149329176133019750252296784425775630983250181521025774221802304241862006867567709553894701904786181765289947015319496027177075568333731983154428121154169778369740014689834290174745826837100419699453761181123354131705355223248009179821697971967386661973336381880758017399616924472135859877782284992770693141591690727419312674340263918286083382949292696410401003395519355221439753730062870058868547601977427531696956221094228178079381423071926317561332466316949661073881575744701245095734223404552350324846262685675636462059303461781325383805434307475907351781920058309504641568693273724493864714787459031524977229552856828112021053149334105972196337913737069576822057019862192223998333818892982794981575756384262367207292232236156745876021763838467603936510796365234315834954141829548257465447533503243596729795354996040210301457543965973174035686758240307164824084810694085868680592375992135606738176548166044318344910805698131696107791241189645415952754074632762817438084975741445667023992945070106347030228282643606052914696197617346090478366242171632997612410703484163241378909783035406747221357920827858844718377937427196118857501195546018747138902081836992012327944624784749775291109264399827305865012890513416255184625971696682934573566983542049612476159422791560869811284498450631067978360495376898097433307423637995059202755607650447183030638099462857352621710729130301988674736660678780465270985608053334047951133984079245030650350959284415439539740340607858684507028566866842498409260323645702963388612771514318164595207430472015391866949216442607390938773570653 / 169981342031444010487889867633095884422906338452214026645008320558976670402578308051075086705179919094590268598296699779619980124409912795046828295893978610882536885801569780240218371122612608007710990546815891527387021012877931131236923653380884117115961069124503437823950909440917329286449392009997065417777520512618225318848316087629489307874709734774665350318439466976280646430950205611772278124573492095534276728381409320915641232309996123455569374576617271459303493490249837814931174188075672472547244608354603656303683291118481082640752920030795293484554734040418930694779871136593674928089203973217427290453993873546498277232826762984378472260196677671989884661849303084283321265727089721713450729024741840518995503274969250687123611216702253572633968697305449878736202705967400393485882283643617538732053168570561041263059246873874749406436712407350649455175629636456971495590508088693244737633823508670601388669939694151444372687456544496438255287472208871549309504100170000112247670057339744407739986664207567414584733771953519184397450981728217218345490985764018088892522596031512011484327123766232554991767195631991824906576978654531277470910217972520998591100581786379716182840344517696091052083617558329062620279327951154937636896630671266253540011041263564069533184104593060348512580687325659736081713916617050707303589598996604480644778560246269937129941131452398022572468303043778905771821920618576928073682438667533683050338926118424255298754904265776595447649675153737314324363537940696538218674616194565692524092648218079941690495358431306726275506135285212540968475022770447143171887978946850665894027803662086262930423177942980137807776001666181107017205018424243615737632792707767763843254123978236161532396063489203634765684165045858170451742534552466496756403270204645003959789698542456034026825964313241759692835175915189305914131319407624007864393261823451833955681655089194301868303892208758810354584047245925367237182561915024258554332976007054929893652969771717356393947085303802382653909521633757828367002387589296515836758621090216964593252778642079172141155281622062572803881142498804453981252861097918163007987672055375215250224708890735600172694134987109486583744815374028303317065426433016457950387523840577208439130188715501549368932021639504623101902566692576362004940797244392349552816969361900537142647378289270869698011325263339321219534729014391946665952048866015920754969349649040715584560460259659392141315492971433133157501590739676354297036611387228485681835404792569527984608133050783557392609061226429347

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyFiveCapFrac : ℝ :=
  1427416999023418223240254997452869062635638100055338203226784632067097094150594777428603869609717423463177595092394321656180913851437644686318270279137678524427424903215678073882567133237374173746758692537122334400002432163849352838843352604647526543841816449905043786892993531440230571983687638781895454300643683092171698021416808728471049459462924306201548868655861925635986595697770728402977481548446353288211630929197521815764373398675011236509620402498749706053572674587945339906944677121920156333354449637202591605179987898456182330887771267159136814064993379065259310582934779699842752646970458996474464475091181668246194734489601871500648871259462526830991315650542619250174659206344015160820391945616890389193626552574050250959926823870776381337861170415975417747556396942779362910668746132789681195461713160151856232049068528305386581418609193816825786794922060672319658595497692737871390754562297504351076110760183366256885389571039865072083494019815321157212409236944288459047925284253798575682652246526801878793690960941218884950522084187518206271018177276789818787158645986370434456225684894680935934212767696787407952305606657130778890182339984514362647831612958975489289116005158267194383167582898694917868528761577139676412983337363201982269095922711155051513267711267848577560411935188720381847428002583680645048874872807023768635486550078276110440090412079833213841992721878693547659597246555669961503484222929327264218647627517171030212908715670139563831866452273923838799729455234415124232469277686638040152331351462473440408166532490980852916071457053003512213220674840606869997796784147372045338741805374365396159487037754399139035345567988336732250879564871030294689836570451045625653097221132152346869273227555575574556640210844678992806837802258132734522705177108567484972281472110202807761812218249807307682150153768593674858601080764146631944949247167235837162310228414375639886921872754538688327517911669278522429339722066594830190119669167950615490744429211597978505242370402873383321422633348563695201430983286874924389142689652368481247847230549505445795011913028645561990372832002508368822131229972314572858944086295612373493248427037764850798791141055090233593913786292381801876780542014968884794347287333115959540926088678991489154417475848523467638286682033151965465965414419289253553130281214466696240001468351975103912113920723156624751463256896899256373338335657937888554715214552456714990908076778182384255010791549199968067897488864822265519920743720289400600227152166452013304107743068644515098251736571414994571 / 1189869394220108073415229073431671190960344369165498186515058243912836692818048156357525606936259433662131880188076898457339860870869389565327798071257850276177758200610988461681528597858288256053976933827711240691709147090145517918658465573666188819811727483871524064767656366086421305005145744069979457924442643588327577231938212613406425155122968143422657452229076268833964525016651439282405946872014444668739937098669865246409488626169972864188985622036320900215124454431748864704518219316529707307830712258482225594125783037829367578485270440215567054391883138282932514863459097956155724496624427812521991033177957114825487940629787340890649305821376743703929192632945121589983248860089628051994155103173192883632968522924784754809865278516915775008437780881138149151153418941771802754401175985505322771124372179993927288841414728117123245845056986851454546186229407455198800469133556620852713163436764560694209720689577859060110608812195811475067787012305462100845166528701190000785733690401378210854179906649452971902093136403674634290782156872097520528418436900348126622247658172220584080390289866363627884942370369423942774346038850581718942296371525807646990137704072504658013279882411623872637364585322908303438341955295658084563458276414698863774780077288844948486732288732151422439588064811279618152571997416319354951125127192976231364513449921723889559909587920166786158007278121306452340402753444330038496515777070672735781352372482828969787091284329860436168133547726076161200270544765584875767530722313361959847668648537526559591833467509019147083928542946996487786779325159393130002203215852627954661258194625634603840512962245600860964654432011663267749120435128969705310163429548954374346902778867847653130726772444424425443359789155321007193162197741867265477294822891432515027718527889797192238187781750192692317849846231406325141398919235853368055050752832764162837689771585624360113078127245461311672482088330721477570660277933405169809880330832049384509255570788402021494757629597126616678577366651436304798569016713125075610857310347631518752152769450494554204988086971354438009627167997491631177868770027685427141055913704387626506751572962235149201208858944909766406086213707618198123219457985031115205652712666884040459073911321008510845582524151476532361713317966848034534034585580710746446869718785533303759998531648024896087886079276843375248536743103100743626661664342062111445284785447543285009091923221817615744989208450800031932102511135177734480079256279710599399772847833547986695892256931355484901748263428585005429

lemma pairThirtyFiveWitnessValue_eq_frac :
    pairThirtyFiveWitnessValue = pairThirtyFiveWitnessValueFrac := by
  norm_num [pairThirtyFiveWitnessValue, pairThirtyFiveWitnessValueFrac, pairThirtyFiveU,
    pairThirtyFiveNum, pairThirtyFiveDen, pairThirtyFiveLower]

lemma pairThirtyFiveCap_eq_frac :
    pairThirtyFiveCap = pairThirtyFiveCapFrac := by
  norm_num [pairThirtyFiveCap, pairThirtyFiveCapFrac, pairThirtyFiveCapU,
    pairThirtyFiveNum, pairThirtyFiveDen, pairThirtyFiveLower, pairThirtyFiveUpper]

lemma pairThirtyFive_root_interval_width :
    pairThirtyFiveUpper - pairThirtyFiveLower = 1 / 10000000000000000000000000000000000000 := by
  norm_num [pairThirtyFiveLower, pairThirtyFiveUpper]

lemma monotoneOn_pairThirtyFiveNum : MonotoneOn pairThirtyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyFiveNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 33) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyFiveDen a ≤ pairThirtyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyFiveDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyFiveLower pairThirtyFiveUpper,
      pairThirtyFiveCritical r₀ = 0 ∧
      IsMaxOn pairThirtyFiveU (Icc 0 1) r₀ ∧
      pairThirtyFiveWitnessValue < 2 * pairThirtyFiveU r₀ - 1 ∧
      2 * pairThirtyFiveU r₀ - 1 ≤ pairThirtyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyFiveLower] : (0 : ℝ) ≤ pairThirtyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyFiveUpper] : pairThirtyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyFiveLower
      (by constructor <;> norm_num [pairThirtyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyFiveWitnessValue]
    linarith
  · have hN : pairThirtyFiveNum r₀ ≤ pairThirtyFiveNum pairThirtyFiveUpper :=
      monotoneOn_pairThirtyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyFiveUpper]) hr₀.2.le
    have hD : pairThirtyFiveDen pairThirtyFiveLower ≤ pairThirtyFiveDen r₀ :=
      pairThirtyFiveDen_mono (by norm_num [pairThirtyFiveLower]) hr₀.1.le
    have hDr : 0 < pairThirtyFiveDen r₀ := pairThirtyFiveDen_pos hr₀0
    have hDl : 0 < pairThirtyFiveDen pairThirtyFiveLower :=
      pairThirtyFiveDen_pos (by norm_num [pairThirtyFiveLower])
    have hNu : 0 ≤ pairThirtyFiveNum pairThirtyFiveUpper := by
      norm_num [pairThirtyFiveNum, pairThirtyFiveUpper]
    have hvalue : pairThirtyFiveU r₀ ≤ pairThirtyFiveCapU := by
      unfold pairThirtyFiveU pairThirtyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyFiveCap]
    linarith

lemma pairThirtyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyFiveU w ≤ pairThirtyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyFive_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyFiveU w ≤ pairThirtyFiveU r₀ at h
  dsimp [pairThirtyFiveCap] at hup
  dsimp [pairThirtyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyFiveCap : (1 : ℝ) ≤ pairThirtyFiveCap := by
  rw [pairThirtyFiveCap_eq_frac]
  norm_num [pairThirtyFiveCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyFiveU w) : pairValue 34 w = 2 * pairThirtyFiveU w - 1 := by
  have hlower := pairU_lower (s := 34) (w := w) (by norm_num) hw hw1
  rw [pairThirtyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyFiveU w ≤ 1) : pairValue 34 w = 1 := by
  have hlower := pairU_lower (s := 34) (w := w) (by norm_num) hw hw1
  rw [pairThirtyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-five two-action scalar value is at most the cap. -/
lemma pairValue_thirtyFour_le_pairThirtyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 34 w ≤ pairThirtyFiveCap := by
  have huCap : pairThirtyFiveU w ≤ pairThirtyFiveCapU :=
    pairThirtyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyFiveU w
  · rw [pairValue_thirtyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyFiveCap]
    linarith
  · rw [pairValue_thirtyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyFiveCap

lemma one_le_pairThirtyFiveU_lower : 1 ≤ pairThirtyFiveU pairThirtyFiveLower := by
  norm_num [pairThirtyFiveU, pairThirtyFiveNum, pairThirtyFiveDen, pairThirtyFiveLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyFour_lower_eq_witness :
    pairValue 34 pairThirtyFiveLower = pairThirtyFiveWitnessValue := by
  rw [pairValue_thirtyFour_eq_two_mul_sub_one
    (by norm_num [pairThirtyFiveLower]) (by norm_num [pairThirtyFiveLower])
    one_le_pairThirtyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyFiveWitnessValue_le_sharpMenuConstant :
    pairThirtyFiveWitnessValue ≤ sharpMenuConstant 2 35 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 35) (w := pairThirtyFiveLower)
    (by norm_num) (by norm_num [pairThirtyFiveLower]) (by norm_num [pairThirtyFiveLower])
  have hsub : (35 : ℝ) - 1 = 34 := by norm_num
  rw [hsub, pairValue_thirtyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_five_le_pairThirtyFiveCap :
    sharpMenuConstant 2 35 ≤ pairThirtyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 35)]
  apply csSup_le (fixedPairValueSet_nonempty 35)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (35 : ℝ) - 1 = 34 := by norm_num
  rw [hsub]
  exact pairValue_thirtyFour_le_pairThirtyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-five menus. -/
lemma universalMenuBound_two_thirty_five_pairThirtyFiveCap :
    UniversalMenuBound 2 35 pairThirtyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_five_le_pairThirtyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_five_pairThirtyFiveCap :
    MenuMeanBound (Fin 2) 2 35 pairThirtyFiveCap :=
  universalMenuBound_two_thirty_five_pairThirtyFiveCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_five_pairThirtyFiveCapFrac :
    UniversalMenuBound 2 35 pairThirtyFiveCapFrac := by
  rw [← pairThirtyFiveCap_eq_frac]
  exact universalMenuBound_two_thirty_five_pairThirtyFiveCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_five_pairThirtyFiveCapFrac :
    MenuMeanBound (Fin 2) 2 35 pairThirtyFiveCapFrac :=
  universalMenuBound_two_thirty_five_pairThirtyFiveCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-five sharp constant. -/
theorem sharpMenuConstant_two_thirty_five_bracket :
    pairThirtyFiveWitnessValue ≤ sharpMenuConstant 2 35 ∧
      sharpMenuConstant 2 35 ≤ pairThirtyFiveCap :=
  ⟨pairThirtyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_five_le_pairThirtyFiveCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_five_bracket_frac :
    pairThirtyFiveWitnessValueFrac ≤ sharpMenuConstant 2 35 ∧
      sharpMenuConstant 2 35 ≤ pairThirtyFiveCapFrac := by
  rw [← pairThirtyFiveWitnessValue_eq_frac, ← pairThirtyFiveCap_eq_frac]
  exact sharpMenuConstant_two_thirty_five_bracket

/-- The exact bracket has positive width below `10⁻³⁵`. -/
lemma pairThirtyFive_bracket_width_certificate_1e35 :
    0 < pairThirtyFiveCap - pairThirtyFiveWitnessValue ∧
      pairThirtyFiveCap - pairThirtyFiveWitnessValue < 1 / 100000000000000000000000000000000000 := by
  rw [pairThirtyFiveCap_eq_frac, pairThirtyFiveWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyFiveCapFrac, pairThirtyFiveWitnessValueFrac]

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairThirtyFiveCompactWitness : ℝ :=
  11996417472011784425100729467141325350393 / 10000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairThirtyFiveCompactCap : ℝ :=
  11996417472011784425100729467141325363932 / 10000000000000000000000000000000000000000

lemma pairThirtyFiveCompactWitness_le_witness :
    pairThirtyFiveCompactWitness ≤ pairThirtyFiveWitnessValue := by
  rw [pairThirtyFiveWitnessValue_eq_frac]
  norm_num [pairThirtyFiveCompactWitness, pairThirtyFiveWitnessValueFrac]

lemma pairThirtyFiveCap_le_compactCap :
    pairThirtyFiveCap ≤ pairThirtyFiveCompactCap := by
  rw [pairThirtyFiveCap_eq_frac]
  norm_num [pairThirtyFiveCompactCap, pairThirtyFiveCapFrac]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_thirty_five_compact_bracket :
    pairThirtyFiveCompactWitness ≤ sharpMenuConstant 2 35 ∧
      sharpMenuConstant 2 35 ≤ pairThirtyFiveCompactCap := by
  constructor
  · exact pairThirtyFiveCompactWitness_le_witness.trans
      pairThirtyFiveWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_thirty_five_le_pairThirtyFiveCap.trans
      pairThirtyFiveCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_five_compactCap :
    UniversalMenuBound 2 35 pairThirtyFiveCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_thirty_five_le_pairThirtyFiveCap.trans
      pairThirtyFiveCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_five_compactCap :
    MenuMeanBound (Fin 2) 2 35 pairThirtyFiveCompactCap :=
  universalMenuBound_two_thirty_five_compactCap (Fin 2)

/-- The compact exact rational bracket has positive width below `10⁻³⁵`. -/
lemma pairThirtyFive_compact_bracket_width_certificate_1e35 :
    0 < pairThirtyFiveCompactCap - pairThirtyFiveCompactWitness ∧
      pairThirtyFiveCompactCap - pairThirtyFiveCompactWitness <
        1 / 100000000000000000000000000000000000 := by
  constructor <;> norm_num [pairThirtyFiveCompactCap, pairThirtyFiveCompactWitness]

end SafeAgents.Rough.Cap4.TwoActionThirtyFiveM7
