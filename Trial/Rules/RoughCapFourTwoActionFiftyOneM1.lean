import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-one bracket

At exponent fifty-one the fixed-pair scalar value is `pairValue 50 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 51*w^50 - 50*w^51) / ((1 + w^50) * (1 + w^51))`.
The derivative numerator is `w^49 * Q w`, where
`Q w = 2500*w^102 - 2601*w^101 - 202*w^51 - 2601*w + 2500`.
With `y = w + 1/w - 2`, the identity `Q w = w^51 * pairFiftyOneShift y`
reduces the sign classification to a strictly increasing degree-fifty-one polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `2 * 10^-59`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiftyOneM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-one two-action first coefficient. -/
noncomputable def pairFiftyOneNum (w : ℝ) : ℝ := 1 + 51 * w ^ 50 - 50 * w ^ 51

/-- Denominator of the fixed exponent-fifty-one two-action first coefficient. -/
noncomputable def pairFiftyOneDen (w : ℝ) : ℝ := (1 + w ^ 50) * (1 + w ^ 51)

/-- The first coefficient at `pairU 50 w`, as a rational function. -/
noncomputable def pairFiftyOneU (w : ℝ) : ℝ := pairFiftyOneNum w / pairFiftyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyOneCritical (w : ℝ) : ℝ :=
  2500 * w ^ 102 - 2601 * w ^ 101 - 202 * w ^ 51 - 2601 * w + 2500

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-one polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-404`. -/
noncomputable def pairFiftyOneShift (y : ℝ) : ℝ :=
    2500 * y ^ 51 +
    252399 * y ^ 50 +
    12362400 * y ^ 49 +
    391390150 * y ^ 48 +
    9003948000 * y ^ 47 +
    160419524625 * y ^ 46 +
    2303837015480 * y ^ 45 +
    27407798536950 * y ^ 44 +
    275476132631700 * y ^ 43 +
    2374135947522625 * y ^ 42 +
    17745886707186000 * y ^ 41 +
    116082298001415330 * y ^ 40 +
    669315391530296400 * y ^ 39 +
    3421434600125265150 * y ^ 38 +
    15578892733894830000 * y ^ 37 +
    63425952825096802500 * y ^ 36 +
    231595336315639181700 * y ^ 35 +
    760297838510251465875 * y ^ 34 +
    2248293020000944824000 * y ^ 33 +
    5997281946604734678750 * y ^ 32 +
    14445066193972694280000 * y ^ 31 +
    31434642262351927842100 * y ^ 30 +
    61819009980642099276000 * y ^ 29 +
    109852055838749702691000 * y ^ 28 +
    176305768630092115430000 * y ^ 27 +
    255357849098847993097500 * y ^ 26 +
    333395207783455939788096 * y ^ 25 +
    391783866337123419399800 * y ^ 24 +
    413618158215862110772800 * y ^ 23 +
    391413735145496472381000 * y ^ 22 +
    331122194006384675048000 * y ^ 21 +
    249623408836426124382960 * y ^ 20 +
    167082029942001467693400 * y ^ 19 +
    98870931859618713626650 * y ^ 18 +
    51470278011927729864000 * y ^ 17 +
    23437358737574234134500 * y ^ 16 +
    9273448380268688423360 * y ^ 15 +
    3163691517279164637675 * y ^ 14 +
    922209673053035845800 * y ^ 13 +
    227247007248731951250 * y ^ 12 +
    46736344262779447500 * y ^ 11 +
    7899582091245404175 * y ^ 10 +
    1076797128391446000 * y ^ 9 +
    115602418254534750 * y ^ 8 +
    9482084887590000 * y ^ 7 +
    570681034901250 * y ^ 6 +
    23819730152400 * y ^ 5 +
    633503461500 * y ^ 4 +
    9296696500 * y ^ 3 +
    54729375 * y ^ 2 +
    (-404)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyOneLower : ℝ :=
  953597525124259618793017439725231675162481397378264448069598 / 1000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyOneUpper : ℝ :=
  953597525124259618793017439725231675162481397378264448069599 / 1000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyOneDen w := by
  unfold pairFiftyOneDen
  positivity

lemma pairFiftyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 50 w = pairFiftyOneU w := by
  unfold pairU pairFiftyOneU pairFiftyOneNum pairFiftyOneDen
  norm_num [Real.rpow_natCast]
  have h50 : (1 + w ^ 50 : ℝ) ≠ 0 := by positivity
  have h51 : (1 + w ^ 51 : ℝ) ≠ 0 := by positivity
  field_simp [h50, h51]
  ring

lemma hasDerivAt_pairFiftyOneNum (w : ℝ) :
    HasDerivAt pairFiftyOneNum (2550 * w ^ 49 - 2550 * w ^ 50) w := by
  unfold pairFiftyOneNum
  convert (((hasDerivAt_pow 50 w).const_mul 51).sub
    ((hasDerivAt_pow 51 w).const_mul 50) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyOneDen (w : ℝ) :
    HasDerivAt pairFiftyOneDen (w ^ 49 * (50 + 51 * w + 101 * w ^ 51)) w := by
  unfold pairFiftyOneDen
  convert ((hasDerivAt_pow 50 w).add_const 1).mul
    ((hasDerivAt_pow 51 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyOneU
      (w ^ 49 * pairFiftyOneCritical w / (pairFiftyOneDen w) ^ 2) w := by
  have hD := (pairFiftyOneDen_pos hw).ne'
  unfold pairFiftyOneU
  convert (hasDerivAt_pairFiftyOneNum w).div (hasDerivAt_pairFiftyOneDen w) hD using 1
  unfold pairFiftyOneCritical pairFiftyOneNum pairFiftyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyOneU : ContinuousOn pairFiftyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyOneU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyOneCritical w = w ^ 51 * pairFiftyOneShift (pairFiftyOneY w) := by
  unfold pairFiftyOneCritical pairFiftyOneShift pairFiftyOneY
  field_simp [hw]
  ring

lemma pairFiftyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyOneY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyOneY
  field_simp [hw]
  ring

lemma pairFiftyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyOneY w := by
  rw [pairFiftyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyOneShift : StrictMonoOn pairFiftyOneShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^ 13 < b ^ 13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^ 14 < b ^ 14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^ 15 < b ^ 15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^ 24 < b ^ 24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^ 25 < b ^ 25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^ 26 < b ^ 26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^ 27 < b ^ 27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^ 28 < b ^ 28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^ 29 < b ^ 29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^ 30 < b ^ 30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^ 31 < b ^ 31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^ 32 < b ^ 32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^ 33 < b ^ 33 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h34 : a ^ 34 < b ^ 34 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h35 : a ^ 35 < b ^ 35 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h36 : a ^ 36 < b ^ 36 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h37 : a ^ 37 < b ^ 37 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h38 : a ^ 38 < b ^ 38 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h39 : a ^ 39 < b ^ 39 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h40 : a ^ 40 < b ^ 40 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h41 : a ^ 41 < b ^ 41 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h42 : a ^ 42 < b ^ 42 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h43 : a ^ 43 < b ^ 43 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h44 : a ^ 44 < b ^ 44 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h45 : a ^ 45 < b ^ 45 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h46 : a ^ 46 < b ^ 46 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h47 : a ^ 47 < b ^ 47 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h48 : a ^ 48 < b ^ 48 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h49 : a ^ 49 < b ^ 49 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h50 : a ^ 50 < b ^ 50 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h51 : a ^ 51 < b ^ 51 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFiftyOneShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51]

lemma strictAntiOn_pairFiftyOneY : StrictAntiOn pairFiftyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyOneY a - pairFiftyOneY b := by
    rw [show pairFiftyOneY a - pairFiftyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyOneCritical r = 0) : pairFiftyOneShift (pairFiftyOneY r) = 0 := by
  have hmul : r ^ 51 * pairFiftyOneShift (pairFiftyOneY r) = 0 := by
    rw [← pairFiftyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 51 hr.ne')

lemma pairFiftyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyOneCritical r₀ = 0) : 0 < pairFiftyOneCritical w := by
  have hy : pairFiftyOneY r₀ < pairFiftyOneY w :=
    strictAntiOn_pairFiftyOneY hw hr₀ h
  have hs : pairFiftyOneShift (pairFiftyOneY r₀) <
      pairFiftyOneShift (pairFiftyOneY w) :=
    strictMonoOn_pairFiftyOneShift (pairFiftyOneY_nonneg hr₀.1)
      (pairFiftyOneY_nonneg hw.1) hy
  rw [pairFiftyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 51) hs

lemma pairFiftyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyOneCritical r₀ = 0) : pairFiftyOneCritical w < 0 := by
  have hy : pairFiftyOneY w < pairFiftyOneY r₀ :=
    strictAntiOn_pairFiftyOneY hr₀ hw h
  have hs : pairFiftyOneShift (pairFiftyOneY w) <
      pairFiftyOneShift (pairFiftyOneY r₀) :=
    strictMonoOn_pairFiftyOneShift (pairFiftyOneY_nonneg hw.1)
      (pairFiftyOneY_nonneg hr₀.1) hy
  rw [pairFiftyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 51) hs

lemma deriv_pairFiftyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyOneCritical r₀ = 0) : 0 < deriv pairFiftyOneU w := by
  rw [(hasDerivAt_pairFiftyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 49)
      (pairFiftyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyOneDen_pos hw.1.le))

lemma deriv_pairFiftyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyOneCritical r₀ = 0) : deriv pairFiftyOneU w < 0 := by
  rw [(hasDerivAt_pairFiftyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 49)
      (pairFiftyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyOneCritical_root :
    ∃ r ∈ Ioo pairFiftyOneLower pairFiftyOneUpper, pairFiftyOneCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyOneCritical (Icc pairFiftyOneLower pairFiftyOneUpper) := by
    unfold pairFiftyOneCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyOneCritical pairFiftyOneLower := by
    norm_num [pairFiftyOneCritical, pairFiftyOneLower]
  have hupneg : pairFiftyOneCritical pairFiftyOneUpper < 0 := by
    norm_num [pairFiftyOneCritical, pairFiftyOneUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyOneCritical pairFiftyOneLower)
      (-pairFiftyOneCritical pairFiftyOneUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyOneLower, pairFiftyOneUpper] : pairFiftyOneLower ≤ pairFiftyOneUpper)
    hcont.neg hzero
  have hroot : pairFiftyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyOneLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyOneUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyOneLower pairFiftyOneUpper,
      pairFiftyOneCritical r₀ = 0 ∧
      IsMaxOn pairFiftyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyOneU w < pairFiftyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyOneLower] : (0 : ℝ) < pairFiftyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyOneCapU : ℝ :=
  pairFiftyOneNum pairFiftyOneUpper / pairFiftyOneDen pairFiftyOneLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyOneWitnessValue : ℝ :=
  2 * pairFiftyOneU pairFiftyOneLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyOneCap : ℝ := 2 * pairFiftyOneCapU - 1

lemma monotoneOn_pairFiftyOneNum : MonotoneOn pairFiftyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyOneNum w).deriv]
    have hw49 : w ^ 50 = w ^ 49 * w := by rw [pow_succ]
    rw [hw49]
    have h := mul_nonneg (pow_nonneg hw.1.le 49) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyOneDen a ≤ pairFiftyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyOneDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyOneLower pairFiftyOneUpper,
      pairFiftyOneCritical r₀ = 0 ∧
      IsMaxOn pairFiftyOneU (Icc 0 1) r₀ ∧
      pairFiftyOneWitnessValue < 2 * pairFiftyOneU r₀ - 1 ∧
      2 * pairFiftyOneU r₀ - 1 ≤ pairFiftyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyOneLower] : (0 : ℝ) ≤ pairFiftyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyOneUpper] : pairFiftyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyOneLower
      (by constructor <;> norm_num [pairFiftyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyOneWitnessValue]
    linarith
  · have hN : pairFiftyOneNum r₀ ≤ pairFiftyOneNum pairFiftyOneUpper :=
      monotoneOn_pairFiftyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyOneUpper]) hr₀.2.le
    have hD : pairFiftyOneDen pairFiftyOneLower ≤ pairFiftyOneDen r₀ :=
      pairFiftyOneDen_mono (by norm_num [pairFiftyOneLower]) hr₀.1.le
    have hDr : 0 < pairFiftyOneDen r₀ := pairFiftyOneDen_pos hr₀0
    have hDl : 0 < pairFiftyOneDen pairFiftyOneLower :=
      pairFiftyOneDen_pos (by norm_num [pairFiftyOneLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyOneUpper := by norm_num [pairFiftyOneUpper]
    have hU1 : pairFiftyOneUpper ≤ 1 := by norm_num [pairFiftyOneUpper]
    have hNu : 0 ≤ pairFiftyOneNum pairFiftyOneUpper := by
      have hw50 : 0 ≤ pairFiftyOneUpper ^ 50 := pow_nonneg hU0 50
      have hlin : 0 ≤ 51 - 50 * pairFiftyOneUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyOneUpper ^ 50 * (51 - 50 * pairFiftyOneUpper) :=
        mul_nonneg hw50 hlin
      have hid : pairFiftyOneNum pairFiftyOneUpper =
          1 + pairFiftyOneUpper ^ 50 * (51 - 50 * pairFiftyOneUpper) := by
        unfold pairFiftyOneNum
        ring
      linarith

    have hvalue : pairFiftyOneU r₀ ≤ pairFiftyOneCapU := by
      unfold pairFiftyOneU pairFiftyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyOneCap]
    linarith

lemma pairFiftyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyOneU w ≤ pairFiftyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyOne_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyOneU w ≤ pairFiftyOneU r₀ at h
  dsimp [pairFiftyOneCap] at hup
  dsimp [pairFiftyOneCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyOneCap : (1 : ℝ) ≤ pairFiftyOneCap := by
  norm_num [pairFiftyOneCap, pairFiftyOneCapU, pairFiftyOneNum, pairFiftyOneDen,
    pairFiftyOneLower, pairFiftyOneUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyOneU w) : pairValue 50 w = 2 * pairFiftyOneU w - 1 := by
  have hlower := pairU_lower (s := 50) (w := w) (by norm_num) hw hw1
  rw [pairFiftyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyOneU w ≤ 1) : pairValue 50 w = 1 := by
  have hlower := pairU_lower (s := 50) (w := w) (by norm_num) hw hw1
  rw [pairFiftyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-one two-action scalar value is at most the cap. -/
lemma pairValue_fiftyOne_le_pairFiftyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 50 w ≤ pairFiftyOneCap := by
  have huCap : pairFiftyOneU w ≤ pairFiftyOneCapU :=
    pairFiftyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyOneU w
  · rw [pairValue_fiftyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyOneCap]
    linarith
  · rw [pairValue_fiftyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyOneCap

lemma one_le_pairFiftyOneU_lower : 1 ≤ pairFiftyOneU pairFiftyOneLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyOneLower := by norm_num [pairFiftyOneLower]
  have hLle : pairFiftyOneLower ≤ 24 / 25 := by norm_num [pairFiftyOneLower]
  have hL51 : pairFiftyOneLower ^ 51 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 50 - 51 * pairFiftyOneLower - pairFiftyOneLower ^ 51 := by
    nlinarith [hLle, hL51]
  have hnon : 0 ≤ pairFiftyOneLower ^ 50 *
      (50 - 51 * pairFiftyOneLower - pairFiftyOneLower ^ 51) :=
    mul_nonneg (pow_nonneg hL0 50) hpos
  have hden : 0 < pairFiftyOneDen pairFiftyOneLower := pairFiftyOneDen_pos hL0
  rw [pairFiftyOneU, le_div_iff₀ hden]
  unfold pairFiftyOneNum pairFiftyOneDen
  have hid : (1 + 51 * pairFiftyOneLower ^ 50 - 50 * pairFiftyOneLower ^ 51) -
      (1 + pairFiftyOneLower ^ 50) * (1 + pairFiftyOneLower ^ 51) =
      pairFiftyOneLower ^ 50 *
        (50 - 51 * pairFiftyOneLower - pairFiftyOneLower ^ 51) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyOne_lower_eq_witness :
    pairValue 50 pairFiftyOneLower = pairFiftyOneWitnessValue := by
  rw [pairValue_fiftyOne_eq_two_mul_sub_one
    (by norm_num [pairFiftyOneLower]) (by norm_num [pairFiftyOneLower])
    one_le_pairFiftyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyOneWitnessValue_le_sharpMenuConstant :
    pairFiftyOneWitnessValue ≤ sharpMenuConstant 2 51 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 51) (w := pairFiftyOneLower)
    (by norm_num) (by norm_num [pairFiftyOneLower]) (by norm_num [pairFiftyOneLower])
  have hsub : (51 : ℝ) - 1 = 50 := by norm_num
  rw [hsub, pairValue_fiftyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyOne_le_pairFiftyOneCap :
    sharpMenuConstant 2 51 ≤ pairFiftyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 51)]
  apply csSup_le (fixedPairValueSet_nonempty 51)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (51 : ℝ) - 1 = 50 := by norm_num
  rw [hsub]
  exact pairValue_fiftyOne_le_pairFiftyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-one menus. -/
lemma universalMenuBound_two_fiftyOne_pairFiftyOneCap :
    UniversalMenuBound 2 51 pairFiftyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyOne_le_pairFiftyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyOne_pairFiftyOneCap :
    MenuMeanBound (Fin 2) 2 51 pairFiftyOneCap :=
  universalMenuBound_two_fiftyOne_pairFiftyOneCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-one sharp constant. -/
theorem sharpMenuConstant_two_fiftyOne_bracket :
    pairFiftyOneWitnessValue ≤ sharpMenuConstant 2 51 ∧
      sharpMenuConstant 2 51 ≤ pairFiftyOneCap :=
  ⟨pairFiftyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyOne_le_pairFiftyOneCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyOneCompactWitness : ℝ :=
  119966142174461934831363244465519229121152968356177248977192 / 100000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyOneCompactCap : ℝ :=
  119966142174461934831363244465519229121152968356177248977194 / 100000000000000000000000000000000000000000000000000000000000

lemma pairFiftyOneCompactWitness_le_witness :
    pairFiftyOneCompactWitness ≤ pairFiftyOneWitnessValue := by
  norm_num [pairFiftyOneCompactWitness, pairFiftyOneWitnessValue, pairFiftyOneU,
    pairFiftyOneNum, pairFiftyOneDen, pairFiftyOneLower]

lemma pairFiftyOneCap_le_compactCap :
    pairFiftyOneCap ≤ pairFiftyOneCompactCap := by
  norm_num [pairFiftyOneCompactCap, pairFiftyOneCap, pairFiftyOneCapU,
    pairFiftyOneNum, pairFiftyOneDen, pairFiftyOneLower, pairFiftyOneUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyOne_compact_bracket :
    pairFiftyOneCompactWitness ≤ sharpMenuConstant 2 51 ∧
      sharpMenuConstant 2 51 ≤ pairFiftyOneCompactCap := by
  constructor
  · exact pairFiftyOneCompactWitness_le_witness.trans
      pairFiftyOneWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyOne_le_pairFiftyOneCap.trans
      pairFiftyOneCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyOne_compactCap :
    UniversalMenuBound 2 51 pairFiftyOneCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyOne_le_pairFiftyOneCap.trans
      pairFiftyOneCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyOne_compactCap :
    MenuMeanBound (Fin 2) 2 51 pairFiftyOneCompactCap :=
  universalMenuBound_two_fiftyOne_compactCap (Fin 2)

/-- The compact rational bracket has width `2 * 10⁻⁵⁹`. -/
lemma pairFiftyOne_compact_bracket_width :
    pairFiftyOneCompactCap - pairFiftyOneCompactWitness =
      2 / 100000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyOneCompactCap, pairFiftyOneCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁵⁸`. -/
lemma pairFiftyOne_compact_bracket_width_certificate_1e58 :
    0 < pairFiftyOneCompactCap - pairFiftyOneCompactWitness ∧
      pairFiftyOneCompactCap - pairFiftyOneCompactWitness <
        1 / 10000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyOne_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyOneM1
