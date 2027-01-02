import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-four bracket

At exponent fifty-four the fixed-pair scalar value is `pairValue 53 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 54*w^53 - 53*w^54) / ((1 + w^53) * (1 + w^54))`.
The derivative numerator is `w^52 * Q w`, where
`Q w = 2809*w^108 - 2916*w^107 - 214*w^54 - 2916*w + 2809`.
With `y = w + 1/w - 2`, the identity `Q w = w^54 * pairFiftyFourShift y`
reduces the sign classification to a strictly increasing degree-fifty-four polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `21 * 10^-75`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiftyFourM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-four two-action first coefficient. -/
noncomputable def pairFiftyFourNum (w : ℝ) : ℝ := 1 + 54 * w ^ 53 - 53 * w ^ 54

/-- Denominator of the fixed exponent-fifty-four two-action first coefficient. -/
noncomputable def pairFiftyFourDen (w : ℝ) : ℝ := (1 + w ^ 53) * (1 + w ^ 54)

/-- The first coefficient at `pairU 53 w`, as a rational function. -/
noncomputable def pairFiftyFourU (w : ℝ) : ℝ := pairFiftyFourNum w / pairFiftyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyFourCritical (w : ℝ) : ℝ :=
  2809 * w ^ 108 - 2916 * w ^ 107 - 214 * w ^ 54 - 2916 * w + 2809

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-four polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-428`. -/
noncomputable def pairFiftyFourShift (y : ℝ) : ℝ :=
    2809 * y ^ 54 +
    300456 * y ^ 53 +
    15617934 * y ^ 52 +
    525701700 * y ^ 51 +
    12882192561 * y ^ 50 +
    244962701280 * y ^ 49 +
    3762545572170 * y ^ 48 +
    47977602384096 * y ^ 47 +
    518058547482420 * y ^ 46 +
    4808168078080224 * y ^ 45 +
    38802186765069624 * y ^ 44 +
    274773624882876756 * y ^ 43 +
    1719975002373579627 * y ^ 42 +
    9573802017123944880 * y ^ 41 +
    47618635309365446118 * y ^ 40 +
    212487763952010507984 * y ^ 39 +
    853445920346726415291 * y ^ 38 +
    3093571857536623572120 * y ^ 37 +
    10141864875579994083450 * y ^ 36 +
    30121962581934511477380 * y ^ 35 +
    81155165921814431784645 * y ^ 34 +
    198526359107237988502080 * y ^ 33 +
    441210235589431485476130 * y ^ 32 +
    891083785762666674734400 * y ^ 31 +
    1635413110021381451665320 * y ^ 30 +
    2726697181922949192414912 * y ^ 29 +
    4127500404504244519287408 * y ^ 28 +
    5667527990272632049117552 * y ^ 27 +
    7050904640840291123841300 * y ^ 26 +
    7935914740587141458006208 * y ^ 25 +
    8066175967389708173857320 * y ^ 24 +
    7387990802640547650492480 * y ^ 23 +
    6082499246037587241797502 * y ^ 22 +
    4488159031825246699224240 * y ^ 21 +
    2958170572184899708001988 * y ^ 20 +
    1734866952108437422738008 * y ^ 19 +
    901295207122584578296902 * y ^ 18 +
    412675706917812970666944 * y ^ 17 +
    165554255993201570755260 * y ^ 16 +
    57798328487520950594496 * y ^ 15 +
    17422683773823612772488 * y ^ 14 +
    4493108965720843000512 * y ^ 13 +
    980638861566057004080 * y ^ 12 +
    178816282896559020300 * y ^ 11 +
    26822442434483853045 * y ^ 10 +
    3247320788563556880 * y ^ 9 +
    309861062415499770 * y ^ 8 +
    22603846498395120 * y ^ 7 +
    1210540272689475 * y ^ 6 +
    44979962278680 * y ^ 5 +
    1065314896074 * y ^ 4 +
    13925684916 * y ^ 3 +
    73036809 * y ^ 2 +
    (-428)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyFourLower : ℝ :=
  956141747548393496307133349739786583132021523035733382851922736032775346110 / 1000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyFourUpper : ℝ :=
  956141747548393496307133349739786583132021523035733382851922736032775346111 / 1000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyFourDen w := by
  unfold pairFiftyFourDen
  positivity

lemma pairFiftyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 53 w = pairFiftyFourU w := by
  unfold pairU pairFiftyFourU pairFiftyFourNum pairFiftyFourDen
  norm_num [Real.rpow_natCast]
  have h53 : (1 + w ^ 53 : ℝ) ≠ 0 := by positivity
  have h54 : (1 + w ^ 54 : ℝ) ≠ 0 := by positivity
  field_simp [h53, h54]
  ring

lemma hasDerivAt_pairFiftyFourNum (w : ℝ) :
    HasDerivAt pairFiftyFourNum (2862 * w ^ 52 - 2862 * w ^ 53) w := by
  unfold pairFiftyFourNum
  convert (((hasDerivAt_pow 53 w).const_mul 54).sub
    ((hasDerivAt_pow 54 w).const_mul 53) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyFourDen (w : ℝ) :
    HasDerivAt pairFiftyFourDen (w ^ 52 * (53 + 54 * w + 107 * w ^ 54)) w := by
  unfold pairFiftyFourDen
  convert ((hasDerivAt_pow 53 w).add_const 1).mul
    ((hasDerivAt_pow 54 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyFourU
      (w ^ 52 * pairFiftyFourCritical w / (pairFiftyFourDen w) ^ 2) w := by
  have hD := (pairFiftyFourDen_pos hw).ne'
  unfold pairFiftyFourU
  convert (hasDerivAt_pairFiftyFourNum w).div (hasDerivAt_pairFiftyFourDen w) hD using 1
  unfold pairFiftyFourCritical pairFiftyFourNum pairFiftyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyFourU : ContinuousOn pairFiftyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyFourU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyFourCritical w = w ^ 54 * pairFiftyFourShift (pairFiftyFourY w) := by
  unfold pairFiftyFourCritical pairFiftyFourShift pairFiftyFourY
  field_simp [hw]
  ring

lemma pairFiftyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyFourY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyFourY
  field_simp [hw]
  ring

lemma pairFiftyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyFourY w := by
  rw [pairFiftyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyFourShift : StrictMonoOn pairFiftyFourShift (Ici 0) := by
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
  have h52 : a ^ 52 < b ^ 52 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h53 : a ^ 53 < b ^ 53 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h54 : a ^ 54 < b ^ 54 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFiftyFourShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54]

lemma strictAntiOn_pairFiftyFourY : StrictAntiOn pairFiftyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyFourY a - pairFiftyFourY b := by
    rw [show pairFiftyFourY a - pairFiftyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyFourCritical r = 0) : pairFiftyFourShift (pairFiftyFourY r) = 0 := by
  have hmul : r ^ 54 * pairFiftyFourShift (pairFiftyFourY r) = 0 := by
    rw [← pairFiftyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 54 hr.ne')

lemma pairFiftyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyFourCritical r₀ = 0) : 0 < pairFiftyFourCritical w := by
  have hy : pairFiftyFourY r₀ < pairFiftyFourY w :=
    strictAntiOn_pairFiftyFourY hw hr₀ h
  have hs : pairFiftyFourShift (pairFiftyFourY r₀) <
      pairFiftyFourShift (pairFiftyFourY w) :=
    strictMonoOn_pairFiftyFourShift (pairFiftyFourY_nonneg hr₀.1)
      (pairFiftyFourY_nonneg hw.1) hy
  rw [pairFiftyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 54) hs

lemma pairFiftyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyFourCritical r₀ = 0) : pairFiftyFourCritical w < 0 := by
  have hy : pairFiftyFourY w < pairFiftyFourY r₀ :=
    strictAntiOn_pairFiftyFourY hr₀ hw h
  have hs : pairFiftyFourShift (pairFiftyFourY w) <
      pairFiftyFourShift (pairFiftyFourY r₀) :=
    strictMonoOn_pairFiftyFourShift (pairFiftyFourY_nonneg hw.1)
      (pairFiftyFourY_nonneg hr₀.1) hy
  rw [pairFiftyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 54) hs

lemma deriv_pairFiftyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyFourCritical r₀ = 0) : 0 < deriv pairFiftyFourU w := by
  rw [(hasDerivAt_pairFiftyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 52)
      (pairFiftyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyFourDen_pos hw.1.le))

lemma deriv_pairFiftyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyFourCritical r₀ = 0) : deriv pairFiftyFourU w < 0 := by
  rw [(hasDerivAt_pairFiftyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 52)
      (pairFiftyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyFourCritical_root :
    ∃ r ∈ Ioo pairFiftyFourLower pairFiftyFourUpper, pairFiftyFourCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyFourCritical (Icc pairFiftyFourLower pairFiftyFourUpper) := by
    unfold pairFiftyFourCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyFourCritical pairFiftyFourLower := by
    norm_num [pairFiftyFourCritical, pairFiftyFourLower]
  have hupneg : pairFiftyFourCritical pairFiftyFourUpper < 0 := by
    norm_num [pairFiftyFourCritical, pairFiftyFourUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyFourCritical pairFiftyFourLower)
      (-pairFiftyFourCritical pairFiftyFourUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyFourLower, pairFiftyFourUpper] : pairFiftyFourLower ≤ pairFiftyFourUpper)
    hcont.neg hzero
  have hroot : pairFiftyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyFourLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyFourUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyFourLower pairFiftyFourUpper,
      pairFiftyFourCritical r₀ = 0 ∧
      IsMaxOn pairFiftyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyFourU w < pairFiftyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyFourLower] : (0 : ℝ) < pairFiftyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyFourCapU : ℝ :=
  pairFiftyFourNum pairFiftyFourUpper / pairFiftyFourDen pairFiftyFourLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyFourWitnessValue : ℝ :=
  2 * pairFiftyFourU pairFiftyFourLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyFourCap : ℝ := 2 * pairFiftyFourCapU - 1

lemma monotoneOn_pairFiftyFourNum : MonotoneOn pairFiftyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyFourNum w).deriv]
    have hw53 : w ^ 53 = w ^ 52 * w := by rw [pow_succ]
    rw [hw53]
    have h := mul_nonneg (pow_nonneg hw.1.le 52) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyFourDen a ≤ pairFiftyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyFourDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyFourLower pairFiftyFourUpper,
      pairFiftyFourCritical r₀ = 0 ∧
      IsMaxOn pairFiftyFourU (Icc 0 1) r₀ ∧
      pairFiftyFourWitnessValue < 2 * pairFiftyFourU r₀ - 1 ∧
      2 * pairFiftyFourU r₀ - 1 ≤ pairFiftyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyFourLower] : (0 : ℝ) ≤ pairFiftyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyFourUpper] : pairFiftyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyFourLower
      (by constructor <;> norm_num [pairFiftyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyFourWitnessValue]
    linarith
  · have hN : pairFiftyFourNum r₀ ≤ pairFiftyFourNum pairFiftyFourUpper :=
      monotoneOn_pairFiftyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyFourUpper]) hr₀.2.le
    have hD : pairFiftyFourDen pairFiftyFourLower ≤ pairFiftyFourDen r₀ :=
      pairFiftyFourDen_mono (by norm_num [pairFiftyFourLower]) hr₀.1.le
    have hDr : 0 < pairFiftyFourDen r₀ := pairFiftyFourDen_pos hr₀0
    have hDl : 0 < pairFiftyFourDen pairFiftyFourLower :=
      pairFiftyFourDen_pos (by norm_num [pairFiftyFourLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyFourUpper := by norm_num [pairFiftyFourUpper]
    have hU1 : pairFiftyFourUpper ≤ 1 := by norm_num [pairFiftyFourUpper]
    have hNu : 0 ≤ pairFiftyFourNum pairFiftyFourUpper := by
      have hw53 : 0 ≤ pairFiftyFourUpper ^ 53 := pow_nonneg hU0 53
      have hlin : 0 ≤ 54 - 53 * pairFiftyFourUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyFourUpper ^ 53 * (54 - 53 * pairFiftyFourUpper) :=
        mul_nonneg hw53 hlin
      have hid : pairFiftyFourNum pairFiftyFourUpper =
          1 + pairFiftyFourUpper ^ 53 * (54 - 53 * pairFiftyFourUpper) := by
        unfold pairFiftyFourNum
        ring
      linarith

    have hvalue : pairFiftyFourU r₀ ≤ pairFiftyFourCapU := by
      unfold pairFiftyFourU pairFiftyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyFourCap]
    linarith

lemma pairFiftyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyFourU w ≤ pairFiftyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyFour_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyFourU w ≤ pairFiftyFourU r₀ at h
  dsimp [pairFiftyFourCap] at hup
  dsimp [pairFiftyFourCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyFourCap : (1 : ℝ) ≤ pairFiftyFourCap := by
  norm_num [pairFiftyFourCap, pairFiftyFourCapU, pairFiftyFourNum, pairFiftyFourDen,
    pairFiftyFourLower, pairFiftyFourUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyFourU w) : pairValue 53 w = 2 * pairFiftyFourU w - 1 := by
  have hlower := pairU_lower (s := 53) (w := w) (by norm_num) hw hw1
  rw [pairFiftyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyFourU w ≤ 1) : pairValue 53 w = 1 := by
  have hlower := pairU_lower (s := 53) (w := w) (by norm_num) hw hw1
  rw [pairFiftyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-four two-action scalar value is at most the cap. -/
lemma pairValue_fiftyFour_le_pairFiftyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 53 w ≤ pairFiftyFourCap := by
  have huCap : pairFiftyFourU w ≤ pairFiftyFourCapU :=
    pairFiftyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyFourU w
  · rw [pairValue_fiftyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyFourCap]
    linarith
  · rw [pairValue_fiftyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyFourCap

lemma one_le_pairFiftyFourU_lower : 1 ≤ pairFiftyFourU pairFiftyFourLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyFourLower := by norm_num [pairFiftyFourLower]
  have hLle : pairFiftyFourLower ≤ 24 / 25 := by norm_num [pairFiftyFourLower]
  have hL54 : pairFiftyFourLower ^ 54 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 53 - 54 * pairFiftyFourLower - pairFiftyFourLower ^ 54 := by
    nlinarith [hLle, hL54]
  have hnon : 0 ≤ pairFiftyFourLower ^ 53 *
      (53 - 54 * pairFiftyFourLower - pairFiftyFourLower ^ 54) :=
    mul_nonneg (pow_nonneg hL0 53) hpos
  have hden : 0 < pairFiftyFourDen pairFiftyFourLower := pairFiftyFourDen_pos hL0
  rw [pairFiftyFourU, le_div_iff₀ hden]
  unfold pairFiftyFourNum pairFiftyFourDen
  have hid : (1 + 54 * pairFiftyFourLower ^ 53 - 53 * pairFiftyFourLower ^ 54) -
      (1 + pairFiftyFourLower ^ 53) * (1 + pairFiftyFourLower ^ 54) =
      pairFiftyFourLower ^ 53 *
        (53 - 54 * pairFiftyFourLower - pairFiftyFourLower ^ 54) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyFour_lower_eq_witness :
    pairValue 53 pairFiftyFourLower = pairFiftyFourWitnessValue := by
  rw [pairValue_fiftyFour_eq_two_mul_sub_one
    (by norm_num [pairFiftyFourLower]) (by norm_num [pairFiftyFourLower])
    one_le_pairFiftyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyFourWitnessValue_le_sharpMenuConstant :
    pairFiftyFourWitnessValue ≤ sharpMenuConstant 2 54 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 54) (w := pairFiftyFourLower)
    (by norm_num) (by norm_num [pairFiftyFourLower]) (by norm_num [pairFiftyFourLower])
  have hsub : (54 : ℝ) - 1 = 53 := by norm_num
  rw [hsub, pairValue_fiftyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyFour_le_pairFiftyFourCap :
    sharpMenuConstant 2 54 ≤ pairFiftyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 54)]
  apply csSup_le (fixedPairValueSet_nonempty 54)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (54 : ℝ) - 1 = 53 := by norm_num
  rw [hsub]
  exact pairValue_fiftyFour_le_pairFiftyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-four menus. -/
lemma universalMenuBound_two_fiftyFour_pairFiftyFourCap :
    UniversalMenuBound 2 54 pairFiftyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyFour_le_pairFiftyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyFour_pairFiftyFourCap :
    MenuMeanBound (Fin 2) 2 54 pairFiftyFourCap :=
  universalMenuBound_two_fiftyFour_pairFiftyFourCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-four sharp constant. -/
theorem sharpMenuConstant_two_fiftyFour_bracket :
    pairFiftyFourWitnessValue ≤ sharpMenuConstant 2 54 ∧
      sharpMenuConstant 2 54 ≤ pairFiftyFourCap :=
  ⟨pairFiftyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyFour_le_pairFiftyFourCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyFourCompactWitness : ℝ :=
  1199663298666195464460994902966702601856572937894712955017889506187144579457 / 1000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyFourCompactCap : ℝ :=
  1199663298666195464460994902966702601856572937894712955017889506187144579478 / 1000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyFourCompactWitness_le_witness :
    pairFiftyFourCompactWitness ≤ pairFiftyFourWitnessValue := by
  norm_num [pairFiftyFourCompactWitness, pairFiftyFourWitnessValue, pairFiftyFourU,
    pairFiftyFourNum, pairFiftyFourDen, pairFiftyFourLower]

lemma pairFiftyFourCap_le_compactCap :
    pairFiftyFourCap ≤ pairFiftyFourCompactCap := by
  norm_num [pairFiftyFourCompactCap, pairFiftyFourCap, pairFiftyFourCapU,
    pairFiftyFourNum, pairFiftyFourDen, pairFiftyFourLower, pairFiftyFourUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyFour_compact_bracket :
    pairFiftyFourCompactWitness ≤ sharpMenuConstant 2 54 ∧
      sharpMenuConstant 2 54 ≤ pairFiftyFourCompactCap := by
  constructor
  · exact pairFiftyFourCompactWitness_le_witness.trans
      pairFiftyFourWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyFour_le_pairFiftyFourCap.trans
      pairFiftyFourCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyFour_compactCap :
    UniversalMenuBound 2 54 pairFiftyFourCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyFour_le_pairFiftyFourCap.trans
      pairFiftyFourCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyFour_compactCap :
    MenuMeanBound (Fin 2) 2 54 pairFiftyFourCompactCap :=
  universalMenuBound_two_fiftyFour_compactCap (Fin 2)

/-- The compact rational bracket has width `21 * 10⁻⁷⁵`. -/
lemma pairFiftyFour_compact_bracket_width :
    pairFiftyFourCompactCap - pairFiftyFourCompactWitness =
      21 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyFourCompactCap, pairFiftyFourCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁷³`. -/
lemma pairFiftyFour_compact_bracket_width_certificate_1e73 :
    0 < pairFiftyFourCompactCap - pairFiftyFourCompactWitness ∧
      pairFiftyFourCompactCap - pairFiftyFourCompactWitness <
        1 / 10000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyFour_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyFourM4
