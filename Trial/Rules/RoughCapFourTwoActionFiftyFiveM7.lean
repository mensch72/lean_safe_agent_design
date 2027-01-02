import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-five bracket

At exponent fifty-five the fixed-pair scalar value is `pairValue 54 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 55*w^54 - 54*w^55) / ((1 + w^54) * (1 + w^55))`.
The derivative numerator is `w^53 * Q w`, where
`Q w = 2916*w^110 - 3025*w^109 - 218*w^55 - 3025*w + 2916`.
With `y = w + 1/w - 2`, the identity `Q w = w^55 * pairFiftyFiveShift y`
reduces the sign classification to a strictly increasing degree-fifty-five polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `21 * 10^-80`.
-/


namespace SafeAgents.Rough.Cap4.TwoActionFiftyFiveM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-five two-action first coefficient. -/
noncomputable def pairFiftyFiveNum (w : ℝ) : ℝ := 1 + 55 * w ^ 54 - 54 * w ^ 55

/-- Denominator of the fixed exponent-fifty-five two-action first coefficient. -/
noncomputable def pairFiftyFiveDen (w : ℝ) : ℝ := (1 + w ^ 54) * (1 + w ^ 55)

/-- The first coefficient at `pairU 54 w`, as a rational function. -/
noncomputable def pairFiftyFiveU (w : ℝ) : ℝ := pairFiftyFiveNum w / pairFiftyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyFiveCritical (w : ℝ) : ℝ :=
  2916 * w ^ 110 - 3025 * w ^ 109 - 218 * w ^ 55 - 3025 * w + 2916

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-five polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-436`. -/
noncomputable def pairFiftyFiveShift (y : ℝ) : ℝ :=
    2916 * y ^ 55 +
    317735 * y ^ 54 +
    16833960 * y ^ 53 +
    577858050 * y ^ 52 +
    14449149000 * y ^ 51 +
    280534673727 * y ^ 50 +
    4402287727200 * y ^ 49 +
    57389790946950 * y ^ 48 +
    633983702814000 * y ^ 47 +
    6024223402173900 * y ^ 46 +
    49812146491851744 * y ^ 45 +
    361713560806807560 * y ^ 44 +
    2323777649335702560 * y ^ 43 +
    13287152764087366725 * y ^ 42 +
    67953808231224735600 * y ^ 41 +
    312103166251772926602 * y ^ 40 +
    1291609739575161739260 * y ^ 39 +
    4829453821979263562085 * y ^ 38 +
    16351581102038492607000 * y ^ 37 +
    50220816097505162397750 * y ^ 36 +
    140108821898477965746840 * y ^ 35 +
    355423114374815427813675 * y ^ 34 +
    820395913538727254548800 * y ^ 33 +
    1723717968615952628640750 * y ^ 32 +
    3296978581337533680588000 * y ^ 31 +
    5739778045141873317770328 * y ^ 30 +
    9090901534538085763596480 * y ^ 29 +
    13089947941281755894795280 * y ^ 28 +
    17118084642005405513998400 * y ^ 27 +
    20305022482352234159923500 * y ^ 26 +
    21812220606865063287946176 * y ^ 25 +
    21180015012352604016331800 * y ^ 24 +
    18548957246842963765855800 * y ^ 23 +
    14613657596061034415357250 * y ^ 22 +
    10326438906348264094810800 * y ^ 21 +
    6522402087604295456641308 * y ^ 20 +
    3667969450851730682177520 * y ^ 19 +
    1828324278742452176455770 * y ^ 18 +
    803623979842319711275200 * y ^ 17 +
    309638085639794888753700 * y ^ 16 +
    103870863124769840942304 * y ^ 15 +
    30097854630588924499320 * y ^ 14 +
    7463991504256266006720 * y ^ 13 +
    1567052479898763858000 * y ^ 12 +
    274956442754010696000 * y ^ 11 +
    39696836422610294235 * y ^ 10 +
    4626883779032869200 * y ^ 9 +
    425136627260140950 * y ^ 8 +
    29869083882445500 * y ^ 7 +
    1540865438380125 * y ^ 6 +
    55157759421336 * y ^ 5 +
    1258670980710 * y ^ 4 +
    15853705560 * y ^ 3 +
    80123175 * y ^ 2 +
    (-436)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyFiveLower : ℝ :=
  95692894354824116806265597947502236391932149747023216841695726715045933142219404 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyFiveUpper : ℝ :=
  95692894354824116806265597947502236391932149747023216841695726715045933142219405 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyFiveDen w := by
  unfold pairFiftyFiveDen
  positivity

lemma pairFiftyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 54 w = pairFiftyFiveU w := by
  unfold pairU pairFiftyFiveU pairFiftyFiveNum pairFiftyFiveDen
  norm_num [Real.rpow_natCast]
  have h54 : (1 + w ^ 54 : ℝ) ≠ 0 := by positivity
  have h55 : (1 + w ^ 55 : ℝ) ≠ 0 := by positivity
  field_simp [h54, h55]
  ring

lemma hasDerivAt_pairFiftyFiveNum (w : ℝ) :
    HasDerivAt pairFiftyFiveNum (2970 * w ^ 53 - 2970 * w ^ 54) w := by
  unfold pairFiftyFiveNum
  convert (((hasDerivAt_pow 54 w).const_mul 55).sub
    ((hasDerivAt_pow 55 w).const_mul 54) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyFiveDen (w : ℝ) :
    HasDerivAt pairFiftyFiveDen (w ^ 53 * (54 + 55 * w + 109 * w ^ 55)) w := by
  unfold pairFiftyFiveDen
  convert ((hasDerivAt_pow 54 w).add_const 1).mul
    ((hasDerivAt_pow 55 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyFiveU
      (w ^ 53 * pairFiftyFiveCritical w / (pairFiftyFiveDen w) ^ 2) w := by
  have hD := (pairFiftyFiveDen_pos hw).ne'
  unfold pairFiftyFiveU
  convert (hasDerivAt_pairFiftyFiveNum w).div (hasDerivAt_pairFiftyFiveDen w) hD using 1
  unfold pairFiftyFiveCritical pairFiftyFiveNum pairFiftyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyFiveU : ContinuousOn pairFiftyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyFiveCritical w = w ^ 55 * pairFiftyFiveShift (pairFiftyFiveY w) := by
  unfold pairFiftyFiveCritical pairFiftyFiveShift pairFiftyFiveY
  field_simp [hw]
  ring

lemma pairFiftyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyFiveY
  field_simp [hw]
  ring

lemma pairFiftyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyFiveY w := by
  rw [pairFiftyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyFiveShift : StrictMonoOn pairFiftyFiveShift (Ici 0) := by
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
  have h55 : a ^ 55 < b ^ 55 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFiftyFiveShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55]

lemma strictAntiOn_pairFiftyFiveY : StrictAntiOn pairFiftyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyFiveY a - pairFiftyFiveY b := by
    rw [show pairFiftyFiveY a - pairFiftyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyFiveCritical r = 0) : pairFiftyFiveShift (pairFiftyFiveY r) = 0 := by
  have hmul : r ^ 55 * pairFiftyFiveShift (pairFiftyFiveY r) = 0 := by
    rw [← pairFiftyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 55 hr.ne')

lemma pairFiftyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyFiveCritical r₀ = 0) : 0 < pairFiftyFiveCritical w := by
  have hy : pairFiftyFiveY r₀ < pairFiftyFiveY w :=
    strictAntiOn_pairFiftyFiveY hw hr₀ h
  have hs : pairFiftyFiveShift (pairFiftyFiveY r₀) <
      pairFiftyFiveShift (pairFiftyFiveY w) :=
    strictMonoOn_pairFiftyFiveShift (pairFiftyFiveY_nonneg hr₀.1)
      (pairFiftyFiveY_nonneg hw.1) hy
  rw [pairFiftyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 55) hs

lemma pairFiftyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyFiveCritical r₀ = 0) : pairFiftyFiveCritical w < 0 := by
  have hy : pairFiftyFiveY w < pairFiftyFiveY r₀ :=
    strictAntiOn_pairFiftyFiveY hr₀ hw h
  have hs : pairFiftyFiveShift (pairFiftyFiveY w) <
      pairFiftyFiveShift (pairFiftyFiveY r₀) :=
    strictMonoOn_pairFiftyFiveShift (pairFiftyFiveY_nonneg hw.1)
      (pairFiftyFiveY_nonneg hr₀.1) hy
  rw [pairFiftyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 55) hs

lemma deriv_pairFiftyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyFiveCritical r₀ = 0) : 0 < deriv pairFiftyFiveU w := by
  rw [(hasDerivAt_pairFiftyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 53)
      (pairFiftyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyFiveDen_pos hw.1.le))

lemma deriv_pairFiftyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyFiveCritical r₀ = 0) : deriv pairFiftyFiveU w < 0 := by
  rw [(hasDerivAt_pairFiftyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 53)
      (pairFiftyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyFiveCritical_root :
    ∃ r ∈ Ioo pairFiftyFiveLower pairFiftyFiveUpper, pairFiftyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyFiveCritical (Icc pairFiftyFiveLower pairFiftyFiveUpper) := by
    unfold pairFiftyFiveCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyFiveCritical pairFiftyFiveLower := by
    norm_num [pairFiftyFiveCritical, pairFiftyFiveLower]
  have hupneg : pairFiftyFiveCritical pairFiftyFiveUpper < 0 := by
    norm_num [pairFiftyFiveCritical, pairFiftyFiveUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyFiveCritical pairFiftyFiveLower)
      (-pairFiftyFiveCritical pairFiftyFiveUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyFiveLower, pairFiftyFiveUpper] : pairFiftyFiveLower ≤ pairFiftyFiveUpper)
    hcont.neg hzero
  have hroot : pairFiftyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyFiveLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyFiveUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyFiveLower pairFiftyFiveUpper,
      pairFiftyFiveCritical r₀ = 0 ∧
      IsMaxOn pairFiftyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyFiveU w < pairFiftyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyFiveLower] : (0 : ℝ) < pairFiftyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyFiveCapU : ℝ :=
  pairFiftyFiveNum pairFiftyFiveUpper / pairFiftyFiveDen pairFiftyFiveLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyFiveWitnessValue : ℝ :=
  2 * pairFiftyFiveU pairFiftyFiveLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyFiveCap : ℝ := 2 * pairFiftyFiveCapU - 1

lemma monotoneOn_pairFiftyFiveNum : MonotoneOn pairFiftyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyFiveNum w).deriv]
    have hw54 : w ^ 54 = w ^ 53 * w := by rw [pow_succ]
    rw [hw54]
    have h := mul_nonneg (pow_nonneg hw.1.le 53) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyFiveDen a ≤ pairFiftyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyFiveDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyFiveLower pairFiftyFiveUpper,
      pairFiftyFiveCritical r₀ = 0 ∧
      IsMaxOn pairFiftyFiveU (Icc 0 1) r₀ ∧
      pairFiftyFiveWitnessValue < 2 * pairFiftyFiveU r₀ - 1 ∧
      2 * pairFiftyFiveU r₀ - 1 ≤ pairFiftyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyFiveLower] : (0 : ℝ) ≤ pairFiftyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyFiveUpper] : pairFiftyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyFiveLower
      (by constructor <;> norm_num [pairFiftyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyFiveWitnessValue]
    linarith
  · have hN : pairFiftyFiveNum r₀ ≤ pairFiftyFiveNum pairFiftyFiveUpper :=
      monotoneOn_pairFiftyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyFiveUpper]) hr₀.2.le
    have hD : pairFiftyFiveDen pairFiftyFiveLower ≤ pairFiftyFiveDen r₀ :=
      pairFiftyFiveDen_mono (by norm_num [pairFiftyFiveLower]) hr₀.1.le
    have hDr : 0 < pairFiftyFiveDen r₀ := pairFiftyFiveDen_pos hr₀0
    have hDl : 0 < pairFiftyFiveDen pairFiftyFiveLower :=
      pairFiftyFiveDen_pos (by norm_num [pairFiftyFiveLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyFiveUpper := by norm_num [pairFiftyFiveUpper]
    have hU1 : pairFiftyFiveUpper ≤ 1 := by norm_num [pairFiftyFiveUpper]
    have hNu : 0 ≤ pairFiftyFiveNum pairFiftyFiveUpper := by
      have hw54 : 0 ≤ pairFiftyFiveUpper ^ 54 := pow_nonneg hU0 54
      have hlin : 0 ≤ 55 - 54 * pairFiftyFiveUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyFiveUpper ^ 54 * (55 - 54 * pairFiftyFiveUpper) :=
        mul_nonneg hw54 hlin
      have hid : pairFiftyFiveNum pairFiftyFiveUpper =
          1 + pairFiftyFiveUpper ^ 54 * (55 - 54 * pairFiftyFiveUpper) := by
        unfold pairFiftyFiveNum
        ring
      linarith

    have hvalue : pairFiftyFiveU r₀ ≤ pairFiftyFiveCapU := by
      unfold pairFiftyFiveU pairFiftyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyFiveCap]
    linarith

lemma pairFiftyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyFiveU w ≤ pairFiftyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyFive_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyFiveU w ≤ pairFiftyFiveU r₀ at h
  dsimp [pairFiftyFiveCap] at hup
  dsimp [pairFiftyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyFiveCap : (1 : ℝ) ≤ pairFiftyFiveCap := by
  norm_num [pairFiftyFiveCap, pairFiftyFiveCapU, pairFiftyFiveNum, pairFiftyFiveDen,
    pairFiftyFiveLower, pairFiftyFiveUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyFiveU w) : pairValue 54 w = 2 * pairFiftyFiveU w - 1 := by
  have hlower := pairU_lower (s := 54) (w := w) (by norm_num) hw hw1
  rw [pairFiftyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyFiveU w ≤ 1) : pairValue 54 w = 1 := by
  have hlower := pairU_lower (s := 54) (w := w) (by norm_num) hw hw1
  rw [pairFiftyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-five two-action scalar value is at most the cap. -/
lemma pairValue_fiftyFive_le_pairFiftyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 54 w ≤ pairFiftyFiveCap := by
  have huCap : pairFiftyFiveU w ≤ pairFiftyFiveCapU :=
    pairFiftyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyFiveU w
  · rw [pairValue_fiftyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyFiveCap]
    linarith
  · rw [pairValue_fiftyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyFiveCap

lemma one_le_pairFiftyFiveU_lower : 1 ≤ pairFiftyFiveU pairFiftyFiveLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyFiveLower := by norm_num [pairFiftyFiveLower]
  have hLle : pairFiftyFiveLower ≤ 24 / 25 := by norm_num [pairFiftyFiveLower]
  have hL55 : pairFiftyFiveLower ^ 55 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 54 - 55 * pairFiftyFiveLower - pairFiftyFiveLower ^ 55 := by
    nlinarith [hLle, hL55]
  have hnon : 0 ≤ pairFiftyFiveLower ^ 54 *
      (54 - 55 * pairFiftyFiveLower - pairFiftyFiveLower ^ 55) :=
    mul_nonneg (pow_nonneg hL0 54) hpos
  have hden : 0 < pairFiftyFiveDen pairFiftyFiveLower := pairFiftyFiveDen_pos hL0
  rw [pairFiftyFiveU, le_div_iff₀ hden]
  unfold pairFiftyFiveNum pairFiftyFiveDen
  have hid : (1 + 55 * pairFiftyFiveLower ^ 54 - 54 * pairFiftyFiveLower ^ 55) -
      (1 + pairFiftyFiveLower ^ 54) * (1 + pairFiftyFiveLower ^ 55) =
      pairFiftyFiveLower ^ 54 *
        (54 - 55 * pairFiftyFiveLower - pairFiftyFiveLower ^ 55) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyFive_lower_eq_witness :
    pairValue 54 pairFiftyFiveLower = pairFiftyFiveWitnessValue := by
  rw [pairValue_fiftyFive_eq_two_mul_sub_one
    (by norm_num [pairFiftyFiveLower]) (by norm_num [pairFiftyFiveLower])
    one_le_pairFiftyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyFiveWitnessValue_le_sharpMenuConstant :
    pairFiftyFiveWitnessValue ≤ sharpMenuConstant 2 55 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 55) (w := pairFiftyFiveLower)
    (by norm_num) (by norm_num [pairFiftyFiveLower]) (by norm_num [pairFiftyFiveLower])
  have hsub : (55 : ℝ) - 1 = 54 := by norm_num
  rw [hsub, pairValue_fiftyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyFive_le_pairFiftyFiveCap :
    sharpMenuConstant 2 55 ≤ pairFiftyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 55)]
  apply csSup_le (fixedPairValueSet_nonempty 55)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (55 : ℝ) - 1 = 54 := by norm_num
  rw [hsub]
  exact pairValue_fiftyFive_le_pairFiftyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-five menus. -/
lemma universalMenuBound_two_fiftyFive_pairFiftyFiveCap :
    UniversalMenuBound 2 55 pairFiftyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyFive_le_pairFiftyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyFive_pairFiftyFiveCap :
    MenuMeanBound (Fin 2) 2 55 pairFiftyFiveCap :=
  universalMenuBound_two_fiftyFive_pairFiftyFiveCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-five sharp constant. -/
theorem sharpMenuConstant_two_fiftyFive_bracket :
    pairFiftyFiveWitnessValue ≤ sharpMenuConstant 2 55 ∧
      sharpMenuConstant 2 55 ≤ pairFiftyFiveCap :=
  ⟨pairFiftyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyFive_le_pairFiftyFiveCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyFiveCompactWitness : ℝ :=
  119966385649956764560884240707311193461853953321134866088888042429708562722586193 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyFiveCompactCap : ℝ :=
  119966385649956764560884240707311193461853953321134866088888042429708562722586214 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyFiveCompactWitness_le_witness :
    pairFiftyFiveCompactWitness ≤ pairFiftyFiveWitnessValue := by
  norm_num [pairFiftyFiveCompactWitness, pairFiftyFiveWitnessValue, pairFiftyFiveU,
    pairFiftyFiveNum, pairFiftyFiveDen, pairFiftyFiveLower]

lemma pairFiftyFiveCap_le_compactCap :
    pairFiftyFiveCap ≤ pairFiftyFiveCompactCap := by
  norm_num [pairFiftyFiveCompactCap, pairFiftyFiveCap, pairFiftyFiveCapU,
    pairFiftyFiveNum, pairFiftyFiveDen, pairFiftyFiveLower, pairFiftyFiveUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyFive_compact_bracket :
    pairFiftyFiveCompactWitness ≤ sharpMenuConstant 2 55 ∧
      sharpMenuConstant 2 55 ≤ pairFiftyFiveCompactCap := by
  constructor
  · exact pairFiftyFiveCompactWitness_le_witness.trans
      pairFiftyFiveWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyFive_le_pairFiftyFiveCap.trans
      pairFiftyFiveCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyFive_compactCap :
    UniversalMenuBound 2 55 pairFiftyFiveCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyFive_le_pairFiftyFiveCap.trans
      pairFiftyFiveCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyFive_compactCap :
    MenuMeanBound (Fin 2) 2 55 pairFiftyFiveCompactCap :=
  universalMenuBound_two_fiftyFive_compactCap (Fin 2)

/-- The compact rational bracket has width `21 * 10⁻⁸⁰`. -/
lemma pairFiftyFive_compact_bracket_width :
    pairFiftyFiveCompactCap - pairFiftyFiveCompactWitness =
      21 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyFiveCompactCap, pairFiftyFiveCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁷⁸`. -/
lemma pairFiftyFive_compact_bracket_width_certificate_1e78 :
    0 < pairFiftyFiveCompactCap - pairFiftyFiveCompactWitness ∧
      pairFiftyFiveCompactCap - pairFiftyFiveCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyFive_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyFiveM7
