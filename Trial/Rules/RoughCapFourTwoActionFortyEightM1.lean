import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-eight bracket

At exponent forty-eight the fixed-pair scalar value is `pairValue 47 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 48*w^47 - 47*w^48) / ((1 + w^47) * (1 + w^48))`.
The derivative numerator is `w^46 * Q w`, where
`Q w = 2209*w^96 - 2304*w^95 - 190*w^48 - 2304*w + 2209`.
With `y = w + 1/w - 2`, the identity `Q w = w^48 * pairFortyEightShift y`
reduces the sign classification to a strictly increasing degree-forty-eight polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `10^-54`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyEightM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-eight two-action first coefficient. -/
noncomputable def pairFortyEightNum (w : ℝ) : ℝ := 1 + 48 * w ^ 47 - 47 * w ^ 48

/-- Denominator of the fixed exponent-forty-eight two-action first coefficient. -/
noncomputable def pairFortyEightDen (w : ℝ) : ℝ := (1 + w ^ 47) * (1 + w ^ 48)

/-- The first coefficient at `pairU 47 w`, as a rational function. -/
noncomputable def pairFortyEightU (w : ℝ) : ℝ := pairFortyEightNum w / pairFortyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyEightCritical (w : ℝ) : ℝ :=
  2209 * w ^ 96 - 2304 * w ^ 95 - 190 * w ^ 48 - 2304 * w + 2209

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-eight polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-380`. -/
noncomputable def pairFortyEightShift (y : ℝ) : ℝ :=
    2209 * y ^ 48 +
    209760 * y ^ 47 +
    9644400 * y ^ 46 +
    286045760 * y ^ 45 +
    6151519800 * y ^ 44 +
    102223953216 * y ^ 43 +
    1366039817120 * y ^ 42 +
    15083987337600 * y ^ 41 +
    140349350285820 * y ^ 40 +
    1116620286379200 * y ^ 39 +
    7682278429713888 * y ^ 38 +
    46109849472835200 * y ^ 37 +
    243138923466894000 * y ^ 36 +
    1132658536851619200 * y ^ 35 +
    4682395585350648000 * y ^ 34 +
    17238783262107112960 * y ^ 33 +
    56679830548546898550 * y ^ 32 +
    166788116166793968000 * y ^ 31 +
    439946777415623588800 * y ^ 30 +
    1041348853219901856000 * y ^ 29 +
    2213163841336068558816 * y ^ 28 +
    4223989713861298684160 * y ^ 27 +
    7237917042503494608000 * y ^ 26 +
    11127510722735807362560 * y ^ 25 +
    15332434204473854286000 * y ^ 24 +
    18906319861775064246528 * y ^ 23 +
    20823394253353654677120 * y ^ 22 +
    20436695677635187596800 * y ^ 21 +
    17821103656206505005120 * y ^ 20 +
    13760561806805220825600 * y ^ 19 +
    9370511347756649235712 * y ^ 18 +
    5600969780917162256640 * y ^ 17 +
    2922380996181666690825 * y ^ 16 +
    1322451198272107755040 * y ^ 15 +
    515116512345279608400 * y ^ 14 +
    171177179487046762176 * y ^ 13 +
    48019335896593861800 * y ^ 12 +
    11228786501279256000 * y ^ 11 +
    2155553752184632800 * y ^ 10 +
    333378276691152000 * y ^ 9 +
    40573651629116340 * y ^ 8 +
    3769909559035200 * y ^ 7 +
    256859665972000 * y ^ 6 +
    12130760611200 * y ^ 5 +
    364895874000 * y ^ 4 +
    6054568576 * y ^ 3 +
    40292160 * y ^ 2 +
    (-380)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyEightLower : ℝ :=
  95073999962801544369500306814546727909641365567631173701 / 100000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyEightUpper : ℝ :=
  95073999962801544369500306814546727909641365567631173702 / 100000000000000000000000000000000000000000000000000000000

lemma pairFortyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyEightDen w := by
  unfold pairFortyEightDen
  positivity

lemma pairFortyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 47 w = pairFortyEightU w := by
  unfold pairU pairFortyEightU pairFortyEightNum pairFortyEightDen
  norm_num [Real.rpow_natCast]
  have h47' : (1 + w ^ 47 : ℝ) ≠ 0 := by positivity
  have h48 : (1 + w ^ 48 : ℝ) ≠ 0 := by positivity
  field_simp [h47', h48]
  ring

lemma hasDerivAt_pairFortyEightNum (w : ℝ) :
    HasDerivAt pairFortyEightNum (2256 * w ^ 46 - 2256 * w ^ 47) w := by
  unfold pairFortyEightNum
  convert (((hasDerivAt_pow 47 w).const_mul 48).sub
    ((hasDerivAt_pow 48 w).const_mul 47) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyEightDen (w : ℝ) :
    HasDerivAt pairFortyEightDen (w ^ 46 * (47 + 48 * w + 95 * w ^ 48)) w := by
  unfold pairFortyEightDen
  convert ((hasDerivAt_pow 47 w).add_const 1).mul
    ((hasDerivAt_pow 48 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyEightU
      (w ^ 46 * pairFortyEightCritical w / (pairFortyEightDen w) ^ 2) w := by
  have hD := (pairFortyEightDen_pos hw).ne'
  unfold pairFortyEightU
  convert (hasDerivAt_pairFortyEightNum w).div (hasDerivAt_pairFortyEightDen w) hD using 1
  unfold pairFortyEightCritical pairFortyEightNum pairFortyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyEightU : ContinuousOn pairFortyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyEightU hw.1).continuousAt.continuousWithinAt

lemma pairFortyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyEightCritical w = w ^ 48 * pairFortyEightShift (pairFortyEightY w) := by
  unfold pairFortyEightCritical pairFortyEightShift pairFortyEightY
  field_simp [hw]
  ring

lemma pairFortyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyEightY w = (1 - w) ^ 2 / w := by
  unfold pairFortyEightY
  field_simp [hw]
  ring

lemma pairFortyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyEightY w := by
  rw [pairFortyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyEightShift : StrictMonoOn pairFortyEightShift (Ici 0) := by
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
  unfold pairFortyEightShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48]

lemma strictAntiOn_pairFortyEightY : StrictAntiOn pairFortyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyEightY a - pairFortyEightY b := by
    rw [show pairFortyEightY a - pairFortyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyEightCritical r = 0) : pairFortyEightShift (pairFortyEightY r) = 0 := by
  have hmul : r ^ 48 * pairFortyEightShift (pairFortyEightY r) = 0 := by
    rw [← pairFortyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 48 hr.ne')

lemma pairFortyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyEightCritical r₀ = 0) : 0 < pairFortyEightCritical w := by
  have hy : pairFortyEightY r₀ < pairFortyEightY w :=
    strictAntiOn_pairFortyEightY hw hr₀ h
  have hs : pairFortyEightShift (pairFortyEightY r₀) <
      pairFortyEightShift (pairFortyEightY w) :=
    strictMonoOn_pairFortyEightShift (pairFortyEightY_nonneg hr₀.1)
      (pairFortyEightY_nonneg hw.1) hy
  rw [pairFortyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 48) hs

lemma pairFortyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyEightCritical r₀ = 0) : pairFortyEightCritical w < 0 := by
  have hy : pairFortyEightY w < pairFortyEightY r₀ :=
    strictAntiOn_pairFortyEightY hr₀ hw h
  have hs : pairFortyEightShift (pairFortyEightY w) <
      pairFortyEightShift (pairFortyEightY r₀) :=
    strictMonoOn_pairFortyEightShift (pairFortyEightY_nonneg hw.1)
      (pairFortyEightY_nonneg hr₀.1) hy
  rw [pairFortyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 48) hs

lemma deriv_pairFortyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyEightCritical r₀ = 0) : 0 < deriv pairFortyEightU w := by
  rw [(hasDerivAt_pairFortyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 46)
      (pairFortyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyEightDen_pos hw.1.le))

lemma deriv_pairFortyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyEightCritical r₀ = 0) : deriv pairFortyEightU w < 0 := by
  rw [(hasDerivAt_pairFortyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 46)
      (pairFortyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFortyEightCritical_root :
    ∃ r ∈ Ioo pairFortyEightLower pairFortyEightUpper, pairFortyEightCritical r = 0 := by
  have hcont : ContinuousOn pairFortyEightCritical (Icc pairFortyEightLower pairFortyEightUpper) := by
    unfold pairFortyEightCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyEightCritical pairFortyEightLower := by
    norm_num [pairFortyEightCritical, pairFortyEightLower]
  have hupneg : pairFortyEightCritical pairFortyEightUpper < 0 := by
    norm_num [pairFortyEightCritical, pairFortyEightUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyEightCritical pairFortyEightLower)
      (-pairFortyEightCritical pairFortyEightUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyEightLower, pairFortyEightUpper] : pairFortyEightLower ≤ pairFortyEightUpper)
    hcont.neg hzero
  have hroot : pairFortyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyEightLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyEightUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFortyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyEightLower pairFortyEightUpper,
      pairFortyEightCritical r₀ = 0 ∧
      IsMaxOn pairFortyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyEightU w < pairFortyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyEightLower] : (0 : ℝ) < pairFortyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyEightCapU : ℝ :=
  pairFortyEightNum pairFortyEightUpper / pairFortyEightDen pairFortyEightLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyEightWitnessValue : ℝ :=
  2 * pairFortyEightU pairFortyEightLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyEightCap : ℝ := 2 * pairFortyEightCapU - 1

lemma monotoneOn_pairFortyEightNum : MonotoneOn pairFortyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyEightNum w).deriv]
    have hw46 : w ^ 47 = w ^ 46 * w := by rw [pow_succ]
    rw [hw46]
    have h := mul_nonneg (pow_nonneg hw.1.le 46) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyEightDen a ≤ pairFortyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyEightDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyEightLower pairFortyEightUpper,
      pairFortyEightCritical r₀ = 0 ∧
      IsMaxOn pairFortyEightU (Icc 0 1) r₀ ∧
      pairFortyEightWitnessValue < 2 * pairFortyEightU r₀ - 1 ∧
      2 * pairFortyEightU r₀ - 1 ≤ pairFortyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyEightLower] : (0 : ℝ) ≤ pairFortyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyEightUpper] : pairFortyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyEightLower
      (by constructor <;> norm_num [pairFortyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyEightWitnessValue]
    linarith
  · have hN : pairFortyEightNum r₀ ≤ pairFortyEightNum pairFortyEightUpper :=
      monotoneOn_pairFortyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyEightUpper]) hr₀.2.le
    have hD : pairFortyEightDen pairFortyEightLower ≤ pairFortyEightDen r₀ :=
      pairFortyEightDen_mono (by norm_num [pairFortyEightLower]) hr₀.1.le
    have hDr : 0 < pairFortyEightDen r₀ := pairFortyEightDen_pos hr₀0
    have hDl : 0 < pairFortyEightDen pairFortyEightLower :=
      pairFortyEightDen_pos (by norm_num [pairFortyEightLower])
    have hU0 : (0 : ℝ) ≤ pairFortyEightUpper := by norm_num [pairFortyEightUpper]
    have hU1 : pairFortyEightUpper ≤ 1 := by norm_num [pairFortyEightUpper]
    have hNu : 0 ≤ pairFortyEightNum pairFortyEightUpper := by
      have hw47 : 0 ≤ pairFortyEightUpper ^ 47 := pow_nonneg hU0 47
      have hlin : 0 ≤ 48 - 47 * pairFortyEightUpper := by nlinarith
      have hprod : 0 ≤ pairFortyEightUpper ^ 47 * (48 - 47 * pairFortyEightUpper) :=
        mul_nonneg hw47 hlin
      have hid : pairFortyEightNum pairFortyEightUpper =
          1 + pairFortyEightUpper ^ 47 * (48 - 47 * pairFortyEightUpper) := by
        unfold pairFortyEightNum
        ring
      linarith

    have hvalue : pairFortyEightU r₀ ≤ pairFortyEightCapU := by
      unfold pairFortyEightU pairFortyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyEightCap]
    linarith

lemma pairFortyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyEightU w ≤ pairFortyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyEight_maximizer_value_bounds
  have h := hmax hw
  change pairFortyEightU w ≤ pairFortyEightU r₀ at h
  dsimp [pairFortyEightCap] at hup
  dsimp [pairFortyEightCapU] at hup ⊢
  linarith

lemma one_le_pairFortyEightCap : (1 : ℝ) ≤ pairFortyEightCap := by
  norm_num [pairFortyEightCap, pairFortyEightCapU, pairFortyEightNum, pairFortyEightDen,
    pairFortyEightLower, pairFortyEightUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyEightU w) : pairValue 47 w = 2 * pairFortyEightU w - 1 := by
  have hlower := pairU_lower (s := 47) (w := w) (by norm_num) hw hw1
  rw [pairFortyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyEightU w ≤ 1) : pairValue 47 w = 1 := by
  have hlower := pairU_lower (s := 47) (w := w) (by norm_num) hw hw1
  rw [pairFortyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-eight two-action scalar value is at most the cap. -/
lemma pairValue_fortyEight_le_pairFortyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 47 w ≤ pairFortyEightCap := by
  have huCap : pairFortyEightU w ≤ pairFortyEightCapU :=
    pairFortyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyEightU w
  · rw [pairValue_fortyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyEightCap]
    linarith
  · rw [pairValue_fortyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyEightCap

lemma one_le_pairFortyEightU_lower : 1 ≤ pairFortyEightU pairFortyEightLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyEightLower := by norm_num [pairFortyEightLower]
  have hLle : pairFortyEightLower ≤ 20 / 21 := by norm_num [pairFortyEightLower]
  have hL48 : pairFortyEightLower ^ 48 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 47 - 48 * pairFortyEightLower - pairFortyEightLower ^ 48 := by
    nlinarith
  have hnon : 0 ≤ pairFortyEightLower ^ 47 *
      (47 - 48 * pairFortyEightLower - pairFortyEightLower ^ 48) :=
    mul_nonneg (pow_nonneg hL0 47) hpos
  have hden : 0 < pairFortyEightDen pairFortyEightLower := pairFortyEightDen_pos hL0
  rw [pairFortyEightU, le_div_iff₀ hden]
  unfold pairFortyEightNum pairFortyEightDen
  have hid : (1 + 48 * pairFortyEightLower ^ 47 - 47 * pairFortyEightLower ^ 48) -
      (1 + pairFortyEightLower ^ 47) * (1 + pairFortyEightLower ^ 48) =
      pairFortyEightLower ^ 47 *
        (47 - 48 * pairFortyEightLower - pairFortyEightLower ^ 48) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fortyEight_lower_eq_witness :
    pairValue 47 pairFortyEightLower = pairFortyEightWitnessValue := by
  rw [pairValue_fortyEight_eq_two_mul_sub_one
    (by norm_num [pairFortyEightLower]) (by norm_num [pairFortyEightLower])
    one_le_pairFortyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyEightWitnessValue_le_sharpMenuConstant :
    pairFortyEightWitnessValue ≤ sharpMenuConstant 2 48 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 48) (w := pairFortyEightLower)
    (by norm_num) (by norm_num [pairFortyEightLower]) (by norm_num [pairFortyEightLower])
  have hsub : (48 : ℝ) - 1 = 47 := by norm_num
  rw [hsub, pairValue_fortyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyEight_le_pairFortyEightCap :
    sharpMenuConstant 2 48 ≤ pairFortyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 48)]
  apply csSup_le (fixedPairValueSet_nonempty 48)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (48 : ℝ) - 1 = 47 := by norm_num
  rw [hsub]
  exact pairValue_fortyEight_le_pairFortyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-eight menus. -/
lemma universalMenuBound_two_fortyEight_pairFortyEightCap :
    UniversalMenuBound 2 48 pairFortyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyEight_le_pairFortyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyEight_pairFortyEightCap :
    MenuMeanBound (Fin 2) 2 48 pairFortyEightCap :=
  universalMenuBound_two_fortyEight_pairFortyEightCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-forty-eight sharp constant. -/
theorem sharpMenuConstant_two_fortyEight_bracket :
    pairFortyEightWitnessValue ≤ sharpMenuConstant 2 48 ∧
      sharpMenuConstant 2 48 ≤ pairFortyEightCap :=
  ⟨pairFortyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyEight_le_pairFortyEightCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyEightCompactWitness : ℝ :=
  1199659178068658358370247106322987569279491577883189773 / 1000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFortyEightCompactCap : ℝ :=
  1199659178068658358370247106322987569279491577883189774 / 1000000000000000000000000000000000000000000000000000000

lemma pairFortyEightCompactWitness_le_witness :
    pairFortyEightCompactWitness ≤ pairFortyEightWitnessValue := by
  norm_num [pairFortyEightCompactWitness, pairFortyEightWitnessValue, pairFortyEightU,
    pairFortyEightNum, pairFortyEightDen, pairFortyEightLower]

lemma pairFortyEightCap_le_compactCap :
    pairFortyEightCap ≤ pairFortyEightCompactCap := by
  norm_num [pairFortyEightCompactCap, pairFortyEightCap, pairFortyEightCapU,
    pairFortyEightNum, pairFortyEightDen, pairFortyEightLower, pairFortyEightUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fortyEight_compact_bracket :
    pairFortyEightCompactWitness ≤ sharpMenuConstant 2 48 ∧
      sharpMenuConstant 2 48 ≤ pairFortyEightCompactCap := by
  constructor
  · exact pairFortyEightCompactWitness_le_witness.trans
      pairFortyEightWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyEight_le_pairFortyEightCap.trans
      pairFortyEightCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyEight_compactCap :
    UniversalMenuBound 2 48 pairFortyEightCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyEight_le_pairFortyEightCap.trans
      pairFortyEightCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyEight_compactCap :
    MenuMeanBound (Fin 2) 2 48 pairFortyEightCompactCap :=
  universalMenuBound_two_fortyEight_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻⁵⁴`. -/
lemma pairFortyEight_compact_bracket_width :
    pairFortyEightCompactCap - pairFortyEightCompactWitness =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyEightCompactCap, pairFortyEightCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁵³`. -/
lemma pairFortyEight_compact_bracket_width_certificate_1e53 :
    0 < pairFortyEightCompactCap - pairFortyEightCompactWitness ∧
      pairFortyEightCompactCap - pairFortyEightCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000 := by
  rw [pairFortyEight_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyEightM1
