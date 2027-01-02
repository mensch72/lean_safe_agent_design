import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-five bracket

At exponent forty-five the fixed-pair scalar value is `pairValue 44 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 45*w^44 - 44*w^45) / ((1 + w^44) * (1 + w^45))`.
The derivative numerator is `w^43 * Q w`, where
`Q w = 1936*w^90 - 2025*w^89 - 178*w^45 - 2025*w + 1936`.
With `y = w + 1/w - 2`, the identity `Q w = w^45 * pairFortyFiveShift y`
reduces the sign classification to a strictly increasing degree-forty-five polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-50`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyFiveM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-five two-action first coefficient. -/
noncomputable def pairFortyFiveNum (w : ℝ) : ℝ := 1 + 45 * w ^ 44 - 44 * w ^ 45

/-- Denominator of the fixed exponent-forty-five two-action first coefficient. -/
noncomputable def pairFortyFiveDen (w : ℝ) : ℝ := (1 + w ^ 44) * (1 + w ^ 45)

/-- The first coefficient at `pairU 44 w`, as a rational function. -/
noncomputable def pairFortyFiveU (w : ℝ) : ℝ := pairFortyFiveNum w / pairFortyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyFiveCritical (w : ℝ) : ℝ :=
  1936 * w ^ 90 - 2025 * w ^ 89 - 178 * w ^ 45 - 2025 * w + 1936

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-five polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-356`. -/
noncomputable def pairFortyFiveShift (y : ℝ) : ℝ :=
    1936 * y ^ 45 +
    172215 * y ^ 44 +
    7401240 * y ^ 43 +
    204708900 * y ^ 42 +
    4095352800 * y ^ 41 +
    63145952298 * y ^ 40 +
    780822361440 * y ^ 39 +
    7955066330640 * y ^ 38 +
    68083901028000 * y ^ 37 +
    496628980222375 * y ^ 36 +
    3121811565804360 * y ^ 35 +
    17056956858410700 * y ^ 34 +
    81554763685603200 * y ^ 33 +
    343053138365016750 * y ^ 32 +
    1274829727085481600 * y ^ 31 +
    4198822066284728256 * y ^ 30 +
    12287058432042461760 * y ^ 29 +
    32001850191438323460 * y ^ 28 +
    74268479781208512800 * y ^ 27 +
    153670032630001998000 * y ^ 26 +
    283501166285054120832 * y ^ 25 +
    466132432311006060600 * y ^ 24 +
    682410621215853129600 * y ^ 23 +
    888261759020635272000 * y ^ 22 +
    1026001982946912048000 * y ^ 21 +
    1049022902439283387077 * y ^ 20 +
    946486829268526364280 * y ^ 19 +
    750794112344893042580 * y ^ 18 +
    521284243865306644800 * y ^ 17 +
    315129806905643348850 * y ^ 16 +
    164840781857083797696 * y ^ 15 +
    74064406594772674080 * y ^ 14 +
    28336382280186306480 * y ^ 13 +
    9136234366131497625 * y ^ 12 +
    2451726480361977000 * y ^ 11 +
    539379825679634940 * y ^ 10 +
    95487693341840800 * y ^ 9 +
    13288373124884550 * y ^ 8 +
    1410530539572000 * y ^ 7 +
    109707930855600 * y ^ 6 +
    5910794642016 * y ^ 5 +
    202733047935 * y ^ 4 +
    3834194760 * y ^ 3 +
    29076300 * y ^ 2 +
    (-356)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyFiveLower : ℝ :=
  9475075153452432068002960839674906419675456872338092 / 10000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyFiveUpper : ℝ :=
  9475075153452432068002960839674906419675456872338093 / 10000000000000000000000000000000000000000000000000000

lemma pairFortyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyFiveDen w := by
  unfold pairFortyFiveDen
  positivity

lemma pairFortyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 44 w = pairFortyFiveU w := by
  unfold pairU pairFortyFiveU pairFortyFiveNum pairFortyFiveDen
  norm_num [Real.rpow_natCast]
  have h44' : (1 + w ^ 44 : ℝ) ≠ 0 := by positivity
  have h45 : (1 + w ^ 45 : ℝ) ≠ 0 := by positivity
  field_simp [h44', h45]
  ring

lemma hasDerivAt_pairFortyFiveNum (w : ℝ) :
    HasDerivAt pairFortyFiveNum (1980 * w ^ 43 - 1980 * w ^ 44) w := by
  unfold pairFortyFiveNum
  convert (((hasDerivAt_pow 44 w).const_mul 45).sub
    ((hasDerivAt_pow 45 w).const_mul 44) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyFiveDen (w : ℝ) :
    HasDerivAt pairFortyFiveDen (w ^ 43 * (44 + 45 * w + 89 * w ^ 45)) w := by
  unfold pairFortyFiveDen
  convert ((hasDerivAt_pow 44 w).add_const 1).mul
    ((hasDerivAt_pow 45 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyFiveU
      (w ^ 43 * pairFortyFiveCritical w / (pairFortyFiveDen w) ^ 2) w := by
  have hD := (pairFortyFiveDen_pos hw).ne'
  unfold pairFortyFiveU
  convert (hasDerivAt_pairFortyFiveNum w).div (hasDerivAt_pairFortyFiveDen w) hD using 1
  unfold pairFortyFiveCritical pairFortyFiveNum pairFortyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyFiveU : ContinuousOn pairFortyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairFortyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyFiveCritical w = w ^ 45 * pairFortyFiveShift (pairFortyFiveY w) := by
  unfold pairFortyFiveCritical pairFortyFiveShift pairFortyFiveY
  field_simp [hw]
  ring

lemma pairFortyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairFortyFiveY
  field_simp [hw]
  ring

lemma pairFortyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyFiveY w := by
  rw [pairFortyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyFiveShift : StrictMonoOn pairFortyFiveShift (Ici 0) := by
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
  unfold pairFortyFiveShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45]

lemma strictAntiOn_pairFortyFiveY : StrictAntiOn pairFortyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyFiveY a - pairFortyFiveY b := by
    rw [show pairFortyFiveY a - pairFortyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyFiveCritical r = 0) : pairFortyFiveShift (pairFortyFiveY r) = 0 := by
  have hmul : r ^ 45 * pairFortyFiveShift (pairFortyFiveY r) = 0 := by
    rw [← pairFortyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 45 hr.ne')

lemma pairFortyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyFiveCritical r₀ = 0) : 0 < pairFortyFiveCritical w := by
  have hy : pairFortyFiveY r₀ < pairFortyFiveY w :=
    strictAntiOn_pairFortyFiveY hw hr₀ h
  have hs : pairFortyFiveShift (pairFortyFiveY r₀) <
      pairFortyFiveShift (pairFortyFiveY w) :=
    strictMonoOn_pairFortyFiveShift (pairFortyFiveY_nonneg hr₀.1)
      (pairFortyFiveY_nonneg hw.1) hy
  rw [pairFortyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 45) hs

lemma pairFortyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyFiveCritical r₀ = 0) : pairFortyFiveCritical w < 0 := by
  have hy : pairFortyFiveY w < pairFortyFiveY r₀ :=
    strictAntiOn_pairFortyFiveY hr₀ hw h
  have hs : pairFortyFiveShift (pairFortyFiveY w) <
      pairFortyFiveShift (pairFortyFiveY r₀) :=
    strictMonoOn_pairFortyFiveShift (pairFortyFiveY_nonneg hw.1)
      (pairFortyFiveY_nonneg hr₀.1) hy
  rw [pairFortyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 45) hs

lemma deriv_pairFortyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyFiveCritical r₀ = 0) : 0 < deriv pairFortyFiveU w := by
  rw [(hasDerivAt_pairFortyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 43)
      (pairFortyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyFiveDen_pos hw.1.le))

lemma deriv_pairFortyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyFiveCritical r₀ = 0) : deriv pairFortyFiveU w < 0 := by
  rw [(hasDerivAt_pairFortyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 43)
      (pairFortyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortyFiveCritical_root :
    ∃ r ∈ Ioo pairFortyFiveLower pairFortyFiveUpper, pairFortyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairFortyFiveCritical (Icc pairFortyFiveLower pairFortyFiveUpper) := by
    unfold pairFortyFiveCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyFiveCritical pairFortyFiveLower := by
    norm_num [pairFortyFiveCritical, pairFortyFiveLower]
  have hupneg : pairFortyFiveCritical pairFortyFiveUpper < 0 := by
    norm_num [pairFortyFiveCritical, pairFortyFiveUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyFiveCritical pairFortyFiveLower)
      (-pairFortyFiveCritical pairFortyFiveUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyFiveLower, pairFortyFiveUpper] : pairFortyFiveLower ≤ pairFortyFiveUpper)
    hcont.neg hzero
  have hroot : pairFortyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyFiveLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyFiveUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyFiveLower pairFortyFiveUpper,
      pairFortyFiveCritical r₀ = 0 ∧
      IsMaxOn pairFortyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyFiveU w < pairFortyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyFiveLower] : (0 : ℝ) < pairFortyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyFiveCapU : ℝ :=
  pairFortyFiveNum pairFortyFiveUpper / pairFortyFiveDen pairFortyFiveLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyFiveWitnessValue : ℝ :=
  2 * pairFortyFiveU pairFortyFiveLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyFiveCap : ℝ := 2 * pairFortyFiveCapU - 1

lemma monotoneOn_pairFortyFiveNum : MonotoneOn pairFortyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyFiveNum w).deriv]
    have hw44 : w ^ 44 = w ^ 43 * w := by rw [pow_succ]
    rw [hw44]
    have h := mul_nonneg (pow_nonneg hw.1.le 43) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyFiveDen a ≤ pairFortyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyFiveDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyFiveLower pairFortyFiveUpper,
      pairFortyFiveCritical r₀ = 0 ∧
      IsMaxOn pairFortyFiveU (Icc 0 1) r₀ ∧
      pairFortyFiveWitnessValue < 2 * pairFortyFiveU r₀ - 1 ∧
      2 * pairFortyFiveU r₀ - 1 ≤ pairFortyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyFiveLower] : (0 : ℝ) ≤ pairFortyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyFiveUpper] : pairFortyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyFiveLower
      (by constructor <;> norm_num [pairFortyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyFiveWitnessValue]
    linarith
  · have hN : pairFortyFiveNum r₀ ≤ pairFortyFiveNum pairFortyFiveUpper :=
      monotoneOn_pairFortyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyFiveUpper]) hr₀.2.le
    have hD : pairFortyFiveDen pairFortyFiveLower ≤ pairFortyFiveDen r₀ :=
      pairFortyFiveDen_mono (by norm_num [pairFortyFiveLower]) hr₀.1.le
    have hDr : 0 < pairFortyFiveDen r₀ := pairFortyFiveDen_pos hr₀0
    have hDl : 0 < pairFortyFiveDen pairFortyFiveLower :=
      pairFortyFiveDen_pos (by norm_num [pairFortyFiveLower])
    have hU0 : (0 : ℝ) ≤ pairFortyFiveUpper := by norm_num [pairFortyFiveUpper]
    have hU1 : pairFortyFiveUpper ≤ 1 := by norm_num [pairFortyFiveUpper]
    have hNu : 0 ≤ pairFortyFiveNum pairFortyFiveUpper := by
      have hw44 : 0 ≤ pairFortyFiveUpper ^ 44 := pow_nonneg hU0 44
      have hlin : 0 ≤ 45 - 44 * pairFortyFiveUpper := by nlinarith
      have hprod : 0 ≤ pairFortyFiveUpper ^ 44 * (45 - 44 * pairFortyFiveUpper) :=
        mul_nonneg hw44 hlin
      have hid : pairFortyFiveNum pairFortyFiveUpper =
          1 + pairFortyFiveUpper ^ 44 * (45 - 44 * pairFortyFiveUpper) := by
        unfold pairFortyFiveNum
        ring
      linarith

    have hvalue : pairFortyFiveU r₀ ≤ pairFortyFiveCapU := by
      unfold pairFortyFiveU pairFortyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyFiveCap]
    linarith

lemma pairFortyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyFiveU w ≤ pairFortyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyFive_maximizer_value_bounds
  have h := hmax hw
  change pairFortyFiveU w ≤ pairFortyFiveU r₀ at h
  dsimp [pairFortyFiveCap] at hup
  dsimp [pairFortyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairFortyFiveCap : (1 : ℝ) ≤ pairFortyFiveCap := by
  norm_num [pairFortyFiveCap, pairFortyFiveCapU, pairFortyFiveNum, pairFortyFiveDen,
    pairFortyFiveLower, pairFortyFiveUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyFiveU w) : pairValue 44 w = 2 * pairFortyFiveU w - 1 := by
  have hlower := pairU_lower (s := 44) (w := w) (by norm_num) hw hw1
  rw [pairFortyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyFiveU w ≤ 1) : pairValue 44 w = 1 := by
  have hlower := pairU_lower (s := 44) (w := w) (by norm_num) hw hw1
  rw [pairFortyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-five two-action scalar value is at most the cap. -/
lemma pairValue_fortyFive_le_pairFortyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 44 w ≤ pairFortyFiveCap := by
  have huCap : pairFortyFiveU w ≤ pairFortyFiveCapU :=
    pairFortyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyFiveU w
  · rw [pairValue_fortyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyFiveCap]
    linarith
  · rw [pairValue_fortyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyFiveCap

lemma one_le_pairFortyFiveU_lower : 1 ≤ pairFortyFiveU pairFortyFiveLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyFiveLower := by norm_num [pairFortyFiveLower]
  have hLle : pairFortyFiveLower ≤ 19 / 20 := by norm_num [pairFortyFiveLower]
  have hL45 : pairFortyFiveLower ^ 45 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 44 - 45 * pairFortyFiveLower - pairFortyFiveLower ^ 45 := by
    nlinarith
  have hnon : 0 ≤ pairFortyFiveLower ^ 44 *
      (44 - 45 * pairFortyFiveLower - pairFortyFiveLower ^ 45) :=
    mul_nonneg (pow_nonneg hL0 44) hpos
  have hden : 0 < pairFortyFiveDen pairFortyFiveLower := pairFortyFiveDen_pos hL0
  rw [pairFortyFiveU, le_div_iff₀ hden]
  unfold pairFortyFiveNum pairFortyFiveDen
  have hid : (1 + 45 * pairFortyFiveLower ^ 44 - 44 * pairFortyFiveLower ^ 45) -
      (1 + pairFortyFiveLower ^ 44) * (1 + pairFortyFiveLower ^ 45) =
      pairFortyFiveLower ^ 44 *
        (44 - 45 * pairFortyFiveLower - pairFortyFiveLower ^ 45) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortyFive_lower_eq_witness :
    pairValue 44 pairFortyFiveLower = pairFortyFiveWitnessValue := by
  rw [pairValue_fortyFive_eq_two_mul_sub_one
    (by norm_num [pairFortyFiveLower]) (by norm_num [pairFortyFiveLower])
    one_le_pairFortyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyFiveWitnessValue_le_sharpMenuConstant :
    pairFortyFiveWitnessValue ≤ sharpMenuConstant 2 45 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 45) (w := pairFortyFiveLower)
    (by norm_num) (by norm_num [pairFortyFiveLower]) (by norm_num [pairFortyFiveLower])
  have hsub : (45 : ℝ) - 1 = 44 := by norm_num
  rw [hsub, pairValue_fortyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyFive_le_pairFortyFiveCap :
    sharpMenuConstant 2 45 ≤ pairFortyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 45)]
  apply csSup_le (fixedPairValueSet_nonempty 45)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (45 : ℝ) - 1 = 44 := by norm_num
  rw [hsub]
  exact pairValue_fortyFive_le_pairFortyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-five menus. -/
lemma universalMenuBound_two_fortyFive_pairFortyFiveCap :
    UniversalMenuBound 2 45 pairFortyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyFive_le_pairFortyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyFive_pairFortyFiveCap :
    MenuMeanBound (Fin 2) 2 45 pairFortyFiveCap :=
  universalMenuBound_two_fortyFive_pairFortyFiveCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-five sharp constant. -/
theorem sharpMenuConstant_two_fortyFive_bracket :
    pairFortyFiveWitnessValue ≤ sharpMenuConstant 2 45 ∧
      sharpMenuConstant 2 45 ≤ pairFortyFiveCap :=
  ⟨pairFortyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyFive_le_pairFortyFiveCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyFiveCompactWitness : ℝ :=
  119965646546879375923417873836361553531627102227443 / 100000000000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortyFiveCompactCap : ℝ :=
  119965646546879375923417873836361553531627102227444 / 100000000000000000000000000000000000000000000000000

lemma pairFortyFiveCompactWitness_le_witness :
    pairFortyFiveCompactWitness ≤ pairFortyFiveWitnessValue := by
  norm_num [pairFortyFiveCompactWitness, pairFortyFiveWitnessValue, pairFortyFiveU,
    pairFortyFiveNum, pairFortyFiveDen, pairFortyFiveLower]

lemma pairFortyFiveCap_le_compactCap :
    pairFortyFiveCap ≤ pairFortyFiveCompactCap := by
  norm_num [pairFortyFiveCompactCap, pairFortyFiveCap, pairFortyFiveCapU,
    pairFortyFiveNum, pairFortyFiveDen, pairFortyFiveLower, pairFortyFiveUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortyFive_compact_bracket :
    pairFortyFiveCompactWitness ≤ sharpMenuConstant 2 45 ∧
      sharpMenuConstant 2 45 ≤ pairFortyFiveCompactCap := by
  constructor
  · exact pairFortyFiveCompactWitness_le_witness.trans
      pairFortyFiveWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyFive_le_pairFortyFiveCap.trans
      pairFortyFiveCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyFive_compactCap :
    UniversalMenuBound 2 45 pairFortyFiveCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyFive_le_pairFortyFiveCap.trans
      pairFortyFiveCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyFive_compactCap :
    MenuMeanBound (Fin 2) 2 45 pairFortyFiveCompactCap :=
  universalMenuBound_two_fortyFive_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁵⁰`. -/
lemma pairFortyFive_compact_bracket_width :
    pairFortyFiveCompactCap - pairFortyFiveCompactWitness =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyFiveCompactCap, pairFortyFiveCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁹`. -/
lemma pairFortyFive_compact_bracket_width_certificate_1e49 :
    0 < pairFortyFiveCompactCap - pairFortyFiveCompactWitness ∧
      pairFortyFiveCompactCap - pairFortyFiveCompactWitness <
        1 / 10000000000000000000000000000000000000000000000000 := by
  rw [pairFortyFive_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyFiveM6
