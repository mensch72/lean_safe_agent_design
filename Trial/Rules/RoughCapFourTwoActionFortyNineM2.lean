import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-nine bracket

At exponent forty-nine the fixed-pair scalar value is `pairValue 48 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 49*w^48 - 48*w^49) / ((1 + w^48) * (1 + w^49))`.
The derivative numerator is `w^47 * Q w`, where
`Q w = 2304*w^98 - 2401*w^97 - 194*w^49 - 2401*w + 2304`.
With `y = w + 1/w - 2`, the identity `Q w = w^49 * pairFortyNineShift y`
reduces the sign classification to a strictly increasing degree-forty-nine polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `3 * 10^-55`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyNineM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-nine two-action first coefficient. -/
noncomputable def pairFortyNineNum (w : ℝ) : ℝ := 1 + 49 * w ^ 48 - 48 * w ^ 49

/-- Denominator of the fixed exponent-forty-nine two-action first coefficient. -/
noncomputable def pairFortyNineDen (w : ℝ) : ℝ := (1 + w ^ 48) * (1 + w ^ 49)

/-- The first coefficient at `pairU 48 w`, as a rational function. -/
noncomputable def pairFortyNineU (w : ℝ) : ℝ := pairFortyNineNum w / pairFortyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyNineCritical (w : ℝ) : ℝ :=
  2304 * w ^ 98 - 2401 * w ^ 97 - 194 * w ^ 49 - 2401 * w + 2304

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-nine polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-388`. -/
noncomputable def pairFortyNineShift (y : ℝ) : ℝ :=
    2304 * y ^ 49 +
    223391 * y ^ 48 +
    10494624 * y ^ 47 +
    318260880 * y ^ 46 +
    7003412416 * y ^ 45 +
    119179117512 * y ^ 44 +
    1632263548608 * y ^ 43 +
    18488499930208 * y ^ 42 +
    176626228437120 * y ^ 41 +
    1444220484908292 * y ^ 40 +
    10222339866064704 * y ^ 39 +
    63192077715495456 * y ^ 38 +
    343588085511914880 * y ^ 37 +
    1652477597876926800 * y ^ 36 +
    7062056216665672320 * y ^ 35 +
    26915857015168376640 * y ^ 34 +
    91753568695179292160 * y ^ 33 +
    280383894778765948170 * y ^ 32 +
    769366995881301417600 * y ^ 31 +
    1897944970181497455680 * y ^ 30 +
    4212366893067398741760 * y ^ 29 +
    8413987952223911262240 * y ^ 28 +
    15124403035108660244224 * y ^ 27 +
    24454285391892448713600 * y ^ 26 +
    35535761566739054240256 * y ^ 25 +
    46352781580688558019408 * y ^ 24 +
    54184871058757702002432 * y ^ 23 +
    56647819743246688457088 * y ^ 22 +
    52833320986997305807360 * y ^ 21 +
    43828615518574489132992 * y ^ 20 +
    32225910546257440556544 * y ^ 19 +
    20915165468574056266496 * y ^ 18 +
    11924483479820502667776 * y ^ 17 +
    5938951733113726914615 * y ^ 16 +
    2567076304683580435424 * y ^ 15 +
    955682455759423789488 * y ^ 14 +
    303697325159362919232 * y ^ 13 +
    81510355664018200920 * y ^ 12 +
    18244147403510683200 * y ^ 11 +
    3353632400698382880 * y ^ 10 +
    496834429733093760 * y ^ 9 +
    57938771150276940 * y ^ 8 +
    5159667931750080 * y ^ 7 +
    337015347250400 * y ^ 6 +
    15261072328320 * y ^ 5 +
    440223240240 * y ^ 4 +
    7005541760 * y ^ 3 +
    44716224 * y ^ 2 +
    (-388)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyNineLower : ℝ :=
  95173081943853208248889678727321329576857111603166794681 / 100000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyNineUpper : ℝ :=
  95173081943853208248889678727321329576857111603166794682 / 100000000000000000000000000000000000000000000000000000000

lemma pairFortyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyNineDen w := by
  unfold pairFortyNineDen
  positivity

lemma pairFortyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 48 w = pairFortyNineU w := by
  unfold pairU pairFortyNineU pairFortyNineNum pairFortyNineDen
  norm_num [Real.rpow_natCast]
  have h48 : (1 + w ^ 48 : ℝ) ≠ 0 := by positivity
  have h49 : (1 + w ^ 49 : ℝ) ≠ 0 := by positivity
  field_simp [h48, h49]
  ring

lemma hasDerivAt_pairFortyNineNum (w : ℝ) :
    HasDerivAt pairFortyNineNum (2352 * w ^ 47 - 2352 * w ^ 48) w := by
  unfold pairFortyNineNum
  convert (((hasDerivAt_pow 48 w).const_mul 49).sub
    ((hasDerivAt_pow 49 w).const_mul 48) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyNineDen (w : ℝ) :
    HasDerivAt pairFortyNineDen (w ^ 47 * (48 + 49 * w + 97 * w ^ 49)) w := by
  unfold pairFortyNineDen
  convert ((hasDerivAt_pow 48 w).add_const 1).mul
    ((hasDerivAt_pow 49 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyNineU
      (w ^ 47 * pairFortyNineCritical w / (pairFortyNineDen w) ^ 2) w := by
  have hD := (pairFortyNineDen_pos hw).ne'
  unfold pairFortyNineU
  convert (hasDerivAt_pairFortyNineNum w).div (hasDerivAt_pairFortyNineDen w) hD using 1
  unfold pairFortyNineCritical pairFortyNineNum pairFortyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyNineU : ContinuousOn pairFortyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyNineU hw.1).continuousAt.continuousWithinAt

lemma pairFortyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyNineCritical w = w ^ 49 * pairFortyNineShift (pairFortyNineY w) := by
  unfold pairFortyNineCritical pairFortyNineShift pairFortyNineY
  field_simp [hw]
  ring

lemma pairFortyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyNineY w = (1 - w) ^ 2 / w := by
  unfold pairFortyNineY
  field_simp [hw]
  ring

lemma pairFortyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyNineY w := by
  rw [pairFortyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyNineShift : StrictMonoOn pairFortyNineShift (Ici 0) := by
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
  unfold pairFortyNineShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49]

lemma strictAntiOn_pairFortyNineY : StrictAntiOn pairFortyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyNineY a - pairFortyNineY b := by
    rw [show pairFortyNineY a - pairFortyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyNineCritical r = 0) : pairFortyNineShift (pairFortyNineY r) = 0 := by
  have hmul : r ^ 49 * pairFortyNineShift (pairFortyNineY r) = 0 := by
    rw [← pairFortyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 49 hr.ne')

lemma pairFortyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyNineCritical r₀ = 0) : 0 < pairFortyNineCritical w := by
  have hy : pairFortyNineY r₀ < pairFortyNineY w :=
    strictAntiOn_pairFortyNineY hw hr₀ h
  have hs : pairFortyNineShift (pairFortyNineY r₀) <
      pairFortyNineShift (pairFortyNineY w) :=
    strictMonoOn_pairFortyNineShift (pairFortyNineY_nonneg hr₀.1)
      (pairFortyNineY_nonneg hw.1) hy
  rw [pairFortyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 49) hs

lemma pairFortyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyNineCritical r₀ = 0) : pairFortyNineCritical w < 0 := by
  have hy : pairFortyNineY w < pairFortyNineY r₀ :=
    strictAntiOn_pairFortyNineY hr₀ hw h
  have hs : pairFortyNineShift (pairFortyNineY w) <
      pairFortyNineShift (pairFortyNineY r₀) :=
    strictMonoOn_pairFortyNineShift (pairFortyNineY_nonneg hw.1)
      (pairFortyNineY_nonneg hr₀.1) hy
  rw [pairFortyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 49) hs

lemma deriv_pairFortyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyNineCritical r₀ = 0) : 0 < deriv pairFortyNineU w := by
  rw [(hasDerivAt_pairFortyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 47)
      (pairFortyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyNineDen_pos hw.1.le))

lemma deriv_pairFortyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyNineCritical r₀ = 0) : deriv pairFortyNineU w < 0 := by
  rw [(hasDerivAt_pairFortyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 47)
      (pairFortyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFortyNineCritical_root :
    ∃ r ∈ Ioo pairFortyNineLower pairFortyNineUpper, pairFortyNineCritical r = 0 := by
  have hcont : ContinuousOn pairFortyNineCritical (Icc pairFortyNineLower pairFortyNineUpper) := by
    unfold pairFortyNineCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyNineCritical pairFortyNineLower := by
    norm_num [pairFortyNineCritical, pairFortyNineLower]
  have hupneg : pairFortyNineCritical pairFortyNineUpper < 0 := by
    norm_num [pairFortyNineCritical, pairFortyNineUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyNineCritical pairFortyNineLower)
      (-pairFortyNineCritical pairFortyNineUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyNineLower, pairFortyNineUpper] : pairFortyNineLower ≤ pairFortyNineUpper)
    hcont.neg hzero
  have hroot : pairFortyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyNineLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyNineUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFortyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyNineLower pairFortyNineUpper,
      pairFortyNineCritical r₀ = 0 ∧
      IsMaxOn pairFortyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyNineU w < pairFortyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyNineLower] : (0 : ℝ) < pairFortyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyNineCapU : ℝ :=
  pairFortyNineNum pairFortyNineUpper / pairFortyNineDen pairFortyNineLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyNineWitnessValue : ℝ :=
  2 * pairFortyNineU pairFortyNineLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyNineCap : ℝ := 2 * pairFortyNineCapU - 1

lemma monotoneOn_pairFortyNineNum : MonotoneOn pairFortyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyNineNum w).deriv]
    have hw47 : w ^ 48 = w ^ 47 * w := by rw [pow_succ]
    rw [hw47]
    have h := mul_nonneg (pow_nonneg hw.1.le 47) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyNineDen a ≤ pairFortyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyNineDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyNineLower pairFortyNineUpper,
      pairFortyNineCritical r₀ = 0 ∧
      IsMaxOn pairFortyNineU (Icc 0 1) r₀ ∧
      pairFortyNineWitnessValue < 2 * pairFortyNineU r₀ - 1 ∧
      2 * pairFortyNineU r₀ - 1 ≤ pairFortyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyNineLower] : (0 : ℝ) ≤ pairFortyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyNineUpper] : pairFortyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyNineLower
      (by constructor <;> norm_num [pairFortyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyNineWitnessValue]
    linarith
  · have hN : pairFortyNineNum r₀ ≤ pairFortyNineNum pairFortyNineUpper :=
      monotoneOn_pairFortyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyNineUpper]) hr₀.2.le
    have hD : pairFortyNineDen pairFortyNineLower ≤ pairFortyNineDen r₀ :=
      pairFortyNineDen_mono (by norm_num [pairFortyNineLower]) hr₀.1.le
    have hDr : 0 < pairFortyNineDen r₀ := pairFortyNineDen_pos hr₀0
    have hDl : 0 < pairFortyNineDen pairFortyNineLower :=
      pairFortyNineDen_pos (by norm_num [pairFortyNineLower])
    have hU0 : (0 : ℝ) ≤ pairFortyNineUpper := by norm_num [pairFortyNineUpper]
    have hU1 : pairFortyNineUpper ≤ 1 := by norm_num [pairFortyNineUpper]
    have hNu : 0 ≤ pairFortyNineNum pairFortyNineUpper := by
      have hw48 : 0 ≤ pairFortyNineUpper ^ 48 := pow_nonneg hU0 48
      have hlin : 0 ≤ 49 - 48 * pairFortyNineUpper := by nlinarith
      have hprod : 0 ≤ pairFortyNineUpper ^ 48 * (49 - 48 * pairFortyNineUpper) :=
        mul_nonneg hw48 hlin
      have hid : pairFortyNineNum pairFortyNineUpper =
          1 + pairFortyNineUpper ^ 48 * (49 - 48 * pairFortyNineUpper) := by
        unfold pairFortyNineNum
        ring
      linarith

    have hvalue : pairFortyNineU r₀ ≤ pairFortyNineCapU := by
      unfold pairFortyNineU pairFortyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyNineCap]
    linarith

lemma pairFortyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyNineU w ≤ pairFortyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyNine_maximizer_value_bounds
  have h := hmax hw
  change pairFortyNineU w ≤ pairFortyNineU r₀ at h
  dsimp [pairFortyNineCap] at hup
  dsimp [pairFortyNineCapU] at hup ⊢
  linarith

lemma one_le_pairFortyNineCap : (1 : ℝ) ≤ pairFortyNineCap := by
  norm_num [pairFortyNineCap, pairFortyNineCapU, pairFortyNineNum, pairFortyNineDen,
    pairFortyNineLower, pairFortyNineUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyNineU w) : pairValue 48 w = 2 * pairFortyNineU w - 1 := by
  have hlower := pairU_lower (s := 48) (w := w) (by norm_num) hw hw1
  rw [pairFortyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyNineU w ≤ 1) : pairValue 48 w = 1 := by
  have hlower := pairU_lower (s := 48) (w := w) (by norm_num) hw hw1
  rw [pairFortyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-nine two-action scalar value is at most the cap. -/
lemma pairValue_fortyNine_le_pairFortyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 48 w ≤ pairFortyNineCap := by
  have huCap : pairFortyNineU w ≤ pairFortyNineCapU :=
    pairFortyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyNineU w
  · rw [pairValue_fortyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyNineCap]
    linarith
  · rw [pairValue_fortyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyNineCap

lemma one_le_pairFortyNineU_lower : 1 ≤ pairFortyNineU pairFortyNineLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyNineLower := by norm_num [pairFortyNineLower]
  have hLle : pairFortyNineLower ≤ 20 / 21 := by norm_num [pairFortyNineLower]
  have hL49 : pairFortyNineLower ^ 49 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 48 - 49 * pairFortyNineLower - pairFortyNineLower ^ 49 := by
    nlinarith
  have hnon : 0 ≤ pairFortyNineLower ^ 48 *
      (48 - 49 * pairFortyNineLower - pairFortyNineLower ^ 49) :=
    mul_nonneg (pow_nonneg hL0 48) hpos
  have hden : 0 < pairFortyNineDen pairFortyNineLower := pairFortyNineDen_pos hL0
  rw [pairFortyNineU, le_div_iff₀ hden]
  unfold pairFortyNineNum pairFortyNineDen
  have hid : (1 + 49 * pairFortyNineLower ^ 48 - 48 * pairFortyNineLower ^ 49) -
      (1 + pairFortyNineLower ^ 48) * (1 + pairFortyNineLower ^ 49) =
      pairFortyNineLower ^ 48 *
        (48 - 49 * pairFortyNineLower - pairFortyNineLower ^ 49) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fortyNine_lower_eq_witness :
    pairValue 48 pairFortyNineLower = pairFortyNineWitnessValue := by
  rw [pairValue_fortyNine_eq_two_mul_sub_one
    (by norm_num [pairFortyNineLower]) (by norm_num [pairFortyNineLower])
    one_le_pairFortyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyNineWitnessValue_le_sharpMenuConstant :
    pairFortyNineWitnessValue ≤ sharpMenuConstant 2 49 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 49) (w := pairFortyNineLower)
    (by norm_num) (by norm_num [pairFortyNineLower]) (by norm_num [pairFortyNineLower])
  have hsub : (49 : ℝ) - 1 = 48 := by norm_num
  rw [hsub, pairValue_fortyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyNine_le_pairFortyNineCap :
    sharpMenuConstant 2 49 ≤ pairFortyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 49)]
  apply csSup_le (fixedPairValueSet_nonempty 49)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (49 : ℝ) - 1 = 48 := by norm_num
  rw [hsub]
  exact pairValue_fortyNine_le_pairFortyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-nine menus. -/
lemma universalMenuBound_two_fortyNine_pairFortyNineCap :
    UniversalMenuBound 2 49 pairFortyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyNine_le_pairFortyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyNine_pairFortyNineCap :
    MenuMeanBound (Fin 2) 2 49 pairFortyNineCap :=
  universalMenuBound_two_fortyNine_pairFortyNineCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-forty-nine sharp constant. -/
theorem sharpMenuConstant_two_fortyNine_bracket :
    pairFortyNineWitnessValue ≤ sharpMenuConstant 2 49 ∧
      sharpMenuConstant 2 49 ≤ pairFortyNineCap :=
  ⟨pairFortyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyNine_le_pairFortyNineCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyNineCompactWitness : ℝ :=
  11996599723669757990447443181429176539448452191152519978 / 10000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFortyNineCompactCap : ℝ :=
  11996599723669757990447443181429176539448452191152519981 / 10000000000000000000000000000000000000000000000000000000

lemma pairFortyNineCompactWitness_le_witness :
    pairFortyNineCompactWitness ≤ pairFortyNineWitnessValue := by
  norm_num [pairFortyNineCompactWitness, pairFortyNineWitnessValue, pairFortyNineU,
    pairFortyNineNum, pairFortyNineDen, pairFortyNineLower]

lemma pairFortyNineCap_le_compactCap :
    pairFortyNineCap ≤ pairFortyNineCompactCap := by
  norm_num [pairFortyNineCompactCap, pairFortyNineCap, pairFortyNineCapU,
    pairFortyNineNum, pairFortyNineDen, pairFortyNineLower, pairFortyNineUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fortyNine_compact_bracket :
    pairFortyNineCompactWitness ≤ sharpMenuConstant 2 49 ∧
      sharpMenuConstant 2 49 ≤ pairFortyNineCompactCap := by
  constructor
  · exact pairFortyNineCompactWitness_le_witness.trans
      pairFortyNineWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyNine_le_pairFortyNineCap.trans
      pairFortyNineCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyNine_compactCap :
    UniversalMenuBound 2 49 pairFortyNineCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyNine_le_pairFortyNineCap.trans
      pairFortyNineCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyNine_compactCap :
    MenuMeanBound (Fin 2) 2 49 pairFortyNineCompactCap :=
  universalMenuBound_two_fortyNine_compactCap (Fin 2)

/-- The compact rational bracket has width `3 * 10⁻⁵⁵`. -/
lemma pairFortyNine_compact_bracket_width :
    pairFortyNineCompactCap - pairFortyNineCompactWitness =
      3 / 10000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyNineCompactCap, pairFortyNineCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁵⁴`. -/
lemma pairFortyNine_compact_bracket_width_certificate_1e54 :
    0 < pairFortyNineCompactCap - pairFortyNineCompactWitness ∧
      pairFortyNineCompactCap - pairFortyNineCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000 := by
  rw [pairFortyNine_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyNineM2
