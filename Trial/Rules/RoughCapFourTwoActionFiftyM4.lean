import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty bracket

At exponent fifty the fixed-pair scalar value is `pairValue 49 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 50*w^49 - 49*w^50) / ((1 + w^49) * (1 + w^50))`.
The derivative numerator is `w^48 * Q w`, where
`Q w = 2401*w^100 - 2500*w^99 - 198*w^50 - 2500*w + 2401`.
With `y = w + 1/w - 2`, the identity `Q w = w^50 * pairFiftyShift y`
reduces the sign classification to a strictly increasing degree-fifty polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `3 * 10^-55`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiftyM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty two-action first coefficient. -/
noncomputable def pairFiftyNum (w : ℝ) : ℝ := 1 + 50 * w ^ 49 - 49 * w ^ 50

/-- Denominator of the fixed exponent-fifty two-action first coefficient. -/
noncomputable def pairFiftyDen (w : ℝ) : ℝ := (1 + w ^ 49) * (1 + w ^ 50)

/-- The first coefficient at `pairU 49 w`, as a rational function. -/
noncomputable def pairFiftyU (w : ℝ) : ℝ := pairFiftyNum w / pairFiftyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyCritical (w : ℝ) : ℝ :=
  2401 * w ^ 100 - 2500 * w ^ 99 - 198 * w ^ 50 - 2500 * w + 2401

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-396`. -/
noncomputable def pairFiftyShift (y : ℝ) : ℝ :=
    2401 * y ^ 50 +
    237600 * y ^ 49 +
    11399850 * y ^ 48 +
    353314500 * y ^ 47 +
    7951395375 * y ^ 46 +
    138488870520 * y ^ 45 +
    1942803913050 * y ^ 44 +
    22559312575800 * y ^ 43 +
    221129368527375 * y ^ 42 +
    1856927380154000 * y ^ 41 +
    13511650412930670 * y ^ 40 +
    85954597456278600 * y ^ 39 +
    481473143676374850 * y ^ 38 +
    2388393586094670000 * y ^ 37 +
    10540933130787097500 * y ^ 36 +
    41544183800359270800 * y ^ 35 +
    146654133946209784125 * y ^ 34 +
    464784128870175576000 * y ^ 33 +
    1324837990793138071250 * y ^ 32 +
    3400942346484252570000 * y ^ 31 +
    7869378790668773277900 * y ^ 30 +
    16420631251970207724000 * y ^ 29 +
    30901888742059467909000 * y ^ 28 +
    52432902162558737820000 * y ^ 27 +
    80161840806219608782500 * y ^ 26 +
    110316558781281419671104 * y ^ 25 +
    136466852988347558800200 * y ^ 24 +
    151483334396083065807200 * y ^ 23 +
    150562020902636978019000 * y ^ 22 +
    133644543067224565992000 * y ^ 21 +
    105617926571822544689040 * y ^ 20 +
    74047522673943300081600 * y ^ 19 +
    45861419127088328113350 * y ^ 18 +
    24970728936479789736000 * y ^ 17 +
    11885106561112976845500 * y ^ 16 +
    4912510711926697096140 * y ^ 15 +
    1749826661372226762325 * y ^ 14 +
    532305930922434484200 * y ^ 13 +
    136827272292759798750 * y ^ 12 +
    29342911540638465000 * y ^ 11 +
    5169823143473505825 * y ^ 10 +
    734336153451054000 * y ^ 9 +
    82129701372815250 * y ^ 8 +
    7016301019035000 * y ^ 7 +
    439726854498750 * y ^ 6 +
    19109117627600 * y ^ 5 +
    529067038500 * y ^ 4 +
    8081766000 * y ^ 3 +
    49520625 * y ^ 2 +
    (-396)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyLower : ℝ :=
  95268257278595712343626029219481337293608028838250288817 / 100000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyUpper : ℝ :=
  95268257278595712343626029219481337293608028838250288818 / 100000000000000000000000000000000000000000000000000000000

lemma pairFiftyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyDen w := by
  unfold pairFiftyDen
  positivity

lemma pairFiftyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 49 w = pairFiftyU w := by
  unfold pairU pairFiftyU pairFiftyNum pairFiftyDen
  norm_num [Real.rpow_natCast]
  have h49 : (1 + w ^ 49 : ℝ) ≠ 0 := by positivity
  have h50 : (1 + w ^ 50 : ℝ) ≠ 0 := by positivity
  field_simp [h49, h50]
  ring

lemma hasDerivAt_pairFiftyNum (w : ℝ) :
    HasDerivAt pairFiftyNum (2450 * w ^ 48 - 2450 * w ^ 49) w := by
  unfold pairFiftyNum
  convert (((hasDerivAt_pow 49 w).const_mul 50).sub
    ((hasDerivAt_pow 50 w).const_mul 49) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyDen (w : ℝ) :
    HasDerivAt pairFiftyDen (w ^ 48 * (49 + 50 * w + 99 * w ^ 50)) w := by
  unfold pairFiftyDen
  convert ((hasDerivAt_pow 49 w).add_const 1).mul
    ((hasDerivAt_pow 50 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyU
      (w ^ 48 * pairFiftyCritical w / (pairFiftyDen w) ^ 2) w := by
  have hD := (pairFiftyDen_pos hw).ne'
  unfold pairFiftyU
  convert (hasDerivAt_pairFiftyNum w).div (hasDerivAt_pairFiftyDen w) hD using 1
  unfold pairFiftyCritical pairFiftyNum pairFiftyDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyU : ContinuousOn pairFiftyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyCritical w = w ^ 50 * pairFiftyShift (pairFiftyY w) := by
  unfold pairFiftyCritical pairFiftyShift pairFiftyY
  field_simp [hw]
  ring

lemma pairFiftyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyY
  field_simp [hw]
  ring

lemma pairFiftyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyY w := by
  rw [pairFiftyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyShift : StrictMonoOn pairFiftyShift (Ici 0) := by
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
  unfold pairFiftyShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50]

lemma strictAntiOn_pairFiftyY : StrictAntiOn pairFiftyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyY a - pairFiftyY b := by
    rw [show pairFiftyY a - pairFiftyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyCritical r = 0) : pairFiftyShift (pairFiftyY r) = 0 := by
  have hmul : r ^ 50 * pairFiftyShift (pairFiftyY r) = 0 := by
    rw [← pairFiftyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 50 hr.ne')

lemma pairFiftyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyCritical r₀ = 0) : 0 < pairFiftyCritical w := by
  have hy : pairFiftyY r₀ < pairFiftyY w :=
    strictAntiOn_pairFiftyY hw hr₀ h
  have hs : pairFiftyShift (pairFiftyY r₀) <
      pairFiftyShift (pairFiftyY w) :=
    strictMonoOn_pairFiftyShift (pairFiftyY_nonneg hr₀.1)
      (pairFiftyY_nonneg hw.1) hy
  rw [pairFiftyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 50) hs

lemma pairFiftyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyCritical r₀ = 0) : pairFiftyCritical w < 0 := by
  have hy : pairFiftyY w < pairFiftyY r₀ :=
    strictAntiOn_pairFiftyY hr₀ hw h
  have hs : pairFiftyShift (pairFiftyY w) <
      pairFiftyShift (pairFiftyY r₀) :=
    strictMonoOn_pairFiftyShift (pairFiftyY_nonneg hw.1)
      (pairFiftyY_nonneg hr₀.1) hy
  rw [pairFiftyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 50) hs

lemma deriv_pairFiftyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyCritical r₀ = 0) : 0 < deriv pairFiftyU w := by
  rw [(hasDerivAt_pairFiftyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 48)
      (pairFiftyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyDen_pos hw.1.le))

lemma deriv_pairFiftyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyCritical r₀ = 0) : deriv pairFiftyU w < 0 := by
  rw [(hasDerivAt_pairFiftyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 48)
      (pairFiftyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyCritical_root :
    ∃ r ∈ Ioo pairFiftyLower pairFiftyUpper, pairFiftyCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyCritical (Icc pairFiftyLower pairFiftyUpper) := by
    unfold pairFiftyCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyCritical pairFiftyLower := by
    norm_num [pairFiftyCritical, pairFiftyLower]
  have hupneg : pairFiftyCritical pairFiftyUpper < 0 := by
    norm_num [pairFiftyCritical, pairFiftyUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyCritical pairFiftyLower)
      (-pairFiftyCritical pairFiftyUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyLower, pairFiftyUpper] : pairFiftyLower ≤ pairFiftyUpper)
    hcont.neg hzero
  have hroot : pairFiftyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFifty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyLower pairFiftyUpper,
      pairFiftyCritical r₀ = 0 ∧
      IsMaxOn pairFiftyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyU w < pairFiftyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyLower] : (0 : ℝ) < pairFiftyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyCapU : ℝ :=
  pairFiftyNum pairFiftyUpper / pairFiftyDen pairFiftyLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyWitnessValue : ℝ :=
  2 * pairFiftyU pairFiftyLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyCap : ℝ := 2 * pairFiftyCapU - 1

lemma monotoneOn_pairFiftyNum : MonotoneOn pairFiftyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyNum w).deriv]
    have hw48 : w ^ 49 = w ^ 48 * w := by rw [pow_succ]
    rw [hw48]
    have h := mul_nonneg (pow_nonneg hw.1.le 48) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyDen a ≤ pairFiftyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFifty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyLower pairFiftyUpper,
      pairFiftyCritical r₀ = 0 ∧
      IsMaxOn pairFiftyU (Icc 0 1) r₀ ∧
      pairFiftyWitnessValue < 2 * pairFiftyU r₀ - 1 ∧
      2 * pairFiftyU r₀ - 1 ≤ pairFiftyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFifty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyLower] : (0 : ℝ) ≤ pairFiftyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyUpper] : pairFiftyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyLower
      (by constructor <;> norm_num [pairFiftyLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyWitnessValue]
    linarith
  · have hN : pairFiftyNum r₀ ≤ pairFiftyNum pairFiftyUpper :=
      monotoneOn_pairFiftyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyUpper]) hr₀.2.le
    have hD : pairFiftyDen pairFiftyLower ≤ pairFiftyDen r₀ :=
      pairFiftyDen_mono (by norm_num [pairFiftyLower]) hr₀.1.le
    have hDr : 0 < pairFiftyDen r₀ := pairFiftyDen_pos hr₀0
    have hDl : 0 < pairFiftyDen pairFiftyLower :=
      pairFiftyDen_pos (by norm_num [pairFiftyLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyUpper := by norm_num [pairFiftyUpper]
    have hU1 : pairFiftyUpper ≤ 1 := by norm_num [pairFiftyUpper]
    have hNu : 0 ≤ pairFiftyNum pairFiftyUpper := by
      have hw49 : 0 ≤ pairFiftyUpper ^ 49 := pow_nonneg hU0 49
      have hlin : 0 ≤ 50 - 49 * pairFiftyUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyUpper ^ 49 * (50 - 49 * pairFiftyUpper) :=
        mul_nonneg hw49 hlin
      have hid : pairFiftyNum pairFiftyUpper =
          1 + pairFiftyUpper ^ 49 * (50 - 49 * pairFiftyUpper) := by
        unfold pairFiftyNum
        ring
      linarith

    have hvalue : pairFiftyU r₀ ≤ pairFiftyCapU := by
      unfold pairFiftyU pairFiftyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyCap]
    linarith

lemma pairFiftyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyU w ≤ pairFiftyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFifty_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyU w ≤ pairFiftyU r₀ at h
  dsimp [pairFiftyCap] at hup
  dsimp [pairFiftyCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyCap : (1 : ℝ) ≤ pairFiftyCap := by
  norm_num [pairFiftyCap, pairFiftyCapU, pairFiftyNum, pairFiftyDen,
    pairFiftyLower, pairFiftyUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fifty_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyU w) : pairValue 49 w = 2 * pairFiftyU w - 1 := by
  have hlower := pairU_lower (s := 49) (w := w) (by norm_num) hw hw1
  rw [pairFiftyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fifty_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyU w ≤ 1) : pairValue 49 w = 1 := by
  have hlower := pairU_lower (s := 49) (w := w) (by norm_num) hw hw1
  rw [pairFiftyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty two-action scalar value is at most the cap. -/
lemma pairValue_fifty_le_pairFiftyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 49 w ≤ pairFiftyCap := by
  have huCap : pairFiftyU w ≤ pairFiftyCapU :=
    pairFiftyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyU w
  · rw [pairValue_fifty_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyCap]
    linarith
  · rw [pairValue_fifty_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyCap

lemma one_le_pairFiftyU_lower : 1 ≤ pairFiftyU pairFiftyLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyLower := by norm_num [pairFiftyLower]
  have hLle : pairFiftyLower ≤ 24 / 25 := by norm_num [pairFiftyLower]
  have hL50 : pairFiftyLower ^ 50 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 49 - 50 * pairFiftyLower - pairFiftyLower ^ 50 := by
    nlinarith
  have hnon : 0 ≤ pairFiftyLower ^ 49 *
      (49 - 50 * pairFiftyLower - pairFiftyLower ^ 50) :=
    mul_nonneg (pow_nonneg hL0 49) hpos
  have hden : 0 < pairFiftyDen pairFiftyLower := pairFiftyDen_pos hL0
  rw [pairFiftyU, le_div_iff₀ hden]
  unfold pairFiftyNum pairFiftyDen
  have hid : (1 + 50 * pairFiftyLower ^ 49 - 49 * pairFiftyLower ^ 50) -
      (1 + pairFiftyLower ^ 49) * (1 + pairFiftyLower ^ 50) =
      pairFiftyLower ^ 49 *
        (49 - 50 * pairFiftyLower - pairFiftyLower ^ 50) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fifty_lower_eq_witness :
    pairValue 49 pairFiftyLower = pairFiftyWitnessValue := by
  rw [pairValue_fifty_eq_two_mul_sub_one
    (by norm_num [pairFiftyLower]) (by norm_num [pairFiftyLower])
    one_le_pairFiftyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyWitnessValue_le_sharpMenuConstant :
    pairFiftyWitnessValue ≤ sharpMenuConstant 2 50 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 50) (w := pairFiftyLower)
    (by norm_num) (by norm_num [pairFiftyLower]) (by norm_num [pairFiftyLower])
  have hsub : (50 : ℝ) - 1 = 49 := by norm_num
  rw [hsub, pairValue_fifty_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fifty_le_pairFiftyCap :
    sharpMenuConstant 2 50 ≤ pairFiftyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 50)]
  apply csSup_le (fixedPairValueSet_nonempty 50)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (50 : ℝ) - 1 = 49 := by norm_num
  rw [hsub]
  exact pairValue_fifty_le_pairFiftyCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty menus. -/
lemma universalMenuBound_two_fifty_pairFiftyCap :
    UniversalMenuBound 2 50 pairFiftyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fifty_le_pairFiftyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fifty_pairFiftyCap :
    MenuMeanBound (Fin 2) 2 50 pairFiftyCap :=
  universalMenuBound_two_fifty_pairFiftyCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty sharp constant. -/
theorem sharpMenuConstant_two_fifty_bracket :
    pairFiftyWitnessValue ≤ sharpMenuConstant 2 50 ∧
      sharpMenuConstant 2 50 ≤ pairFiftyCap :=
  ⟨pairFiftyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fifty_le_pairFiftyCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyCompactWitness : ℝ :=
  11996607190133491881960614033940319931166751132907628226 / 10000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyCompactCap : ℝ :=
  11996607190133491881960614033940319931166751132907628229 / 10000000000000000000000000000000000000000000000000000000

lemma pairFiftyCompactWitness_le_witness :
    pairFiftyCompactWitness ≤ pairFiftyWitnessValue := by
  norm_num [pairFiftyCompactWitness, pairFiftyWitnessValue, pairFiftyU,
    pairFiftyNum, pairFiftyDen, pairFiftyLower]

lemma pairFiftyCap_le_compactCap :
    pairFiftyCap ≤ pairFiftyCompactCap := by
  norm_num [pairFiftyCompactCap, pairFiftyCap, pairFiftyCapU,
    pairFiftyNum, pairFiftyDen, pairFiftyLower, pairFiftyUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fifty_compact_bracket :
    pairFiftyCompactWitness ≤ sharpMenuConstant 2 50 ∧
      sharpMenuConstant 2 50 ≤ pairFiftyCompactCap := by
  constructor
  · exact pairFiftyCompactWitness_le_witness.trans
      pairFiftyWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fifty_le_pairFiftyCap.trans
      pairFiftyCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fifty_compactCap :
    UniversalMenuBound 2 50 pairFiftyCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fifty_le_pairFiftyCap.trans
      pairFiftyCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fifty_compactCap :
    MenuMeanBound (Fin 2) 2 50 pairFiftyCompactCap :=
  universalMenuBound_two_fifty_compactCap (Fin 2)

/-- The compact rational bracket has width `3 * 10⁻⁵⁵`. -/
lemma pairFifty_compact_bracket_width :
    pairFiftyCompactCap - pairFiftyCompactWitness =
      3 / 10000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyCompactCap, pairFiftyCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁵⁴`. -/
lemma pairFifty_compact_bracket_width_certificate_1e54 :
    0 < pairFiftyCompactCap - pairFiftyCompactWitness ∧
      pairFiftyCompactCap - pairFiftyCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000 := by
  rw [pairFifty_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyM4
