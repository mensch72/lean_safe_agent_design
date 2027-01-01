import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 2000

/-!
# A tight fixed-exponent two-action exponent-twenty-nine bracket

At exponent twenty-nine the fixed-pair scalar value is `pairValue 28 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 29*w^28 - 28*w^29) / ((1 + w^28) * (1 + w^29))`.
The derivative numerator is `w^27 * Q w`, where
`Q w = 784*w^58 - 841*w^57 - 114*w^29 - 841*w + 784`.
With `y = w + 1/w - 2`, the identity `Q w = w^29 * pairTwentyNineShift y`
reduces the sign classification to a strictly increasing degree-twenty-nine
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-40`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyNineM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-nine two-action first coefficient. -/
noncomputable def pairTwentyNineNum (w : ℝ) : ℝ := 1 + 29 * w ^ 28 - 28 * w ^ 29

/-- Denominator of the fixed exponent-twenty-nine two-action first coefficient. -/
noncomputable def pairTwentyNineDen (w : ℝ) : ℝ := (1 + w ^ 28) * (1 + w ^ 29)

/-- The first coefficient at `pairU 28 w`, as a rational function. -/
noncomputable def pairTwentyNineU (w : ℝ) : ℝ := pairTwentyNineNum w / pairTwentyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyNineCritical (w : ℝ) : ℝ :=
  784 * w ^ 58 - 841 * w ^ 57 - 114 * w ^ 29 - 841 * w + 784

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-nine polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyNineShift (y : ℝ) : ℝ :=
  784 * y ^ 29 +
    44631 * y ^ 28 +
    1203384 * y ^ 27 +
    20442100 * y ^ 26 +
    245490336 * y ^ 25 +
    2216887890 * y ^ 24 +
    15633500960 * y ^ 23 +
    88258219056 * y ^ 22 +
    405696186720 * y ^ 21 +
    1536292573739 * y ^ 20 +
    4830805763784 * y ^ 19 +
    12677417585196 * y ^ 18 +
    27840603324352 * y ^ 17 +
    51197263324830 * y ^ 16 +
    78740597237568 * y ^ 15 +
    100970085573344 * y ^ 14 +
    107410954071456 * y ^ 13 +
    94116215883690 * y ^ 12 +
    67278103040400 * y ^ 11 +
    38745478177560 * y ^ 10 +
    17685623672640 * y ^ 9 +
    6263658384060 * y ^ 8 +
    1673407805760 * y ^ 7 +
    324552664800 * y ^ 6 +
    43273688640 * y ^ 5 +
    3651217479 * y ^ 4 +
    169121736 * y ^ 3 +
    3131884 * y ^ 2 - 228

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyNineLower : ℝ :=
  919250501181268569919572765131486768677367 / 1000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyNineUpper : ℝ :=
  919250501181268569919572765131486768677368 / 1000000000000000000000000000000000000000000


lemma pairTwentyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyNineDen w := by
  unfold pairTwentyNineDen
  positivity

lemma pairTwentyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 28 w = pairTwentyNineU w := by
  unfold pairU pairTwentyNineU pairTwentyNineNum pairTwentyNineDen
  norm_num [Real.rpow_natCast]
  have h₂₈ : (1 + w ^ 28 : ℝ) ≠ 0 := by positivity
  have h₂₉ : (1 + w ^ 29 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₈, h₂₉]
  ring

lemma hasDerivAt_pairTwentyNineNum (w : ℝ) :
    HasDerivAt pairTwentyNineNum (812 * w ^ 27 - 812 * w ^ 28) w := by
  unfold pairTwentyNineNum
  convert (((hasDerivAt_pow 28 w).const_mul 29).sub
    ((hasDerivAt_pow 29 w).const_mul 28) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyNineDen (w : ℝ) :
    HasDerivAt pairTwentyNineDen (w ^ 27 * (28 + 29 * w + 57 * w ^ 29)) w := by
  unfold pairTwentyNineDen
  convert ((hasDerivAt_pow 28 w).add_const 1).mul
    ((hasDerivAt_pow 29 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyNineU (w ^ 27 * pairTwentyNineCritical w / (pairTwentyNineDen w) ^ 2) w := by
  have hD := (pairTwentyNineDen_pos hw).ne'
  unfold pairTwentyNineU
  convert (hasDerivAt_pairTwentyNineNum w).div (hasDerivAt_pairTwentyNineDen w) hD using 1
  unfold pairTwentyNineCritical pairTwentyNineNum pairTwentyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyNineU : ContinuousOn pairTwentyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyNineU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyNineCritical w = w ^ 29 * pairTwentyNineShift (pairTwentyNineY w) := by
  unfold pairTwentyNineCritical pairTwentyNineShift pairTwentyNineY
  field_simp [hw]
  ring

lemma pairTwentyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyNineY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyNineY
  field_simp [hw]
  ring

lemma pairTwentyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyNineY w := by
  rw [pairTwentyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyNineShift : StrictMonoOn pairTwentyNineShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₆ : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₇ : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₈ : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₉ : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₀ : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₁ : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₂ : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₃ : a ^ 13 < b ^ 13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₄ : a ^ 14 < b ^ 14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₅ : a ^ 15 < b ^ 15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₆ : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₇ : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₈ : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₉ : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₀ : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₁ : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₂ : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₃ : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₄ : a ^ 24 < b ^ 24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₅ : a ^ 25 < b ^ 25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₆ : a ^ 26 < b ^ 26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₇ : a ^ 27 < b ^ 27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₈ : a ^ 28 < b ^ 28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₉ : a ^ 29 < b ^ 29 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentyNineShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈, h₂₉]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyNineY : StrictAntiOn pairTwentyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyNineY a - pairTwentyNineY b := by
    rw [show pairTwentyNineY a - pairTwentyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyNineCritical r = 0) : pairTwentyNineShift (pairTwentyNineY r) = 0 := by
  have hmul : r ^ 29 * pairTwentyNineShift (pairTwentyNineY r) = 0 := by
    rw [← pairTwentyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 29 hr.ne')

lemma pairTwentyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyNineCritical r₀ = 0) : 0 < pairTwentyNineCritical w := by
  have hy : pairTwentyNineY r₀ < pairTwentyNineY w :=
    strictAntiOn_pairTwentyNineY hw hr₀ h
  have hs : pairTwentyNineShift (pairTwentyNineY r₀) < pairTwentyNineShift (pairTwentyNineY w) :=
    strictMonoOn_pairTwentyNineShift (pairTwentyNineY_nonneg hr₀.1) (pairTwentyNineY_nonneg hw.1) hy
  rw [pairTwentyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 29) hs

lemma pairTwentyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyNineCritical r₀ = 0) : pairTwentyNineCritical w < 0 := by
  have hy : pairTwentyNineY w < pairTwentyNineY r₀ :=
    strictAntiOn_pairTwentyNineY hr₀ hw h
  have hs : pairTwentyNineShift (pairTwentyNineY w) < pairTwentyNineShift (pairTwentyNineY r₀) :=
    strictMonoOn_pairTwentyNineShift (pairTwentyNineY_nonneg hw.1) (pairTwentyNineY_nonneg hr₀.1) hy
  rw [pairTwentyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 29) hs

lemma deriv_pairTwentyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyNineCritical r₀ = 0) : 0 < deriv pairTwentyNineU w := by
  rw [(hasDerivAt_pairTwentyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 27)
      (pairTwentyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyNineDen_pos hw.1.le))

lemma deriv_pairTwentyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyNineCritical r₀ = 0) : deriv pairTwentyNineU w < 0 := by
  rw [(hasDerivAt_pairTwentyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 27)
      (pairTwentyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyNineCritical_root :
    ∃ r ∈ Ioo pairTwentyNineLower pairTwentyNineUpper, pairTwentyNineCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyNineCritical (Icc pairTwentyNineLower pairTwentyNineUpper) := by
    unfold pairTwentyNineCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyNineCritical pairTwentyNineLower)
      (-pairTwentyNineCritical pairTwentyNineUpper) := by
    constructor <;> norm_num [pairTwentyNineCritical, pairTwentyNineLower, pairTwentyNineUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyNineLower, pairTwentyNineUpper] : pairTwentyNineLower ≤ pairTwentyNineUpper)
    hcont.neg hzero
  have hroot : pairTwentyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyNineCritical pairTwentyNineLower ≠ 0 := by
    norm_num [pairTwentyNineCritical, pairTwentyNineLower]
  have hupne : pairTwentyNineCritical pairTwentyNineUpper ≠ 0 := by
    norm_num [pairTwentyNineCritical, pairTwentyNineUpper]
  have hrlow : r ≠ pairTwentyNineLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyNineUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyNineLower pairTwentyNineUpper,
      pairTwentyNineCritical r₀ = 0 ∧
      IsMaxOn pairTwentyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyNineU w < pairTwentyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyNineLower] : (0 : ℝ) < pairTwentyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyNineCapU : ℝ :=
  pairTwentyNineNum pairTwentyNineUpper / pairTwentyNineDen pairTwentyNineLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyNineWitnessValue : ℝ := 2 * pairTwentyNineU pairTwentyNineLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyNineCap : ℝ := 2 * pairTwentyNineCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyNineWitnessValueFrac : ℝ :=
  1427439286054797152258126856418688092725585090199636793650140042891341808178590192790188351448885887656273913624287459514212395025067783046449917180844931511887013836708455805778471646923880679765896782395130541442318016092765697125085368116099382282109299561392308315318571467317703510941036332264292372035410169877409226869762086434074440834821389718277977138289345395853806128400974256054424599491599736549518187419658297822289014844244013530078384785321240880227391038349455463237396873629556945398964964275811540412771953849278052641524920423948083889119218594927951719078217247409797064273188239787651520544615114200801130153260467655566940424646949513567183037190473396856262131095193309554586818177221261728019911727256937843311040009983632279641330926569662262596083722975235784984023522910958262918410347600247811719410413680275979323808070375572700429511161657130945120950606858589377322559117855127180043103205799518967216777795207309434982206215915039789865524052759481304414776090872186882933899481733348515483083529901518491698562996344924637592653336507899547158921633846657983860208201402534474701903695605744435220546321784637624248609499022926529010617903999882616078864938235235428369201510501847832389199188055051197198990815930337680820351559755824703174291235696025402303983429901280842947927260905481082079574393229188628635301572214247684320450470824943086154074047413835595762648587920422029816972890966328045768626197187936756503425133623930271252516035093795019602129874018807687558876938134949664786414075427564025303616958615475916156015372935522826105816863683614189238948518000646229876069851304108565123521124792238243296744035380223682185585907274911112678449244686373706141837228773371014926851124137742738505987788239887752905059352243586318844490193503374239026558470037781286673471663771105759752508406421282200769063160963191287532107039940142156002815167303925617701804408212162809267112979913181714558564201006862970453497088508638355188361854681687046155170143636359300166722295553892759263706230450846172790495823675182692615117387893124862330657233584467836435560505164445533253697358963972817836495597898586381286707934406495178382245722678227123664416472413130479902246317755506974553580962557327533637507087749879952748054069717590431816550945127174760939013065400711909558672174762743405579476114043988707598334605279965236803538799899125325174473 / 1189905002486771901694990925946916388182165360646277378090405789818621883465522779554636960302206379403650206012871280615773137802625480317108611245686669625347090728724483857362876104931366476032353371641782012365909831270117728837743758360672913822913606415467303429541642495405745960764476962337509762269576634163159603845788066025540288888873045423784388209910111783634005207332197892956625724182011506584018851695024751608759479677182556406477092654749777730559997093747622183715582819816809430409308114988100121810183122938295414185140176314289584871798334187148144253178834023047231454793142303676202766272451934464806732255955815572004856842483049296953439278899823526090582096971303945656454232122049778696486013016763417101134408423822321626413981360692720226558958176917230732843673999494188636130350405807562133304491836589958782795141954519681536385603853142466856001439016643946466094917817652227332767857503886596160793995528836197033899828668120633092428208760865516010065812118454252142746516183507504687653057711008173859985952734681963656385605802259877164482075103847058029628138673214037976881568928130067169583060264353884475693609571308393288612038433983733646674529777625866568516200003572384735610800811944948802801009184069662319179648440244175296825708764303974597696016570098719157052072739094518917920425606770811371364698427785752315679549529175056913845925952586164404237351412079577970183027109033671954231373802812063243496574866376069728747483964906204980397870125981192312441123061865050335213585924572435974696383041384524083843984627064477173894183136316385810761051481999353770123930148695891434876478875207761756703255964619776317814414092725088887321550755313626293858162771226628985073148875862257261494012211760112247094940647756413681155509806496625760973441529962218713326528336228894240247491593578717799230936839036808712467892960059857843997184832696074382298195591787837190732887020086818285441435798993137029546502911491361644811638145318312953844829856363640699833277704446107240736293769549153827209504176324817307384882612106875137669342766415532163564439494835554466746302641036027182163504402101413618713292065593504821617754277321772876335583527586869520097753682244493025446419037442672466362492912250120047251945930282409568183449054872825239060986934599288090441327825237256594420523885956011292401665394720034763196461200100874674825527

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyNineCapFrac : ℝ :=
  1427439286054797152258126856418688092725598593517598671466685471838440349018816123290006238309447799465592745970722979614406981822869197720620235573756846392421203719814053927155711207722035333517086836645678718262057349821748495001829134930955377743426949686616632046873962830540906588304660208650421986786501689831026735753384580285660791416742367707872874694513774893402905369980709068434302359162819282120123645374743053316447435170514495510076280764854930974181106578877362941438419838176088378820495661899628254007770098026865880384471256013583612573535447645738974784086144659380325671399179918741179670399225104604373497349526658222253174206492622731763151955589399343983012754853266209766959968343465352497974526880068791702836415921112854258523813622106428727732870161293392184201479963221145472838786904712209034362241626741069500102177829525569811982306162783288903932471802539154983308240694801914218477938390317119927031088644269639606327707883998452546978361899952675242326192943613299082975673180184789500414152363296620851692869694041958583085875636453186372161301221602498823178328393665810210324713727918121445758123016123904980028233058954562672138749389099178814070536171726124793207074980685364256389199188055051197198990815930337680820351559755824703174291235696025402303983429901280842947927260905481082079574393229188628635301572214247684320450470824943086154074047413835595762648587920422029816972890966328045768626197187936756503425133623930271252516035093795019602129874018807687558876938134949664786414075427564025303616958615475916156015372935522826105816863683614189238948518000646229876069851304108565123521124792238243296744035380223682185585907274911112678449244686373706141837228773371014926851124137742738505987788239887752905059352243586318844490193503374239026558470037781286673471663771105759752508406421282200769063160963191287532107039940142156002815167303925617701804408212162809267112979913181714558564201006862970453497088508638355188361854681687046155170143636359300166722295553892759263706230450846172790495823675182692615117387893124862330657233584467836435560505164445533253697358963972817836495597898586381286707934406495178382245722678227123664416472413130479902246317755506974553580962557327533637507087749879952748054069717590431816550945127174760939013065400711909558672174762743405579476114043988707598334605279965236803538799899125325174473 / 1189905002486771901694990925946916388182165360646277378090405789818621883465522779554636960302206379403650206012871280615773137802625480317108611245686669625347090728724483857362876104931366476032353371641782012365909831270117728837743758360672913822913606415467303429541642495405745960764476962337509762269576634163159603845788066025540288888873045423784388209910111783634005207332197892956625724182011506584018851695024751608759479677182556406477092654749777730559997093747622183715582819816809430409308114988100121810183122938295414185140176314289584871798334187148144253178834023047231454793142303676202766272451934464806732255955815572004856842483049296953439278899823526090582096971303945656454232122049778696486013016763417101134408423822321626413981360692720226558958176917230732843673999494188636130350405807562133304491836589958782795141954519681536385603853142466856001439016643946466094917817652227332767857503886596160793995528836197033899828668120633092428208760865516010065812118454252142746516183507504687653057711008173859985952734681963656385605802259877164482075103847058029628138673214037976881568928130067169583060264353884475693609571308393288612038433983733646674529777625866568516200003572384735610800811944948802801009184069662319179648440244175296825708764303974597696016570098719157052072739094518917920425606770811371364698427785752315679549529175056913845925952586164404237351412079577970183027109033671954231373802812063243496574866376069728747483964906204980397870125981192312441123061865050335213585924572435974696383041384524083843984627064477173894183136316385810761051481999353770123930148695891434876478875207761756703255964619776317814414092725088887321550755313626293858162771226628985073148875862257261494012211760112247094940647756413681155509806496625760973441529962218713326528336228894240247491593578717799230936839036808712467892960059857843997184832696074382298195591787837190732887020086818285441435798993137029546502911491361644811638145318312953844829856363640699833277704446107240736293769549153827209504176324817307384882612106875137669342766415532163564439494835554466746302641036027182163504402101413618713292065593504821617754277321772876335583527586869520097753682244493025446419037442672466362492912250120047251945930282409568183449054872825239060986934599288090441327825237256594420523885956011292401665394720034763196461200100874674825527


lemma pairTwentyNineWitnessValue_eq_frac :
    pairTwentyNineWitnessValue = pairTwentyNineWitnessValueFrac := by
  norm_num [pairTwentyNineWitnessValue, pairTwentyNineWitnessValueFrac, pairTwentyNineU,
    pairTwentyNineNum, pairTwentyNineDen, pairTwentyNineLower]

lemma pairTwentyNineCap_eq_frac :
    pairTwentyNineCap = pairTwentyNineCapFrac := by
  norm_num [pairTwentyNineCap, pairTwentyNineCapFrac, pairTwentyNineCapU,
    pairTwentyNineNum, pairTwentyNineDen, pairTwentyNineLower, pairTwentyNineUpper]

lemma pairTwentyNine_root_interval_width :
    pairTwentyNineUpper - pairTwentyNineLower < 1 / 100000000000000000000000000000000000000000 := by
  norm_num [pairTwentyNineLower, pairTwentyNineUpper]


lemma monotoneOn_pairTwentyNineNum : MonotoneOn pairTwentyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyNineNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 27) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyNineDen a ≤ pairTwentyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyNineDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyNineLower pairTwentyNineUpper,
      pairTwentyNineCritical r₀ = 0 ∧
      IsMaxOn pairTwentyNineU (Icc 0 1) r₀ ∧
      pairTwentyNineWitnessValue < 2 * pairTwentyNineU r₀ - 1 ∧
      2 * pairTwentyNineU r₀ - 1 ≤ pairTwentyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyNineLower] : (0 : ℝ) ≤ pairTwentyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyNineUpper] : pairTwentyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyNineLower
      (by constructor <;> norm_num [pairTwentyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyNineWitnessValue]
    linarith
  · have hN : pairTwentyNineNum r₀ ≤ pairTwentyNineNum pairTwentyNineUpper :=
      monotoneOn_pairTwentyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyNineUpper]) hr₀.2.le
    have hD : pairTwentyNineDen pairTwentyNineLower ≤ pairTwentyNineDen r₀ :=
      pairTwentyNineDen_mono (by norm_num [pairTwentyNineLower]) hr₀.1.le
    have hDr : 0 < pairTwentyNineDen r₀ := pairTwentyNineDen_pos hr₀0
    have hDl : 0 < pairTwentyNineDen pairTwentyNineLower :=
      pairTwentyNineDen_pos (by norm_num [pairTwentyNineLower])
    have hNu : 0 ≤ pairTwentyNineNum pairTwentyNineUpper := by
      norm_num [pairTwentyNineNum, pairTwentyNineUpper]
    have hvalue : pairTwentyNineU r₀ ≤ pairTwentyNineCapU := by
      unfold pairTwentyNineU pairTwentyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyNineCap]
    linarith

lemma pairTwentyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyNineU w ≤ pairTwentyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyNine_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyNineU w ≤ pairTwentyNineU r₀ at h
  dsimp [pairTwentyNineCap] at hup
  dsimp [pairTwentyNineCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyNineCap : (1 : ℝ) ≤ pairTwentyNineCap := by
  rw [pairTwentyNineCap_eq_frac]
  norm_num [pairTwentyNineCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyNineU w) : pairValue 28 w = 2 * pairTwentyNineU w - 1 := by
  have hlower := pairU_lower (s := 28) (w := w) (by norm_num) hw hw1
  rw [pairTwentyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyNineU w ≤ 1) : pairValue 28 w = 1 := by
  have hlower := pairU_lower (s := 28) (w := w) (by norm_num) hw hw1
  rw [pairTwentyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-nine two-action scalar value is at most the cap. -/
lemma pairValue_twentyEight_le_pairTwentyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 28 w ≤ pairTwentyNineCap := by
  have huCap : pairTwentyNineU w ≤ pairTwentyNineCapU :=
    pairTwentyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyNineU w
  · rw [pairValue_twentyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyNineCap]
    linarith
  · rw [pairValue_twentyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyNineCap

lemma one_le_pairTwentyNineU_lower : 1 ≤ pairTwentyNineU pairTwentyNineLower := by
  norm_num [pairTwentyNineU, pairTwentyNineNum, pairTwentyNineDen, pairTwentyNineLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyEight_lower_eq_witness :
    pairValue 28 pairTwentyNineLower = pairTwentyNineWitnessValue := by
  rw [pairValue_twentyEight_eq_two_mul_sub_one
    (by norm_num [pairTwentyNineLower]) (by norm_num [pairTwentyNineLower])
    one_le_pairTwentyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyNineWitnessValue_le_sharpMenuConstant :
    pairTwentyNineWitnessValue ≤ sharpMenuConstant 2 29 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 29) (w := pairTwentyNineLower)
    (by norm_num) (by norm_num [pairTwentyNineLower]) (by norm_num [pairTwentyNineLower])
  have hsub : (29 : ℝ) - 1 = 28 := by norm_num
  rw [hsub, pairValue_twentyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_nine_le_pairTwentyNineCap :
    sharpMenuConstant 2 29 ≤ pairTwentyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 29)]
  apply csSup_le (fixedPairValueSet_nonempty 29)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (29 : ℝ) - 1 = 28 := by norm_num
  rw [hsub]
  exact pairValue_twentyEight_le_pairTwentyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-nine menus. -/
lemma universalMenuBound_two_twenty_nine_pairTwentyNineCap :
    UniversalMenuBound 2 29 pairTwentyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_nine_le_pairTwentyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_nine_pairTwentyNineCap :
    MenuMeanBound (Fin 2) 2 29 pairTwentyNineCap :=
  universalMenuBound_two_twenty_nine_pairTwentyNineCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_nine_pairTwentyNineCapFrac :
    UniversalMenuBound 2 29 pairTwentyNineCapFrac := by
  rw [← pairTwentyNineCap_eq_frac]
  exact universalMenuBound_two_twenty_nine_pairTwentyNineCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_nine_pairTwentyNineCapFrac :
    MenuMeanBound (Fin 2) 2 29 pairTwentyNineCapFrac :=
  universalMenuBound_two_twenty_nine_pairTwentyNineCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-nine sharp constant. -/
theorem sharpMenuConstant_two_twenty_nine_bracket :
    pairTwentyNineWitnessValue ≤ sharpMenuConstant 2 29 ∧
      sharpMenuConstant 2 29 ≤ pairTwentyNineCap :=
  ⟨pairTwentyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_nine_le_pairTwentyNineCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_nine_bracket_frac :
    pairTwentyNineWitnessValueFrac ≤ sharpMenuConstant 2 29 ∧
      sharpMenuConstant 2 29 ≤ pairTwentyNineCapFrac := by
  rw [← pairTwentyNineWitnessValue_eq_frac, ← pairTwentyNineCap_eq_frac]
  exact sharpMenuConstant_two_twenty_nine_bracket

/-- The exact bracket has positive width below `10⁻²⁹`. -/
lemma pairTwentyNine_bracket_width_certificate_1e29 :
    0 < pairTwentyNineCap - pairTwentyNineWitnessValue ∧
      pairTwentyNineCap - pairTwentyNineWitnessValue < 1 / 100000000000000000000000000000 := by
  rw [pairTwentyNineCap_eq_frac, pairTwentyNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyNineCapFrac, pairTwentyNineWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻³⁰`. -/
lemma pairTwentyNine_bracket_width_certificate_1e30 :
    0 < pairTwentyNineCap - pairTwentyNineWitnessValue ∧
      pairTwentyNineCap - pairTwentyNineWitnessValue < 1 / 1000000000000000000000000000000 := by
  rw [pairTwentyNineCap_eq_frac, pairTwentyNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyNineCapFrac, pairTwentyNineWitnessValueFrac]


/-- The exact bracket has positive width below `10⁻³⁸`. -/
lemma pairTwentyNine_bracket_width_certificate_1e38 :
    0 < pairTwentyNineCap - pairTwentyNineWitnessValue ∧
      pairTwentyNineCap - pairTwentyNineWitnessValue < 1 / 100000000000000000000000000000000000000 := by
  rw [pairTwentyNineCap_eq_frac, pairTwentyNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyNineCapFrac, pairTwentyNineWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻⁴⁰`. -/
lemma pairTwentyNine_bracket_width_certificate_1e40 :
    0 < pairTwentyNineCap - pairTwentyNineWitnessValue ∧
      pairTwentyNineCap - pairTwentyNineWitnessValue < 1 / 10000000000000000000000000000000000000000 := by
  rw [pairTwentyNineCap_eq_frac, pairTwentyNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyNineCapFrac, pairTwentyNineWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyNineM2
