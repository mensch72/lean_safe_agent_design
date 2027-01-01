import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-three bracket

At exponent three the fixed-pair scalar value is `pairValue 2 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 3w² - 2w³) / ((1 + w²) * (1 + w³))`.  The derivative numerator
is `w * P w`, where `P` is palindromic.  With `y = w + 1/w - 2`, the identity
`P w = w³ * (4y³ + 15y² - 20)` reduces the sign classification to a strictly
increasing cubic and a strictly decreasing change of variables.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThreeTightM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-three two-action first coefficient. -/
noncomputable def pairThreeNum (w : ℝ) : ℝ := 1 + 3 * w ^ 2 - 2 * w ^ 3

/-- Denominator of the fixed exponent-three two-action first coefficient. -/
noncomputable def pairThreeDen (w : ℝ) : ℝ := (1 + w ^ 2) * (1 + w ^ 3)

/-- The first coefficient at `pairU 2 w`, as a rational function. -/
noncomputable def pairThreeU (w : ℝ) : ℝ := pairThreeNum w / pairThreeDen w

/-- The polynomial controlling the sign of the derivative of `pairThreeU`. -/
noncomputable def pairThreeCritical (w : ℝ) : ℝ :=
  4 * w ^ 6 - 9 * w ^ 5 - 10 * w ^ 3 - 9 * w + 4

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted cubic after using the palindromic critical polynomial. -/
noncomputable def pairThreeShift (y : ℝ) : ℝ := 4 * y ^ 3 + 15 * y ^ 2 - 20

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThreeLower : ℝ := 1890040009247619 / 5000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThreeUpper : ℝ := 3780080018495239 / 10000000000000000

lemma pairThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThreeDen w := by
  unfold pairThreeDen
  positivity

lemma pairThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 2 w = pairThreeU w := by
  unfold pairU pairThreeU pairThreeNum pairThreeDen
  norm_num [Real.rpow_natCast]
  have h₂ : (1 + w ^ 2 : ℝ) ≠ 0 := by positivity
  have h₃ : (1 + w ^ 3 : ℝ) ≠ 0 := by positivity
  field_simp [h₂, h₃]
  ring

lemma hasDerivAt_pairThreeNum (w : ℝ) :
    HasDerivAt pairThreeNum (6 * w - 6 * w ^ 2) w := by
  unfold pairThreeNum
  convert (((hasDerivAt_pow 2 w).const_mul 3).sub
    ((hasDerivAt_pow 3 w).const_mul 2) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThreeDen (w : ℝ) :
    HasDerivAt pairThreeDen (w * (5 * w ^ 3 + 3 * w + 2)) w := by
  unfold pairThreeDen
  convert ((hasDerivAt_pow 2 w).add_const 1).mul
    ((hasDerivAt_pow 3 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThreeU (w * pairThreeCritical w / (pairThreeDen w) ^ 2) w := by
  have hD := (pairThreeDen_pos hw).ne'
  unfold pairThreeU
  convert (hasDerivAt_pairThreeNum w).div (hasDerivAt_pairThreeDen w) hD using 1
  unfold pairThreeCritical pairThreeNum pairThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairThreeU : ContinuousOn pairThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThreeU hw.1).continuousAt.continuousWithinAt

lemma pairThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThreeCritical w = w ^ 3 * pairThreeShift (pairThreeY w) := by
  unfold pairThreeCritical pairThreeShift pairThreeY
  field_simp [hw]
  ring

lemma pairThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThreeY w = (1 - w) ^ 2 / w := by
  unfold pairThreeY
  field_simp [hw]
  ring

lemma pairThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThreeY w := by
  rw [pairThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical cubic is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThreeShift : StrictMonoOn pairThreeShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairThreeShift
  nlinarith

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThreeY : StrictAntiOn pairThreeY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThreeY a - pairThreeY b := by
    rw [show pairThreeY a - pairThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThreeCritical r = 0) : pairThreeShift (pairThreeY r) = 0 := by
  have hmul : r ^ 3 * pairThreeShift (pairThreeY r) = 0 := by
    rw [← pairThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hr.ne')

lemma pairThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThreeCritical r₀ = 0) : 0 < pairThreeCritical w := by
  have hy : pairThreeY r₀ < pairThreeY w :=
    strictAntiOn_pairThreeY hw hr₀ h
  have hs : pairThreeShift (pairThreeY r₀) < pairThreeShift (pairThreeY w) :=
    strictMonoOn_pairThreeShift (pairThreeY_nonneg hr₀.1) (pairThreeY_nonneg hw.1) hy
  rw [pairThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 3) hs

lemma pairThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThreeCritical r₀ = 0) : pairThreeCritical w < 0 := by
  have hy : pairThreeY w < pairThreeY r₀ :=
    strictAntiOn_pairThreeY hr₀ hw h
  have hs : pairThreeShift (pairThreeY w) < pairThreeShift (pairThreeY r₀) :=
    strictMonoOn_pairThreeShift (pairThreeY_nonneg hw.1) (pairThreeY_nonneg hr₀.1) hy
  rw [pairThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 3) hs

lemma deriv_pairThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThreeCritical r₀ = 0) : 0 < deriv pairThreeU w := by
  rw [(hasDerivAt_pairThreeU hw.1.le).deriv]
  exact div_pos (mul_pos hw.1 (pairThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThreeDen_pos hw.1.le))

lemma deriv_pairThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThreeCritical r₀ = 0) : deriv pairThreeU w < 0 := by
  rw [(hasDerivAt_pairThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hw.1 (pairThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThreeCritical_root :
    ∃ r ∈ Ioo pairThreeLower pairThreeUpper, pairThreeCritical r = 0 := by
  have hcont : ContinuousOn pairThreeCritical (Icc pairThreeLower pairThreeUpper) := by
    unfold pairThreeCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThreeCritical pairThreeLower)
      (-pairThreeCritical pairThreeUpper) := by
    constructor <;> norm_num [pairThreeCritical, pairThreeLower, pairThreeUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThreeLower, pairThreeUpper] : pairThreeLower ≤ pairThreeUpper)
    hcont.neg hzero
  have hroot : pairThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThreeCritical pairThreeLower ≠ 0 := by
    norm_num [pairThreeCritical, pairThreeLower]
  have hupne : pairThreeCritical pairThreeUpper ≠ 0 := by
    norm_num [pairThreeCritical, pairThreeUpper]
  have hrlow : r ≠ pairThreeLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThreeUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻¹⁶`. -/
theorem exists_pairThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThreeLower pairThreeUpper,
      pairThreeCritical r₀ = 0 ∧
      IsMaxOn pairThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThreeU w < pairThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairThreeLower] : (0 : ℝ) < pairThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThreeCapU : ℝ :=
  pairThreeNum pairThreeUpper / pairThreeDen pairThreeLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThreeWitnessValue : ℝ := 2 * pairThreeU pairThreeLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThreeCap : ℝ := 2 * pairThreeCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThreeWitnessValueFrac : ℝ :=
  4489576042153249540597696850650485945695810319641462230072184428184772776725901 /
    3764442609246653371784457390735736185482241914458537769927815571815227223274099

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThreeCapFrac : ℝ :=
  4489576042153250422290018302853824436926541374053962230072184428184772776725901 /
    3764442609246653371784457390735736185482241914458537769927815571815227223274099

lemma pairThreeWitnessValue_eq_frac :
    pairThreeWitnessValue = pairThreeWitnessValueFrac := by
  norm_num [pairThreeWitnessValue, pairThreeWitnessValueFrac, pairThreeU,
    pairThreeNum, pairThreeDen, pairThreeLower]

lemma pairThreeCap_eq_frac : pairThreeCap = pairThreeCapFrac := by
  norm_num [pairThreeCap, pairThreeCapFrac, pairThreeCapU,
    pairThreeNum, pairThreeDen, pairThreeLower, pairThreeUpper]

lemma pairThree_root_interval_width :
    pairThreeUpper - pairThreeLower = 1 / 10000000000000000 := by
  norm_num [pairThreeLower, pairThreeUpper]

lemma monotoneOn_pairThreeNum : MonotoneOn pairThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThreeNum w).deriv]
    nlinarith [mul_nonneg hw.1.le (sub_nonneg.mpr hw.2.le)]

lemma pairThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThreeDen a ≤ pairThreeDen b := by
  unfold pairThreeDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThreeLower pairThreeUpper,
      pairThreeCritical r₀ = 0 ∧
      IsMaxOn pairThreeU (Icc 0 1) r₀ ∧
      pairThreeWitnessValue < 2 * pairThreeU r₀ - 1 ∧
      2 * pairThreeU r₀ - 1 ≤ pairThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThreeLower] : (0 : ℝ) ≤ pairThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThreeUpper] : pairThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThreeLower
      (by constructor <;> norm_num [pairThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairThreeWitnessValue]
    linarith
  · have hN : pairThreeNum r₀ ≤ pairThreeNum pairThreeUpper :=
      monotoneOn_pairThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThreeUpper]) hr₀.2.le
    have hD : pairThreeDen pairThreeLower ≤ pairThreeDen r₀ :=
      pairThreeDen_mono (by norm_num [pairThreeLower]) hr₀.1.le
    have hDr : 0 < pairThreeDen r₀ := pairThreeDen_pos hr₀0
    have hDl : 0 < pairThreeDen pairThreeLower :=
      pairThreeDen_pos (by norm_num [pairThreeLower])
    have hNu : 0 ≤ pairThreeNum pairThreeUpper := by
      norm_num [pairThreeNum, pairThreeUpper]
    have hvalue : pairThreeU r₀ ≤ pairThreeCapU := by
      unfold pairThreeU pairThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThreeCap]
    linarith

lemma pairThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThreeU w ≤ pairThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThree_maximizer_value_bounds
  have h := hmax hw
  change pairThreeU w ≤ pairThreeU r₀ at h
  dsimp [pairThreeCap] at hup
  dsimp [pairThreeCapU] at hup ⊢
  linarith

lemma one_le_pairThreeCap : (1 : ℝ) ≤ pairThreeCap := by
  rw [pairThreeCap_eq_frac]
  norm_num [pairThreeCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_two_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThreeU w) : pairValue 2 w = 2 * pairThreeU w - 1 := by
  have hlower := pairU_lower (s := 2) (w := w) (by norm_num) hw hw1
  rw [pairThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_two_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThreeU w ≤ 1) : pairValue 2 w = 1 := by
  have hlower := pairU_lower (s := 2) (w := w) (by norm_num) hw hw1
  rw [pairThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-three two-action scalar value is at most the cap. -/
lemma pairValue_two_le_pairThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 2 w ≤ pairThreeCap := by
  have huCap : pairThreeU w ≤ pairThreeCapU :=
    pairThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThreeU w
  · rw [pairValue_two_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThreeCap]
    linarith
  · rw [pairValue_two_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThreeCap

lemma one_le_pairThreeU_lower : 1 ≤ pairThreeU pairThreeLower := by
  norm_num [pairThreeU, pairThreeNum, pairThreeDen, pairThreeLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_two_lower_eq_witness :
    pairValue 2 pairThreeLower = pairThreeWitnessValue := by
  rw [pairValue_two_eq_two_mul_sub_one
    (by norm_num [pairThreeLower]) (by norm_num [pairThreeLower])
    one_le_pairThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThreeWitnessValue_le_sharpMenuConstant :
    pairThreeWitnessValue ≤ sharpMenuConstant 2 3 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 3) (w := pairThreeLower)
    (by norm_num) (by norm_num [pairThreeLower]) (by norm_num [pairThreeLower])
  have hsub : (3 : ℝ) - 1 = 2 := by norm_num
  rw [hsub, pairValue_two_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_three_le_pairThreeCap :
    sharpMenuConstant 2 3 ≤ pairThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 3)]
  apply csSup_le (fixedPairValueSet_nonempty 3)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (3 : ℝ) - 1 = 2 := by norm_num
  rw [hsub]
  exact pairValue_two_le_pairThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-three menus. -/
lemma universalMenuBound_two_three_pairThreeCap :
    UniversalMenuBound 2 3 pairThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_three_le_pairThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_three_pairThreeCap :
    MenuMeanBound (Fin 2) 2 3 pairThreeCap :=
  universalMenuBound_two_three_pairThreeCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_three_pairThreeCapFrac :
    UniversalMenuBound 2 3 pairThreeCapFrac := by
  rw [← pairThreeCap_eq_frac]
  exact universalMenuBound_two_three_pairThreeCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_three_pairThreeCapFrac :
    MenuMeanBound (Fin 2) 2 3 pairThreeCapFrac :=
  universalMenuBound_two_three_pairThreeCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-three sharp constant. -/
theorem sharpMenuConstant_two_three_bracket :
    pairThreeWitnessValue ≤ sharpMenuConstant 2 3 ∧
      sharpMenuConstant 2 3 ≤ pairThreeCap :=
  ⟨pairThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_three_le_pairThreeCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_three_bracket_frac :
    pairThreeWitnessValueFrac ≤ sharpMenuConstant 2 3 ∧
      sharpMenuConstant 2 3 ≤ pairThreeCapFrac := by
  rw [← pairThreeWitnessValue_eq_frac, ← pairThreeCap_eq_frac]
  exact sharpMenuConstant_two_three_bracket

/-- The exact bracket has positive width below `10⁻¹⁵`. -/
lemma pairThree_bracket_width_certificate :
    0 < pairThreeCap - pairThreeWitnessValue ∧
      pairThreeCap - pairThreeWitnessValue < 1 / 1000000000000000 := by
  rw [pairThreeCap_eq_frac, pairThreeWitnessValue_eq_frac]
  constructor <;> norm_num [pairThreeCapFrac, pairThreeWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionThreeTightM9
