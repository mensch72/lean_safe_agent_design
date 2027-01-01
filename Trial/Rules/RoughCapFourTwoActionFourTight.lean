import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-four bracket

At exponent four the fixed-pair scalar value is `pairValue 3 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 4w³ - 3w⁴) / ((1 + w³) * (1 + w⁴))`.  The derivative numerator
is `w² * Q w`, where `Q` is palindromic of degree eight.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁴ * (9y⁴ + 56y³ + 84y² - 28)` reduces the sign classification to a
strictly increasing quartic and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻²²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFourTightM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-four two-action first coefficient. -/
noncomputable def pairFourNum (w : ℝ) : ℝ := 1 + 4 * w ^ 3 - 3 * w ^ 4

/-- Denominator of the fixed exponent-four two-action first coefficient. -/
noncomputable def pairFourDen (w : ℝ) : ℝ := (1 + w ^ 3) * (1 + w ^ 4)

/-- The first coefficient at `pairU 3 w`, as a rational function. -/
noncomputable def pairFourU (w : ℝ) : ℝ := pairFourNum w / pairFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFourCritical (w : ℝ) : ℝ :=
  9 * w ^ 8 - 16 * w ^ 7 - 14 * w ^ 4 - 16 * w + 9

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted quartic after using the palindromic critical polynomial. -/
noncomputable def pairFourShift (y : ℝ) : ℝ :=
  9 * y ^ 4 + 56 * y ^ 3 + 84 * y ^ 2 - 28

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFourLower : ℝ :=
  501451082942922291592213 / 1000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFourUpper : ℝ :=
  250725541471461145796107 / 500000000000000000000000

lemma pairFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFourDen w := by
  unfold pairFourDen
  positivity

lemma pairFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 3 w = pairFourU w := by
  unfold pairU pairFourU pairFourNum pairFourDen
  norm_num [Real.rpow_natCast]
  have h₃ : (1 + w ^ 3 : ℝ) ≠ 0 := by positivity
  have h₄ : (1 + w ^ 4 : ℝ) ≠ 0 := by positivity
  field_simp [h₃, h₄]
  ring

lemma hasDerivAt_pairFourNum (w : ℝ) :
    HasDerivAt pairFourNum (12 * w ^ 2 - 12 * w ^ 3) w := by
  unfold pairFourNum
  convert (((hasDerivAt_pow 3 w).const_mul 4).sub
    ((hasDerivAt_pow 4 w).const_mul 3) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFourDen (w : ℝ) :
    HasDerivAt pairFourDen (w ^ 2 * (7 * w ^ 4 + 4 * w + 3)) w := by
  unfold pairFourDen
  convert ((hasDerivAt_pow 3 w).add_const 1).mul
    ((hasDerivAt_pow 4 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFourU (w ^ 2 * pairFourCritical w / (pairFourDen w) ^ 2) w := by
  have hD := (pairFourDen_pos hw).ne'
  unfold pairFourU
  convert (hasDerivAt_pairFourNum w).div (hasDerivAt_pairFourDen w) hD using 1
  unfold pairFourCritical pairFourNum pairFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairFourU : ContinuousOn pairFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFourU hw.1).continuousAt.continuousWithinAt

lemma pairFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFourCritical w = w ^ 4 * pairFourShift (pairFourY w) := by
  unfold pairFourCritical pairFourShift pairFourY
  field_simp [hw]
  ring

lemma pairFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFourY w = (1 - w) ^ 2 / w := by
  unfold pairFourY
  field_simp [hw]
  ring

lemma pairFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFourY w := by
  rw [pairFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical cubic is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFourShift : StrictMonoOn pairFourShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFourShift
  nlinarith

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairFourY : StrictAntiOn pairFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFourY a - pairFourY b := by
    rw [show pairFourY a - pairFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFourCritical r = 0) : pairFourShift (pairFourY r) = 0 := by
  have hmul : r ^ 4 * pairFourShift (pairFourY r) = 0 := by
    rw [← pairFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hr.ne')

lemma pairFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFourCritical r₀ = 0) : 0 < pairFourCritical w := by
  have hy : pairFourY r₀ < pairFourY w :=
    strictAntiOn_pairFourY hw hr₀ h
  have hs : pairFourShift (pairFourY r₀) < pairFourShift (pairFourY w) :=
    strictMonoOn_pairFourShift (pairFourY_nonneg hr₀.1) (pairFourY_nonneg hw.1) hy
  rw [pairFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 4) hs

lemma pairFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFourCritical r₀ = 0) : pairFourCritical w < 0 := by
  have hy : pairFourY w < pairFourY r₀ :=
    strictAntiOn_pairFourY hr₀ hw h
  have hs : pairFourShift (pairFourY w) < pairFourShift (pairFourY r₀) :=
    strictMonoOn_pairFourShift (pairFourY_nonneg hw.1) (pairFourY_nonneg hr₀.1) hy
  rw [pairFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 4) hs

lemma deriv_pairFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFourCritical r₀ = 0) : 0 < deriv pairFourU w := by
  rw [(hasDerivAt_pairFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 2)
      (pairFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFourDen_pos hw.1.le))

lemma deriv_pairFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFourCritical r₀ = 0) : deriv pairFourU w < 0 := by
  rw [(hasDerivAt_pairFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 2)
      (pairFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFourDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFourCritical_root :
    ∃ r ∈ Ioo pairFourLower pairFourUpper, pairFourCritical r = 0 := by
  have hcont : ContinuousOn pairFourCritical (Icc pairFourLower pairFourUpper) := by
    unfold pairFourCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairFourCritical pairFourLower)
      (-pairFourCritical pairFourUpper) := by
    constructor <;> norm_num [pairFourCritical, pairFourLower, pairFourUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFourLower, pairFourUpper] : pairFourLower ≤ pairFourUpper)
    hcont.neg hzero
  have hroot : pairFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairFourCritical pairFourLower ≠ 0 := by
    norm_num [pairFourCritical, pairFourLower]
  have hupne : pairFourCritical pairFourUpper ≠ 0 := by
    norm_num [pairFourCritical, pairFourUpper]
  have hrlow : r ≠ pairFourLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairFourUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻²⁴`. -/
theorem exists_pairFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFourLower pairFourUpper,
      pairFourCritical r₀ = 0 ∧
      IsMaxOn pairFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFourU w < pairFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairFourLower] : (0 : ℝ) < pairFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFourCapU : ℝ :=
  pairFourNum pairFourUpper / pairFourDen pairFourLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFourWitnessValue : ℝ := 2 * pairFourU pairFourLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFourCap : ℝ := 2 * pairFourCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairFourWitnessValueFrac : ℝ :=
  1432066773003348273094897682620492286274493213200943434805679330629836832214039232884988539805471381252769751475575034035883201047995654586530416528472908664823561702883 /
    1197292780502094898614748077552483181219984201741894828319926145684179836750553450945925499941562618747230248524424965964116798952004345413469583471527091335176438297117

/-- The cap as an explicit rational fraction. -/
noncomputable def pairFourCapFrac : ℝ :=
  204580967571906896156414384471664130323285111632587281945808058710047224525804425369739392694963054464681393067939290576554743006856522083790059504067558380689080243269 /
    171041825786013556944964011078926168745712028820270689759989449383454262392936207277989357134508945535318606932060709423445256993143477916209940495932441619310919756731

lemma pairFourWitnessValue_eq_frac :
    pairFourWitnessValue = pairFourWitnessValueFrac := by
  norm_num [pairFourWitnessValue, pairFourWitnessValueFrac, pairFourU,
    pairFourNum, pairFourDen, pairFourLower]

lemma pairFourCap_eq_frac : pairFourCap = pairFourCapFrac := by
  norm_num [pairFourCap, pairFourCapFrac, pairFourCapU,
    pairFourNum, pairFourDen, pairFourLower, pairFourUpper]

lemma pairFour_root_interval_width :
    pairFourUpper - pairFourLower = 1 / 1000000000000000000000000 := by
  norm_num [pairFourLower, pairFourUpper]

lemma monotoneOn_pairFourNum : MonotoneOn pairFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFourNum w).deriv]
    have h := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFourDen a ≤ pairFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFourDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFourLower pairFourUpper,
      pairFourCritical r₀ = 0 ∧
      IsMaxOn pairFourU (Icc 0 1) r₀ ∧
      pairFourWitnessValue < 2 * pairFourU r₀ - 1 ∧
      2 * pairFourU r₀ - 1 ≤ pairFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFourLower] : (0 : ℝ) ≤ pairFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFourUpper] : pairFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFourLower
      (by constructor <;> norm_num [pairFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairFourWitnessValue]
    linarith
  · have hN : pairFourNum r₀ ≤ pairFourNum pairFourUpper :=
      monotoneOn_pairFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFourUpper]) hr₀.2.le
    have hD : pairFourDen pairFourLower ≤ pairFourDen r₀ :=
      pairFourDen_mono (by norm_num [pairFourLower]) hr₀.1.le
    have hDr : 0 < pairFourDen r₀ := pairFourDen_pos hr₀0
    have hDl : 0 < pairFourDen pairFourLower :=
      pairFourDen_pos (by norm_num [pairFourLower])
    have hNu : 0 ≤ pairFourNum pairFourUpper := by
      norm_num [pairFourNum, pairFourUpper]
    have hvalue : pairFourU r₀ ≤ pairFourCapU := by
      unfold pairFourU pairFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFourCap]
    linarith

lemma pairFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFourU w ≤ pairFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFour_maximizer_value_bounds
  have h := hmax hw
  change pairFourU w ≤ pairFourU r₀ at h
  dsimp [pairFourCap] at hup
  dsimp [pairFourCapU] at hup ⊢
  linarith

lemma one_le_pairFourCap : (1 : ℝ) ≤ pairFourCap := by
  rw [pairFourCap_eq_frac]
  norm_num [pairFourCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_three_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFourU w) : pairValue 3 w = 2 * pairFourU w - 1 := by
  have hlower := pairU_lower (s := 3) (w := w) (by norm_num) hw hw1
  rw [pairFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_three_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFourU w ≤ 1) : pairValue 3 w = 1 := by
  have hlower := pairU_lower (s := 3) (w := w) (by norm_num) hw hw1
  rw [pairFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-four two-action scalar value is at most the cap. -/
lemma pairValue_three_le_pairFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 3 w ≤ pairFourCap := by
  have huCap : pairFourU w ≤ pairFourCapU :=
    pairFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFourU w
  · rw [pairValue_three_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFourCap]
    linarith
  · rw [pairValue_three_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFourCap

lemma one_le_pairFourU_lower : 1 ≤ pairFourU pairFourLower := by
  norm_num [pairFourU, pairFourNum, pairFourDen, pairFourLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_three_lower_eq_witness :
    pairValue 3 pairFourLower = pairFourWitnessValue := by
  rw [pairValue_three_eq_two_mul_sub_one
    (by norm_num [pairFourLower]) (by norm_num [pairFourLower])
    one_le_pairFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFourWitnessValue_le_sharpMenuConstant :
    pairFourWitnessValue ≤ sharpMenuConstant 2 4 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 4) (w := pairFourLower)
    (by norm_num) (by norm_num [pairFourLower]) (by norm_num [pairFourLower])
  have hsub : (4 : ℝ) - 1 = 3 := by norm_num
  rw [hsub, pairValue_three_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_four_le_pairFourCap :
    sharpMenuConstant 2 4 ≤ pairFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 4)]
  apply csSup_le (fixedPairValueSet_nonempty 4)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (4 : ℝ) - 1 = 3 := by norm_num
  rw [hsub]
  exact pairValue_three_le_pairFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-four menus. -/
lemma universalMenuBound_two_four_pairFourCap :
    UniversalMenuBound 2 4 pairFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_four_le_pairFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_four_pairFourCap :
    MenuMeanBound (Fin 2) 2 4 pairFourCap :=
  universalMenuBound_two_four_pairFourCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_four_pairFourCapFrac :
    UniversalMenuBound 2 4 pairFourCapFrac := by
  rw [← pairFourCap_eq_frac]
  exact universalMenuBound_two_four_pairFourCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_four_pairFourCapFrac :
    MenuMeanBound (Fin 2) 2 4 pairFourCapFrac :=
  universalMenuBound_two_four_pairFourCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-four sharp constant. -/
theorem sharpMenuConstant_two_four_bracket :
    pairFourWitnessValue ≤ sharpMenuConstant 2 4 ∧
      sharpMenuConstant 2 4 ≤ pairFourCap :=
  ⟨pairFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_four_le_pairFourCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_four_bracket_frac :
    pairFourWitnessValueFrac ≤ sharpMenuConstant 2 4 ∧
      sharpMenuConstant 2 4 ≤ pairFourCapFrac := by
  rw [← pairFourWitnessValue_eq_frac, ← pairFourCap_eq_frac]
  exact sharpMenuConstant_two_four_bracket

/-- The exact bracket has positive width below `10⁻²²`. -/
lemma pairFour_bracket_width_certificate :
    0 < pairFourCap - pairFourWitnessValue ∧
      pairFourCap - pairFourWitnessValue < 1 / 100000000000000000000000 := by
  rw [pairFourCap_eq_frac, pairFourWitnessValue_eq_frac]
  constructor <;> norm_num [pairFourCapFrac, pairFourWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionFourTightM7
