import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-five bracket

At exponent five the fixed-pair scalar value is `pairValue 4 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 5w⁴ - 4w⁵) / ((1 + w⁴) * (1 + w⁵))`.  The derivative numerator
is `w³ * Q w`, where `Q` is palindromic of degree ten.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁵ * (16y⁵ + 135y⁴ + 360y³ + 300y² - 36)` reduces the sign
classification to a strictly increasing quintic and a strictly decreasing
change of variables.  The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiveTightM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-five two-action first coefficient. -/
noncomputable def pairFiveNum (w : ℝ) : ℝ := 1 + 5 * w ^ 4 - 4 * w ^ 5

/-- Denominator of the fixed exponent-five two-action first coefficient. -/
noncomputable def pairFiveDen (w : ℝ) : ℝ := (1 + w ^ 4) * (1 + w ^ 5)

/-- The first coefficient at `pairU 4 w`, as a rational function. -/
noncomputable def pairFiveU (w : ℝ) : ℝ := pairFiveNum w / pairFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiveCritical (w : ℝ) : ℝ :=
  16 * w ^ 10 - 25 * w ^ 9 - 18 * w ^ 5 - 25 * w + 16

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted quintic after using the palindromic critical polynomial. -/
noncomputable def pairFiveShift (y : ℝ) : ℝ :=
  16 * y ^ 5 + 135 * y ^ 4 + 360 * y ^ 3 + 300 * y ^ 2 - 36

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiveLower : ℝ :=
  585434894104190 / 1000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiveUpper : ℝ :=
  585434894104191 / 1000000000000000

lemma pairFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiveDen w := by
  unfold pairFiveDen
  positivity

lemma pairFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 4 w = pairFiveU w := by
  unfold pairU pairFiveU pairFiveNum pairFiveDen
  norm_num [Real.rpow_natCast]
  have h₄ : (1 + w ^ 4 : ℝ) ≠ 0 := by positivity
  have h₅ : (1 + w ^ 5 : ℝ) ≠ 0 := by positivity
  field_simp [h₄, h₅]
  ring

lemma hasDerivAt_pairFiveNum (w : ℝ) :
    HasDerivAt pairFiveNum (20 * w ^ 3 - 20 * w ^ 4) w := by
  unfold pairFiveNum
  convert (((hasDerivAt_pow 4 w).const_mul 5).sub
    ((hasDerivAt_pow 5 w).const_mul 4) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiveDen (w : ℝ) :
    HasDerivAt pairFiveDen (w ^ 3 * (9 * w ^ 5 + 5 * w + 4)) w := by
  unfold pairFiveDen
  convert ((hasDerivAt_pow 4 w).add_const 1).mul
    ((hasDerivAt_pow 5 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiveU (w ^ 3 * pairFiveCritical w / (pairFiveDen w) ^ 2) w := by
  have hD := (pairFiveDen_pos hw).ne'
  unfold pairFiveU
  convert (hasDerivAt_pairFiveNum w).div (hasDerivAt_pairFiveDen w) hD using 1
  unfold pairFiveCritical pairFiveNum pairFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiveU : ContinuousOn pairFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiveU hw.1).continuousAt.continuousWithinAt

lemma pairFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiveCritical w = w ^ 5 * pairFiveShift (pairFiveY w) := by
  unfold pairFiveCritical pairFiveShift pairFiveY
  field_simp [hw]
  ring

lemma pairFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiveY w = (1 - w) ^ 2 / w := by
  unfold pairFiveY
  field_simp [hw]
  ring

lemma pairFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiveY w := by
  rw [pairFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical quintic is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiveShift : StrictMonoOn pairFiveShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  have hbpos : 0 < b := ha.trans_lt hab
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFiveShift
  nlinarith

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairFiveY : StrictAntiOn pairFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiveY a - pairFiveY b := by
    rw [show pairFiveY a - pairFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiveCritical r = 0) : pairFiveShift (pairFiveY r) = 0 := by
  have hmul : r ^ 5 * pairFiveShift (pairFiveY r) = 0 := by
    rw [← pairFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 5 hr.ne')

lemma pairFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiveCritical r₀ = 0) : 0 < pairFiveCritical w := by
  have hy : pairFiveY r₀ < pairFiveY w :=
    strictAntiOn_pairFiveY hw hr₀ h
  have hs : pairFiveShift (pairFiveY r₀) < pairFiveShift (pairFiveY w) :=
    strictMonoOn_pairFiveShift (pairFiveY_nonneg hr₀.1) (pairFiveY_nonneg hw.1) hy
  rw [pairFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 5) hs

lemma pairFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiveCritical r₀ = 0) : pairFiveCritical w < 0 := by
  have hy : pairFiveY w < pairFiveY r₀ :=
    strictAntiOn_pairFiveY hr₀ hw h
  have hs : pairFiveShift (pairFiveY w) < pairFiveShift (pairFiveY r₀) :=
    strictMonoOn_pairFiveShift (pairFiveY_nonneg hw.1) (pairFiveY_nonneg hr₀.1) hy
  rw [pairFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 5) hs

lemma deriv_pairFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiveCritical r₀ = 0) : 0 < deriv pairFiveU w := by
  rw [(hasDerivAt_pairFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 3)
      (pairFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiveDen_pos hw.1.le))

lemma deriv_pairFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiveCritical r₀ = 0) : deriv pairFiveU w < 0 := by
  rw [(hasDerivAt_pairFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 3)
      (pairFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFiveCritical_root :
    ∃ r ∈ Ioo pairFiveLower pairFiveUpper, pairFiveCritical r = 0 := by
  have hcont : ContinuousOn pairFiveCritical (Icc pairFiveLower pairFiveUpper) := by
    unfold pairFiveCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairFiveCritical pairFiveLower)
      (-pairFiveCritical pairFiveUpper) := by
    constructor <;> norm_num [pairFiveCritical, pairFiveLower, pairFiveUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiveLower, pairFiveUpper] : pairFiveLower ≤ pairFiveUpper)
    hcont.neg hzero
  have hroot : pairFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairFiveCritical pairFiveLower ≠ 0 := by
    norm_num [pairFiveCritical, pairFiveLower]
  have hupne : pairFiveCritical pairFiveUpper ≠ 0 := by
    norm_num [pairFiveCritical, pairFiveUpper]
  have hrlow : r ≠ pairFiveLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairFiveUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻¹⁵`. -/
theorem exists_pairFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiveLower pairFiveUpper,
      pairFiveCritical r₀ = 0 ∧
      IsMaxOn pairFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiveU w < pairFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairFiveLower] : (0 : ℝ) < pairFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiveCapU : ℝ :=
  pairFiveNum pairFiveUpper / pairFiveDen pairFiveLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiveWitnessValue : ℝ := 2 * pairFiveU pairFiveLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiveCap : ℝ := 2 * pairFiveCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairFiveWitnessValueFrac : ℝ :=
  1430199933815358615269476045471933528270549302116786586951557209823503635386651557479690533038301232643824857539255328038424621 /
    1194313721570772081427499772996484786780929890447106902258471749722017164613348442520309466961698767356175142460744671961575379

/-- The cap as an explicit rational fraction. -/
noncomputable def pairFiveCapFrac : ℝ :=
  1430199933815361942543344682374296174271656128015924270430348549604601859778651557479690533038301232643824857539255328038424621 /
    1194313721570772081427499772996484786780929890447106902258471749722017164613348442520309466961698767356175142460744671961575379

lemma pairFiveWitnessValue_eq_frac :
    pairFiveWitnessValue = pairFiveWitnessValueFrac := by
  norm_num [pairFiveWitnessValue, pairFiveWitnessValueFrac, pairFiveU,
    pairFiveNum, pairFiveDen, pairFiveLower]

lemma pairFiveCap_eq_frac :
    pairFiveCap = pairFiveCapFrac := by
  norm_num [pairFiveCap, pairFiveCapFrac, pairFiveCapU,
    pairFiveNum, pairFiveDen, pairFiveLower, pairFiveUpper]

lemma pairFive_root_interval_width :
    pairFiveUpper - pairFiveLower = 1 / 1000000000000000 := by
  norm_num [pairFiveLower, pairFiveUpper]

lemma monotoneOn_pairFiveNum : MonotoneOn pairFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiveNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 3) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiveDen a ≤ pairFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiveDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiveLower pairFiveUpper,
      pairFiveCritical r₀ = 0 ∧
      IsMaxOn pairFiveU (Icc 0 1) r₀ ∧
      pairFiveWitnessValue < 2 * pairFiveU r₀ - 1 ∧
      2 * pairFiveU r₀ - 1 ≤ pairFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiveLower] : (0 : ℝ) ≤ pairFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiveUpper] : pairFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiveLower
      (by constructor <;> norm_num [pairFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiveWitnessValue]
    linarith
  · have hN : pairFiveNum r₀ ≤ pairFiveNum pairFiveUpper :=
      monotoneOn_pairFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiveUpper]) hr₀.2.le
    have hD : pairFiveDen pairFiveLower ≤ pairFiveDen r₀ :=
      pairFiveDen_mono (by norm_num [pairFiveLower]) hr₀.1.le
    have hDr : 0 < pairFiveDen r₀ := pairFiveDen_pos hr₀0
    have hDl : 0 < pairFiveDen pairFiveLower :=
      pairFiveDen_pos (by norm_num [pairFiveLower])
    have hNu : 0 ≤ pairFiveNum pairFiveUpper := by
      norm_num [pairFiveNum, pairFiveUpper]
    have hvalue : pairFiveU r₀ ≤ pairFiveCapU := by
      unfold pairFiveU pairFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiveCap]
    linarith

lemma pairFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiveU w ≤ pairFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFive_maximizer_value_bounds
  have h := hmax hw
  change pairFiveU w ≤ pairFiveU r₀ at h
  dsimp [pairFiveCap] at hup
  dsimp [pairFiveCapU] at hup ⊢
  linarith

lemma one_le_pairFiveCap : (1 : ℝ) ≤ pairFiveCap := by
  rw [pairFiveCap_eq_frac]
  norm_num [pairFiveCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_four_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiveU w) : pairValue 4 w = 2 * pairFiveU w - 1 := by
  have hlower := pairU_lower (s := 4) (w := w) (by norm_num) hw hw1
  rw [pairFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_four_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiveU w ≤ 1) : pairValue 4 w = 1 := by
  have hlower := pairU_lower (s := 4) (w := w) (by norm_num) hw hw1
  rw [pairFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-five two-action scalar value is at most the cap. -/
lemma pairValue_four_le_pairFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 4 w ≤ pairFiveCap := by
  have huCap : pairFiveU w ≤ pairFiveCapU :=
    pairFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiveU w
  · rw [pairValue_four_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiveCap]
    linarith
  · rw [pairValue_four_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiveCap

lemma one_le_pairFiveU_lower : 1 ≤ pairFiveU pairFiveLower := by
  norm_num [pairFiveU, pairFiveNum, pairFiveDen, pairFiveLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_four_lower_eq_witness :
    pairValue 4 pairFiveLower = pairFiveWitnessValue := by
  rw [pairValue_four_eq_two_mul_sub_one
    (by norm_num [pairFiveLower]) (by norm_num [pairFiveLower])
    one_le_pairFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiveWitnessValue_le_sharpMenuConstant :
    pairFiveWitnessValue ≤ sharpMenuConstant 2 5 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 5) (w := pairFiveLower)
    (by norm_num) (by norm_num [pairFiveLower]) (by norm_num [pairFiveLower])
  have hsub : (5 : ℝ) - 1 = 4 := by norm_num
  rw [hsub, pairValue_four_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_five_le_pairFiveCap :
    sharpMenuConstant 2 5 ≤ pairFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 5)]
  apply csSup_le (fixedPairValueSet_nonempty 5)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (5 : ℝ) - 1 = 4 := by norm_num
  rw [hsub]
  exact pairValue_four_le_pairFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-five menus. -/
lemma universalMenuBound_two_five_pairFiveCap :
    UniversalMenuBound 2 5 pairFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_five_le_pairFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_five_pairFiveCap :
    MenuMeanBound (Fin 2) 2 5 pairFiveCap :=
  universalMenuBound_two_five_pairFiveCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_five_pairFiveCapFrac :
    UniversalMenuBound 2 5 pairFiveCapFrac := by
  rw [← pairFiveCap_eq_frac]
  exact universalMenuBound_two_five_pairFiveCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_five_pairFiveCapFrac :
    MenuMeanBound (Fin 2) 2 5 pairFiveCapFrac :=
  universalMenuBound_two_five_pairFiveCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-five sharp constant. -/
theorem sharpMenuConstant_two_five_bracket :
    pairFiveWitnessValue ≤ sharpMenuConstant 2 5 ∧
      sharpMenuConstant 2 5 ≤ pairFiveCap :=
  ⟨pairFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_five_le_pairFiveCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_five_bracket_frac :
    pairFiveWitnessValueFrac ≤ sharpMenuConstant 2 5 ∧
      sharpMenuConstant 2 5 ≤ pairFiveCapFrac := by
  rw [← pairFiveWitnessValue_eq_frac, ← pairFiveCap_eq_frac]
  exact sharpMenuConstant_two_five_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairFive_bracket_width_certificate :
    0 < pairFiveCap - pairFiveWitnessValue ∧
      pairFiveCap - pairFiveWitnessValue < 1 / 1000000000000 := by
  rw [pairFiveCap_eq_frac, pairFiveWitnessValue_eq_frac]
  constructor <;> norm_num [pairFiveCapFrac, pairFiveWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionFiveTightM1
