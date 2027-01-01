import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-seven bracket

At exponent seven the fixed-pair scalar value is `pairValue 6 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 7w⁶ - 6w⁷) / ((1 + w⁶) * (1 + w⁷))`.  The derivative numerator
is `w⁵ * Q w`, where `Q` is palindromic of degree fourteen.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁷ * (36y⁷ + 455y⁶ + 2184y⁵ + 4914y⁴ + 5096y³ + 1911y² - 52)`
reduces the sign classification to a strictly increasing septic and a
strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSevenTightM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seven two-action first coefficient. -/
noncomputable def pairSevenNum (w : ℝ) : ℝ := 1 + 7 * w ^ 6 - 6 * w ^ 7

/-- Denominator of the fixed exponent-seven two-action first coefficient. -/
noncomputable def pairSevenDen (w : ℝ) : ℝ := (1 + w ^ 6) * (1 + w ^ 7)

/-- The first coefficient at `pairU 6 w`, as a rational function. -/
noncomputable def pairSevenU (w : ℝ) : ℝ := pairSevenNum w / pairSevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSevenCritical (w : ℝ) : ℝ :=
  36 * w ^ 14 - 49 * w ^ 13 - 26 * w ^ 7 - 49 * w + 36

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted septic after using the palindromic critical polynomial. -/
noncomputable def pairSevenShift (y : ℝ) : ℝ :=
  36 * y ^ 7 + 455 * y ^ 6 + 2184 * y ^ 5 + 4914 * y ^ 4 + 5096 * y ^ 3 +
    1911 * y ^ 2 - 52

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSevenLower : ℝ :=
  69082936226941 / 100000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSevenUpper : ℝ :=
  34541468113471 / 50000000000000

lemma pairSevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSevenDen w := by
  unfold pairSevenDen
  positivity

lemma pairSevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 6 w = pairSevenU w := by
  unfold pairU pairSevenU pairSevenNum pairSevenDen
  norm_num [Real.rpow_natCast]
  have h₆ : (1 + w ^ 6 : ℝ) ≠ 0 := by positivity
  have h₇ : (1 + w ^ 7 : ℝ) ≠ 0 := by positivity
  field_simp [h₆, h₇]
  ring

lemma hasDerivAt_pairSevenNum (w : ℝ) :
    HasDerivAt pairSevenNum (42 * w ^ 5 - 42 * w ^ 6) w := by
  unfold pairSevenNum
  convert (((hasDerivAt_pow 6 w).const_mul 7).sub
    ((hasDerivAt_pow 7 w).const_mul 6) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSevenDen (w : ℝ) :
    HasDerivAt pairSevenDen (w ^ 5 * (13 * w ^ 7 + 7 * w + 6)) w := by
  unfold pairSevenDen
  convert ((hasDerivAt_pow 6 w).add_const 1).mul
    ((hasDerivAt_pow 7 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSevenU (w ^ 5 * pairSevenCritical w / (pairSevenDen w) ^ 2) w := by
  have hD := (pairSevenDen_pos hw).ne'
  unfold pairSevenU
  convert (hasDerivAt_pairSevenNum w).div (hasDerivAt_pairSevenDen w) hD using 1
  unfold pairSevenCritical pairSevenNum pairSevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairSevenU : ContinuousOn pairSevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSevenU hw.1).continuousAt.continuousWithinAt

lemma pairSevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSevenCritical w = w ^ 7 * pairSevenShift (pairSevenY w) := by
  unfold pairSevenCritical pairSevenShift pairSevenY
  field_simp [hw]
  ring

lemma pairSevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSevenY w = (1 - w) ^ 2 / w := by
  unfold pairSevenY
  field_simp [hw]
  ring

lemma pairSevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSevenY w := by
  rw [pairSevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical septic is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSevenShift : StrictMonoOn pairSevenShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₆ : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₇ : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSevenShift
  nlinarith

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairSevenY : StrictAntiOn pairSevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSevenY a - pairSevenY b := by
    rw [show pairSevenY a - pairSevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSevenCritical r = 0) : pairSevenShift (pairSevenY r) = 0 := by
  have hmul : r ^ 7 * pairSevenShift (pairSevenY r) = 0 := by
    rw [← pairSevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 7 hr.ne')

lemma pairSevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSevenCritical r₀ = 0) : 0 < pairSevenCritical w := by
  have hy : pairSevenY r₀ < pairSevenY w :=
    strictAntiOn_pairSevenY hw hr₀ h
  have hs : pairSevenShift (pairSevenY r₀) < pairSevenShift (pairSevenY w) :=
    strictMonoOn_pairSevenShift (pairSevenY_nonneg hr₀.1) (pairSevenY_nonneg hw.1) hy
  rw [pairSevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 7) hs

lemma pairSevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSevenCritical r₀ = 0) : pairSevenCritical w < 0 := by
  have hy : pairSevenY w < pairSevenY r₀ :=
    strictAntiOn_pairSevenY hr₀ hw h
  have hs : pairSevenShift (pairSevenY w) < pairSevenShift (pairSevenY r₀) :=
    strictMonoOn_pairSevenShift (pairSevenY_nonneg hw.1) (pairSevenY_nonneg hr₀.1) hy
  rw [pairSevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 7) hs

lemma deriv_pairSevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSevenCritical r₀ = 0) : 0 < deriv pairSevenU w := by
  rw [(hasDerivAt_pairSevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 5)
      (pairSevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSevenDen_pos hw.1.le))

lemma deriv_pairSevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSevenCritical r₀ = 0) : deriv pairSevenU w < 0 := by
  rw [(hasDerivAt_pairSevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 5)
      (pairSevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSevenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairSevenCritical_root :
    ∃ r ∈ Ioo pairSevenLower pairSevenUpper, pairSevenCritical r = 0 := by
  have hcont : ContinuousOn pairSevenCritical (Icc pairSevenLower pairSevenUpper) := by
    unfold pairSevenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairSevenCritical pairSevenLower)
      (-pairSevenCritical pairSevenUpper) := by
    constructor <;> norm_num [pairSevenCritical, pairSevenLower, pairSevenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSevenLower, pairSevenUpper] : pairSevenLower ≤ pairSevenUpper)
    hcont.neg hzero
  have hroot : pairSevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairSevenCritical pairSevenLower ≠ 0 := by
    norm_num [pairSevenCritical, pairSevenLower]
  have hupne : pairSevenCritical pairSevenUpper ≠ 0 := by
    norm_num [pairSevenCritical, pairSevenUpper]
  have hrlow : r ≠ pairSevenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairSevenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻¹⁴`. -/
theorem exists_pairSeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSevenLower pairSevenUpper,
      pairSevenCritical r₀ = 0 ∧
      IsMaxOn pairSevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSevenU w < pairSevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairSevenLower] : (0 : ℝ) < pairSevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSevenCapU : ℝ :=
  pairSevenNum pairSevenUpper / pairSevenDen pairSevenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSevenWitnessValue : ℝ := 2 * pairSevenU pairSevenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSevenCap : ℝ := 2 * pairSevenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairSevenWitnessValueFrac : ℝ :=
  142872173922424661762982132710168417898511769953257157118491311638312894438874134771533561804671700215437207604163367785572794898375096431460100747826406020314400388651302778564464979 /
    119195355828140627470060025424105167619289869186721080199369547965484223235132757448724939654558127784562792395836632214427205101624903568539899252173593979685599611348697221435535021

/-- The cap as an explicit rational fraction. -/
noncomputable def pairSevenCapFrac : ℝ :=
  142872173922428748074466547489552296304728516111715091873474751174939323156144565395711863814460496215437207604163367785572794898375096431460100747826406020314400388651302778564464979 /
    119195355828140627470060025424105167619289869186721080199369547965484223235132757448724939654558127784562792395836632214427205101624903568539899252173593979685599611348697221435535021

lemma pairSevenWitnessValue_eq_frac :
    pairSevenWitnessValue = pairSevenWitnessValueFrac := by
  norm_num [pairSevenWitnessValue, pairSevenWitnessValueFrac, pairSevenU,
    pairSevenNum, pairSevenDen, pairSevenLower]

lemma pairSevenCap_eq_frac :
    pairSevenCap = pairSevenCapFrac := by
  norm_num [pairSevenCap, pairSevenCapFrac, pairSevenCapU,
    pairSevenNum, pairSevenDen, pairSevenLower, pairSevenUpper]

lemma pairSeven_root_interval_width :
    pairSevenUpper - pairSevenLower = 1 / 100000000000000 := by
  norm_num [pairSevenLower, pairSevenUpper]

lemma monotoneOn_pairSevenNum : MonotoneOn pairSevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSevenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 5) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairSevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSevenDen a ≤ pairSevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSevenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSevenLower pairSevenUpper,
      pairSevenCritical r₀ = 0 ∧
      IsMaxOn pairSevenU (Icc 0 1) r₀ ∧
      pairSevenWitnessValue < 2 * pairSevenU r₀ - 1 ∧
      2 * pairSevenU r₀ - 1 ≤ pairSevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSevenLower] : (0 : ℝ) ≤ pairSevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSevenUpper] : pairSevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSevenLower
      (by constructor <;> norm_num [pairSevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairSevenWitnessValue]
    linarith
  · have hN : pairSevenNum r₀ ≤ pairSevenNum pairSevenUpper :=
      monotoneOn_pairSevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSevenUpper]) hr₀.2.le
    have hD : pairSevenDen pairSevenLower ≤ pairSevenDen r₀ :=
      pairSevenDen_mono (by norm_num [pairSevenLower]) hr₀.1.le
    have hDr : 0 < pairSevenDen r₀ := pairSevenDen_pos hr₀0
    have hDl : 0 < pairSevenDen pairSevenLower :=
      pairSevenDen_pos (by norm_num [pairSevenLower])
    have hNu : 0 ≤ pairSevenNum pairSevenUpper := by
      norm_num [pairSevenNum, pairSevenUpper]
    have hvalue : pairSevenU r₀ ≤ pairSevenCapU := by
      unfold pairSevenU pairSevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSevenCap]
    linarith

lemma pairSevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSevenU w ≤ pairSevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeven_maximizer_value_bounds
  have h := hmax hw
  change pairSevenU w ≤ pairSevenU r₀ at h
  dsimp [pairSevenCap] at hup
  dsimp [pairSevenCapU] at hup ⊢
  linarith

lemma one_le_pairSevenCap : (1 : ℝ) ≤ pairSevenCap := by
  rw [pairSevenCap_eq_frac]
  norm_num [pairSevenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_six_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSevenU w) : pairValue 6 w = 2 * pairSevenU w - 1 := by
  have hlower := pairU_lower (s := 6) (w := w) (by norm_num) hw hw1
  rw [pairSevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_six_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSevenU w ≤ 1) : pairValue 6 w = 1 := by
  have hlower := pairU_lower (s := 6) (w := w) (by norm_num) hw hw1
  rw [pairSevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seven two-action scalar value is at most the cap. -/
lemma pairValue_six_le_pairSevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 6 w ≤ pairSevenCap := by
  have huCap : pairSevenU w ≤ pairSevenCapU :=
    pairSevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSevenU w
  · rw [pairValue_six_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSevenCap]
    linarith
  · rw [pairValue_six_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSevenCap

lemma one_le_pairSevenU_lower : 1 ≤ pairSevenU pairSevenLower := by
  norm_num [pairSevenU, pairSevenNum, pairSevenDen, pairSevenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_six_lower_eq_witness :
    pairValue 6 pairSevenLower = pairSevenWitnessValue := by
  rw [pairValue_six_eq_two_mul_sub_one
    (by norm_num [pairSevenLower]) (by norm_num [pairSevenLower])
    one_le_pairSevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSevenWitnessValue_le_sharpMenuConstant :
    pairSevenWitnessValue ≤ sharpMenuConstant 2 7 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 7) (w := pairSevenLower)
    (by norm_num) (by norm_num [pairSevenLower]) (by norm_num [pairSevenLower])
  have hsub : (7 : ℝ) - 1 = 6 := by norm_num
  rw [hsub, pairValue_six_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seven_le_pairSevenCap :
    sharpMenuConstant 2 7 ≤ pairSevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 7)]
  apply csSup_le (fixedPairValueSet_nonempty 7)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (7 : ℝ) - 1 = 6 := by norm_num
  rw [hsub]
  exact pairValue_six_le_pairSevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-seven menus. -/
lemma universalMenuBound_two_seven_pairSevenCap :
    UniversalMenuBound 2 7 pairSevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seven_le_pairSevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seven_pairSevenCap :
    MenuMeanBound (Fin 2) 2 7 pairSevenCap :=
  universalMenuBound_two_seven_pairSevenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_seven_pairSevenCapFrac :
    UniversalMenuBound 2 7 pairSevenCapFrac := by
  rw [← pairSevenCap_eq_frac]
  exact universalMenuBound_two_seven_pairSevenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seven_pairSevenCapFrac :
    MenuMeanBound (Fin 2) 2 7 pairSevenCapFrac :=
  universalMenuBound_two_seven_pairSevenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-seven sharp constant. -/
theorem sharpMenuConstant_two_seven_bracket :
    pairSevenWitnessValue ≤ sharpMenuConstant 2 7 ∧
      sharpMenuConstant 2 7 ≤ pairSevenCap :=
  ⟨pairSevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seven_le_pairSevenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_seven_bracket_frac :
    pairSevenWitnessValueFrac ≤ sharpMenuConstant 2 7 ∧
      sharpMenuConstant 2 7 ≤ pairSevenCapFrac := by
  rw [← pairSevenWitnessValue_eq_frac, ← pairSevenCap_eq_frac]
  exact sharpMenuConstant_two_seven_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairSeven_bracket_width_certificate :
    0 < pairSevenCap - pairSevenWitnessValue ∧
      pairSevenCap - pairSevenWitnessValue < 1 / 1000000000000 := by
  rw [pairSevenCap_eq_frac, pairSevenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSevenCapFrac, pairSevenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionSevenTightM1
