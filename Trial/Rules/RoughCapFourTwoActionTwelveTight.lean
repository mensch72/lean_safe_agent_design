import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twelve bracket

At exponent twelve the fixed-pair scalar value is `pairValue 11 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 12w¹¹ - 11w¹²) / ((1 + w¹¹) * (1 + w¹²))`.  The derivative numerator
is `w¹⁰ * Q w`, where `Q` is palindromic of degree twenty-four.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹² * (121y¹² + 2760y¹¹ + 27324y¹⁰ + 153824y⁹ + 541926y⁸ + 1238688y⁷ + 1841840y⁶ + 1736592y⁵ + 976833y⁴ + 289432y³ + 33396y² - 92)`
reduces the sign classification to a strictly increasing degree-twelve polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwelveM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twelve two-action first coefficient. -/
noncomputable def pairTwelveNum (w : ℝ) : ℝ := 1 + 12 * w ^ 11 - 11 * w ^ 12

/-- Denominator of the fixed exponent-twelve two-action first coefficient. -/
noncomputable def pairTwelveDen (w : ℝ) : ℝ := (1 + w ^ 11) * (1 + w ^ 12)

/-- The first coefficient at `pairU 11 w`, as a rational function. -/
noncomputable def pairTwelveU (w : ℝ) : ℝ := pairTwelveNum w / pairTwelveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwelveCritical (w : ℝ) : ℝ :=
  121 * w ^ 24 - 144 * w ^ 23 - 46 * w ^ 12 - 144 * w + 121

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwelveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twelve polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwelveShift (y : ℝ) : ℝ :=
  121 * y ^ 12 + 2760 * y ^ 11 + 27324 * y ^ 10 + 153824 * y ^ 9 +
    541926 * y ^ 8 + 1238688 * y ^ 7 + 1841840 * y ^ 6 + 1736592 * y ^ 5 +
    976833 * y ^ 4 + 289432 * y ^ 3 + 33396 * y ^ 2 - 92

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwelveLower : ℝ :=
  811580763243785 / 1000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwelveUpper : ℝ :=
  811580763243786 / 1000000000000000

lemma pairTwelveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwelveDen w := by
  unfold pairTwelveDen
  positivity

lemma pairTwelveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 11 w = pairTwelveU w := by
  unfold pairU pairTwelveU pairTwelveNum pairTwelveDen
  norm_num [Real.rpow_natCast]
  have h₁₁ : (1 + w ^ 11 : ℝ) ≠ 0 := by positivity
  have h₁₂ : (1 + w ^ 12 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₁, h₁₂]
  ring

lemma hasDerivAt_pairTwelveNum (w : ℝ) :
    HasDerivAt pairTwelveNum (132 * w ^ 10 - 132 * w ^ 11) w := by
  unfold pairTwelveNum
  convert (((hasDerivAt_pow 11 w).const_mul 12).sub
    ((hasDerivAt_pow 12 w).const_mul 11) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwelveDen (w : ℝ) :
    HasDerivAt pairTwelveDen (w ^ 10 * (11 + 12 * w + 23 * w ^ 12)) w := by
  unfold pairTwelveDen
  convert ((hasDerivAt_pow 11 w).add_const 1).mul
    ((hasDerivAt_pow 12 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwelveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwelveU (w ^ 10 * pairTwelveCritical w / (pairTwelveDen w) ^ 2) w := by
  have hD := (pairTwelveDen_pos hw).ne'
  unfold pairTwelveU
  convert (hasDerivAt_pairTwelveNum w).div (hasDerivAt_pairTwelveDen w) hD using 1
  unfold pairTwelveCritical pairTwelveNum pairTwelveDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwelveU : ContinuousOn pairTwelveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwelveU hw.1).continuousAt.continuousWithinAt

lemma pairTwelveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwelveCritical w = w ^ 12 * pairTwelveShift (pairTwelveY w) := by
  unfold pairTwelveCritical pairTwelveShift pairTwelveY
  field_simp [hw]
  ring

lemma pairTwelveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwelveY w = (1 - w) ^ 2 / w := by
  unfold pairTwelveY
  field_simp [hw]
  ring

lemma pairTwelveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwelveY w := by
  rw [pairTwelveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwelveShift : StrictMonoOn pairTwelveShift (Ici 0) := by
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
  unfold pairTwelveShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwelveY : StrictAntiOn pairTwelveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwelveY a - pairTwelveY b := by
    rw [show pairTwelveY a - pairTwelveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwelveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwelveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwelveCritical r = 0) : pairTwelveShift (pairTwelveY r) = 0 := by
  have hmul : r ^ 12 * pairTwelveShift (pairTwelveY r) = 0 := by
    rw [← pairTwelveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 12 hr.ne')

lemma pairTwelveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwelveCritical r₀ = 0) : 0 < pairTwelveCritical w := by
  have hy : pairTwelveY r₀ < pairTwelveY w :=
    strictAntiOn_pairTwelveY hw hr₀ h
  have hs : pairTwelveShift (pairTwelveY r₀) < pairTwelveShift (pairTwelveY w) :=
    strictMonoOn_pairTwelveShift (pairTwelveY_nonneg hr₀.1) (pairTwelveY_nonneg hw.1) hy
  rw [pairTwelveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwelveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 12) hs

lemma pairTwelveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwelveCritical r₀ = 0) : pairTwelveCritical w < 0 := by
  have hy : pairTwelveY w < pairTwelveY r₀ :=
    strictAntiOn_pairTwelveY hr₀ hw h
  have hs : pairTwelveShift (pairTwelveY w) < pairTwelveShift (pairTwelveY r₀) :=
    strictMonoOn_pairTwelveShift (pairTwelveY_nonneg hw.1) (pairTwelveY_nonneg hr₀.1) hy
  rw [pairTwelveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwelveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 12) hs

lemma deriv_pairTwelveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwelveCritical r₀ = 0) : 0 < deriv pairTwelveU w := by
  rw [(hasDerivAt_pairTwelveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 10)
      (pairTwelveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwelveDen_pos hw.1.le))

lemma deriv_pairTwelveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwelveCritical r₀ = 0) : deriv pairTwelveU w < 0 := by
  rw [(hasDerivAt_pairTwelveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 10)
      (pairTwelveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwelveDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwelveCritical_root :
    ∃ r ∈ Ioo pairTwelveLower pairTwelveUpper, pairTwelveCritical r = 0 := by
  have hcont : ContinuousOn pairTwelveCritical (Icc pairTwelveLower pairTwelveUpper) := by
    unfold pairTwelveCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwelveCritical pairTwelveLower)
      (-pairTwelveCritical pairTwelveUpper) := by
    constructor <;> norm_num [pairTwelveCritical, pairTwelveLower, pairTwelveUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwelveLower, pairTwelveUpper] : pairTwelveLower ≤ pairTwelveUpper)
    hcont.neg hzero
  have hroot : pairTwelveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwelveCritical pairTwelveLower ≠ 0 := by
    norm_num [pairTwelveCritical, pairTwelveLower]
  have hupne : pairTwelveCritical pairTwelveUpper ≠ 0 := by
    norm_num [pairTwelveCritical, pairTwelveUpper]
  have hrlow : r ≠ pairTwelveLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwelveUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwelve_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwelveLower pairTwelveUpper,
      pairTwelveCritical r₀ = 0 ∧
      IsMaxOn pairTwelveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwelveU w < pairTwelveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwelveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairTwelveLower] : (0 : ℝ) < pairTwelveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwelveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwelveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwelveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwelveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwelveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwelveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwelveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwelveCapU : ℝ :=
  pairTwelveNum pairTwelveUpper / pairTwelveDen pairTwelveLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwelveWitnessValue : ℝ := 2 * pairTwelveU pairTwelveLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwelveCap : ℝ := 2 * pairTwelveCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwelveWitnessValueFrac : ℝ :=
  119772579569755389603442542854203085987562217449129582883304434978167000586761278074405321313407488187666671723684421049551648768536248041217275041297458903167407835894583382066220745300610900389021724437877649790475601171579454108380210815771534571766074170809115041163033284917295117810610179733987517253860340321135849937379907 / 99864863390348565056243267129329043908786150178865491433210911913954535342654210818822727479666576190295316264011676564208993599489176326448917451672163437137039268265602535373779254699389099610978275562122350209524398828420545891619789184228465428233925829190884958836966715082704882189389820266012482746139659678864150062620093

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwelveCapFrac : ℝ :=
  119772579569755906896336017024346263824485368760574518419429697460343896425245239556076780272864468243279054493386395235230594864275169807876129195641944465929664858425705450106160178731650900389021724437877649790475601171579454108380210815771534571766074170809115041163033284917295117810610179733987517253860340321135849937379907 / 99864863390348565056243267129329043908786150178865491433210911913954535342654210818822727479666576190295316264011676564208993599489176326448917451672163437137039268265602535373779254699389099610978275562122350209524398828420545891619789184228465428233925829190884958836966715082704882189389820266012482746139659678864150062620093

lemma pairTwelveWitnessValue_eq_frac :
    pairTwelveWitnessValue = pairTwelveWitnessValueFrac := by
  norm_num [pairTwelveWitnessValue, pairTwelveWitnessValueFrac, pairTwelveU,
    pairTwelveNum, pairTwelveDen, pairTwelveLower]

lemma pairTwelveCap_eq_frac :
    pairTwelveCap = pairTwelveCapFrac := by
  norm_num [pairTwelveCap, pairTwelveCapFrac, pairTwelveCapU,
    pairTwelveNum, pairTwelveDen, pairTwelveLower, pairTwelveUpper]

lemma pairTwelve_root_interval_width :
    pairTwelveUpper - pairTwelveLower < 1 / 100000000000000 := by
  norm_num [pairTwelveLower, pairTwelveUpper]

lemma monotoneOn_pairTwelveNum : MonotoneOn pairTwelveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwelveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwelveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwelveNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 10) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwelveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwelveDen a ≤ pairTwelveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwelveDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwelve_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwelveLower pairTwelveUpper,
      pairTwelveCritical r₀ = 0 ∧
      IsMaxOn pairTwelveU (Icc 0 1) r₀ ∧
      pairTwelveWitnessValue < 2 * pairTwelveU r₀ - 1 ∧
      2 * pairTwelveU r₀ - 1 ≤ pairTwelveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwelve_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwelveLower] : (0 : ℝ) ≤ pairTwelveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwelveUpper] : pairTwelveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwelveLower
      (by constructor <;> norm_num [pairTwelveLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwelveWitnessValue]
    linarith
  · have hN : pairTwelveNum r₀ ≤ pairTwelveNum pairTwelveUpper :=
      monotoneOn_pairTwelveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwelveUpper]) hr₀.2.le
    have hD : pairTwelveDen pairTwelveLower ≤ pairTwelveDen r₀ :=
      pairTwelveDen_mono (by norm_num [pairTwelveLower]) hr₀.1.le
    have hDr : 0 < pairTwelveDen r₀ := pairTwelveDen_pos hr₀0
    have hDl : 0 < pairTwelveDen pairTwelveLower :=
      pairTwelveDen_pos (by norm_num [pairTwelveLower])
    have hNu : 0 ≤ pairTwelveNum pairTwelveUpper := by
      norm_num [pairTwelveNum, pairTwelveUpper]
    have hvalue : pairTwelveU r₀ ≤ pairTwelveCapU := by
      unfold pairTwelveU pairTwelveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwelveCap]
    linarith

lemma pairTwelveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwelveU w ≤ pairTwelveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwelve_maximizer_value_bounds
  have h := hmax hw
  change pairTwelveU w ≤ pairTwelveU r₀ at h
  dsimp [pairTwelveCap] at hup
  dsimp [pairTwelveCapU] at hup ⊢
  linarith

lemma one_le_pairTwelveCap : (1 : ℝ) ≤ pairTwelveCap := by
  rw [pairTwelveCap_eq_frac]
  norm_num [pairTwelveCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eleven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwelveU w) : pairValue 11 w = 2 * pairTwelveU w - 1 := by
  have hlower := pairU_lower (s := 11) (w := w) (by norm_num) hw hw1
  rw [pairTwelveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwelveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwelveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwelveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eleven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwelveU w ≤ 1) : pairValue 11 w = 1 := by
  have hlower := pairU_lower (s := 11) (w := w) (by norm_num) hw hw1
  rw [pairTwelveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwelveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwelveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twelve two-action scalar value is at most the cap. -/
lemma pairValue_eleven_le_pairTwelveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 11 w ≤ pairTwelveCap := by
  have huCap : pairTwelveU w ≤ pairTwelveCapU :=
    pairTwelveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwelveU w
  · rw [pairValue_eleven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwelveCap]
    linarith
  · rw [pairValue_eleven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwelveCap

lemma one_le_pairTwelveU_lower : 1 ≤ pairTwelveU pairTwelveLower := by
  norm_num [pairTwelveU, pairTwelveNum, pairTwelveDen, pairTwelveLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_eleven_lower_eq_witness :
    pairValue 11 pairTwelveLower = pairTwelveWitnessValue := by
  rw [pairValue_eleven_eq_two_mul_sub_one
    (by norm_num [pairTwelveLower]) (by norm_num [pairTwelveLower])
    one_le_pairTwelveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwelveWitnessValue_le_sharpMenuConstant :
    pairTwelveWitnessValue ≤ sharpMenuConstant 2 12 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 12) (w := pairTwelveLower)
    (by norm_num) (by norm_num [pairTwelveLower]) (by norm_num [pairTwelveLower])
  have hsub : (12 : ℝ) - 1 = 11 := by norm_num
  rw [hsub, pairValue_eleven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twelve_le_pairTwelveCap :
    sharpMenuConstant 2 12 ≤ pairTwelveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 12)]
  apply csSup_le (fixedPairValueSet_nonempty 12)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (12 : ℝ) - 1 = 11 := by norm_num
  rw [hsub]
  exact pairValue_eleven_le_pairTwelveCap hw hw1

/-- The cap is universally admissible for two-action exponent-twelve menus. -/
lemma universalMenuBound_two_twelve_pairTwelveCap :
    UniversalMenuBound 2 12 pairTwelveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twelve_le_pairTwelveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twelve_pairTwelveCap :
    MenuMeanBound (Fin 2) 2 12 pairTwelveCap :=
  universalMenuBound_two_twelve_pairTwelveCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twelve_pairTwelveCapFrac :
    UniversalMenuBound 2 12 pairTwelveCapFrac := by
  rw [← pairTwelveCap_eq_frac]
  exact universalMenuBound_two_twelve_pairTwelveCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twelve_pairTwelveCapFrac :
    MenuMeanBound (Fin 2) 2 12 pairTwelveCapFrac :=
  universalMenuBound_two_twelve_pairTwelveCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twelve sharp constant. -/
theorem sharpMenuConstant_two_twelve_bracket :
    pairTwelveWitnessValue ≤ sharpMenuConstant 2 12 ∧
      sharpMenuConstant 2 12 ≤ pairTwelveCap :=
  ⟨pairTwelveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twelve_le_pairTwelveCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twelve_bracket_frac :
    pairTwelveWitnessValueFrac ≤ sharpMenuConstant 2 12 ∧
      sharpMenuConstant 2 12 ≤ pairTwelveCapFrac := by
  rw [← pairTwelveWitnessValue_eq_frac, ← pairTwelveCap_eq_frac]
  exact sharpMenuConstant_two_twelve_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwelve_bracket_width_certificate :
    0 < pairTwelveCap - pairTwelveWitnessValue ∧
      pairTwelveCap - pairTwelveWitnessValue < 1 / 1000000000000 := by
  rw [pairTwelveCap_eq_frac, pairTwelveWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwelveCapFrac, pairTwelveWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁴`. -/
lemma pairTwelve_bracket_width_certificate_1e14 :
    0 < pairTwelveCap - pairTwelveWitnessValue ∧
      pairTwelveCap - pairTwelveWitnessValue < 1 / 100000000000000 := by
  rw [pairTwelveCap_eq_frac, pairTwelveWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwelveCapFrac, pairTwelveWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwelveM5
