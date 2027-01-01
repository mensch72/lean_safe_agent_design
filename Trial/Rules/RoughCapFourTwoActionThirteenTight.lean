import Trial.Rules.RoughCapFourTwoActionTwelveTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-thirteen bracket

At exponent thirteen the fixed-pair scalar value is `pairValue 12 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 13w¹² - 12w¹³) / ((1 + w¹²) * (1 + w¹³))`.  The derivative numerator
is `w¹¹ * Q w`, where `Q` is palindromic of degree twenty-six.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹³ * (144y¹³ + 3575y¹² + 39000y¹¹ + 245700y¹⁰ + 988000y⁹ + 2645370y⁸ + 4773600y⁷ + 5746000y⁶ + 4461600y⁵ + 2091375y⁴ + 520520y³ + 50700y² - 100)`
reduces the sign classification to a strictly increasing degree-thirteen polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹⁴`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirteenM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirteen two-action first coefficient. -/
noncomputable def pairThirteenNum (w : ℝ) : ℝ := 1 + 13 * w ^ 12 - 12 * w ^ 13

/-- Denominator of the fixed exponent-thirteen two-action first coefficient. -/
noncomputable def pairThirteenDen (w : ℝ) : ℝ := (1 + w ^ 12) * (1 + w ^ 13)

/-- The first coefficient at `pairU 12 w`, as a rational function. -/
noncomputable def pairThirteenU (w : ℝ) : ℝ := pairThirteenNum w / pairThirteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirteenCritical (w : ℝ) : ℝ :=
  144 * w ^ 26 - 169 * w ^ 25 - 50 * w ^ 13 - 169 * w + 144

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirteenShift (y : ℝ) : ℝ :=
  144 * y ^ 13 + 3575 * y ^ 12 + 39000 * y ^ 11 + 245700 * y ^ 10 +
    988000 * y ^ 9 + 2645370 * y ^ 8 + 4773600 * y ^ 7 + 5746000 * y ^ 6 +
    4461600 * y ^ 5 + 2091375 * y ^ 4 + 520520 * y ^ 3 + 50700 * y ^ 2 - 100

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirteenLower : ℝ :=
  825264738804266 / 1000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirteenUpper : ℝ :=
  825264738804267 / 1000000000000000

lemma pairThirteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirteenDen w := by
  unfold pairThirteenDen
  positivity

lemma pairThirteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 12 w = pairThirteenU w := by
  unfold pairU pairThirteenU pairThirteenNum pairThirteenDen
  norm_num [Real.rpow_natCast]
  have h₁₂ : (1 + w ^ 12 : ℝ) ≠ 0 := by positivity
  have h₁₃ : (1 + w ^ 13 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₂, h₁₃]
  ring

lemma hasDerivAt_pairThirteenNum (w : ℝ) :
    HasDerivAt pairThirteenNum (156 * w ^ 11 - 156 * w ^ 12) w := by
  unfold pairThirteenNum
  convert (((hasDerivAt_pow 12 w).const_mul 13).sub
    ((hasDerivAt_pow 13 w).const_mul 12) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirteenDen (w : ℝ) :
    HasDerivAt pairThirteenDen (w ^ 11 * (12 + 13 * w + 25 * w ^ 13)) w := by
  unfold pairThirteenDen
  convert ((hasDerivAt_pow 12 w).add_const 1).mul
    ((hasDerivAt_pow 13 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirteenU (w ^ 11 * pairThirteenCritical w / (pairThirteenDen w) ^ 2) w := by
  have hD := (pairThirteenDen_pos hw).ne'
  unfold pairThirteenU
  convert (hasDerivAt_pairThirteenNum w).div (hasDerivAt_pairThirteenDen w) hD using 1
  unfold pairThirteenCritical pairThirteenNum pairThirteenDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirteenU : ContinuousOn pairThirteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirteenU hw.1).continuousAt.continuousWithinAt

lemma pairThirteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirteenCritical w = w ^ 13 * pairThirteenShift (pairThirteenY w) := by
  unfold pairThirteenCritical pairThirteenShift pairThirteenY
  field_simp [hw]
  ring

lemma pairThirteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirteenY w = (1 - w) ^ 2 / w := by
  unfold pairThirteenY
  field_simp [hw]
  ring

lemma pairThirteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirteenY w := by
  rw [pairThirteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirteenShift : StrictMonoOn pairThirteenShift (Ici 0) := by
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
  unfold pairThirteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirteenY : StrictAntiOn pairThirteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirteenY a - pairThirteenY b := by
    rw [show pairThirteenY a - pairThirteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirteenCritical r = 0) : pairThirteenShift (pairThirteenY r) = 0 := by
  have hmul : r ^ 13 * pairThirteenShift (pairThirteenY r) = 0 := by
    rw [← pairThirteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 13 hr.ne')

lemma pairThirteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirteenCritical r₀ = 0) : 0 < pairThirteenCritical w := by
  have hy : pairThirteenY r₀ < pairThirteenY w :=
    strictAntiOn_pairThirteenY hw hr₀ h
  have hs : pairThirteenShift (pairThirteenY r₀) < pairThirteenShift (pairThirteenY w) :=
    strictMonoOn_pairThirteenShift (pairThirteenY_nonneg hr₀.1) (pairThirteenY_nonneg hw.1) hy
  rw [pairThirteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 13) hs

lemma pairThirteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirteenCritical r₀ = 0) : pairThirteenCritical w < 0 := by
  have hy : pairThirteenY w < pairThirteenY r₀ :=
    strictAntiOn_pairThirteenY hr₀ hw h
  have hs : pairThirteenShift (pairThirteenY w) < pairThirteenShift (pairThirteenY r₀) :=
    strictMonoOn_pairThirteenShift (pairThirteenY_nonneg hw.1) (pairThirteenY_nonneg hr₀.1) hy
  rw [pairThirteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 13) hs

lemma deriv_pairThirteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirteenCritical r₀ = 0) : 0 < deriv pairThirteenU w := by
  rw [(hasDerivAt_pairThirteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 11)
      (pairThirteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirteenDen_pos hw.1.le))

lemma deriv_pairThirteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirteenCritical r₀ = 0) : deriv pairThirteenU w < 0 := by
  rw [(hasDerivAt_pairThirteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 11)
      (pairThirteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirteenCritical_root :
    ∃ r ∈ Ioo pairThirteenLower pairThirteenUpper, pairThirteenCritical r = 0 := by
  have hcont : ContinuousOn pairThirteenCritical (Icc pairThirteenLower pairThirteenUpper) := by
    unfold pairThirteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirteenCritical pairThirteenLower)
      (-pairThirteenCritical pairThirteenUpper) := by
    constructor <;> norm_num [pairThirteenCritical, pairThirteenLower, pairThirteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirteenLower, pairThirteenUpper] : pairThirteenLower ≤ pairThirteenUpper)
    hcont.neg hzero
  have hroot : pairThirteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirteenCritical pairThirteenLower ≠ 0 := by
    norm_num [pairThirteenCritical, pairThirteenLower]
  have hupne : pairThirteenCritical pairThirteenUpper ≠ 0 := by
    norm_num [pairThirteenCritical, pairThirteenUpper]
  have hrlow : r ≠ pairThirteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirteenLower pairThirteenUpper,
      pairThirteenCritical r₀ = 0 ∧
      IsMaxOn pairThirteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirteenU w < pairThirteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairThirteenLower] : (0 : ℝ) < pairThirteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirteenCapU : ℝ :=
  pairThirteenNum pairThirteenUpper / pairThirteenDen pairThirteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirteenWitnessValue : ℝ := 2 * pairThirteenU pairThirteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirteenCap : ℝ := 2 * pairThirteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirteenWitnessValueFrac : ℝ :=
  42549792359111213655882768748478996030474059245484213300093528956174967030619250909291941467040852332959423978280266768543212948991559061660040837811788130665396161443857499319785863139659517518102035098216304653538395318544118030200923010881218146310199855054859721439398749422124491406092485807942822977984809196975743510739186722878158736966730794864877738167487307 / 35475970177660536034325432778094804861478234343284631277249184515016138556720714344789028006031903122069452139370510782693575992901104480707346677445132737773674381646362415220849756795111890685022964901783695346461604681455881969799076989118781853689800144945140278560601250577875508593907514192057177022015190803024256489260813277121841263033269205135122261832512693

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirteenCapFrac : ℝ :=
  42549792359111410132756307926927071263834822584874925771385723244783175050850527057876879112189107162433796638068441062476162143252791230851240537540433984786976827681517191711978487302685877774058684878489742153538395318544118030200923010881218146310199855054859721439398749422124491406092485807942822977984809196975743510739186722878158736966730794864877738167487307 / 35475970177660536034325432778094804861478234343284631277249184515016138556720714344789028006031903122069452139370510782693575992901104480707346677445132737773674381646362415220849756795111890685022964901783695346461604681455881969799076989118781853689800144945140278560601250577875508593907514192057177022015190803024256489260813277121841263033269205135122261832512693

lemma pairThirteenWitnessValue_eq_frac :
    pairThirteenWitnessValue = pairThirteenWitnessValueFrac := by
  norm_num [pairThirteenWitnessValue, pairThirteenWitnessValueFrac, pairThirteenU,
    pairThirteenNum, pairThirteenDen, pairThirteenLower]

lemma pairThirteenCap_eq_frac :
    pairThirteenCap = pairThirteenCapFrac := by
  norm_num [pairThirteenCap, pairThirteenCapFrac, pairThirteenCapU,
    pairThirteenNum, pairThirteenDen, pairThirteenLower, pairThirteenUpper]

lemma pairThirteen_root_interval_width :
    pairThirteenUpper - pairThirteenLower < 1 / 100000000000000 := by
  norm_num [pairThirteenLower, pairThirteenUpper]

lemma monotoneOn_pairThirteenNum : MonotoneOn pairThirteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 11) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirteenDen a ≤ pairThirteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirteenLower pairThirteenUpper,
      pairThirteenCritical r₀ = 0 ∧
      IsMaxOn pairThirteenU (Icc 0 1) r₀ ∧
      pairThirteenWitnessValue < 2 * pairThirteenU r₀ - 1 ∧
      2 * pairThirteenU r₀ - 1 ≤ pairThirteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirteenLower] : (0 : ℝ) ≤ pairThirteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirteenUpper] : pairThirteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirteenLower
      (by constructor <;> norm_num [pairThirteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirteenWitnessValue]
    linarith
  · have hN : pairThirteenNum r₀ ≤ pairThirteenNum pairThirteenUpper :=
      monotoneOn_pairThirteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirteenUpper]) hr₀.2.le
    have hD : pairThirteenDen pairThirteenLower ≤ pairThirteenDen r₀ :=
      pairThirteenDen_mono (by norm_num [pairThirteenLower]) hr₀.1.le
    have hDr : 0 < pairThirteenDen r₀ := pairThirteenDen_pos hr₀0
    have hDl : 0 < pairThirteenDen pairThirteenLower :=
      pairThirteenDen_pos (by norm_num [pairThirteenLower])
    have hNu : 0 ≤ pairThirteenNum pairThirteenUpper := by
      norm_num [pairThirteenNum, pairThirteenUpper]
    have hvalue : pairThirteenU r₀ ≤ pairThirteenCapU := by
      unfold pairThirteenU pairThirteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirteenCap]
    linarith

lemma pairThirteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirteenU w ≤ pairThirteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirteen_maximizer_value_bounds
  have h := hmax hw
  change pairThirteenU w ≤ pairThirteenU r₀ at h
  dsimp [pairThirteenCap] at hup
  dsimp [pairThirteenCapU] at hup ⊢
  linarith

lemma one_le_pairThirteenCap : (1 : ℝ) ≤ pairThirteenCap := by
  rw [pairThirteenCap_eq_frac]
  norm_num [pairThirteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twelve_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirteenU w) : pairValue 12 w = 2 * pairThirteenU w - 1 := by
  have hlower := pairU_lower (s := 12) (w := w) (by norm_num) hw hw1
  rw [pairThirteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twelve_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirteenU w ≤ 1) : pairValue 12 w = 1 := by
  have hlower := pairU_lower (s := 12) (w := w) (by norm_num) hw hw1
  rw [pairThirteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirteen two-action scalar value is at most the cap. -/
lemma pairValue_twelve_le_pairThirteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 12 w ≤ pairThirteenCap := by
  have huCap : pairThirteenU w ≤ pairThirteenCapU :=
    pairThirteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirteenU w
  · rw [pairValue_twelve_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirteenCap]
    linarith
  · rw [pairValue_twelve_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirteenCap

lemma one_le_pairThirteenU_lower : 1 ≤ pairThirteenU pairThirteenLower := by
  norm_num [pairThirteenU, pairThirteenNum, pairThirteenDen, pairThirteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twelve_lower_eq_witness :
    pairValue 12 pairThirteenLower = pairThirteenWitnessValue := by
  rw [pairValue_twelve_eq_two_mul_sub_one
    (by norm_num [pairThirteenLower]) (by norm_num [pairThirteenLower])
    one_le_pairThirteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirteenWitnessValue_le_sharpMenuConstant :
    pairThirteenWitnessValue ≤ sharpMenuConstant 2 13 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 13) (w := pairThirteenLower)
    (by norm_num) (by norm_num [pairThirteenLower]) (by norm_num [pairThirteenLower])
  have hsub : (13 : ℝ) - 1 = 12 := by norm_num
  rw [hsub, pairValue_twelve_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirteen_le_pairThirteenCap :
    sharpMenuConstant 2 13 ≤ pairThirteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 13)]
  apply csSup_le (fixedPairValueSet_nonempty 13)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (13 : ℝ) - 1 = 12 := by norm_num
  rw [hsub]
  exact pairValue_twelve_le_pairThirteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirteen menus. -/
lemma universalMenuBound_two_thirteen_pairThirteenCap :
    UniversalMenuBound 2 13 pairThirteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirteen_le_pairThirteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirteen_pairThirteenCap :
    MenuMeanBound (Fin 2) 2 13 pairThirteenCap :=
  universalMenuBound_two_thirteen_pairThirteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirteen_pairThirteenCapFrac :
    UniversalMenuBound 2 13 pairThirteenCapFrac := by
  rw [← pairThirteenCap_eq_frac]
  exact universalMenuBound_two_thirteen_pairThirteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirteen_pairThirteenCapFrac :
    MenuMeanBound (Fin 2) 2 13 pairThirteenCapFrac :=
  universalMenuBound_two_thirteen_pairThirteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirteen sharp constant. -/
theorem sharpMenuConstant_two_thirteen_bracket :
    pairThirteenWitnessValue ≤ sharpMenuConstant 2 13 ∧
      sharpMenuConstant 2 13 ≤ pairThirteenCap :=
  ⟨pairThirteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirteen_le_pairThirteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirteen_bracket_frac :
    pairThirteenWitnessValueFrac ≤ sharpMenuConstant 2 13 ∧
      sharpMenuConstant 2 13 ≤ pairThirteenCapFrac := by
  rw [← pairThirteenWitnessValue_eq_frac, ← pairThirteenCap_eq_frac]
  exact sharpMenuConstant_two_thirteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairThirteen_bracket_width_certificate :
    0 < pairThirteenCap - pairThirteenWitnessValue ∧
      pairThirteenCap - pairThirteenWitnessValue < 1 / 1000000000000 := by
  rw [pairThirteenCap_eq_frac, pairThirteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirteenCapFrac, pairThirteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁴`. -/
lemma pairThirteen_bracket_width_certificate_1e14 :
    0 < pairThirteenCap - pairThirteenWitnessValue ∧
      pairThirteenCap - pairThirteenWitnessValue < 1 / 100000000000000 := by
  rw [pairThirteenCap_eq_frac, pairThirteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirteenCapFrac, pairThirteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionThirteenM6
