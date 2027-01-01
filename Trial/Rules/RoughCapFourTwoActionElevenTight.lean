import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-eleven bracket

At exponent eleven the fixed-pair scalar value is `pairValue 10 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 11w¹⁰ - 10w¹¹) / ((1 + w¹⁰) * (1 + w¹¹))`.  The derivative numerator
is `w⁹ * Q w`, where `Q` is palindromic of degree twenty-two.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹¹ * (100y¹¹ + 2079y¹⁰ + 18480y⁹ + 91630y⁸ + 277200y⁷ + 525525y⁶ + 616616y⁵ + 424710y⁴ + 152460y³ + 21175y² - 84)`
reduces the sign classification to a strictly increasing degree-eleven polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionElevenTightM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eleven two-action first coefficient. -/
noncomputable def pairElevenNum (w : ℝ) : ℝ := 1 + 11 * w ^ 10 - 10 * w ^ 11

/-- Denominator of the fixed exponent-eleven two-action first coefficient. -/
noncomputable def pairElevenDen (w : ℝ) : ℝ := (1 + w ^ 10) * (1 + w ^ 11)

/-- The first coefficient at `pairU 10 w`, as a rational function. -/
noncomputable def pairElevenU (w : ℝ) : ℝ := pairElevenNum w / pairElevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairElevenCritical (w : ℝ) : ℝ :=
  100 * w ^ 22 - 121 * w ^ 21 - 42 * w ^ 11 - 121 * w + 100

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairElevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eleven polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairElevenShift (y : ℝ) : ℝ :=
  100 * y ^ 11 + 2079 * y ^ 10 + 18480 * y ^ 9 + 91630 * y ^ 8 + 277200 * y ^ 7 +
    525525 * y ^ 6 + 616616 * y ^ 5 + 424710 * y ^ 4 + 152460 * y ^ 3 +
    21175 * y ^ 2 - 84

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairElevenLower : ℝ :=
  795580563476158 / 1000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairElevenUpper : ℝ :=
  795580563476159 / 1000000000000000

lemma pairElevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairElevenDen w := by
  unfold pairElevenDen
  positivity

lemma pairElevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 10 w = pairElevenU w := by
  unfold pairU pairElevenU pairElevenNum pairElevenDen
  norm_num [Real.rpow_natCast]
  have h₁₀ : (1 + w ^ 10 : ℝ) ≠ 0 := by positivity
  have h₁₁ : (1 + w ^ 11 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₀, h₁₁]
  ring

lemma hasDerivAt_pairElevenNum (w : ℝ) :
    HasDerivAt pairElevenNum (110 * w ^ 9 - 110 * w ^ 10) w := by
  unfold pairElevenNum
  convert (((hasDerivAt_pow 10 w).const_mul 11).sub
    ((hasDerivAt_pow 11 w).const_mul 10) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairElevenDen (w : ℝ) :
    HasDerivAt pairElevenDen (w ^ 9 * (21 * w ^ 11 + 11 * w + 10)) w := by
  unfold pairElevenDen
  convert ((hasDerivAt_pow 10 w).add_const 1).mul
    ((hasDerivAt_pow 11 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairElevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairElevenU (w ^ 9 * pairElevenCritical w / (pairElevenDen w) ^ 2) w := by
  have hD := (pairElevenDen_pos hw).ne'
  unfold pairElevenU
  convert (hasDerivAt_pairElevenNum w).div (hasDerivAt_pairElevenDen w) hD using 1
  unfold pairElevenCritical pairElevenNum pairElevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairElevenU : ContinuousOn pairElevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairElevenU hw.1).continuousAt.continuousWithinAt

lemma pairElevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairElevenCritical w = w ^ 11 * pairElevenShift (pairElevenY w) := by
  unfold pairElevenCritical pairElevenShift pairElevenY
  field_simp [hw]
  ring

lemma pairElevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairElevenY w = (1 - w) ^ 2 / w := by
  unfold pairElevenY
  field_simp [hw]
  ring

lemma pairElevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairElevenY w := by
  rw [pairElevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairElevenShift : StrictMonoOn pairElevenShift (Ici 0) := by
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
  unfold pairElevenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairElevenY : StrictAntiOn pairElevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairElevenY a - pairElevenY b := by
    rw [show pairElevenY a - pairElevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairElevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairElevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairElevenCritical r = 0) : pairElevenShift (pairElevenY r) = 0 := by
  have hmul : r ^ 11 * pairElevenShift (pairElevenY r) = 0 := by
    rw [← pairElevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 11 hr.ne')

lemma pairElevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairElevenCritical r₀ = 0) : 0 < pairElevenCritical w := by
  have hy : pairElevenY r₀ < pairElevenY w :=
    strictAntiOn_pairElevenY hw hr₀ h
  have hs : pairElevenShift (pairElevenY r₀) < pairElevenShift (pairElevenY w) :=
    strictMonoOn_pairElevenShift (pairElevenY_nonneg hr₀.1) (pairElevenY_nonneg hw.1) hy
  rw [pairElevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairElevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 11) hs

lemma pairElevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairElevenCritical r₀ = 0) : pairElevenCritical w < 0 := by
  have hy : pairElevenY w < pairElevenY r₀ :=
    strictAntiOn_pairElevenY hr₀ hw h
  have hs : pairElevenShift (pairElevenY w) < pairElevenShift (pairElevenY r₀) :=
    strictMonoOn_pairElevenShift (pairElevenY_nonneg hw.1) (pairElevenY_nonneg hr₀.1) hy
  rw [pairElevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairElevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 11) hs

lemma deriv_pairElevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairElevenCritical r₀ = 0) : 0 < deriv pairElevenU w := by
  rw [(hasDerivAt_pairElevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 9)
      (pairElevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairElevenDen_pos hw.1.le))

lemma deriv_pairElevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairElevenCritical r₀ = 0) : deriv pairElevenU w < 0 := by
  rw [(hasDerivAt_pairElevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 9)
      (pairElevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairElevenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairElevenCritical_root :
    ∃ r ∈ Ioo pairElevenLower pairElevenUpper, pairElevenCritical r = 0 := by
  have hcont : ContinuousOn pairElevenCritical (Icc pairElevenLower pairElevenUpper) := by
    unfold pairElevenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairElevenCritical pairElevenLower)
      (-pairElevenCritical pairElevenUpper) := by
    constructor <;> norm_num [pairElevenCritical, pairElevenLower, pairElevenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairElevenLower, pairElevenUpper] : pairElevenLower ≤ pairElevenUpper)
    hcont.neg hzero
  have hroot : pairElevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairElevenCritical pairElevenLower ≠ 0 := by
    norm_num [pairElevenCritical, pairElevenLower]
  have hupne : pairElevenCritical pairElevenUpper ≠ 0 := by
    norm_num [pairElevenCritical, pairElevenUpper]
  have hrlow : r ≠ pairElevenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairElevenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairEleven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairElevenLower pairElevenUpper,
      pairElevenCritical r₀ = 0 ∧
      IsMaxOn pairElevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairElevenU w < pairElevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairElevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairElevenLower] : (0 : ℝ) < pairElevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairElevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairElevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairElevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairElevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairElevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairElevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairElevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairElevenCapU : ℝ :=
  pairElevenNum pairElevenUpper / pairElevenDen pairElevenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairElevenWitnessValue : ℝ := 2 * pairElevenU pairElevenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairElevenCap : ℝ := 2 * pairElevenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairElevenWitnessValueFrac : ℝ :=
  680869373446097198558404207304692941568105197276046525981020462202897144818670531913900196564032098291355576651593059770539665675502023805155211522064996916198509357528942566194053159442586411473875717093675390646336170559676250116008443440620813327907504210543261132144550462645994828374629287085661271084321 / 567731655208866711153555259894523642355854929707374963606183269838233524158583815050769870907867659188526083983705840503666315546315546196634869468351011489135885173721057433805946840557413588526124282906324609353663829440323749883991556559379186672092495789456738867855449537354005171625370712914338728915679

/-- The cap as an explicit rational fraction. -/
noncomputable def pairElevenCapFrac : ℝ :=
  680869373446099936804260970542764256648225937567698401552465700132339469747134544170248415969693396592951107697167289314381315315631991437577497939752369308083679655151623230256553159442586411473875717093675390646336170559676250116008443440620813327907504210543261132144550462645994828374629287085661271084321 / 567731655208866711153555259894523642355854929707374963606183269838233524158583815050769870907867659188526083983705840503666315546315546196634869468351011489135885173721057433805946840557413588526124282906324609353663829440323749883991556559379186672092495789456738867855449537354005171625370712914338728915679

lemma pairElevenWitnessValue_eq_frac :
    pairElevenWitnessValue = pairElevenWitnessValueFrac := by
  norm_num [pairElevenWitnessValue, pairElevenWitnessValueFrac, pairElevenU,
    pairElevenNum, pairElevenDen, pairElevenLower]

lemma pairElevenCap_eq_frac :
    pairElevenCap = pairElevenCapFrac := by
  norm_num [pairElevenCap, pairElevenCapFrac, pairElevenCapU,
    pairElevenNum, pairElevenDen, pairElevenLower, pairElevenUpper]

lemma pairEleven_root_interval_width :
    pairElevenUpper - pairElevenLower < 1 / 100000000000000 := by
  norm_num [pairElevenLower, pairElevenUpper]

lemma monotoneOn_pairElevenNum : MonotoneOn pairElevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairElevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairElevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairElevenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 9) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairElevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairElevenDen a ≤ pairElevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairElevenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEleven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairElevenLower pairElevenUpper,
      pairElevenCritical r₀ = 0 ∧
      IsMaxOn pairElevenU (Icc 0 1) r₀ ∧
      pairElevenWitnessValue < 2 * pairElevenU r₀ - 1 ∧
      2 * pairElevenU r₀ - 1 ≤ pairElevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEleven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairElevenLower] : (0 : ℝ) ≤ pairElevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairElevenUpper] : pairElevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairElevenLower
      (by constructor <;> norm_num [pairElevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairElevenWitnessValue]
    linarith
  · have hN : pairElevenNum r₀ ≤ pairElevenNum pairElevenUpper :=
      monotoneOn_pairElevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairElevenUpper]) hr₀.2.le
    have hD : pairElevenDen pairElevenLower ≤ pairElevenDen r₀ :=
      pairElevenDen_mono (by norm_num [pairElevenLower]) hr₀.1.le
    have hDr : 0 < pairElevenDen r₀ := pairElevenDen_pos hr₀0
    have hDl : 0 < pairElevenDen pairElevenLower :=
      pairElevenDen_pos (by norm_num [pairElevenLower])
    have hNu : 0 ≤ pairElevenNum pairElevenUpper := by
      norm_num [pairElevenNum, pairElevenUpper]
    have hvalue : pairElevenU r₀ ≤ pairElevenCapU := by
      unfold pairElevenU pairElevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairElevenCap]
    linarith

lemma pairElevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairElevenU w ≤ pairElevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEleven_maximizer_value_bounds
  have h := hmax hw
  change pairElevenU w ≤ pairElevenU r₀ at h
  dsimp [pairElevenCap] at hup
  dsimp [pairElevenCapU] at hup ⊢
  linarith

lemma one_le_pairElevenCap : (1 : ℝ) ≤ pairElevenCap := by
  rw [pairElevenCap_eq_frac]
  norm_num [pairElevenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_ten_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairElevenU w) : pairValue 10 w = 2 * pairElevenU w - 1 := by
  have hlower := pairU_lower (s := 10) (w := w) (by norm_num) hw hw1
  rw [pairElevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairElevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairElevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairElevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_ten_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairElevenU w ≤ 1) : pairValue 10 w = 1 := by
  have hlower := pairU_lower (s := 10) (w := w) (by norm_num) hw hw1
  rw [pairElevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairElevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairElevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eleven two-action scalar value is at most the cap. -/
lemma pairValue_ten_le_pairElevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 10 w ≤ pairElevenCap := by
  have huCap : pairElevenU w ≤ pairElevenCapU :=
    pairElevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairElevenU w
  · rw [pairValue_ten_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairElevenCap]
    linarith
  · rw [pairValue_ten_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairElevenCap

lemma one_le_pairElevenU_lower : 1 ≤ pairElevenU pairElevenLower := by
  norm_num [pairElevenU, pairElevenNum, pairElevenDen, pairElevenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_ten_lower_eq_witness :
    pairValue 10 pairElevenLower = pairElevenWitnessValue := by
  rw [pairValue_ten_eq_two_mul_sub_one
    (by norm_num [pairElevenLower]) (by norm_num [pairElevenLower])
    one_le_pairElevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairElevenWitnessValue_le_sharpMenuConstant :
    pairElevenWitnessValue ≤ sharpMenuConstant 2 11 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 11) (w := pairElevenLower)
    (by norm_num) (by norm_num [pairElevenLower]) (by norm_num [pairElevenLower])
  have hsub : (11 : ℝ) - 1 = 10 := by norm_num
  rw [hsub, pairValue_ten_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eleven_le_pairElevenCap :
    sharpMenuConstant 2 11 ≤ pairElevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 11)]
  apply csSup_le (fixedPairValueSet_nonempty 11)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (11 : ℝ) - 1 = 10 := by norm_num
  rw [hsub]
  exact pairValue_ten_le_pairElevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-eleven menus. -/
lemma universalMenuBound_two_eleven_pairElevenCap :
    UniversalMenuBound 2 11 pairElevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eleven_le_pairElevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eleven_pairElevenCap :
    MenuMeanBound (Fin 2) 2 11 pairElevenCap :=
  universalMenuBound_two_eleven_pairElevenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_eleven_pairElevenCapFrac :
    UniversalMenuBound 2 11 pairElevenCapFrac := by
  rw [← pairElevenCap_eq_frac]
  exact universalMenuBound_two_eleven_pairElevenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eleven_pairElevenCapFrac :
    MenuMeanBound (Fin 2) 2 11 pairElevenCapFrac :=
  universalMenuBound_two_eleven_pairElevenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-eleven sharp constant. -/
theorem sharpMenuConstant_two_eleven_bracket :
    pairElevenWitnessValue ≤ sharpMenuConstant 2 11 ∧
      sharpMenuConstant 2 11 ≤ pairElevenCap :=
  ⟨pairElevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eleven_le_pairElevenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_eleven_bracket_frac :
    pairElevenWitnessValueFrac ≤ sharpMenuConstant 2 11 ∧
      sharpMenuConstant 2 11 ≤ pairElevenCapFrac := by
  rw [← pairElevenWitnessValue_eq_frac, ← pairElevenCap_eq_frac]
  exact sharpMenuConstant_two_eleven_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairEleven_bracket_width_certificate :
    0 < pairElevenCap - pairElevenWitnessValue ∧
      pairElevenCap - pairElevenWitnessValue < 1 / 1000000000000 := by
  rw [pairElevenCap_eq_frac, pairElevenWitnessValue_eq_frac]
  constructor <;> norm_num [pairElevenCapFrac, pairElevenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁴`. -/
lemma pairEleven_bracket_width_certificate_1e14 :
    0 < pairElevenCap - pairElevenWitnessValue ∧
      pairElevenCap - pairElevenWitnessValue < 1 / 100000000000000 := by
  rw [pairElevenCap_eq_frac, pairElevenWitnessValue_eq_frac]
  constructor <;> norm_num [pairElevenCapFrac, pairElevenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionElevenTightM1
