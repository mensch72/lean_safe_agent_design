import Trial.Rules.RoughCapFourTwoActionFourteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-fifteen bracket

At exponent fifteen the fixed-pair scalar value is `pairValue 14 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 15w¹⁴ - 14w¹⁵) / ((1 + w¹⁴) * (1 + w¹⁵))`.  The derivative numerator
is `w¹³ * Q w`, where `Q` is palindromic of degree thirty.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹⁵ * (196y¹⁵ + 5655y¹⁴ + 73080y¹³ + 558250y¹² + 2801400y¹¹ + 9706851y¹⁰ + 23759120y⁹ + 41308470y⁸ + 50581800y⁷ + 42619850y⁶ + 23687664y⁵ + 8075340y⁴ + 1477840y³ + 106575y² - 116)`
reduces the sign classification to a strictly increasing degree-fifteen polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻²⁰`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFifteenM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifteen two-action first coefficient. -/
noncomputable def pairFifteenNum (w : ℝ) : ℝ := 1 + 15 * w ^ 14 - 14 * w ^ 15

/-- Denominator of the fixed exponent-fifteen two-action first coefficient. -/
noncomputable def pairFifteenDen (w : ℝ) : ℝ := (1 + w ^ 14) * (1 + w ^ 15)

/-- The first coefficient at `pairU 14 w`, as a rational function. -/
noncomputable def pairFifteenU (w : ℝ) : ℝ := pairFifteenNum w / pairFifteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFifteenCritical (w : ℝ) : ℝ :=
  196 * w ^ 30 - 225 * w ^ 29 - 58 * w ^ 15 - 225 * w + 196

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFifteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairFifteenShift (y : ℝ) : ℝ :=
  196 * y ^ 15 + 5655 * y ^ 14 + 73080 * y ^ 13 + 558250 * y ^ 12 +
    2801400 * y ^ 11 + 9706851 * y ^ 10 + 23759120 * y ^ 9 + 41308470 * y ^ 8 +
    50581800 * y ^ 7 + 42619850 * y ^ 6 + 23687664 * y ^ 5 + 8075340 * y ^ 4 +
    1477840 * y ^ 3 + 106575 * y ^ 2 - 116

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFifteenLower : ℝ :=
  847437197075539996048 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFifteenUpper : ℝ :=
  847437197075539996049 / 1000000000000000000000

lemma pairFifteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFifteenDen w := by
  unfold pairFifteenDen
  positivity

lemma pairFifteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 14 w = pairFifteenU w := by
  unfold pairU pairFifteenU pairFifteenNum pairFifteenDen
  norm_num [Real.rpow_natCast]
  have h₁₄ : (1 + w ^ 14 : ℝ) ≠ 0 := by positivity
  have h₁₅ : (1 + w ^ 15 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₄, h₁₅]
  ring

lemma hasDerivAt_pairFifteenNum (w : ℝ) :
    HasDerivAt pairFifteenNum (210 * w ^ 13 - 210 * w ^ 14) w := by
  unfold pairFifteenNum
  convert (((hasDerivAt_pow 14 w).const_mul 15).sub
    ((hasDerivAt_pow 15 w).const_mul 14) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFifteenDen (w : ℝ) :
    HasDerivAt pairFifteenDen (w ^ 13 * (14 + 15 * w + 29 * w ^ 15)) w := by
  unfold pairFifteenDen
  convert ((hasDerivAt_pow 14 w).add_const 1).mul
    ((hasDerivAt_pow 15 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFifteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFifteenU (w ^ 13 * pairFifteenCritical w / (pairFifteenDen w) ^ 2) w := by
  have hD := (pairFifteenDen_pos hw).ne'
  unfold pairFifteenU
  convert (hasDerivAt_pairFifteenNum w).div (hasDerivAt_pairFifteenDen w) hD using 1
  unfold pairFifteenCritical pairFifteenNum pairFifteenDen
  field_simp [hD]
  ring

lemma continuousOn_pairFifteenU : ContinuousOn pairFifteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFifteenU hw.1).continuousAt.continuousWithinAt

lemma pairFifteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFifteenCritical w = w ^ 15 * pairFifteenShift (pairFifteenY w) := by
  unfold pairFifteenCritical pairFifteenShift pairFifteenY
  field_simp [hw]
  ring

lemma pairFifteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFifteenY w = (1 - w) ^ 2 / w := by
  unfold pairFifteenY
  field_simp [hw]
  ring

lemma pairFifteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFifteenY w := by
  rw [pairFifteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFifteenShift : StrictMonoOn pairFifteenShift (Ici 0) := by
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
  unfold pairFifteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairFifteenY : StrictAntiOn pairFifteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFifteenY a - pairFifteenY b := by
    rw [show pairFifteenY a - pairFifteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFifteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFifteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFifteenCritical r = 0) : pairFifteenShift (pairFifteenY r) = 0 := by
  have hmul : r ^ 15 * pairFifteenShift (pairFifteenY r) = 0 := by
    rw [← pairFifteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 15 hr.ne')

lemma pairFifteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFifteenCritical r₀ = 0) : 0 < pairFifteenCritical w := by
  have hy : pairFifteenY r₀ < pairFifteenY w :=
    strictAntiOn_pairFifteenY hw hr₀ h
  have hs : pairFifteenShift (pairFifteenY r₀) < pairFifteenShift (pairFifteenY w) :=
    strictMonoOn_pairFifteenShift (pairFifteenY_nonneg hr₀.1) (pairFifteenY_nonneg hw.1) hy
  rw [pairFifteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFifteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 15) hs

lemma pairFifteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFifteenCritical r₀ = 0) : pairFifteenCritical w < 0 := by
  have hy : pairFifteenY w < pairFifteenY r₀ :=
    strictAntiOn_pairFifteenY hr₀ hw h
  have hs : pairFifteenShift (pairFifteenY w) < pairFifteenShift (pairFifteenY r₀) :=
    strictMonoOn_pairFifteenShift (pairFifteenY_nonneg hw.1) (pairFifteenY_nonneg hr₀.1) hy
  rw [pairFifteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFifteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 15) hs

lemma deriv_pairFifteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFifteenCritical r₀ = 0) : 0 < deriv pairFifteenU w := by
  rw [(hasDerivAt_pairFifteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 13)
      (pairFifteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFifteenDen_pos hw.1.le))

lemma deriv_pairFifteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFifteenCritical r₀ = 0) : deriv pairFifteenU w < 0 := by
  rw [(hasDerivAt_pairFifteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 13)
      (pairFifteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFifteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFifteenCritical_root :
    ∃ r ∈ Ioo pairFifteenLower pairFifteenUpper, pairFifteenCritical r = 0 := by
  have hcont : ContinuousOn pairFifteenCritical (Icc pairFifteenLower pairFifteenUpper) := by
    unfold pairFifteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairFifteenCritical pairFifteenLower)
      (-pairFifteenCritical pairFifteenUpper) := by
    constructor <;> norm_num [pairFifteenCritical, pairFifteenLower, pairFifteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFifteenLower, pairFifteenUpper] : pairFifteenLower ≤ pairFifteenUpper)
    hcont.neg hzero
  have hroot : pairFifteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairFifteenCritical pairFifteenLower ≠ 0 := by
    norm_num [pairFifteenCritical, pairFifteenLower]
  have hupne : pairFifteenCritical pairFifteenUpper ≠ 0 := by
    norm_num [pairFifteenCritical, pairFifteenUpper]
  have hrlow : r ≠ pairFifteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairFifteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFifteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFifteenLower pairFifteenUpper,
      pairFifteenCritical r₀ = 0 ∧
      IsMaxOn pairFifteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFifteenU w < pairFifteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFifteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairFifteenLower] : (0 : ℝ) < pairFifteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFifteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFifteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFifteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFifteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFifteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFifteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFifteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFifteenCapU : ℝ :=
  pairFifteenNum pairFifteenUpper / pairFifteenDen pairFifteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFifteenWitnessValue : ℝ := 2 * pairFifteenU pairFifteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFifteenCap : ℝ := 2 * pairFifteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairFifteenWitnessValueFrac : ℝ :=
  17184595216427575296611517213232531406307310529069692937629033429796292804759746135461256807193480679263201038915979897651149520950667773019476876262612473265955715513669335147674647679012003676739226802516965660005588719799881404459007572647382734074161225510074347145883784244543980310427369108643200551874904872986105811628553868311197300723180393549684538887675824999902162812016668849139741742011072125678254611929875878700360685111311334172422855268411602915566847097866868199421040141747008385971339940742675216263579107220825934756470952424127583618137701725859727367 / 14326826492541946066225239330457673425507085402253624486898826094667658381450698484312657780391749385948348561236244290440818530747322979693865432824285215107973450013107943106156686300006097650010070414140020611200086820298349815715809716955590464841383312013368607633638839826814012307773230934877753067361119805698665249315049647313802699276819606450315461112324175000097837187983331150860258257988927874321745388070124121299639314888688665827577144731588397084433152902133131800578959858252991614028660059257324783736420892779174065243529047575872416381862298274140272633

/-- The cap as an explicit rational fraction. -/
noncomputable def pairFifteenCapFrac : ℝ :=
  17184595216427575296701180829228690060359679520287040225541045917976595932903635848123424543048135974961131570412893627802994427544001651847519366806666037265777766018794245066494921728249856321622667963892408154623567873788586810139124189765204398778577488423213914615345719903339732929995364422851142534480834222239484206641324821476325812324921473320630080559198785314080070815346899562030366742011072125678254611929875878700360685111311334172422855268411602915566847097866868199421040141747008385971339940742675216263579107220825934756470952424127583618137701725859727367 / 14326826492541946066225239330457673425507085402253624486898826094667658381450698484312657780391749385948348561236244290440818530747322979693865432824285215107973450013107943106156686300006097650010070414140020611200086820298349815715809716955590464841383312013368607633638839826814012307773230934877753067361119805698665249315049647313802699276819606450315461112324175000097837187983331150860258257988927874321745388070124121299639314888688665827577144731588397084433152902133131800578959858252991614028660059257324783736420892779174065243529047575872416381862298274140272633

lemma pairFifteenWitnessValue_eq_frac :
    pairFifteenWitnessValue = pairFifteenWitnessValueFrac := by
  norm_num [pairFifteenWitnessValue, pairFifteenWitnessValueFrac, pairFifteenU,
    pairFifteenNum, pairFifteenDen, pairFifteenLower]

lemma pairFifteenCap_eq_frac :
    pairFifteenCap = pairFifteenCapFrac := by
  norm_num [pairFifteenCap, pairFifteenCapFrac, pairFifteenCapU,
    pairFifteenNum, pairFifteenDen, pairFifteenLower, pairFifteenUpper]

lemma pairFifteen_root_interval_width :
    pairFifteenUpper - pairFifteenLower < 1 / 100000000000000000000 := by
  norm_num [pairFifteenLower, pairFifteenUpper]

lemma monotoneOn_pairFifteenNum : MonotoneOn pairFifteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFifteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFifteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFifteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 13) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFifteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFifteenDen a ≤ pairFifteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFifteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFifteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFifteenLower pairFifteenUpper,
      pairFifteenCritical r₀ = 0 ∧
      IsMaxOn pairFifteenU (Icc 0 1) r₀ ∧
      pairFifteenWitnessValue < 2 * pairFifteenU r₀ - 1 ∧
      2 * pairFifteenU r₀ - 1 ≤ pairFifteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFifteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFifteenLower] : (0 : ℝ) ≤ pairFifteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFifteenUpper] : pairFifteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFifteenLower
      (by constructor <;> norm_num [pairFifteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairFifteenWitnessValue]
    linarith
  · have hN : pairFifteenNum r₀ ≤ pairFifteenNum pairFifteenUpper :=
      monotoneOn_pairFifteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFifteenUpper]) hr₀.2.le
    have hD : pairFifteenDen pairFifteenLower ≤ pairFifteenDen r₀ :=
      pairFifteenDen_mono (by norm_num [pairFifteenLower]) hr₀.1.le
    have hDr : 0 < pairFifteenDen r₀ := pairFifteenDen_pos hr₀0
    have hDl : 0 < pairFifteenDen pairFifteenLower :=
      pairFifteenDen_pos (by norm_num [pairFifteenLower])
    have hNu : 0 ≤ pairFifteenNum pairFifteenUpper := by
      norm_num [pairFifteenNum, pairFifteenUpper]
    have hvalue : pairFifteenU r₀ ≤ pairFifteenCapU := by
      unfold pairFifteenU pairFifteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFifteenCap]
    linarith

lemma pairFifteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFifteenU w ≤ pairFifteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFifteen_maximizer_value_bounds
  have h := hmax hw
  change pairFifteenU w ≤ pairFifteenU r₀ at h
  dsimp [pairFifteenCap] at hup
  dsimp [pairFifteenCapU] at hup ⊢
  linarith

lemma one_le_pairFifteenCap : (1 : ℝ) ≤ pairFifteenCap := by
  rw [pairFifteenCap_eq_frac]
  norm_num [pairFifteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fourteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFifteenU w) : pairValue 14 w = 2 * pairFifteenU w - 1 := by
  have hlower := pairU_lower (s := 14) (w := w) (by norm_num) hw hw1
  rw [pairFifteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFifteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFifteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFifteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fourteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFifteenU w ≤ 1) : pairValue 14 w = 1 := by
  have hlower := pairU_lower (s := 14) (w := w) (by norm_num) hw hw1
  rw [pairFifteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFifteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFifteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifteen two-action scalar value is at most the cap. -/
lemma pairValue_fourteen_le_pairFifteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 14 w ≤ pairFifteenCap := by
  have huCap : pairFifteenU w ≤ pairFifteenCapU :=
    pairFifteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFifteenU w
  · rw [pairValue_fourteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFifteenCap]
    linarith
  · rw [pairValue_fourteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFifteenCap

lemma one_le_pairFifteenU_lower : 1 ≤ pairFifteenU pairFifteenLower := by
  norm_num [pairFifteenU, pairFifteenNum, pairFifteenDen, pairFifteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fourteen_lower_eq_witness :
    pairValue 14 pairFifteenLower = pairFifteenWitnessValue := by
  rw [pairValue_fourteen_eq_two_mul_sub_one
    (by norm_num [pairFifteenLower]) (by norm_num [pairFifteenLower])
    one_le_pairFifteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFifteenWitnessValue_le_sharpMenuConstant :
    pairFifteenWitnessValue ≤ sharpMenuConstant 2 15 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 15) (w := pairFifteenLower)
    (by norm_num) (by norm_num [pairFifteenLower]) (by norm_num [pairFifteenLower])
  have hsub : (15 : ℝ) - 1 = 14 := by norm_num
  rw [hsub, pairValue_fourteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fifteen_le_pairFifteenCap :
    sharpMenuConstant 2 15 ≤ pairFifteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 15)]
  apply csSup_le (fixedPairValueSet_nonempty 15)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (15 : ℝ) - 1 = 14 := by norm_num
  rw [hsub]
  exact pairValue_fourteen_le_pairFifteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifteen menus. -/
lemma universalMenuBound_two_fifteen_pairFifteenCap :
    UniversalMenuBound 2 15 pairFifteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fifteen_le_pairFifteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fifteen_pairFifteenCap :
    MenuMeanBound (Fin 2) 2 15 pairFifteenCap :=
  universalMenuBound_two_fifteen_pairFifteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_fifteen_pairFifteenCapFrac :
    UniversalMenuBound 2 15 pairFifteenCapFrac := by
  rw [← pairFifteenCap_eq_frac]
  exact universalMenuBound_two_fifteen_pairFifteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fifteen_pairFifteenCapFrac :
    MenuMeanBound (Fin 2) 2 15 pairFifteenCapFrac :=
  universalMenuBound_two_fifteen_pairFifteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-fifteen sharp constant. -/
theorem sharpMenuConstant_two_fifteen_bracket :
    pairFifteenWitnessValue ≤ sharpMenuConstant 2 15 ∧
      sharpMenuConstant 2 15 ≤ pairFifteenCap :=
  ⟨pairFifteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fifteen_le_pairFifteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_fifteen_bracket_frac :
    pairFifteenWitnessValueFrac ≤ sharpMenuConstant 2 15 ∧
      sharpMenuConstant 2 15 ≤ pairFifteenCapFrac := by
  rw [← pairFifteenWitnessValue_eq_frac, ← pairFifteenCap_eq_frac]
  exact sharpMenuConstant_two_fifteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairFifteen_bracket_width_certificate :
    0 < pairFifteenCap - pairFifteenWitnessValue ∧
      pairFifteenCap - pairFifteenWitnessValue < 1 / 1000000000000 := by
  rw [pairFifteenCap_eq_frac, pairFifteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFifteenCapFrac, pairFifteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁸`. -/
lemma pairFifteen_bracket_width_certificate_1e18 :
    0 < pairFifteenCap - pairFifteenWitnessValue ∧
      pairFifteenCap - pairFifteenWitnessValue < 1 / 1000000000000000000 := by
  rw [pairFifteenCap_eq_frac, pairFifteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFifteenCapFrac, pairFifteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairFifteen_bracket_width_certificate_1e20 :
    0 < pairFifteenCap - pairFifteenWitnessValue ∧
      pairFifteenCap - pairFifteenWitnessValue < 1 / 100000000000000000000 := by
  rw [pairFifteenCap_eq_frac, pairFifteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFifteenCapFrac, pairFifteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionFifteenM2
