import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-six bracket

At exponent six the fixed-pair scalar value is `pairValue 5 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 6w⁵ - 5w⁶) / ((1 + w⁵) * (1 + w⁶))`.  The derivative numerator
is `w⁴ * Q w`, where `Q` is palindromic of degree twelve.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁶ * (25y⁶ + 264y⁵ + 990y⁴ + 1540y³ + 825y² - 44)` reduces the sign classification to a
strictly increasing sextic and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixTightM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-six two-action first coefficient. -/
noncomputable def pairSixNum (w : ℝ) : ℝ := 1 + 6 * w ^ 5 - 5 * w ^ 6

/-- Denominator of the fixed exponent-six two-action first coefficient. -/
noncomputable def pairSixDen (w : ℝ) : ℝ := (1 + w ^ 5) * (1 + w ^ 6)

/-- The first coefficient at `pairU 5 w`, as a rational function. -/
noncomputable def pairSixU (w : ℝ) : ℝ := pairSixNum w / pairSixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixCritical (w : ℝ) : ℝ :=
  25 * w ^ 12 - 36 * w ^ 11 - 22 * w ^ 6 - 36 * w + 25

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted sextic after using the palindromic critical polynomial. -/
noncomputable def pairSixShift (y : ℝ) : ℝ :=
  25 * y ^ 6 + 264 * y ^ 5 + 990 * y ^ 4 + 1540 * y ^ 3 + 825 * y ^ 2 - 44

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixLower : ℝ :=
  64567805847223 / 100000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixUpper : ℝ :=
  8070975730903 / 12500000000000

lemma pairSixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixDen w := by
  unfold pairSixDen
  positivity

lemma pairSixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 5 w = pairSixU w := by
  unfold pairU pairSixU pairSixNum pairSixDen
  norm_num [Real.rpow_natCast]
  have h₅ : (1 + w ^ 5 : ℝ) ≠ 0 := by positivity
  have h₆ : (1 + w ^ 6 : ℝ) ≠ 0 := by positivity
  field_simp [h₅, h₆]
  ring

lemma hasDerivAt_pairSixNum (w : ℝ) :
    HasDerivAt pairSixNum (30 * w ^ 4 - 30 * w ^ 5) w := by
  unfold pairSixNum
  convert (((hasDerivAt_pow 5 w).const_mul 6).sub
    ((hasDerivAt_pow 6 w).const_mul 5) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixDen (w : ℝ) :
    HasDerivAt pairSixDen (w ^ 4 * (11 * w ^ 6 + 6 * w + 5)) w := by
  unfold pairSixDen
  convert ((hasDerivAt_pow 5 w).add_const 1).mul
    ((hasDerivAt_pow 6 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixU (w ^ 4 * pairSixCritical w / (pairSixDen w) ^ 2) w := by
  have hD := (pairSixDen_pos hw).ne'
  unfold pairSixU
  convert (hasDerivAt_pairSixNum w).div (hasDerivAt_pairSixDen w) hD using 1
  unfold pairSixCritical pairSixNum pairSixDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixU : ContinuousOn pairSixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixU hw.1).continuousAt.continuousWithinAt

lemma pairSixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixCritical w = w ^ 6 * pairSixShift (pairSixY w) := by
  unfold pairSixCritical pairSixShift pairSixY
  field_simp [hw]
  ring

lemma pairSixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixY w = (1 - w) ^ 2 / w := by
  unfold pairSixY
  field_simp [hw]
  ring

lemma pairSixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixY w := by
  rw [pairSixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical sextic is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixShift : StrictMonoOn pairSixShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₆ : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSixShift
  nlinarith

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairSixY : StrictAntiOn pairSixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixY a - pairSixY b := by
    rw [show pairSixY a - pairSixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixCritical r = 0) : pairSixShift (pairSixY r) = 0 := by
  have hmul : r ^ 6 * pairSixShift (pairSixY r) = 0 := by
    rw [← pairSixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 6 hr.ne')

lemma pairSixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixCritical r₀ = 0) : 0 < pairSixCritical w := by
  have hy : pairSixY r₀ < pairSixY w :=
    strictAntiOn_pairSixY hw hr₀ h
  have hs : pairSixShift (pairSixY r₀) < pairSixShift (pairSixY w) :=
    strictMonoOn_pairSixShift (pairSixY_nonneg hr₀.1) (pairSixY_nonneg hw.1) hy
  rw [pairSixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 6) hs

lemma pairSixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixCritical r₀ = 0) : pairSixCritical w < 0 := by
  have hy : pairSixY w < pairSixY r₀ :=
    strictAntiOn_pairSixY hr₀ hw h
  have hs : pairSixShift (pairSixY w) < pairSixShift (pairSixY r₀) :=
    strictMonoOn_pairSixShift (pairSixY_nonneg hw.1) (pairSixY_nonneg hr₀.1) hy
  rw [pairSixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 6) hs

lemma deriv_pairSixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixCritical r₀ = 0) : 0 < deriv pairSixU w := by
  rw [(hasDerivAt_pairSixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 4)
      (pairSixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixDen_pos hw.1.le))

lemma deriv_pairSixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixCritical r₀ = 0) : deriv pairSixU w < 0 := by
  rw [(hasDerivAt_pairSixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 4)
      (pairSixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairSixCritical_root :
    ∃ r ∈ Ioo pairSixLower pairSixUpper, pairSixCritical r = 0 := by
  have hcont : ContinuousOn pairSixCritical (Icc pairSixLower pairSixUpper) := by
    unfold pairSixCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairSixCritical pairSixLower)
      (-pairSixCritical pairSixUpper) := by
    constructor <;> norm_num [pairSixCritical, pairSixLower, pairSixUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixLower, pairSixUpper] : pairSixLower ≤ pairSixUpper)
    hcont.neg hzero
  have hroot : pairSixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairSixCritical pairSixLower ≠ 0 := by
    norm_num [pairSixCritical, pairSixLower]
  have hupne : pairSixCritical pairSixUpper ≠ 0 := by
    norm_num [pairSixCritical, pairSixUpper]
  have hrlow : r ≠ pairSixLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairSixUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻¹⁴`. -/
theorem exists_pairSix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixLower pairSixUpper,
      pairSixCritical r₀ = 0 ∧
      IsMaxOn pairSixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixU w < pairSixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairSixLower] : (0 : ℝ) < pairSixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixCapU : ℝ :=
  pairSixNum pairSixUpper / pairSixDen pairSixLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixWitnessValue : ℝ := 2 * pairSixU pairSixLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixCap : ℝ := 2 * pairSixCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairSixWitnessValueFrac : ℝ :=
  14292604333019127668540549646538476217886330785563063573224248593838763216107427759778238911159987879368058508494539598439910190896135070217955469643725273 /
    11928137978097641458504967279618484543764312723528330362893899689031132834314734891321761088840012120631941491505460401560089809103864929782044530356274727

/-- The cap as an explicit rational fraction. -/
noncomputable def pairSixCapFrac : ℝ :=
  14292604333019497167662745864704917032489008596434028783763928129982358563363363131078238911159987879368058508494539598439910190896135070217955469643725273 /
    11928137978097641458504967279618484543764312723528330362893899689031132834314734891321761088840012120631941491505460401560089809103864929782044530356274727

lemma pairSixWitnessValue_eq_frac :
    pairSixWitnessValue = pairSixWitnessValueFrac := by
  norm_num [pairSixWitnessValue, pairSixWitnessValueFrac, pairSixU,
    pairSixNum, pairSixDen, pairSixLower]

lemma pairSixCap_eq_frac : pairSixCap = pairSixCapFrac := by
  norm_num [pairSixCap, pairSixCapFrac, pairSixCapU,
    pairSixNum, pairSixDen, pairSixLower, pairSixUpper]

lemma pairSix_root_interval_width :
    pairSixUpper - pairSixLower = 1 / 100000000000000 := by
  norm_num [pairSixLower, pairSixUpper]

lemma monotoneOn_pairSixNum : MonotoneOn pairSixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 4) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairSixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixDen a ≤ pairSixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixLower pairSixUpper,
      pairSixCritical r₀ = 0 ∧
      IsMaxOn pairSixU (Icc 0 1) r₀ ∧
      pairSixWitnessValue < 2 * pairSixU r₀ - 1 ∧
      2 * pairSixU r₀ - 1 ≤ pairSixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixLower] : (0 : ℝ) ≤ pairSixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixUpper] : pairSixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixLower
      (by constructor <;> norm_num [pairSixLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixWitnessValue]
    linarith
  · have hN : pairSixNum r₀ ≤ pairSixNum pairSixUpper :=
      monotoneOn_pairSixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixUpper]) hr₀.2.le
    have hD : pairSixDen pairSixLower ≤ pairSixDen r₀ :=
      pairSixDen_mono (by norm_num [pairSixLower]) hr₀.1.le
    have hDr : 0 < pairSixDen r₀ := pairSixDen_pos hr₀0
    have hDl : 0 < pairSixDen pairSixLower :=
      pairSixDen_pos (by norm_num [pairSixLower])
    have hNu : 0 ≤ pairSixNum pairSixUpper := by
      norm_num [pairSixNum, pairSixUpper]
    have hvalue : pairSixU r₀ ≤ pairSixCapU := by
      unfold pairSixU pairSixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixCap]
    linarith

lemma pairSixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixU w ≤ pairSixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSix_maximizer_value_bounds
  have h := hmax hw
  change pairSixU w ≤ pairSixU r₀ at h
  dsimp [pairSixCap] at hup
  dsimp [pairSixCapU] at hup ⊢
  linarith

lemma one_le_pairSixCap : (1 : ℝ) ≤ pairSixCap := by
  rw [pairSixCap_eq_frac]
  norm_num [pairSixCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_five_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixU w) : pairValue 5 w = 2 * pairSixU w - 1 := by
  have hlower := pairU_lower (s := 5) (w := w) (by norm_num) hw hw1
  rw [pairSixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_five_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixU w ≤ 1) : pairValue 5 w = 1 := by
  have hlower := pairU_lower (s := 5) (w := w) (by norm_num) hw hw1
  rw [pairSixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-six two-action scalar value is at most the cap. -/
lemma pairValue_five_le_pairSixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 5 w ≤ pairSixCap := by
  have huCap : pairSixU w ≤ pairSixCapU :=
    pairSixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixU w
  · rw [pairValue_five_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixCap]
    linarith
  · rw [pairValue_five_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixCap

lemma one_le_pairSixU_lower : 1 ≤ pairSixU pairSixLower := by
  norm_num [pairSixU, pairSixNum, pairSixDen, pairSixLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_five_lower_eq_witness :
    pairValue 5 pairSixLower = pairSixWitnessValue := by
  rw [pairValue_five_eq_two_mul_sub_one
    (by norm_num [pairSixLower]) (by norm_num [pairSixLower])
    one_le_pairSixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixWitnessValue_le_sharpMenuConstant :
    pairSixWitnessValue ≤ sharpMenuConstant 2 6 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 6) (w := pairSixLower)
    (by norm_num) (by norm_num [pairSixLower]) (by norm_num [pairSixLower])
  have hsub : (6 : ℝ) - 1 = 5 := by norm_num
  rw [hsub, pairValue_five_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_six_le_pairSixCap :
    sharpMenuConstant 2 6 ≤ pairSixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 6)]
  apply csSup_le (fixedPairValueSet_nonempty 6)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (6 : ℝ) - 1 = 5 := by norm_num
  rw [hsub]
  exact pairValue_five_le_pairSixCap hw hw1

/-- The cap is universally admissible for two-action exponent-six menus. -/
lemma universalMenuBound_two_six_pairSixCap :
    UniversalMenuBound 2 6 pairSixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_six_le_pairSixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_six_pairSixCap :
    MenuMeanBound (Fin 2) 2 6 pairSixCap :=
  universalMenuBound_two_six_pairSixCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_six_pairSixCapFrac :
    UniversalMenuBound 2 6 pairSixCapFrac := by
  rw [← pairSixCap_eq_frac]
  exact universalMenuBound_two_six_pairSixCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_six_pairSixCapFrac :
    MenuMeanBound (Fin 2) 2 6 pairSixCapFrac :=
  universalMenuBound_two_six_pairSixCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-six sharp constant. -/
theorem sharpMenuConstant_two_six_bracket :
    pairSixWitnessValue ≤ sharpMenuConstant 2 6 ∧
      sharpMenuConstant 2 6 ≤ pairSixCap :=
  ⟨pairSixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_six_le_pairSixCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_six_bracket_frac :
    pairSixWitnessValueFrac ≤ sharpMenuConstant 2 6 ∧
      sharpMenuConstant 2 6 ≤ pairSixCapFrac := by
  rw [← pairSixWitnessValue_eq_frac, ← pairSixCap_eq_frac]
  exact sharpMenuConstant_two_six_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairSix_bracket_width_certificate :
    0 < pairSixCap - pairSixWitnessValue ∧
      pairSixCap - pairSixWitnessValue < 1 / 1000000000000 := by
  rw [pairSixCap_eq_frac, pairSixWitnessValue_eq_frac]
  constructor <;> norm_num [pairSixCapFrac, pairSixWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionSixTightM10
