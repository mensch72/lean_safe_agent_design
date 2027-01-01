import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-eight bracket

At exponent eight the fixed-pair scalar value is `pairValue 7 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 8w⁷ - 7w⁸) / ((1 + w⁷) * (1 + w⁸))`.  The derivative numerator
is `w⁶ * Q w`, where `Q` is palindromic of degree sixteen.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁸ * (49y⁸ + 720y⁷ + 4200y⁶ + 12320y⁵ + 18900y⁴ + 14112y³ + 3920y² - 60)`
reduces the sign classification to a strictly increasing degree-eight polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹²`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionEightTightM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eight two-action first coefficient. -/
noncomputable def pairEightNum (w : ℝ) : ℝ := 1 + 8 * w ^ 7 - 7 * w ^ 8

/-- Denominator of the fixed exponent-eight two-action first coefficient. -/
noncomputable def pairEightDen (w : ℝ) : ℝ := (1 + w ^ 7) * (1 + w ^ 8)

/-- The first coefficient at `pairU 7 w`, as a rational function. -/
noncomputable def pairEightU (w : ℝ) : ℝ := pairEightNum w / pairEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairEightCritical (w : ℝ) : ℝ :=
  49 * w ^ 16 - 64 * w ^ 15 - 30 * w ^ 8 - 64 * w + 49

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eight polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairEightShift (y : ℝ) : ℝ :=
  49 * y ^ 8 + 720 * y ^ 7 + 4200 * y ^ 6 + 12320 * y ^ 5 + 18900 * y ^ 4 +
    14112 * y ^ 3 + 3920 * y ^ 2 - 60

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairEightLower : ℝ :=
  72586628826966 / 100000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairEightUpper : ℝ :=
  72586628826967 / 100000000000000

lemma pairEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairEightDen w := by
  unfold pairEightDen
  positivity

lemma pairEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 7 w = pairEightU w := by
  unfold pairU pairEightU pairEightNum pairEightDen
  norm_num [Real.rpow_natCast]
  have h₇ : (1 + w ^ 7 : ℝ) ≠ 0 := by positivity
  have h₈ : (1 + w ^ 8 : ℝ) ≠ 0 := by positivity
  field_simp [h₇, h₈]
  ring

lemma hasDerivAt_pairEightNum (w : ℝ) :
    HasDerivAt pairEightNum (56 * w ^ 6 - 56 * w ^ 7) w := by
  unfold pairEightNum
  convert (((hasDerivAt_pow 7 w).const_mul 8).sub
    ((hasDerivAt_pow 8 w).const_mul 7) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairEightDen (w : ℝ) :
    HasDerivAt pairEightDen (w ^ 6 * (15 * w ^ 8 + 8 * w + 7)) w := by
  unfold pairEightDen
  convert ((hasDerivAt_pow 7 w).add_const 1).mul
    ((hasDerivAt_pow 8 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairEightU (w ^ 6 * pairEightCritical w / (pairEightDen w) ^ 2) w := by
  have hD := (pairEightDen_pos hw).ne'
  unfold pairEightU
  convert (hasDerivAt_pairEightNum w).div (hasDerivAt_pairEightDen w) hD using 1
  unfold pairEightCritical pairEightNum pairEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairEightU : ContinuousOn pairEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairEightU hw.1).continuousAt.continuousWithinAt

lemma pairEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairEightCritical w = w ^ 8 * pairEightShift (pairEightY w) := by
  unfold pairEightCritical pairEightShift pairEightY
  field_simp [hw]
  ring

lemma pairEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairEightY w = (1 - w) ^ 2 / w := by
  unfold pairEightY
  field_simp [hw]
  ring

lemma pairEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairEightY w := by
  rw [pairEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairEightShift : StrictMonoOn pairEightShift (Ici 0) := by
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
  unfold pairEightShift
  nlinarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairEightY : StrictAntiOn pairEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairEightY a - pairEightY b := by
    rw [show pairEightY a - pairEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairEightCritical r = 0) : pairEightShift (pairEightY r) = 0 := by
  have hmul : r ^ 8 * pairEightShift (pairEightY r) = 0 := by
    rw [← pairEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 8 hr.ne')

lemma pairEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightCritical r₀ = 0) : 0 < pairEightCritical w := by
  have hy : pairEightY r₀ < pairEightY w :=
    strictAntiOn_pairEightY hw hr₀ h
  have hs : pairEightShift (pairEightY r₀) < pairEightShift (pairEightY w) :=
    strictMonoOn_pairEightShift (pairEightY_nonneg hr₀.1) (pairEightY_nonneg hw.1) hy
  rw [pairEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 8) hs

lemma pairEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightCritical r₀ = 0) : pairEightCritical w < 0 := by
  have hy : pairEightY w < pairEightY r₀ :=
    strictAntiOn_pairEightY hr₀ hw h
  have hs : pairEightShift (pairEightY w) < pairEightShift (pairEightY r₀) :=
    strictMonoOn_pairEightShift (pairEightY_nonneg hw.1) (pairEightY_nonneg hr₀.1) hy
  rw [pairEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 8) hs

lemma deriv_pairEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightCritical r₀ = 0) : 0 < deriv pairEightU w := by
  rw [(hasDerivAt_pairEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 6)
      (pairEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightDen_pos hw.1.le))

lemma deriv_pairEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightCritical r₀ = 0) : deriv pairEightU w < 0 := by
  rw [(hasDerivAt_pairEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 6)
      (pairEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairEightCritical_root :
    ∃ r ∈ Ioo pairEightLower pairEightUpper, pairEightCritical r = 0 := by
  have hcont : ContinuousOn pairEightCritical (Icc pairEightLower pairEightUpper) := by
    unfold pairEightCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairEightCritical pairEightLower)
      (-pairEightCritical pairEightUpper) := by
    constructor <;> norm_num [pairEightCritical, pairEightLower, pairEightUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairEightLower, pairEightUpper] : pairEightLower ≤ pairEightUpper)
    hcont.neg hzero
  have hroot : pairEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairEightCritical pairEightLower ≠ 0 := by
    norm_num [pairEightCritical, pairEightLower]
  have hupne : pairEightCritical pairEightUpper ≠ 0 := by
    norm_num [pairEightCritical, pairEightUpper]
  have hrlow : r ≠ pairEightLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairEightUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to an interval of width `10⁻¹⁴`. -/
theorem exists_pairEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairEightLower pairEightUpper,
      pairEightCritical r₀ = 0 ∧
      IsMaxOn pairEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairEightU w < pairEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairEightLower] : (0 : ℝ) < pairEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairEightCapU : ℝ :=
  pairEightNum pairEightUpper / pairEightDen pairEightLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairEightWitnessValue : ℝ := 2 * pairEightU pairEightLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairEightCap : ℝ := 2 * pairEightCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairEightWitnessValueFrac : ℝ :=
  43590831719748960302538764707127847350388304043255297742342703733063798445831983868692497848416634763301223941670550510650282740753172324749953422377307951704886875882010264388519784521508323755253448943293 /
    36359092498119797544748227809588090860832892313880788581416176407288420264845885236863449231412555368049847797391949489349717259246827675250046577622692048295113124117989735611480215478491676244746551056707

/-- The cap as an explicit rational fraction. -/
noncomputable def pairEightCapFrac : ℝ :=
  43590831719750330774941501813261715018617690423929246013853168244345253033531721693666525930419346496781881306080950901275282740753172324749953422377307951704886875882010264388519784521508323755253448943293 /
    36359092498119797544748227809588090860832892313880788581416176407288420264845885236863449231412555368049847797391949489349717259246827675250046577622692048295113124117989735611480215478491676244746551056707

lemma pairEightWitnessValue_eq_frac :
    pairEightWitnessValue = pairEightWitnessValueFrac := by
  norm_num [pairEightWitnessValue, pairEightWitnessValueFrac, pairEightU,
    pairEightNum, pairEightDen, pairEightLower]

lemma pairEightCap_eq_frac :
    pairEightCap = pairEightCapFrac := by
  norm_num [pairEightCap, pairEightCapFrac, pairEightCapU,
    pairEightNum, pairEightDen, pairEightLower, pairEightUpper]

lemma pairEight_root_interval_width :
    pairEightUpper - pairEightLower = 1 / 100000000000000 := by
  norm_num [pairEightLower, pairEightUpper]

lemma monotoneOn_pairEightNum : MonotoneOn pairEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairEightNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 6) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairEightDen a ≤ pairEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairEightDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairEightLower pairEightUpper,
      pairEightCritical r₀ = 0 ∧
      IsMaxOn pairEightU (Icc 0 1) r₀ ∧
      pairEightWitnessValue < 2 * pairEightU r₀ - 1 ∧
      2 * pairEightU r₀ - 1 ≤ pairEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairEightLower] : (0 : ℝ) ≤ pairEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairEightUpper] : pairEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairEightLower
      (by constructor <;> norm_num [pairEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairEightWitnessValue]
    linarith
  · have hN : pairEightNum r₀ ≤ pairEightNum pairEightUpper :=
      monotoneOn_pairEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairEightUpper]) hr₀.2.le
    have hD : pairEightDen pairEightLower ≤ pairEightDen r₀ :=
      pairEightDen_mono (by norm_num [pairEightLower]) hr₀.1.le
    have hDr : 0 < pairEightDen r₀ := pairEightDen_pos hr₀0
    have hDl : 0 < pairEightDen pairEightLower :=
      pairEightDen_pos (by norm_num [pairEightLower])
    have hNu : 0 ≤ pairEightNum pairEightUpper := by
      norm_num [pairEightNum, pairEightUpper]
    have hvalue : pairEightU r₀ ≤ pairEightCapU := by
      unfold pairEightU pairEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairEightCap]
    linarith

lemma pairEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairEightU w ≤ pairEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEight_maximizer_value_bounds
  have h := hmax hw
  change pairEightU w ≤ pairEightU r₀ at h
  dsimp [pairEightCap] at hup
  dsimp [pairEightCapU] at hup ⊢
  linarith

lemma one_le_pairEightCap : (1 : ℝ) ≤ pairEightCap := by
  rw [pairEightCap_eq_frac]
  norm_num [pairEightCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairEightU w) : pairValue 7 w = 2 * pairEightU w - 1 := by
  have hlower := pairU_lower (s := 7) (w := w) (by norm_num) hw hw1
  rw [pairEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairEightU w ≤ 1) : pairValue 7 w = 1 := by
  have hlower := pairU_lower (s := 7) (w := w) (by norm_num) hw hw1
  rw [pairEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eight two-action scalar value is at most the cap. -/
lemma pairValue_seven_le_pairEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 7 w ≤ pairEightCap := by
  have huCap : pairEightU w ≤ pairEightCapU :=
    pairEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairEightU w
  · rw [pairValue_seven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairEightCap]
    linarith
  · rw [pairValue_seven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairEightCap

lemma one_le_pairEightU_lower : 1 ≤ pairEightU pairEightLower := by
  norm_num [pairEightU, pairEightNum, pairEightDen, pairEightLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_seven_lower_eq_witness :
    pairValue 7 pairEightLower = pairEightWitnessValue := by
  rw [pairValue_seven_eq_two_mul_sub_one
    (by norm_num [pairEightLower]) (by norm_num [pairEightLower])
    one_le_pairEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairEightWitnessValue_le_sharpMenuConstant :
    pairEightWitnessValue ≤ sharpMenuConstant 2 8 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 8) (w := pairEightLower)
    (by norm_num) (by norm_num [pairEightLower]) (by norm_num [pairEightLower])
  have hsub : (8 : ℝ) - 1 = 7 := by norm_num
  rw [hsub, pairValue_seven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eight_le_pairEightCap :
    sharpMenuConstant 2 8 ≤ pairEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 8)]
  apply csSup_le (fixedPairValueSet_nonempty 8)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (8 : ℝ) - 1 = 7 := by norm_num
  rw [hsub]
  exact pairValue_seven_le_pairEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-eight menus. -/
lemma universalMenuBound_two_eight_pairEightCap :
    UniversalMenuBound 2 8 pairEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eight_le_pairEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eight_pairEightCap :
    MenuMeanBound (Fin 2) 2 8 pairEightCap :=
  universalMenuBound_two_eight_pairEightCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_eight_pairEightCapFrac :
    UniversalMenuBound 2 8 pairEightCapFrac := by
  rw [← pairEightCap_eq_frac]
  exact universalMenuBound_two_eight_pairEightCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eight_pairEightCapFrac :
    MenuMeanBound (Fin 2) 2 8 pairEightCapFrac :=
  universalMenuBound_two_eight_pairEightCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-eight sharp constant. -/
theorem sharpMenuConstant_two_eight_bracket :
    pairEightWitnessValue ≤ sharpMenuConstant 2 8 ∧
      sharpMenuConstant 2 8 ≤ pairEightCap :=
  ⟨pairEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eight_le_pairEightCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_eight_bracket_frac :
    pairEightWitnessValueFrac ≤ sharpMenuConstant 2 8 ∧
      sharpMenuConstant 2 8 ≤ pairEightCapFrac := by
  rw [← pairEightWitnessValue_eq_frac, ← pairEightCap_eq_frac]
  exact sharpMenuConstant_two_eight_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairEight_bracket_width_certificate :
    0 < pairEightCap - pairEightWitnessValue ∧
      pairEightCap - pairEightWitnessValue < 1 / 1000000000000 := by
  rw [pairEightCap_eq_frac, pairEightWitnessValue_eq_frac]
  constructor <;> norm_num [pairEightCapFrac, pairEightWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionEightTightM1
