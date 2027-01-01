import Trial.Rules.RoughCapFourTwoActionFixed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-nine bracket

At exponent nine the fixed-pair scalar value is `pairValue 8 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 9w⁸ - 8w⁹) / ((1 + w⁸) * (1 + w⁹))`.  The derivative numerator
is `w⁷ * Q w`, where `Q` is palindromic of degree eighteen.  With
`y = w + 1/w - 2`, the identity
`Q w = w⁹ * (64y⁹ + 1071y⁸ + 7344y⁷ + 26520y⁶ + 53856y⁵ + 60588y⁴ + 34272y³ + 7344y² - 68)`
reduces the sign classification to a strictly increasing degree-nine polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻²⁰`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionNineTightM3

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-nine two-action first coefficient. -/
noncomputable def pairNineNum (w : ℝ) : ℝ := 1 + 9 * w ^ 8 - 8 * w ^ 9

/-- Denominator of the fixed exponent-nine two-action first coefficient. -/
noncomputable def pairNineDen (w : ℝ) : ℝ := (1 + w ^ 8) * (1 + w ^ 9)

/-- The first coefficient at `pairU 8 w`, as a rational function. -/
noncomputable def pairNineU (w : ℝ) : ℝ := pairNineNum w / pairNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairNineCritical (w : ℝ) : ℝ :=
  64 * w ^ 18 - 81 * w ^ 17 - 34 * w ^ 9 - 81 * w + 64

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-nine polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairNineShift (y : ℝ) : ℝ :=
  64 * y ^ 9 + 1071 * y ^ 8 + 7344 * y ^ 7 + 26520 * y ^ 6 + 53856 * y ^ 5 +
    60588 * y ^ 4 + 34272 * y ^ 3 + 7344 * y ^ 2 - 68

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairNineLower : ℝ :=
  64391389081 / 85420273330

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairNineUpper : ℝ :=
  198785186144 / 263704280599

lemma pairNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairNineDen w := by
  unfold pairNineDen
  positivity

lemma pairNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 8 w = pairNineU w := by
  unfold pairU pairNineU pairNineNum pairNineDen
  norm_num [Real.rpow_natCast]
  have h₈ : (1 + w ^ 8 : ℝ) ≠ 0 := by positivity
  have h₉ : (1 + w ^ 9 : ℝ) ≠ 0 := by positivity
  field_simp [h₈, h₉]
  ring

lemma hasDerivAt_pairNineNum (w : ℝ) :
    HasDerivAt pairNineNum (72 * w ^ 7 - 72 * w ^ 8) w := by
  unfold pairNineNum
  convert (((hasDerivAt_pow 8 w).const_mul 9).sub
    ((hasDerivAt_pow 9 w).const_mul 8) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairNineDen (w : ℝ) :
    HasDerivAt pairNineDen (w ^ 7 * (17 * w ^ 9 + 9 * w + 8)) w := by
  unfold pairNineDen
  convert ((hasDerivAt_pow 8 w).add_const 1).mul
    ((hasDerivAt_pow 9 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairNineU (w ^ 7 * pairNineCritical w / (pairNineDen w) ^ 2) w := by
  have hD := (pairNineDen_pos hw).ne'
  unfold pairNineU
  convert (hasDerivAt_pairNineNum w).div (hasDerivAt_pairNineDen w) hD using 1
  unfold pairNineCritical pairNineNum pairNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairNineU : ContinuousOn pairNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairNineU hw.1).continuousAt.continuousWithinAt

lemma pairNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairNineCritical w = w ^ 9 * pairNineShift (pairNineY w) := by
  unfold pairNineCritical pairNineShift pairNineY
  field_simp [hw]
  ring

lemma pairNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairNineY w = (1 - w) ^ 2 / w := by
  unfold pairNineY
  field_simp [hw]
  ring

lemma pairNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairNineY w := by
  rw [pairNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairNineShift : StrictMonoOn pairNineShift (Ici 0) := by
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
  unfold pairNineShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairNineY : StrictAntiOn pairNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairNineY a - pairNineY b := by
    rw [show pairNineY a - pairNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairNineCritical r = 0) : pairNineShift (pairNineY r) = 0 := by
  have hmul : r ^ 9 * pairNineShift (pairNineY r) = 0 := by
    rw [← pairNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 9 hr.ne')

lemma pairNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairNineCritical r₀ = 0) : 0 < pairNineCritical w := by
  have hy : pairNineY r₀ < pairNineY w :=
    strictAntiOn_pairNineY hw hr₀ h
  have hs : pairNineShift (pairNineY r₀) < pairNineShift (pairNineY w) :=
    strictMonoOn_pairNineShift (pairNineY_nonneg hr₀.1) (pairNineY_nonneg hw.1) hy
  rw [pairNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 9) hs

lemma pairNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairNineCritical r₀ = 0) : pairNineCritical w < 0 := by
  have hy : pairNineY w < pairNineY r₀ :=
    strictAntiOn_pairNineY hr₀ hw h
  have hs : pairNineShift (pairNineY w) < pairNineShift (pairNineY r₀) :=
    strictMonoOn_pairNineShift (pairNineY_nonneg hw.1) (pairNineY_nonneg hr₀.1) hy
  rw [pairNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 9) hs

lemma deriv_pairNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairNineCritical r₀ = 0) : 0 < deriv pairNineU w := by
  rw [(hasDerivAt_pairNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 7)
      (pairNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairNineDen_pos hw.1.le))

lemma deriv_pairNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairNineCritical r₀ = 0) : deriv pairNineU w < 0 := by
  rw [(hasDerivAt_pairNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 7)
      (pairNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairNineDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairNineCritical_root :
    ∃ r ∈ Ioo pairNineLower pairNineUpper, pairNineCritical r = 0 := by
  have hcont : ContinuousOn pairNineCritical (Icc pairNineLower pairNineUpper) := by
    unfold pairNineCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairNineCritical pairNineLower)
      (-pairNineCritical pairNineUpper) := by
    constructor <;> norm_num [pairNineCritical, pairNineLower, pairNineUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairNineLower, pairNineUpper] : pairNineLower ≤ pairNineUpper)
    hcont.neg hzero
  have hroot : pairNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairNineCritical pairNineLower ≠ 0 := by
    norm_num [pairNineCritical, pairNineLower]
  have hupne : pairNineCritical pairNineUpper ≠ 0 := by
    norm_num [pairNineCritical, pairNineUpper]
  have hrlow : r ≠ pairNineLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairNineUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairNineLower pairNineUpper,
      pairNineCritical r₀ = 0 ∧
      IsMaxOn pairNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairNineU w < pairNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairNineLower] : (0 : ℝ) < pairNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairNineCapU : ℝ :=
  pairNineNum pairNineUpper / pairNineDen pairNineLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairNineWitnessValue : ℝ := 2 * pairNineU pairNineLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairNineCap : ℝ := 2 * pairNineCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairNineWitnessValueFrac : ℝ :=
  980195892076812727290596229769403286950775133344553457610508891788721051139241738590021490161304736829011803288051466167781667504500735988064446106942017742980912989993847803108445515239 /
    817462979017209925190588555407059036103151540587472124774805896920249153146595839492619526183448809623667576009581945454765292400073737745541987409991721662262542279746963742067954484761

/-- The cap as an explicit rational fraction. -/
noncomputable def pairNineCapFrac : ℝ :=
  6044598989308342926082900876780206838492178260525617724554697670542223386355664206175224318802091015567837705902960282864634197408055301274782698294161976682363863573573064166509332868766473126394842775246848729924718651568451992040185477771630009234604348410407007138179791704202617615361 /
    5041069786871944914792396250916985264081344722102595088821079716574321415323290541297814992954522148839153562579802422624122835539965405617454741015136823288028642913394088752061315726442415190912273562616576126399810056198156601620352311071838049482840786983466123213856008295797382384639

lemma pairNineWitnessValue_eq_frac :
    pairNineWitnessValue = pairNineWitnessValueFrac := by
  norm_num [pairNineWitnessValue, pairNineWitnessValueFrac, pairNineU,
    pairNineNum, pairNineDen, pairNineLower]

lemma pairNineCap_eq_frac :
    pairNineCap = pairNineCapFrac := by
  norm_num [pairNineCap, pairNineCapFrac, pairNineCapU,
    pairNineNum, pairNineDen, pairNineLower, pairNineUpper]

lemma pairNine_root_interval_width :
    pairNineUpper - pairNineLower < 1 / 100000000000000000000 := by
  norm_num [pairNineLower, pairNineUpper]

lemma monotoneOn_pairNineNum : MonotoneOn pairNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairNineNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 7) (sub_nonneg.mpr hw.2.le)
    nlinarith

lemma pairNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairNineDen a ≤ pairNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairNineDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairNineLower pairNineUpper,
      pairNineCritical r₀ = 0 ∧
      IsMaxOn pairNineU (Icc 0 1) r₀ ∧
      pairNineWitnessValue < 2 * pairNineU r₀ - 1 ∧
      2 * pairNineU r₀ - 1 ≤ pairNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairNineLower] : (0 : ℝ) ≤ pairNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairNineUpper] : pairNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairNineLower
      (by constructor <;> norm_num [pairNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairNineWitnessValue]
    linarith
  · have hN : pairNineNum r₀ ≤ pairNineNum pairNineUpper :=
      monotoneOn_pairNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairNineUpper]) hr₀.2.le
    have hD : pairNineDen pairNineLower ≤ pairNineDen r₀ :=
      pairNineDen_mono (by norm_num [pairNineLower]) hr₀.1.le
    have hDr : 0 < pairNineDen r₀ := pairNineDen_pos hr₀0
    have hDl : 0 < pairNineDen pairNineLower :=
      pairNineDen_pos (by norm_num [pairNineLower])
    have hNu : 0 ≤ pairNineNum pairNineUpper := by
      norm_num [pairNineNum, pairNineUpper]
    have hvalue : pairNineU r₀ ≤ pairNineCapU := by
      unfold pairNineU pairNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairNineCap]
    linarith

lemma pairNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairNineU w ≤ pairNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairNine_maximizer_value_bounds
  have h := hmax hw
  change pairNineU w ≤ pairNineU r₀ at h
  dsimp [pairNineCap] at hup
  dsimp [pairNineCapU] at hup ⊢
  linarith

lemma one_le_pairNineCap : (1 : ℝ) ≤ pairNineCap := by
  rw [pairNineCap_eq_frac]
  norm_num [pairNineCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairNineU w) : pairValue 8 w = 2 * pairNineU w - 1 := by
  have hlower := pairU_lower (s := 8) (w := w) (by norm_num) hw hw1
  rw [pairNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairNineU w ≤ 1) : pairValue 8 w = 1 := by
  have hlower := pairU_lower (s := 8) (w := w) (by norm_num) hw hw1
  rw [pairNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-nine two-action scalar value is at most the cap. -/
lemma pairValue_eight_le_pairNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 8 w ≤ pairNineCap := by
  have huCap : pairNineU w ≤ pairNineCapU :=
    pairNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairNineU w
  · rw [pairValue_eight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairNineCap]
    linarith
  · rw [pairValue_eight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairNineCap

lemma one_le_pairNineU_lower : 1 ≤ pairNineU pairNineLower := by
  norm_num [pairNineU, pairNineNum, pairNineDen, pairNineLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_eight_lower_eq_witness :
    pairValue 8 pairNineLower = pairNineWitnessValue := by
  rw [pairValue_eight_eq_two_mul_sub_one
    (by norm_num [pairNineLower]) (by norm_num [pairNineLower])
    one_le_pairNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairNineWitnessValue_le_sharpMenuConstant :
    pairNineWitnessValue ≤ sharpMenuConstant 2 9 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 9) (w := pairNineLower)
    (by norm_num) (by norm_num [pairNineLower]) (by norm_num [pairNineLower])
  have hsub : (9 : ℝ) - 1 = 8 := by norm_num
  rw [hsub, pairValue_eight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_nine_le_pairNineCap :
    sharpMenuConstant 2 9 ≤ pairNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 9)]
  apply csSup_le (fixedPairValueSet_nonempty 9)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (9 : ℝ) - 1 = 8 := by norm_num
  rw [hsub]
  exact pairValue_eight_le_pairNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-nine menus. -/
lemma universalMenuBound_two_nine_pairNineCap :
    UniversalMenuBound 2 9 pairNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_nine_le_pairNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_nine_pairNineCap :
    MenuMeanBound (Fin 2) 2 9 pairNineCap :=
  universalMenuBound_two_nine_pairNineCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_nine_pairNineCapFrac :
    UniversalMenuBound 2 9 pairNineCapFrac := by
  rw [← pairNineCap_eq_frac]
  exact universalMenuBound_two_nine_pairNineCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_nine_pairNineCapFrac :
    MenuMeanBound (Fin 2) 2 9 pairNineCapFrac :=
  universalMenuBound_two_nine_pairNineCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-nine sharp constant. -/
theorem sharpMenuConstant_two_nine_bracket :
    pairNineWitnessValue ≤ sharpMenuConstant 2 9 ∧
      sharpMenuConstant 2 9 ≤ pairNineCap :=
  ⟨pairNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_nine_le_pairNineCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_nine_bracket_frac :
    pairNineWitnessValueFrac ≤ sharpMenuConstant 2 9 ∧
      sharpMenuConstant 2 9 ≤ pairNineCapFrac := by
  rw [← pairNineWitnessValue_eq_frac, ← pairNineCap_eq_frac]
  exact sharpMenuConstant_two_nine_bracket

/-- The exact bracket has positive width below `10⁻²⁰`. -/
lemma pairNine_bracket_width_certificate :
    0 < pairNineCap - pairNineWitnessValue ∧
      pairNineCap - pairNineWitnessValue < 1 / 100000000000000000000 := by
  rw [pairNineCap_eq_frac, pairNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairNineCapFrac, pairNineWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionNineTightM3
