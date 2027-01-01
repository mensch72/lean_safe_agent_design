import Trial.Rules.RoughCapFourTwoActionThirteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-fourteen bracket

At exponent fourteen the fixed-pair scalar value is `pairValue 13 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 14w¹³ - 13w¹⁴) / ((1 + w¹³) * (1 + w¹⁴))`.  The derivative numerator
is `w¹² * Q w`, where `Q` is palindromic of degree twenty-eight.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹⁴ * (169y¹⁴ + 4536y¹³ + 54054y¹² + 376740y¹¹ + 1702701y¹⁰ + 5228496y⁹ + 11110554y⁸ + 16325712y⁷ + 16289910y⁶ + 10618608y⁵ + 4216212y⁴ + 894348y³ + 74529y² - 108)`
reduces the sign classification to a strictly increasing degree-fourteen polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻¹⁹`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFourteenM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fourteen two-action first coefficient. -/
noncomputable def pairFourteenNum (w : ℝ) : ℝ := 1 + 14 * w ^ 13 - 13 * w ^ 14

/-- Denominator of the fixed exponent-fourteen two-action first coefficient. -/
noncomputable def pairFourteenDen (w : ℝ) : ℝ := (1 + w ^ 13) * (1 + w ^ 14)

/-- The first coefficient at `pairU 13 w`, as a rational function. -/
noncomputable def pairFourteenU (w : ℝ) : ℝ := pairFourteenNum w / pairFourteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFourteenCritical (w : ℝ) : ℝ :=
  169 * w ^ 28 - 196 * w ^ 27 - 54 * w ^ 14 - 196 * w + 169

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFourteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fourteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairFourteenShift (y : ℝ) : ℝ :=
  169 * y ^ 14 + 4536 * y ^ 13 + 54054 * y ^ 12 + 376740 * y ^ 11 +
    1702701 * y ^ 10 + 5228496 * y ^ 9 + 11110554 * y ^ 8 + 16325712 * y ^ 7 +
    16289910 * y ^ 6 + 10618608 * y ^ 5 + 4216212 * y ^ 4 + 894348 * y ^ 3 +
    74529 * y ^ 2 - 108

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFourteenLower : ℝ :=
  83710020262388728670 / 100000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFourteenUpper : ℝ :=
  83710020262388728671 / 100000000000000000000

lemma pairFourteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFourteenDen w := by
  unfold pairFourteenDen
  positivity

lemma pairFourteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 13 w = pairFourteenU w := by
  unfold pairU pairFourteenU pairFourteenNum pairFourteenDen
  norm_num [Real.rpow_natCast]
  have h₁₃ : (1 + w ^ 13 : ℝ) ≠ 0 := by positivity
  have h₁₄ : (1 + w ^ 14 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₃, h₁₄]
  ring

lemma hasDerivAt_pairFourteenNum (w : ℝ) :
    HasDerivAt pairFourteenNum (182 * w ^ 12 - 182 * w ^ 13) w := by
  unfold pairFourteenNum
  convert (((hasDerivAt_pow 13 w).const_mul 14).sub
    ((hasDerivAt_pow 14 w).const_mul 13) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFourteenDen (w : ℝ) :
    HasDerivAt pairFourteenDen (w ^ 12 * (13 + 14 * w + 27 * w ^ 14)) w := by
  unfold pairFourteenDen
  convert ((hasDerivAt_pow 13 w).add_const 1).mul
    ((hasDerivAt_pow 14 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFourteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFourteenU (w ^ 12 * pairFourteenCritical w / (pairFourteenDen w) ^ 2) w := by
  have hD := (pairFourteenDen_pos hw).ne'
  unfold pairFourteenU
  convert (hasDerivAt_pairFourteenNum w).div (hasDerivAt_pairFourteenDen w) hD using 1
  unfold pairFourteenCritical pairFourteenNum pairFourteenDen
  field_simp [hD]
  ring

lemma continuousOn_pairFourteenU : ContinuousOn pairFourteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFourteenU hw.1).continuousAt.continuousWithinAt

lemma pairFourteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFourteenCritical w = w ^ 14 * pairFourteenShift (pairFourteenY w) := by
  unfold pairFourteenCritical pairFourteenShift pairFourteenY
  field_simp [hw]
  ring

lemma pairFourteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFourteenY w = (1 - w) ^ 2 / w := by
  unfold pairFourteenY
  field_simp [hw]
  ring

lemma pairFourteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFourteenY w := by
  rw [pairFourteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFourteenShift : StrictMonoOn pairFourteenShift (Ici 0) := by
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
  unfold pairFourteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairFourteenY : StrictAntiOn pairFourteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFourteenY a - pairFourteenY b := by
    rw [show pairFourteenY a - pairFourteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFourteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFourteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFourteenCritical r = 0) : pairFourteenShift (pairFourteenY r) = 0 := by
  have hmul : r ^ 14 * pairFourteenShift (pairFourteenY r) = 0 := by
    rw [← pairFourteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 14 hr.ne')

lemma pairFourteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFourteenCritical r₀ = 0) : 0 < pairFourteenCritical w := by
  have hy : pairFourteenY r₀ < pairFourteenY w :=
    strictAntiOn_pairFourteenY hw hr₀ h
  have hs : pairFourteenShift (pairFourteenY r₀) < pairFourteenShift (pairFourteenY w) :=
    strictMonoOn_pairFourteenShift (pairFourteenY_nonneg hr₀.1) (pairFourteenY_nonneg hw.1) hy
  rw [pairFourteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFourteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 14) hs

lemma pairFourteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFourteenCritical r₀ = 0) : pairFourteenCritical w < 0 := by
  have hy : pairFourteenY w < pairFourteenY r₀ :=
    strictAntiOn_pairFourteenY hr₀ hw h
  have hs : pairFourteenShift (pairFourteenY w) < pairFourteenShift (pairFourteenY r₀) :=
    strictMonoOn_pairFourteenShift (pairFourteenY_nonneg hw.1) (pairFourteenY_nonneg hr₀.1) hy
  rw [pairFourteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFourteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 14) hs

lemma deriv_pairFourteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFourteenCritical r₀ = 0) : 0 < deriv pairFourteenU w := by
  rw [(hasDerivAt_pairFourteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 12)
      (pairFourteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFourteenDen_pos hw.1.le))

lemma deriv_pairFourteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFourteenCritical r₀ = 0) : deriv pairFourteenU w < 0 := by
  rw [(hasDerivAt_pairFourteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 12)
      (pairFourteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFourteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFourteenCritical_root :
    ∃ r ∈ Ioo pairFourteenLower pairFourteenUpper, pairFourteenCritical r = 0 := by
  have hcont : ContinuousOn pairFourteenCritical (Icc pairFourteenLower pairFourteenUpper) := by
    unfold pairFourteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairFourteenCritical pairFourteenLower)
      (-pairFourteenCritical pairFourteenUpper) := by
    constructor <;> norm_num [pairFourteenCritical, pairFourteenLower, pairFourteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFourteenLower, pairFourteenUpper] : pairFourteenLower ≤ pairFourteenUpper)
    hcont.neg hzero
  have hroot : pairFourteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairFourteenCritical pairFourteenLower ≠ 0 := by
    norm_num [pairFourteenCritical, pairFourteenLower]
  have hupne : pairFourteenCritical pairFourteenUpper ≠ 0 := by
    norm_num [pairFourteenCritical, pairFourteenUpper]
  have hrlow : r ≠ pairFourteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairFourteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFourteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFourteenLower pairFourteenUpper,
      pairFourteenCritical r₀ = 0 ∧
      IsMaxOn pairFourteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFourteenU w < pairFourteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFourteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairFourteenLower] : (0 : ℝ) < pairFourteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFourteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFourteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFourteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFourteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFourteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFourteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFourteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFourteenCapU : ℝ :=
  pairFourteenNum pairFourteenUpper / pairFourteenDen pairFourteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFourteenWitnessValue : ℝ := 2 * pairFourteenU pairFourteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFourteenCap : ℝ := 2 * pairFourteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairFourteenWitnessValueFrac : ℝ :=
  1427682009220518065379235130896982876908295489511271445630743484637198897646203410460292038957184320726662708160745622847418939010384562329523493161703300765583866990347049652690946137150972217692522816580379946029048278617009335959147748218483211836964033404063131493838787760300230287745232210468011755548183148745038839030134761251209401871405171681803079436490084487717802967193707063461268011205096879582477195850269940710552464552620576623582665518632587000002417249965958648466493830640925196572336265077477 / 1190292787571400943596480838657844245704562837016761582947656040046536440550260654031268261399785371094589256267361236969695981871525247847351451281578122167639717875491200830441559470203162072652559080180954640838592432460068064248052601668314075560015131751061238966161212239699769712254767789531988244451816851254961160969865238748790598128594828318196920563509915512282197032806292936538731988794903120417522804149730059289447535447379423376417334481367412999997582750034041351533506169359074803427663734922523

/-- The cap as an explicit rational fraction. -/
noncomputable def pairFourteenCapFrac : ℝ :=
  1427682009220518065449437423050801765257345026374153559242752240037771367136910821518024652150956607308298834729265822058071033118365328911199704486281496347861968203299168379865992313872940961640460412916369344433165229705469996472166472545349714412965937956031658588609140065769630287745232210468011755548183148745038839030134761251209401871405171681803079436490084487717802967193707063461268011205096879582477195850269940710552464552620576623582665518632587000002417249965958648466493830640925196572336265077477 / 1190292787571400943596480838657844245704562837016761582947656040046536440550260654031268261399785371094589256267361236969695981871525247847351451281578122167639717875491200830441559470203162072652559080180954640838592432460068064248052601668314075560015131751061238966161212239699769712254767789531988244451816851254961160969865238748790598128594828318196920563509915512282197032806292936538731988794903120417522804149730059289447535447379423376417334481367412999997582750034041351533506169359074803427663734922523

lemma pairFourteenWitnessValue_eq_frac :
    pairFourteenWitnessValue = pairFourteenWitnessValueFrac := by
  norm_num [pairFourteenWitnessValue, pairFourteenWitnessValueFrac, pairFourteenU,
    pairFourteenNum, pairFourteenDen, pairFourteenLower]

lemma pairFourteenCap_eq_frac :
    pairFourteenCap = pairFourteenCapFrac := by
  norm_num [pairFourteenCap, pairFourteenCapFrac, pairFourteenCapU,
    pairFourteenNum, pairFourteenDen, pairFourteenLower, pairFourteenUpper]

lemma pairFourteen_root_interval_width :
    pairFourteenUpper - pairFourteenLower < 1 / 1000000000000000000 := by
  norm_num [pairFourteenLower, pairFourteenUpper]

lemma monotoneOn_pairFourteenNum : MonotoneOn pairFourteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFourteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFourteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFourteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 12) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFourteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFourteenDen a ≤ pairFourteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFourteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFourteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFourteenLower pairFourteenUpper,
      pairFourteenCritical r₀ = 0 ∧
      IsMaxOn pairFourteenU (Icc 0 1) r₀ ∧
      pairFourteenWitnessValue < 2 * pairFourteenU r₀ - 1 ∧
      2 * pairFourteenU r₀ - 1 ≤ pairFourteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFourteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFourteenLower] : (0 : ℝ) ≤ pairFourteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFourteenUpper] : pairFourteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFourteenLower
      (by constructor <;> norm_num [pairFourteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairFourteenWitnessValue]
    linarith
  · have hN : pairFourteenNum r₀ ≤ pairFourteenNum pairFourteenUpper :=
      monotoneOn_pairFourteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFourteenUpper]) hr₀.2.le
    have hD : pairFourteenDen pairFourteenLower ≤ pairFourteenDen r₀ :=
      pairFourteenDen_mono (by norm_num [pairFourteenLower]) hr₀.1.le
    have hDr : 0 < pairFourteenDen r₀ := pairFourteenDen_pos hr₀0
    have hDl : 0 < pairFourteenDen pairFourteenLower :=
      pairFourteenDen_pos (by norm_num [pairFourteenLower])
    have hNu : 0 ≤ pairFourteenNum pairFourteenUpper := by
      norm_num [pairFourteenNum, pairFourteenUpper]
    have hvalue : pairFourteenU r₀ ≤ pairFourteenCapU := by
      unfold pairFourteenU pairFourteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFourteenCap]
    linarith

lemma pairFourteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFourteenU w ≤ pairFourteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFourteen_maximizer_value_bounds
  have h := hmax hw
  change pairFourteenU w ≤ pairFourteenU r₀ at h
  dsimp [pairFourteenCap] at hup
  dsimp [pairFourteenCapU] at hup ⊢
  linarith

lemma one_le_pairFourteenCap : (1 : ℝ) ≤ pairFourteenCap := by
  rw [pairFourteenCap_eq_frac]
  norm_num [pairFourteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFourteenU w) : pairValue 13 w = 2 * pairFourteenU w - 1 := by
  have hlower := pairU_lower (s := 13) (w := w) (by norm_num) hw hw1
  rw [pairFourteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFourteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFourteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFourteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFourteenU w ≤ 1) : pairValue 13 w = 1 := by
  have hlower := pairU_lower (s := 13) (w := w) (by norm_num) hw hw1
  rw [pairFourteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFourteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFourteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fourteen two-action scalar value is at most the cap. -/
lemma pairValue_thirteen_le_pairFourteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 13 w ≤ pairFourteenCap := by
  have huCap : pairFourteenU w ≤ pairFourteenCapU :=
    pairFourteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFourteenU w
  · rw [pairValue_thirteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFourteenCap]
    linarith
  · rw [pairValue_thirteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFourteenCap

lemma one_le_pairFourteenU_lower : 1 ≤ pairFourteenU pairFourteenLower := by
  norm_num [pairFourteenU, pairFourteenNum, pairFourteenDen, pairFourteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirteen_lower_eq_witness :
    pairValue 13 pairFourteenLower = pairFourteenWitnessValue := by
  rw [pairValue_thirteen_eq_two_mul_sub_one
    (by norm_num [pairFourteenLower]) (by norm_num [pairFourteenLower])
    one_le_pairFourteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFourteenWitnessValue_le_sharpMenuConstant :
    pairFourteenWitnessValue ≤ sharpMenuConstant 2 14 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 14) (w := pairFourteenLower)
    (by norm_num) (by norm_num [pairFourteenLower]) (by norm_num [pairFourteenLower])
  have hsub : (14 : ℝ) - 1 = 13 := by norm_num
  rw [hsub, pairValue_thirteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fourteen_le_pairFourteenCap :
    sharpMenuConstant 2 14 ≤ pairFourteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 14)]
  apply csSup_le (fixedPairValueSet_nonempty 14)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (14 : ℝ) - 1 = 13 := by norm_num
  rw [hsub]
  exact pairValue_thirteen_le_pairFourteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-fourteen menus. -/
lemma universalMenuBound_two_fourteen_pairFourteenCap :
    UniversalMenuBound 2 14 pairFourteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fourteen_le_pairFourteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fourteen_pairFourteenCap :
    MenuMeanBound (Fin 2) 2 14 pairFourteenCap :=
  universalMenuBound_two_fourteen_pairFourteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_fourteen_pairFourteenCapFrac :
    UniversalMenuBound 2 14 pairFourteenCapFrac := by
  rw [← pairFourteenCap_eq_frac]
  exact universalMenuBound_two_fourteen_pairFourteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fourteen_pairFourteenCapFrac :
    MenuMeanBound (Fin 2) 2 14 pairFourteenCapFrac :=
  universalMenuBound_two_fourteen_pairFourteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-fourteen sharp constant. -/
theorem sharpMenuConstant_two_fourteen_bracket :
    pairFourteenWitnessValue ≤ sharpMenuConstant 2 14 ∧
      sharpMenuConstant 2 14 ≤ pairFourteenCap :=
  ⟨pairFourteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fourteen_le_pairFourteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_fourteen_bracket_frac :
    pairFourteenWitnessValueFrac ≤ sharpMenuConstant 2 14 ∧
      sharpMenuConstant 2 14 ≤ pairFourteenCapFrac := by
  rw [← pairFourteenWitnessValue_eq_frac, ← pairFourteenCap_eq_frac]
  exact sharpMenuConstant_two_fourteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairFourteen_bracket_width_certificate :
    0 < pairFourteenCap - pairFourteenWitnessValue ∧
      pairFourteenCap - pairFourteenWitnessValue < 1 / 1000000000000 := by
  rw [pairFourteenCap_eq_frac, pairFourteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFourteenCapFrac, pairFourteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁸`. -/
lemma pairFourteen_bracket_width_certificate_1e18 :
    0 < pairFourteenCap - pairFourteenWitnessValue ∧
      pairFourteenCap - pairFourteenWitnessValue < 1 / 1000000000000000000 := by
  rw [pairFourteenCap_eq_frac, pairFourteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFourteenCapFrac, pairFourteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁹`. -/
lemma pairFourteen_bracket_width_certificate_1e19 :
    0 < pairFourteenCap - pairFourteenWitnessValue ∧
      pairFourteenCap - pairFourteenWitnessValue < 1 / 10000000000000000000 := by
  rw [pairFourteenCap_eq_frac, pairFourteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairFourteenCapFrac, pairFourteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionFourteenM4
