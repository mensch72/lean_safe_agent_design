import Trial.Rules.RoughCapFourTwoActionSixteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-seventeen bracket

At exponent seventeen the fixed-pair scalar value is `pairValue 16 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 17w¹⁶ - 16w¹⁷) / ((1 + w¹⁶) * (1 + w¹⁷))`.  The derivative numerator
is `w¹⁵ * Q w`, where `Q` is palindromic of degree thirty-four.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹⁷ * (256y¹⁷ + 8415y¹⁶ + 125664y¹⁵ + 1127984y¹⁴ + 6785856y¹³ + 28880280y¹² + 89460800y¹¹ + 204383520y¹⁰ + 345181056y⁹ + 427880684y⁸ + 382700736y⁷ + 239846880y⁶ + 100507264y⁵ + 26093232y⁴ + 3662208y³ + 203456y² - 132)`
reduces the sign classification to a strictly increasing degree-seventeen polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻²⁰`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventeenM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventeen two-action first coefficient. -/
noncomputable def pairSeventeenNum (w : ℝ) : ℝ := 1 + 17 * w ^ 16 - 16 * w ^ 17

/-- Denominator of the fixed exponent-seventeen two-action first coefficient. -/
noncomputable def pairSeventeenDen (w : ℝ) : ℝ := (1 + w ^ 16) * (1 + w ^ 17)

/-- The first coefficient at `pairU 16 w`, as a rational function. -/
noncomputable def pairSeventeenU (w : ℝ) : ℝ := pairSeventeenNum w / pairSeventeenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventeenCritical (w : ℝ) : ℝ :=
  256 * w ^ 34 - 289 * w ^ 33 - 66 * w ^ 17 - 289 * w + 256

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventeenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventeen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairSeventeenShift (y : ℝ) : ℝ :=
  256 * y ^ 17 + 8415 * y ^ 16 + 125664 * y ^ 15 + 1127984 * y ^ 14 +
    6785856 * y ^ 13 + 28880280 * y ^ 12 + 89460800 * y ^ 11 + 204383520 * y ^ 10 +
    345181056 * y ^ 9 + 427880684 * y ^ 8 + 382700736 * y ^ 7 + 239846880 * y ^ 6 +
    100507264 * y ^ 5 + 26093232 * y ^ 4 + 3662208 * y ^ 3 + 203456 * y ^ 2 - 132

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventeenLower : ℝ :=
  864624364955473554167 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventeenUpper : ℝ :=
  864624364955473554168 / 1000000000000000000000

lemma pairSeventeenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventeenDen w := by
  unfold pairSeventeenDen
  positivity

lemma pairSeventeenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 16 w = pairSeventeenU w := by
  unfold pairU pairSeventeenU pairSeventeenNum pairSeventeenDen
  norm_num [Real.rpow_natCast]
  have h₁₆ : (1 + w ^ 16 : ℝ) ≠ 0 := by positivity
  have h₁₇ : (1 + w ^ 17 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₆, h₁₇]
  ring

lemma hasDerivAt_pairSeventeenNum (w : ℝ) :
    HasDerivAt pairSeventeenNum (272 * w ^ 15 - 272 * w ^ 16) w := by
  unfold pairSeventeenNum
  convert (((hasDerivAt_pow 16 w).const_mul 17).sub
    ((hasDerivAt_pow 17 w).const_mul 16) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventeenDen (w : ℝ) :
    HasDerivAt pairSeventeenDen (w ^ 15 * (16 + 17 * w + 33 * w ^ 17)) w := by
  unfold pairSeventeenDen
  convert ((hasDerivAt_pow 16 w).add_const 1).mul
    ((hasDerivAt_pow 17 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventeenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventeenU (w ^ 15 * pairSeventeenCritical w / (pairSeventeenDen w) ^ 2) w := by
  have hD := (pairSeventeenDen_pos hw).ne'
  unfold pairSeventeenU
  convert (hasDerivAt_pairSeventeenNum w).div (hasDerivAt_pairSeventeenDen w) hD using 1
  unfold pairSeventeenCritical pairSeventeenNum pairSeventeenDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventeenU : ContinuousOn pairSeventeenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventeenU hw.1).continuousAt.continuousWithinAt

lemma pairSeventeenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventeenCritical w = w ^ 17 * pairSeventeenShift (pairSeventeenY w) := by
  unfold pairSeventeenCritical pairSeventeenShift pairSeventeenY
  field_simp [hw]
  ring

lemma pairSeventeenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventeenY w = (1 - w) ^ 2 / w := by
  unfold pairSeventeenY
  field_simp [hw]
  ring

lemma pairSeventeenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventeenY w := by
  rw [pairSeventeenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventeenShift : StrictMonoOn pairSeventeenShift (Ici 0) := by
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
  have h₁₆ : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₇ : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventeenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairSeventeenY : StrictAntiOn pairSeventeenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventeenY a - pairSeventeenY b := by
    rw [show pairSeventeenY a - pairSeventeenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventeenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventeenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventeenCritical r = 0) : pairSeventeenShift (pairSeventeenY r) = 0 := by
  have hmul : r ^ 17 * pairSeventeenShift (pairSeventeenY r) = 0 := by
    rw [← pairSeventeenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 17 hr.ne')

lemma pairSeventeenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventeenCritical r₀ = 0) : 0 < pairSeventeenCritical w := by
  have hy : pairSeventeenY r₀ < pairSeventeenY w :=
    strictAntiOn_pairSeventeenY hw hr₀ h
  have hs : pairSeventeenShift (pairSeventeenY r₀) < pairSeventeenShift (pairSeventeenY w) :=
    strictMonoOn_pairSeventeenShift (pairSeventeenY_nonneg hr₀.1) (pairSeventeenY_nonneg hw.1) hy
  rw [pairSeventeenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventeenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 17) hs

lemma pairSeventeenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventeenCritical r₀ = 0) : pairSeventeenCritical w < 0 := by
  have hy : pairSeventeenY w < pairSeventeenY r₀ :=
    strictAntiOn_pairSeventeenY hr₀ hw h
  have hs : pairSeventeenShift (pairSeventeenY w) < pairSeventeenShift (pairSeventeenY r₀) :=
    strictMonoOn_pairSeventeenShift (pairSeventeenY_nonneg hw.1) (pairSeventeenY_nonneg hr₀.1) hy
  rw [pairSeventeenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventeenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 17) hs

lemma deriv_pairSeventeenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventeenCritical r₀ = 0) : 0 < deriv pairSeventeenU w := by
  rw [(hasDerivAt_pairSeventeenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 15)
      (pairSeventeenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventeenDen_pos hw.1.le))

lemma deriv_pairSeventeenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventeenCritical r₀ = 0) : deriv pairSeventeenU w < 0 := by
  rw [(hasDerivAt_pairSeventeenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 15)
      (pairSeventeenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventeenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairSeventeenCritical_root :
    ∃ r ∈ Ioo pairSeventeenLower pairSeventeenUpper, pairSeventeenCritical r = 0 := by
  have hcont : ContinuousOn pairSeventeenCritical (Icc pairSeventeenLower pairSeventeenUpper) := by
    unfold pairSeventeenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventeenCritical pairSeventeenLower)
      (-pairSeventeenCritical pairSeventeenUpper) := by
    constructor <;> norm_num [pairSeventeenCritical, pairSeventeenLower, pairSeventeenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventeenLower, pairSeventeenUpper] : pairSeventeenLower ≤ pairSeventeenUpper)
    hcont.neg hzero
  have hroot : pairSeventeenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairSeventeenCritical pairSeventeenLower ≠ 0 := by
    norm_num [pairSeventeenCritical, pairSeventeenLower]
  have hupne : pairSeventeenCritical pairSeventeenUpper ≠ 0 := by
    norm_num [pairSeventeenCritical, pairSeventeenUpper]
  have hrlow : r ≠ pairSeventeenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairSeventeenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairSeventeen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventeenLower pairSeventeenUpper,
      pairSeventeenCritical r₀ = 0 ∧
      IsMaxOn pairSeventeenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventeenU w < pairSeventeenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventeenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairSeventeenLower] : (0 : ℝ) < pairSeventeenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventeenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventeenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventeenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventeenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventeenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventeenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventeenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventeenCapU : ℝ :=
  pairSeventeenNum pairSeventeenUpper / pairSeventeenDen pairSeventeenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventeenWitnessValue : ℝ := 2 * pairSeventeenU pairSeventeenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventeenCap : ℝ := 2 * pairSeventeenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairSeventeenWitnessValueFrac : ℝ :=
  1427578528145924957117570016459553904594013344436947670351877827109491501623319032530166481403751129602777641139100758386499442707533748382894612755351228965176381308005390939530160419388617040882459065766164097852263645868167742893438850585301235436672037707994923718384899711584919999285890156080685110966965912171456651807416708997176771085534118139518658403888558177820213004565630487355866573476624598080167903229276770019744122848488757010544251734336431475830001655371558267975956124008350220144492451991450897063798430796583612385330486504048980022068950560264553374550252813287513666160584676067034183165327725552481791296070356275418359314055594902228553868805739440026612171398715913 / 1190127465454716294512262002535966203316983344506474086728386379379704898283894143234960825386018790545697527335659354864504078281835048256795031738011593413398057683581739557818085074961889840994585483886772825413544848309392544594795936710161167364223902601189096273502352822718893862347632515165432069195139066532041964130034486598454797292744501424362077596111441822179786995434369512644133426523375401919832096770723229980255877151511242989455748265663568524169998344628441732024043875991649779855507548008549102936201569203416387614669513495951019977931049439735446625449747186712486333839415323932965816834672274447518208703929643724581640685944405097771446131194260559973387828601284087

/-- The cap as an explicit rational fraction. -/
noncomputable def pairSeventeenCapFrac : ℝ :=
  1427578528145924957125879067987729380278097334369131523583668649835155634461965270392355125332119499620054298692374703099658995742393197803019459879423334551919271442345363364778742561696150176324308103680251570862022077790560570832175343866294785229050660405858512378731273174692205127552391285062168428076252214419674497551713911844475355115776484903677346403888558177820213004565630487355866573476624598080167903229276770019744122848488757010544251734336431475830001655371558267975956124008350220144492451991450897063798430796583612385330486504048980022068950560264553374550252813287513666160584676067034183165327725552481791296070356275418359314055594902228553868805739440026612171398715913 / 1190127465454716294512262002535966203316983344506474086728386379379704898283894143234960825386018790545697527335659354864504078281835048256795031738011593413398057683581739557818085074961889840994585483886772825413544848309392544594795936710161167364223902601189096273502352822718893862347632515165432069195139066532041964130034486598454797292744501424362077596111441822179786995434369512644133426523375401919832096770723229980255877151511242989455748265663568524169998344628441732024043875991649779855507548008549102936201569203416387614669513495951019977931049439735446625449747186712486333839415323932965816834672274447518208703929643724581640685944405097771446131194260559973387828601284087

lemma pairSeventeenWitnessValue_eq_frac :
    pairSeventeenWitnessValue = pairSeventeenWitnessValueFrac := by
  norm_num [pairSeventeenWitnessValue, pairSeventeenWitnessValueFrac, pairSeventeenU,
    pairSeventeenNum, pairSeventeenDen, pairSeventeenLower]

lemma pairSeventeenCap_eq_frac :
    pairSeventeenCap = pairSeventeenCapFrac := by
  norm_num [pairSeventeenCap, pairSeventeenCapFrac, pairSeventeenCapU,
    pairSeventeenNum, pairSeventeenDen, pairSeventeenLower, pairSeventeenUpper]

lemma pairSeventeen_root_interval_width :
    pairSeventeenUpper - pairSeventeenLower < 1 / 100000000000000000000 := by
  norm_num [pairSeventeenLower, pairSeventeenUpper]

lemma monotoneOn_pairSeventeenNum : MonotoneOn pairSeventeenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventeenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventeenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventeenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 15) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairSeventeenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventeenDen a ≤ pairSeventeenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventeenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventeen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventeenLower pairSeventeenUpper,
      pairSeventeenCritical r₀ = 0 ∧
      IsMaxOn pairSeventeenU (Icc 0 1) r₀ ∧
      pairSeventeenWitnessValue < 2 * pairSeventeenU r₀ - 1 ∧
      2 * pairSeventeenU r₀ - 1 ≤ pairSeventeenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventeen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventeenLower] : (0 : ℝ) ≤ pairSeventeenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventeenUpper] : pairSeventeenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventeenLower
      (by constructor <;> norm_num [pairSeventeenLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventeenWitnessValue]
    linarith
  · have hN : pairSeventeenNum r₀ ≤ pairSeventeenNum pairSeventeenUpper :=
      monotoneOn_pairSeventeenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventeenUpper]) hr₀.2.le
    have hD : pairSeventeenDen pairSeventeenLower ≤ pairSeventeenDen r₀ :=
      pairSeventeenDen_mono (by norm_num [pairSeventeenLower]) hr₀.1.le
    have hDr : 0 < pairSeventeenDen r₀ := pairSeventeenDen_pos hr₀0
    have hDl : 0 < pairSeventeenDen pairSeventeenLower :=
      pairSeventeenDen_pos (by norm_num [pairSeventeenLower])
    have hNu : 0 ≤ pairSeventeenNum pairSeventeenUpper := by
      norm_num [pairSeventeenNum, pairSeventeenUpper]
    have hvalue : pairSeventeenU r₀ ≤ pairSeventeenCapU := by
      unfold pairSeventeenU pairSeventeenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventeenCap]
    linarith

lemma pairSeventeenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventeenU w ≤ pairSeventeenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventeen_maximizer_value_bounds
  have h := hmax hw
  change pairSeventeenU w ≤ pairSeventeenU r₀ at h
  dsimp [pairSeventeenCap] at hup
  dsimp [pairSeventeenCapU] at hup ⊢
  linarith

lemma one_le_pairSeventeenCap : (1 : ℝ) ≤ pairSeventeenCap := by
  rw [pairSeventeenCap_eq_frac]
  norm_num [pairSeventeenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventeenU w) : pairValue 16 w = 2 * pairSeventeenU w - 1 := by
  have hlower := pairU_lower (s := 16) (w := w) (by norm_num) hw hw1
  rw [pairSeventeenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventeenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventeenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventeenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventeenU w ≤ 1) : pairValue 16 w = 1 := by
  have hlower := pairU_lower (s := 16) (w := w) (by norm_num) hw hw1
  rw [pairSeventeenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventeenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventeenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventeen two-action scalar value is at most the cap. -/
lemma pairValue_sixteen_le_pairSeventeenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 16 w ≤ pairSeventeenCap := by
  have huCap : pairSeventeenU w ≤ pairSeventeenCapU :=
    pairSeventeenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventeenU w
  · rw [pairValue_sixteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventeenCap]
    linarith
  · rw [pairValue_sixteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventeenCap

lemma one_le_pairSeventeenU_lower : 1 ≤ pairSeventeenU pairSeventeenLower := by
  norm_num [pairSeventeenU, pairSeventeenNum, pairSeventeenDen, pairSeventeenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_sixteen_lower_eq_witness :
    pairValue 16 pairSeventeenLower = pairSeventeenWitnessValue := by
  rw [pairValue_sixteen_eq_two_mul_sub_one
    (by norm_num [pairSeventeenLower]) (by norm_num [pairSeventeenLower])
    one_le_pairSeventeenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventeenWitnessValue_le_sharpMenuConstant :
    pairSeventeenWitnessValue ≤ sharpMenuConstant 2 17 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 17) (w := pairSeventeenLower)
    (by norm_num) (by norm_num [pairSeventeenLower]) (by norm_num [pairSeventeenLower])
  have hsub : (17 : ℝ) - 1 = 16 := by norm_num
  rw [hsub, pairValue_sixteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventeen_le_pairSeventeenCap :
    sharpMenuConstant 2 17 ≤ pairSeventeenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 17)]
  apply csSup_le (fixedPairValueSet_nonempty 17)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (17 : ℝ) - 1 = 16 := by norm_num
  rw [hsub]
  exact pairValue_sixteen_le_pairSeventeenCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventeen menus. -/
lemma universalMenuBound_two_seventeen_pairSeventeenCap :
    UniversalMenuBound 2 17 pairSeventeenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventeen_le_pairSeventeenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventeen_pairSeventeenCap :
    MenuMeanBound (Fin 2) 2 17 pairSeventeenCap :=
  universalMenuBound_two_seventeen_pairSeventeenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_seventeen_pairSeventeenCapFrac :
    UniversalMenuBound 2 17 pairSeventeenCapFrac := by
  rw [← pairSeventeenCap_eq_frac]
  exact universalMenuBound_two_seventeen_pairSeventeenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventeen_pairSeventeenCapFrac :
    MenuMeanBound (Fin 2) 2 17 pairSeventeenCapFrac :=
  universalMenuBound_two_seventeen_pairSeventeenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-seventeen sharp constant. -/
theorem sharpMenuConstant_two_seventeen_bracket :
    pairSeventeenWitnessValue ≤ sharpMenuConstant 2 17 ∧
      sharpMenuConstant 2 17 ≤ pairSeventeenCap :=
  ⟨pairSeventeenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventeen_le_pairSeventeenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_seventeen_bracket_frac :
    pairSeventeenWitnessValueFrac ≤ sharpMenuConstant 2 17 ∧
      sharpMenuConstant 2 17 ≤ pairSeventeenCapFrac := by
  rw [← pairSeventeenWitnessValue_eq_frac, ← pairSeventeenCap_eq_frac]
  exact sharpMenuConstant_two_seventeen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairSeventeen_bracket_width_certificate :
    0 < pairSeventeenCap - pairSeventeenWitnessValue ∧
      pairSeventeenCap - pairSeventeenWitnessValue < 1 / 1000000000000 := by
  rw [pairSeventeenCap_eq_frac, pairSeventeenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSeventeenCapFrac, pairSeventeenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairSeventeen_bracket_width_certificate_1e20 :
    0 < pairSeventeenCap - pairSeventeenWitnessValue ∧
      pairSeventeenCap - pairSeventeenWitnessValue < 1 / 100000000000000000000 := by
  rw [pairSeventeenCap_eq_frac, pairSeventeenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSeventeenCapFrac, pairSeventeenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionSeventeenM1
