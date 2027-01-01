import Trial.Rules.RoughCapFourTwoActionSeventeenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-eighteen bracket

At exponent eighteen the fixed-pair scalar value is `pairValue 17 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 18*w^17 - 17*w^18) / ((1 + w^17) * (1 + w^18))`.
The derivative numerator is `w^16 * Q w`, where
`Q w = 289*w^36 - 324*w^35 - 70*w^18 - 324*w + 289`.
With `y = w + 1/w - 2`, the identity `Q w = w^18 * pairEighteenShift y`
reduces the sign classification to a strictly increasing degree-eighteen
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-20`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionEighteenM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eighteen two-action first coefficient. -/
noncomputable def pairEighteenNum (w : ℝ) : ℝ := 1 + 18 * w ^ 17 - 17 * w ^ 18

/-- Denominator of the fixed exponent-eighteen two-action first coefficient. -/
noncomputable def pairEighteenDen (w : ℝ) : ℝ := (1 + w ^ 17) * (1 + w ^ 18)

/-- The first coefficient at `pairU 17 w`, as a rational function. -/
noncomputable def pairEighteenU (w : ℝ) : ℝ := pairEighteenNum w / pairEighteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairEighteenCritical (w : ℝ) : ℝ :=
  289 * w ^ 36 - 324 * w ^ 35 - 70 * w ^ 18 - 324 * w + 289

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairEighteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eighteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairEighteenShift (y : ℝ) : ℝ :=
  289 * y ^ 18 + 10080 * y ^ 17 + 160650 * y ^ 16 + 1549380 * y ^ 15 +
    10094175 * y ^ 14 + 46961208 * y ^ 13 + 160810650 * y ^ 12 + 411723000 * y ^ 11 +
    792566775 * y ^ 10 + 1144066000 * y ^ 9 + 1225294686 * y ^ 8 + 954775080 * y ^ 7 +
    524665050 * y ^ 6 + 193722480 * y ^ 5 + 44477100 * y ^ 4 + 5534928 * y ^ 3 +
    273105 * y ^ 2 - 140

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairEighteenLower : ℝ :=
  871845146181935518886 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairEighteenUpper : ℝ :=
  871845146181935518887 / 1000000000000000000000


lemma pairEighteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairEighteenDen w := by
  unfold pairEighteenDen
  positivity

lemma pairEighteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 17 w = pairEighteenU w := by
  unfold pairU pairEighteenU pairEighteenNum pairEighteenDen
  norm_num [Real.rpow_natCast]
  have h₁₇ : (1 + w ^ 17 : ℝ) ≠ 0 := by positivity
  have h₁₈ : (1 + w ^ 18 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₇, h₁₈]
  ring

lemma hasDerivAt_pairEighteenNum (w : ℝ) :
    HasDerivAt pairEighteenNum (306 * w ^ 16 - 306 * w ^ 17) w := by
  unfold pairEighteenNum
  convert (((hasDerivAt_pow 17 w).const_mul 18).sub
    ((hasDerivAt_pow 18 w).const_mul 17) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairEighteenDen (w : ℝ) :
    HasDerivAt pairEighteenDen (w ^ 16 * (17 + 18 * w + 35 * w ^ 18)) w := by
  unfold pairEighteenDen
  convert ((hasDerivAt_pow 17 w).add_const 1).mul
    ((hasDerivAt_pow 18 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairEighteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairEighteenU (w ^ 16 * pairEighteenCritical w / (pairEighteenDen w) ^ 2) w := by
  have hD := (pairEighteenDen_pos hw).ne'
  unfold pairEighteenU
  convert (hasDerivAt_pairEighteenNum w).div (hasDerivAt_pairEighteenDen w) hD using 1
  unfold pairEighteenCritical pairEighteenNum pairEighteenDen
  field_simp [hD]
  ring


lemma continuousOn_pairEighteenU : ContinuousOn pairEighteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairEighteenU hw.1).continuousAt.continuousWithinAt

lemma pairEighteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairEighteenCritical w = w ^ 18 * pairEighteenShift (pairEighteenY w) := by
  unfold pairEighteenCritical pairEighteenShift pairEighteenY
  field_simp [hw]
  ring

lemma pairEighteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairEighteenY w = (1 - w) ^ 2 / w := by
  unfold pairEighteenY
  field_simp [hw]
  ring

lemma pairEighteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairEighteenY w := by
  rw [pairEighteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairEighteenShift : StrictMonoOn pairEighteenShift (Ici 0) := by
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
  have h₁₈ : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairEighteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairEighteenY : StrictAntiOn pairEighteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairEighteenY a - pairEighteenY b := by
    rw [show pairEighteenY a - pairEighteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairEighteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairEighteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairEighteenCritical r = 0) : pairEighteenShift (pairEighteenY r) = 0 := by
  have hmul : r ^ 18 * pairEighteenShift (pairEighteenY r) = 0 := by
    rw [← pairEighteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 18 hr.ne')

lemma pairEighteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEighteenCritical r₀ = 0) : 0 < pairEighteenCritical w := by
  have hy : pairEighteenY r₀ < pairEighteenY w :=
    strictAntiOn_pairEighteenY hw hr₀ h
  have hs : pairEighteenShift (pairEighteenY r₀) < pairEighteenShift (pairEighteenY w) :=
    strictMonoOn_pairEighteenShift (pairEighteenY_nonneg hr₀.1) (pairEighteenY_nonneg hw.1) hy
  rw [pairEighteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEighteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 18) hs

lemma pairEighteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEighteenCritical r₀ = 0) : pairEighteenCritical w < 0 := by
  have hy : pairEighteenY w < pairEighteenY r₀ :=
    strictAntiOn_pairEighteenY hr₀ hw h
  have hs : pairEighteenShift (pairEighteenY w) < pairEighteenShift (pairEighteenY r₀) :=
    strictMonoOn_pairEighteenShift (pairEighteenY_nonneg hw.1) (pairEighteenY_nonneg hr₀.1) hy
  rw [pairEighteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEighteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 18) hs

lemma deriv_pairEighteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEighteenCritical r₀ = 0) : 0 < deriv pairEighteenU w := by
  rw [(hasDerivAt_pairEighteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 16)
      (pairEighteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairEighteenDen_pos hw.1.le))

lemma deriv_pairEighteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEighteenCritical r₀ = 0) : deriv pairEighteenU w < 0 := by
  rw [(hasDerivAt_pairEighteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 16)
      (pairEighteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairEighteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairEighteenCritical_root :
    ∃ r ∈ Ioo pairEighteenLower pairEighteenUpper, pairEighteenCritical r = 0 := by
  have hcont : ContinuousOn pairEighteenCritical (Icc pairEighteenLower pairEighteenUpper) := by
    unfold pairEighteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairEighteenCritical pairEighteenLower)
      (-pairEighteenCritical pairEighteenUpper) := by
    constructor <;> norm_num [pairEighteenCritical, pairEighteenLower, pairEighteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairEighteenLower, pairEighteenUpper] : pairEighteenLower ≤ pairEighteenUpper)
    hcont.neg hzero
  have hroot : pairEighteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairEighteenCritical pairEighteenLower ≠ 0 := by
    norm_num [pairEighteenCritical, pairEighteenLower]
  have hupne : pairEighteenCritical pairEighteenUpper ≠ 0 := by
    norm_num [pairEighteenCritical, pairEighteenUpper]
  have hrlow : r ≠ pairEighteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairEighteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairEighteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairEighteenLower pairEighteenUpper,
      pairEighteenCritical r₀ = 0 ∧
      IsMaxOn pairEighteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairEighteenU w < pairEighteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairEighteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairEighteenLower] : (0 : ℝ) < pairEighteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairEighteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairEighteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairEighteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEighteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairEighteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairEighteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEighteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairEighteenCapU : ℝ :=
  pairEighteenNum pairEighteenUpper / pairEighteenDen pairEighteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairEighteenWitnessValue : ℝ := 2 * pairEighteenU pairEighteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairEighteenCap : ℝ := 2 * pairEighteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairEighteenWitnessValueFrac : ℝ :=
  41547326547096529041212328684322690164182785703560218469952711174875238664574509199289115170775937471813694824338670751996974456247483306024871719428983851703230043367634985704912615117006597400715771848400490110567972266859791054686971294997617445274136338935809737971677975804782666931970908645055325590730885602104936955528980169649911481730962979059974862152288497498387810054848800091876514550396262304935150833085448284763328443869558530017028019534968424164172336667503233813529108269960822605530431351777450484843292290543300778372122141563172377569587749390225972192686510547700730230880661003396314039842043089668001170941970106350584196467728372296752406862788029329392145372258207073013425193874084612468514856693 / 34636186534241896172354813335574531009332080842259257048660492658064179985121338068186468974433912376723374929199296344051389580832862890451170384089689332797133043391802844123316343618952023178066935231381945462576922367124676321992436626743896849325120935507881870707288390821156467605390029185070586821825863205381612910544680224595725078428830431457863005070481593776133063968588699908123485449603737695064849166914551715236671556130441469982971980465031575835827663332496766186470891730039177394469568648222549515156707709456699221627877858436827622430412250609774027807313489452299269769119338996603685960157956910331998829058029893649415803532271627703247593137211970670607854627741792926986574806125915387531485143307

/-- The cap as an explicit rational fraction. -/
noncomputable def pairEighteenCapFrac : ℝ :=
  41547326547096529041466698923452549105773158962711865222174253315856610943273618281845289102090504439604997068536046436708316990820268164520859118126419657674595184749973504995765931620680160274790337235392436897453967511068018192753573577899518966306117736042073500596080179735517265949567357991910669080882355188845722564378065921441641330625470521599853342721538635240729455058610896258487232323833762304935150833085448284763328443869558530017028019534968424164172336667503233813529108269960822605530431351777450484843292290543300778372122141563172377569587749390225972192686510547700730230880661003396314039842043089668001170941970106350584196467728372296752406862788029329392145372258207073013425193874084612468514856693 / 34636186534241896172354813335574531009332080842259257048660492658064179985121338068186468974433912376723374929199296344051389580832862890451170384089689332797133043391802844123316343618952023178066935231381945462576922367124676321992436626743896849325120935507881870707288390821156467605390029185070586821825863205381612910544680224595725078428830431457863005070481593776133063968588699908123485449603737695064849166914551715236671556130441469982971980465031575835827663332496766186470891730039177394469568648222549515156707709456699221627877858436827622430412250609774027807313489452299269769119338996603685960157956910331998829058029893649415803532271627703247593137211970670607854627741792926986574806125915387531485143307


lemma pairEighteenWitnessValue_eq_frac :
    pairEighteenWitnessValue = pairEighteenWitnessValueFrac := by
  norm_num [pairEighteenWitnessValue, pairEighteenWitnessValueFrac, pairEighteenU,
    pairEighteenNum, pairEighteenDen, pairEighteenLower]

lemma pairEighteenCap_eq_frac :
    pairEighteenCap = pairEighteenCapFrac := by
  norm_num [pairEighteenCap, pairEighteenCapFrac, pairEighteenCapU,
    pairEighteenNum, pairEighteenDen, pairEighteenLower, pairEighteenUpper]

lemma pairEighteen_root_interval_width :
    pairEighteenUpper - pairEighteenLower < 1 / 100000000000000000000 := by
  norm_num [pairEighteenLower, pairEighteenUpper]

lemma monotoneOn_pairEighteenNum : MonotoneOn pairEighteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairEighteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairEighteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairEighteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 16) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairEighteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairEighteenDen a ≤ pairEighteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairEighteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEighteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairEighteenLower pairEighteenUpper,
      pairEighteenCritical r₀ = 0 ∧
      IsMaxOn pairEighteenU (Icc 0 1) r₀ ∧
      pairEighteenWitnessValue < 2 * pairEighteenU r₀ - 1 ∧
      2 * pairEighteenU r₀ - 1 ≤ pairEighteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEighteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairEighteenLower] : (0 : ℝ) ≤ pairEighteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairEighteenUpper] : pairEighteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairEighteenLower
      (by constructor <;> norm_num [pairEighteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairEighteenWitnessValue]
    linarith
  · have hN : pairEighteenNum r₀ ≤ pairEighteenNum pairEighteenUpper :=
      monotoneOn_pairEighteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairEighteenUpper]) hr₀.2.le
    have hD : pairEighteenDen pairEighteenLower ≤ pairEighteenDen r₀ :=
      pairEighteenDen_mono (by norm_num [pairEighteenLower]) hr₀.1.le
    have hDr : 0 < pairEighteenDen r₀ := pairEighteenDen_pos hr₀0
    have hDl : 0 < pairEighteenDen pairEighteenLower :=
      pairEighteenDen_pos (by norm_num [pairEighteenLower])
    have hNu : 0 ≤ pairEighteenNum pairEighteenUpper := by
      norm_num [pairEighteenNum, pairEighteenUpper]
    have hvalue : pairEighteenU r₀ ≤ pairEighteenCapU := by
      unfold pairEighteenU pairEighteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairEighteenCap]
    linarith

lemma pairEighteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairEighteenU w ≤ pairEighteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEighteen_maximizer_value_bounds
  have h := hmax hw
  change pairEighteenU w ≤ pairEighteenU r₀ at h
  dsimp [pairEighteenCap] at hup
  dsimp [pairEighteenCapU] at hup ⊢
  linarith

lemma one_le_pairEighteenCap : (1 : ℝ) ≤ pairEighteenCap := by
  rw [pairEighteenCap_eq_frac]
  norm_num [pairEighteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventeen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairEighteenU w) : pairValue 17 w = 2 * pairEighteenU w - 1 := by
  have hlower := pairU_lower (s := 17) (w := w) (by norm_num) hw hw1
  rw [pairEighteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEighteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEighteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairEighteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventeen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairEighteenU w ≤ 1) : pairValue 17 w = 1 := by
  have hlower := pairU_lower (s := 17) (w := w) (by norm_num) hw hw1
  rw [pairEighteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEighteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEighteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eighteen two-action scalar value is at most the cap. -/
lemma pairValue_seventeen_le_pairEighteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 17 w ≤ pairEighteenCap := by
  have huCap : pairEighteenU w ≤ pairEighteenCapU :=
    pairEighteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairEighteenU w
  · rw [pairValue_seventeen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairEighteenCap]
    linarith
  · rw [pairValue_seventeen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairEighteenCap

lemma one_le_pairEighteenU_lower : 1 ≤ pairEighteenU pairEighteenLower := by
  norm_num [pairEighteenU, pairEighteenNum, pairEighteenDen, pairEighteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_seventeen_lower_eq_witness :
    pairValue 17 pairEighteenLower = pairEighteenWitnessValue := by
  rw [pairValue_seventeen_eq_two_mul_sub_one
    (by norm_num [pairEighteenLower]) (by norm_num [pairEighteenLower])
    one_le_pairEighteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairEighteenWitnessValue_le_sharpMenuConstant :
    pairEighteenWitnessValue ≤ sharpMenuConstant 2 18 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 18) (w := pairEighteenLower)
    (by norm_num) (by norm_num [pairEighteenLower]) (by norm_num [pairEighteenLower])
  have hsub : (18 : ℝ) - 1 = 17 := by norm_num
  rw [hsub, pairValue_seventeen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eighteen_le_pairEighteenCap :
    sharpMenuConstant 2 18 ≤ pairEighteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 18)]
  apply csSup_le (fixedPairValueSet_nonempty 18)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (18 : ℝ) - 1 = 17 := by norm_num
  rw [hsub]
  exact pairValue_seventeen_le_pairEighteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-eighteen menus. -/
lemma universalMenuBound_two_eighteen_pairEighteenCap :
    UniversalMenuBound 2 18 pairEighteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eighteen_le_pairEighteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eighteen_pairEighteenCap :
    MenuMeanBound (Fin 2) 2 18 pairEighteenCap :=
  universalMenuBound_two_eighteen_pairEighteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_eighteen_pairEighteenCapFrac :
    UniversalMenuBound 2 18 pairEighteenCapFrac := by
  rw [← pairEighteenCap_eq_frac]
  exact universalMenuBound_two_eighteen_pairEighteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eighteen_pairEighteenCapFrac :
    MenuMeanBound (Fin 2) 2 18 pairEighteenCapFrac :=
  universalMenuBound_two_eighteen_pairEighteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-eighteen sharp constant. -/
theorem sharpMenuConstant_two_eighteen_bracket :
    pairEighteenWitnessValue ≤ sharpMenuConstant 2 18 ∧
      sharpMenuConstant 2 18 ≤ pairEighteenCap :=
  ⟨pairEighteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eighteen_le_pairEighteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_eighteen_bracket_frac :
    pairEighteenWitnessValueFrac ≤ sharpMenuConstant 2 18 ∧
      sharpMenuConstant 2 18 ≤ pairEighteenCapFrac := by
  rw [← pairEighteenWitnessValue_eq_frac, ← pairEighteenCap_eq_frac]
  exact sharpMenuConstant_two_eighteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairEighteen_bracket_width_certificate :
    0 < pairEighteenCap - pairEighteenWitnessValue ∧
      pairEighteenCap - pairEighteenWitnessValue < 1 / 1000000000000 := by
  rw [pairEighteenCap_eq_frac, pairEighteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairEighteenCapFrac, pairEighteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairEighteen_bracket_width_certificate_1e20 :
    0 < pairEighteenCap - pairEighteenWitnessValue ∧
      pairEighteenCap - pairEighteenWitnessValue < 1 / 100000000000000000000 := by
  rw [pairEighteenCap_eq_frac, pairEighteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairEighteenCapFrac, pairEighteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionEighteenM7
