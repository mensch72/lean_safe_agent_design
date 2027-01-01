import Trial.Rules.RoughCapFourTwoActionFifteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-sixteen bracket

At exponent sixteen the fixed-pair scalar value is `pairValue 15 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 16w¹⁵ - 15w¹⁶) / ((1 + w¹⁵) * (1 + w¹⁶))`.  The derivative numerator
is `w¹⁴ * Q w`, where `Q` is palindromic of degree thirty-two.  With
`y = w + 1/w - 2`, the identity
`Q w = w¹⁶ * (225y¹⁶ + 6944y¹⁵ + 96720y¹⁴ + 803520y¹³ + 4433000y¹² + 17112000y¹¹ + 47434464y¹⁰ + 95370880y⁹ + 138780180y⁸ + 144187200y⁷ + 104135200y⁶ + 49984896y⁵ + 14798160y⁴ + 2360960y³ + 148800y² - 124)`
reduces the sign classification to a strictly increasing degree-sixteen polynomial
and a strictly decreasing change of variables.
The exact rational bracket has width below `10⁻²⁰`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixteenM2

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixteen two-action first coefficient. -/
noncomputable def pairSixteenNum (w : ℝ) : ℝ := 1 + 16 * w ^ 15 - 15 * w ^ 16

/-- Denominator of the fixed exponent-sixteen two-action first coefficient. -/
noncomputable def pairSixteenDen (w : ℝ) : ℝ := (1 + w ^ 15) * (1 + w ^ 16)

/-- The first coefficient at `pairU 15 w`, as a rational function. -/
noncomputable def pairSixteenU (w : ℝ) : ℝ := pairSixteenNum w / pairSixteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixteenCritical (w : ℝ) : ℝ :=
  225 * w ^ 32 - 256 * w ^ 31 - 62 * w ^ 16 - 256 * w + 225

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairSixteenShift (y : ℝ) : ℝ :=
  225 * y ^ 16 + 6944 * y ^ 15 + 96720 * y ^ 14 + 803520 * y ^ 13 +
    4433000 * y ^ 12 + 17112000 * y ^ 11 + 47434464 * y ^ 10 + 95370880 * y ^ 9 +
    138780180 * y ^ 8 + 144187200 * y ^ 7 + 104135200 * y ^ 6 + 49984896 * y ^ 5 +
    14798160 * y ^ 4 + 2360960 * y ^ 3 + 148800 * y ^ 2 - 124

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixteenLower : ℝ :=
  856542819467501634815 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixteenUpper : ℝ :=
  856542819467501634816 / 1000000000000000000000

lemma pairSixteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixteenDen w := by
  unfold pairSixteenDen
  positivity

lemma pairSixteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 15 w = pairSixteenU w := by
  unfold pairU pairSixteenU pairSixteenNum pairSixteenDen
  norm_num [Real.rpow_natCast]
  have h₁₅ : (1 + w ^ 15 : ℝ) ≠ 0 := by positivity
  have h₁₆ : (1 + w ^ 16 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₅, h₁₆]
  ring

lemma hasDerivAt_pairSixteenNum (w : ℝ) :
    HasDerivAt pairSixteenNum (240 * w ^ 14 - 240 * w ^ 15) w := by
  unfold pairSixteenNum
  convert (((hasDerivAt_pow 15 w).const_mul 16).sub
    ((hasDerivAt_pow 16 w).const_mul 15) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixteenDen (w : ℝ) :
    HasDerivAt pairSixteenDen (w ^ 14 * (15 + 16 * w + 31 * w ^ 16)) w := by
  unfold pairSixteenDen
  convert ((hasDerivAt_pow 15 w).add_const 1).mul
    ((hasDerivAt_pow 16 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixteenU (w ^ 14 * pairSixteenCritical w / (pairSixteenDen w) ^ 2) w := by
  have hD := (pairSixteenDen_pos hw).ne'
  unfold pairSixteenU
  convert (hasDerivAt_pairSixteenNum w).div (hasDerivAt_pairSixteenDen w) hD using 1
  unfold pairSixteenCritical pairSixteenNum pairSixteenDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixteenU : ContinuousOn pairSixteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixteenU hw.1).continuousAt.continuousWithinAt

lemma pairSixteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixteenCritical w = w ^ 16 * pairSixteenShift (pairSixteenY w) := by
  unfold pairSixteenCritical pairSixteenShift pairSixteenY
  field_simp [hw]
  ring

lemma pairSixteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixteenY w = (1 - w) ^ 2 / w := by
  unfold pairSixteenY
  field_simp [hw]
  ring

lemma pairSixteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixteenY w := by
  rw [pairSixteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixteenShift : StrictMonoOn pairSixteenShift (Ici 0) := by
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
  unfold pairSixteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairSixteenY : StrictAntiOn pairSixteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixteenY a - pairSixteenY b := by
    rw [show pairSixteenY a - pairSixteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixteenCritical r = 0) : pairSixteenShift (pairSixteenY r) = 0 := by
  have hmul : r ^ 16 * pairSixteenShift (pairSixteenY r) = 0 := by
    rw [← pairSixteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 16 hr.ne')

lemma pairSixteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixteenCritical r₀ = 0) : 0 < pairSixteenCritical w := by
  have hy : pairSixteenY r₀ < pairSixteenY w :=
    strictAntiOn_pairSixteenY hw hr₀ h
  have hs : pairSixteenShift (pairSixteenY r₀) < pairSixteenShift (pairSixteenY w) :=
    strictMonoOn_pairSixteenShift (pairSixteenY_nonneg hr₀.1) (pairSixteenY_nonneg hw.1) hy
  rw [pairSixteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 16) hs

lemma pairSixteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixteenCritical r₀ = 0) : pairSixteenCritical w < 0 := by
  have hy : pairSixteenY w < pairSixteenY r₀ :=
    strictAntiOn_pairSixteenY hr₀ hw h
  have hs : pairSixteenShift (pairSixteenY w) < pairSixteenShift (pairSixteenY r₀) :=
    strictMonoOn_pairSixteenShift (pairSixteenY_nonneg hw.1) (pairSixteenY_nonneg hr₀.1) hy
  rw [pairSixteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 16) hs

lemma deriv_pairSixteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixteenCritical r₀ = 0) : 0 < deriv pairSixteenU w := by
  rw [(hasDerivAt_pairSixteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 14)
      (pairSixteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixteenDen_pos hw.1.le))

lemma deriv_pairSixteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixteenCritical r₀ = 0) : deriv pairSixteenU w < 0 := by
  rw [(hasDerivAt_pairSixteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 14)
      (pairSixteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairSixteenCritical_root :
    ∃ r ∈ Ioo pairSixteenLower pairSixteenUpper, pairSixteenCritical r = 0 := by
  have hcont : ContinuousOn pairSixteenCritical (Icc pairSixteenLower pairSixteenUpper) := by
    unfold pairSixteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairSixteenCritical pairSixteenLower)
      (-pairSixteenCritical pairSixteenUpper) := by
    constructor <;> norm_num [pairSixteenCritical, pairSixteenLower, pairSixteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixteenLower, pairSixteenUpper] : pairSixteenLower ≤ pairSixteenUpper)
    hcont.neg hzero
  have hroot : pairSixteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairSixteenCritical pairSixteenLower ≠ 0 := by
    norm_num [pairSixteenCritical, pairSixteenLower]
  have hupne : pairSixteenCritical pairSixteenUpper ≠ 0 := by
    norm_num [pairSixteenCritical, pairSixteenUpper]
  have hrlow : r ≠ pairSixteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairSixteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairSixteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixteenLower pairSixteenUpper,
      pairSixteenCritical r₀ = 0 ∧
      IsMaxOn pairSixteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixteenU w < pairSixteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairSixteenLower] : (0 : ℝ) < pairSixteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixteenCapU : ℝ :=
  pairSixteenNum pairSixteenUpper / pairSixteenDen pairSixteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixteenWitnessValue : ℝ := 2 * pairSixteenU pairSixteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixteenCap : ℝ := 2 * pairSixteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairSixteenWitnessValueFrac : ℝ :=
  102192049134071754263906760648205949480402171131247269047536086443461240664981875218761265526894592728984108540214616038541346234895284191863787894968455727298833271811260785265595196079327659614306124808966900885213365438323499798560095242706557653373340586306801644994701780446480239444950411609036619367096616425170446169833928297832073829997572020255145720477994016101324750760020067168853940286464580099856900125821229567104449187760659868016332544132482580120392391115266561211516076966026942269844417141575482080130617164266881663192578347602036814632867224663894878349721157761996247063437274251319087067833731657687565271 / 85195833821112611302258966493091930898437451603194717739545389135661265723108910602451564562539018898398335963261513716800801874832695355481304846666036428904170273820014452168506126379779064109335289522512516657271600698265136564660143960582866689379664658172717625045005447869029579320596518675326524290347842922441399014555191702167926170002427979744854279522005983898675249239979932831146059713535419900143099874178770432895550812239340131983667455867517419879607608884733438788483923033973057730155582858424517919869382835733118336807421652397963185367132775336105121650278842238003752936562725748680912932166268342312434729

/-- The cap as an explicit rational fraction. -/
noncomputable def pairSixteenCapFrac : ℝ :=
  7477467009810128360814931818535787023165907449064412033586947302650145972954749670877354264112399382638911106080599474518215567052229085687170132789229239226387735885804891063202580968092944214209487704399248587148383675831423926372025086285519364324310666241865489237212201507650192276011920961684609577818790618979889189883493188765344595738749172213791150278877610934243274445855126866013702947790091226818797570182041187836910916177609258635341405668230432691736028618190236186208493436538556751452030522554303566838825646165869389989700854702588059607282967658333771586564962763072896126592971286681884419597590121294212093 / 6233841499105800826994558523884775431592984263648393980942345546511799930959188580667187650917489187687683119263037589034205015231660635766924744878002665529573434669757155036719960466813102251902582160183842682239385416946229504731230045896307318735097414012637875003293081551392408242970476976243404216366915335788395049845501831865945817317250827786208849721122389065756725554144873133986297052209908773181202429817958812163089083822390741364658594331769567308263971381809763813791506563461443248547969477445696433161174353834130610010299145297411940392717032341666228413435037236927103873407028713318115580402409878705787907

lemma pairSixteenWitnessValue_eq_frac :
    pairSixteenWitnessValue = pairSixteenWitnessValueFrac := by
  norm_num [pairSixteenWitnessValue, pairSixteenWitnessValueFrac, pairSixteenU,
    pairSixteenNum, pairSixteenDen, pairSixteenLower]

lemma pairSixteenCap_eq_frac :
    pairSixteenCap = pairSixteenCapFrac := by
  norm_num [pairSixteenCap, pairSixteenCapFrac, pairSixteenCapU,
    pairSixteenNum, pairSixteenDen, pairSixteenLower, pairSixteenUpper]

lemma pairSixteen_root_interval_width :
    pairSixteenUpper - pairSixteenLower < 1 / 100000000000000000000 := by
  norm_num [pairSixteenLower, pairSixteenUpper]

lemma monotoneOn_pairSixteenNum : MonotoneOn pairSixteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 14) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairSixteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixteenDen a ≤ pairSixteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixteenLower pairSixteenUpper,
      pairSixteenCritical r₀ = 0 ∧
      IsMaxOn pairSixteenU (Icc 0 1) r₀ ∧
      pairSixteenWitnessValue < 2 * pairSixteenU r₀ - 1 ∧
      2 * pairSixteenU r₀ - 1 ≤ pairSixteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixteenLower] : (0 : ℝ) ≤ pairSixteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixteenUpper] : pairSixteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixteenLower
      (by constructor <;> norm_num [pairSixteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixteenWitnessValue]
    linarith
  · have hN : pairSixteenNum r₀ ≤ pairSixteenNum pairSixteenUpper :=
      monotoneOn_pairSixteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixteenUpper]) hr₀.2.le
    have hD : pairSixteenDen pairSixteenLower ≤ pairSixteenDen r₀ :=
      pairSixteenDen_mono (by norm_num [pairSixteenLower]) hr₀.1.le
    have hDr : 0 < pairSixteenDen r₀ := pairSixteenDen_pos hr₀0
    have hDl : 0 < pairSixteenDen pairSixteenLower :=
      pairSixteenDen_pos (by norm_num [pairSixteenLower])
    have hNu : 0 ≤ pairSixteenNum pairSixteenUpper := by
      norm_num [pairSixteenNum, pairSixteenUpper]
    have hvalue : pairSixteenU r₀ ≤ pairSixteenCapU := by
      unfold pairSixteenU pairSixteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixteenCap]
    linarith

lemma pairSixteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixteenU w ≤ pairSixteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixteen_maximizer_value_bounds
  have h := hmax hw
  change pairSixteenU w ≤ pairSixteenU r₀ at h
  dsimp [pairSixteenCap] at hup
  dsimp [pairSixteenCapU] at hup ⊢
  linarith

lemma one_le_pairSixteenCap : (1 : ℝ) ≤ pairSixteenCap := by
  rw [pairSixteenCap_eq_frac]
  norm_num [pairSixteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fifteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixteenU w) : pairValue 15 w = 2 * pairSixteenU w - 1 := by
  have hlower := pairU_lower (s := 15) (w := w) (by norm_num) hw hw1
  rw [pairSixteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fifteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixteenU w ≤ 1) : pairValue 15 w = 1 := by
  have hlower := pairU_lower (s := 15) (w := w) (by norm_num) hw hw1
  rw [pairSixteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixteen two-action scalar value is at most the cap. -/
lemma pairValue_fifteen_le_pairSixteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 15 w ≤ pairSixteenCap := by
  have huCap : pairSixteenU w ≤ pairSixteenCapU :=
    pairSixteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixteenU w
  · rw [pairValue_fifteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixteenCap]
    linarith
  · rw [pairValue_fifteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixteenCap

lemma one_le_pairSixteenU_lower : 1 ≤ pairSixteenU pairSixteenLower := by
  norm_num [pairSixteenU, pairSixteenNum, pairSixteenDen, pairSixteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fifteen_lower_eq_witness :
    pairValue 15 pairSixteenLower = pairSixteenWitnessValue := by
  rw [pairValue_fifteen_eq_two_mul_sub_one
    (by norm_num [pairSixteenLower]) (by norm_num [pairSixteenLower])
    one_le_pairSixteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixteenWitnessValue_le_sharpMenuConstant :
    pairSixteenWitnessValue ≤ sharpMenuConstant 2 16 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 16) (w := pairSixteenLower)
    (by norm_num) (by norm_num [pairSixteenLower]) (by norm_num [pairSixteenLower])
  have hsub : (16 : ℝ) - 1 = 15 := by norm_num
  rw [hsub, pairValue_fifteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixteen_le_pairSixteenCap :
    sharpMenuConstant 2 16 ≤ pairSixteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 16)]
  apply csSup_le (fixedPairValueSet_nonempty 16)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (16 : ℝ) - 1 = 15 := by norm_num
  rw [hsub]
  exact pairValue_fifteen_le_pairSixteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixteen menus. -/
lemma universalMenuBound_two_sixteen_pairSixteenCap :
    UniversalMenuBound 2 16 pairSixteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixteen_le_pairSixteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixteen_pairSixteenCap :
    MenuMeanBound (Fin 2) 2 16 pairSixteenCap :=
  universalMenuBound_two_sixteen_pairSixteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_sixteen_pairSixteenCapFrac :
    UniversalMenuBound 2 16 pairSixteenCapFrac := by
  rw [← pairSixteenCap_eq_frac]
  exact universalMenuBound_two_sixteen_pairSixteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixteen_pairSixteenCapFrac :
    MenuMeanBound (Fin 2) 2 16 pairSixteenCapFrac :=
  universalMenuBound_two_sixteen_pairSixteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-sixteen sharp constant. -/
theorem sharpMenuConstant_two_sixteen_bracket :
    pairSixteenWitnessValue ≤ sharpMenuConstant 2 16 ∧
      sharpMenuConstant 2 16 ≤ pairSixteenCap :=
  ⟨pairSixteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixteen_le_pairSixteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_sixteen_bracket_frac :
    pairSixteenWitnessValueFrac ≤ sharpMenuConstant 2 16 ∧
      sharpMenuConstant 2 16 ≤ pairSixteenCapFrac := by
  rw [← pairSixteenWitnessValue_eq_frac, ← pairSixteenCap_eq_frac]
  exact sharpMenuConstant_two_sixteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairSixteen_bracket_width_certificate :
    0 < pairSixteenCap - pairSixteenWitnessValue ∧
      pairSixteenCap - pairSixteenWitnessValue < 1 / 1000000000000 := by
  rw [pairSixteenCap_eq_frac, pairSixteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSixteenCapFrac, pairSixteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻¹⁸`. -/
lemma pairSixteen_bracket_width_certificate_1e18 :
    0 < pairSixteenCap - pairSixteenWitnessValue ∧
      pairSixteenCap - pairSixteenWitnessValue < 1 / 1000000000000000000 := by
  rw [pairSixteenCap_eq_frac, pairSixteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSixteenCapFrac, pairSixteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairSixteen_bracket_width_certificate_1e20 :
    0 < pairSixteenCap - pairSixteenWitnessValue ∧
      pairSixteenCap - pairSixteenWitnessValue < 1 / 100000000000000000000 := by
  rw [pairSixteenCap_eq_frac, pairSixteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairSixteenCapFrac, pairSixteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionSixteenM2
