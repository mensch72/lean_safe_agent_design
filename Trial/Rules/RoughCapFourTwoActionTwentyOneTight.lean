import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-one bracket

At exponent twenty-one the fixed-pair scalar value is `pairValue 20 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 21*w^20 - 20*w^21) / ((1 + w^20) * (1 + w^21))`.
The derivative numerator is `w^19 * Q w`, where
`Q w = 400*w^42 - 441*w^41 - 82*w^21 - 441*w + 400`.
With `y = w + 1/w - 2`, the identity `Q w = w^21 * pairTwentyOneShift y`
reduces the sign classification to a strictly increasing degree-twenty-one
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-21`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyOneM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-one two-action first coefficient. -/
noncomputable def pairTwentyOneNum (w : ℝ) : ℝ := 1 + 21 * w ^ 20 - 20 * w ^ 21

/-- Denominator of the fixed exponent-twenty-one two-action first coefficient. -/
noncomputable def pairTwentyOneDen (w : ℝ) : ℝ := (1 + w ^ 20) * (1 + w ^ 21)

/-- The first coefficient at `pairU 20 w`, as a rational function. -/
noncomputable def pairTwentyOneU (w : ℝ) : ℝ := pairTwentyOneNum w / pairTwentyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyOneCritical (w : ℝ) : ℝ :=
  400 * w ^ 42 - 441 * w ^ 41 - 82 * w ^ 21 - 441 * w + 400

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-one polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyOneShift (y : ℝ) : ℝ :=
  400 * y ^21 +
    16359 * y ^20 +
    309960 * y ^19 +
    3610460 * y ^18 +
    28929600 * y ^17 +
    169057350 * y ^16 +
    745355072 * y ^15 +
    2530001760 * y ^14 +
    6687696960 * y ^13 +
    13835947125 * y ^12 +
    22397193000 * y ^11 +
    28220463180 * y ^10 +
    27391509600 * y ^9 +
    20148562350 * y ^8 +
    10965204000 * y ^7 +
    4264246000 * y ^6 +
    1125760944 * y ^5 +
    186247215 * y ^4 +
    16795240 * y ^3 +
    602700 * y ^2 - 164

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyOneLower : ℝ :=
  177905468136445476481 / 200000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyOneUpper : ℝ :=
  8895273406822273824051 / 10000000000000000000000

lemma pairTwentyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyOneDen w := by
  unfold pairTwentyOneDen
  positivity

lemma pairTwentyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 20 w = pairTwentyOneU w := by
  unfold pairU pairTwentyOneU pairTwentyOneNum pairTwentyOneDen
  norm_num [Real.rpow_natCast]
  have h₂₀ : (1 + w ^ 20 : ℝ) ≠ 0 := by positivity
  have h₂₁ : (1 + w ^ 21 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₀, h₂₁]
  ring

lemma hasDerivAt_pairTwentyOneNum (w : ℝ) :
    HasDerivAt pairTwentyOneNum (420 * w ^ 19 - 420 * w ^ 20) w := by
  unfold pairTwentyOneNum
  convert (((hasDerivAt_pow 20 w).const_mul 21).sub
    ((hasDerivAt_pow 21 w).const_mul 20) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyOneDen (w : ℝ) :
    HasDerivAt pairTwentyOneDen (w ^ 19 * (20 + 21 * w + 41 * w ^ 21)) w := by
  unfold pairTwentyOneDen
  convert ((hasDerivAt_pow 20 w).add_const 1).mul
    ((hasDerivAt_pow 21 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyOneU (w ^ 19 * pairTwentyOneCritical w / (pairTwentyOneDen w) ^ 2) w := by
  have hD := (pairTwentyOneDen_pos hw).ne'
  unfold pairTwentyOneU
  convert (hasDerivAt_pairTwentyOneNum w).div (hasDerivAt_pairTwentyOneDen w) hD using 1
  unfold pairTwentyOneCritical pairTwentyOneNum pairTwentyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyOneU : ContinuousOn pairTwentyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyOneU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyOneCritical w = w ^ 21 * pairTwentyOneShift (pairTwentyOneY w) := by
  unfold pairTwentyOneCritical pairTwentyOneShift pairTwentyOneY
  field_simp [hw]
  ring

lemma pairTwentyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyOneY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyOneY
  field_simp [hw]
  ring

lemma pairTwentyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyOneY w := by
  rw [pairTwentyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyOneShift : StrictMonoOn pairTwentyOneShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h₂ : a ^2 < b ^2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃ : a ^3 < b ^3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₄ : a ^4 < b ^4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₅ : a ^5 < b ^5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₆ : a ^6 < b ^6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₇ : a ^7 < b ^7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₈ : a ^8 < b ^8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₉ : a ^9 < b ^9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₀ : a ^10 < b ^10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₁ : a ^11 < b ^11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₂ : a ^12 < b ^12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₃ : a ^13 < b ^13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₄ : a ^14 < b ^14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₅ : a ^15 < b ^15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₆ : a ^16 < b ^16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₇ : a ^17 < b ^17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₈ : a ^18 < b ^18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₁₉ : a ^19 < b ^19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₀ : a ^20 < b ^20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₁ : a ^21 < b ^21 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentyOneShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇,
    h₁₈, h₁₉, h₂₀, h₂₁]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyOneY : StrictAntiOn pairTwentyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyOneY a - pairTwentyOneY b := by
    rw [show pairTwentyOneY a - pairTwentyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyOneCritical r = 0) : pairTwentyOneShift (pairTwentyOneY r) = 0 := by
  have hmul : r ^ 21 * pairTwentyOneShift (pairTwentyOneY r) = 0 := by
    rw [← pairTwentyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 21 hr.ne')

lemma pairTwentyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyOneCritical r₀ = 0) : 0 < pairTwentyOneCritical w := by
  have hy : pairTwentyOneY r₀ < pairTwentyOneY w :=
    strictAntiOn_pairTwentyOneY hw hr₀ h
  have hs : pairTwentyOneShift (pairTwentyOneY r₀) < pairTwentyOneShift (pairTwentyOneY w) :=
    strictMonoOn_pairTwentyOneShift (pairTwentyOneY_nonneg hr₀.1) (pairTwentyOneY_nonneg hw.1) hy
  rw [pairTwentyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 21) hs

lemma pairTwentyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyOneCritical r₀ = 0) : pairTwentyOneCritical w < 0 := by
  have hy : pairTwentyOneY w < pairTwentyOneY r₀ :=
    strictAntiOn_pairTwentyOneY hr₀ hw h
  have hs : pairTwentyOneShift (pairTwentyOneY w) < pairTwentyOneShift (pairTwentyOneY r₀) :=
    strictMonoOn_pairTwentyOneShift (pairTwentyOneY_nonneg hw.1) (pairTwentyOneY_nonneg hr₀.1) hy
  rw [pairTwentyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 21) hs

lemma deriv_pairTwentyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyOneCritical r₀ = 0) : 0 < deriv pairTwentyOneU w := by
  rw [(hasDerivAt_pairTwentyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 19)
      (pairTwentyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyOneDen_pos hw.1.le))

lemma deriv_pairTwentyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyOneCritical r₀ = 0) : deriv pairTwentyOneU w < 0 := by
  rw [(hasDerivAt_pairTwentyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 19)
      (pairTwentyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyOneCritical_root :
    ∃ r ∈ Ioo pairTwentyOneLower pairTwentyOneUpper, pairTwentyOneCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyOneCritical (Icc pairTwentyOneLower pairTwentyOneUpper) := by
    unfold pairTwentyOneCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyOneCritical pairTwentyOneLower)
      (-pairTwentyOneCritical pairTwentyOneUpper) := by
    constructor <;> norm_num [pairTwentyOneCritical, pairTwentyOneLower, pairTwentyOneUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyOneLower, pairTwentyOneUpper] : pairTwentyOneLower ≤ pairTwentyOneUpper)
    hcont.neg hzero
  have hroot : pairTwentyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyOneCritical pairTwentyOneLower ≠ 0 := by
    norm_num [pairTwentyOneCritical, pairTwentyOneLower]
  have hupne : pairTwentyOneCritical pairTwentyOneUpper ≠ 0 := by
    norm_num [pairTwentyOneCritical, pairTwentyOneUpper]
  have hrlow : r ≠ pairTwentyOneLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyOneUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyOneLower pairTwentyOneUpper,
      pairTwentyOneCritical r₀ = 0 ∧
      IsMaxOn pairTwentyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyOneU w < pairTwentyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairTwentyOneLower] : (0 : ℝ) < pairTwentyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyOneCapU : ℝ :=
  pairTwentyOneNum pairTwentyOneUpper / pairTwentyOneDen pairTwentyOneLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyOneWitnessValue : ℝ := 2 * pairTwentyOneU pairTwentyOneLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyOneCap : ℝ := 2 * pairTwentyOneCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyOneWitnessValueFrac : ℝ :=
  1494817219336875564700078795619399932276392642068366360142074839607511971364135089746801311211336047755957537722033300850263676746444536563521198281610868296132586405390263823161414204309702340166464779343888504526771676387430072220231416742742019858941081305618118353823399916052249550742903665281542261879564065747851530783068411262154446462615785150907098174689346937670967316817440450306260882605557793962402603771032830041453582602117023963090671956893025393795974297354249475839027668959011647423439071376919945953360688924804220979729843778336036981983977709045586216027059724607211797511424003621826319788458783117437039633403611052948710464311343282527905565795992849362459571536851295694211291369147757806352737505594209906588285189300459900038575947502016049659871611107566551463181156409157459528463205344469193276905539 / 1246123237724086338072451161404846806091056202492603720100653400332027615699270300065548486095117787078900588782280625030740951149406279983185382718182696848569823055738096993329591559877418520491899357875514703914952525783019269813559897105038905365120867741050954049269835328547473966505936277708422344161094947968949808314348163730385929271976744603027564926534427337636999533206214501680615847970819264247385773575344533552172017397882976036909328043106974606204025702645750524160972331040988352576560928623080054046639311075195779020270156221663963018016022290954413783972940275392788202488575996378173680211541216882562960366596388947051289535688656717472094434204007150637540428463148704305788708630852242193647262494405790093411714810699540099961424052497983950340128388892433448536818843590842540471536794655530806723094461

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyOneCapFrac : ℝ :=
  4484451658010626694103389159108131766755004076402053679735102084779976691809548285779789195707291399515530771105696725476831447688956564207506471396269143086673527398711437166876098582223262173449871199308278138890300412130963716051376244853827173530677879362745445652967333179222678016302904979467649934139612795539805577118459830230077915748387074705196183686092385564706605093544036662078923395913168273533727141780378506578124576894852894174848008233548341870168368997662748427517083006877034942270317214130759837860082066774412662939189531335008110945951933127136758648081179173821635392534272010865478959365376349352311118900210833158846131392934029847583716697387978548087378714610553887082633874107443273419058212516782629719764855567901379700115727842506048148979614833322699654389543469227472378585389616033407579830716617 / 3738369713172259014217353484214540418273168607477811160301960200996082847097810900196645458285353361236701766346841875092222853448218839949556148154548090545709469167214290979988774679632255561475698073626544111744857577349057809440679691315116716095362603223152862147809505985642421899517808833125267032483284843906849424943044491191157787815930233809082694779603282012910998599618643505041847543912457792742157320726033600656516052193648928110727984129320923818612077107937251572482916993122965057729682785869240162139917933225587337060810468664991889054048066872863241351918820826178364607465727989134521040634623650647688881099789166841153868607065970152416283302612021451912621285389446112917366125892556726580941787483217370280235144432098620299884272157493951851020385166677300345610456530772527621414610383966592420169283383

lemma pairTwentyOneWitnessValue_eq_frac :
    pairTwentyOneWitnessValue = pairTwentyOneWitnessValueFrac := by
  norm_num [pairTwentyOneWitnessValue, pairTwentyOneWitnessValueFrac, pairTwentyOneU,
    pairTwentyOneNum, pairTwentyOneDen, pairTwentyOneLower]

lemma pairTwentyOneCap_eq_frac :
    pairTwentyOneCap = pairTwentyOneCapFrac := by
  norm_num [pairTwentyOneCap, pairTwentyOneCapFrac, pairTwentyOneCapU,
    pairTwentyOneNum, pairTwentyOneDen, pairTwentyOneLower, pairTwentyOneUpper]

lemma pairTwentyOne_root_interval_width :
    pairTwentyOneUpper - pairTwentyOneLower < 1 / 1000000000000000000000 := by
  norm_num [pairTwentyOneLower, pairTwentyOneUpper]

lemma monotoneOn_pairTwentyOneNum : MonotoneOn pairTwentyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyOneNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 19) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyOneDen a ≤ pairTwentyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyOneDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyOneLower pairTwentyOneUpper,
      pairTwentyOneCritical r₀ = 0 ∧
      IsMaxOn pairTwentyOneU (Icc 0 1) r₀ ∧
      pairTwentyOneWitnessValue < 2 * pairTwentyOneU r₀ - 1 ∧
      2 * pairTwentyOneU r₀ - 1 ≤ pairTwentyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyOneLower] : (0 : ℝ) ≤ pairTwentyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyOneUpper] : pairTwentyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyOneLower
      (by constructor <;> norm_num [pairTwentyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyOneWitnessValue]
    linarith
  · have hN : pairTwentyOneNum r₀ ≤ pairTwentyOneNum pairTwentyOneUpper :=
      monotoneOn_pairTwentyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyOneUpper]) hr₀.2.le
    have hD : pairTwentyOneDen pairTwentyOneLower ≤ pairTwentyOneDen r₀ :=
      pairTwentyOneDen_mono (by norm_num [pairTwentyOneLower]) hr₀.1.le
    have hDr : 0 < pairTwentyOneDen r₀ := pairTwentyOneDen_pos hr₀0
    have hDl : 0 < pairTwentyOneDen pairTwentyOneLower :=
      pairTwentyOneDen_pos (by norm_num [pairTwentyOneLower])
    have hNu : 0 ≤ pairTwentyOneNum pairTwentyOneUpper := by
      norm_num [pairTwentyOneNum, pairTwentyOneUpper]
    have hvalue : pairTwentyOneU r₀ ≤ pairTwentyOneCapU := by
      unfold pairTwentyOneU pairTwentyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyOneCap]
    linarith

lemma pairTwentyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyOneU w ≤ pairTwentyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyOne_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyOneU w ≤ pairTwentyOneU r₀ at h
  dsimp [pairTwentyOneCap] at hup
  dsimp [pairTwentyOneCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyOneCap : (1 : ℝ) ≤ pairTwentyOneCap := by
  rw [pairTwentyOneCap_eq_frac]
  norm_num [pairTwentyOneCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twenty_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyOneU w) : pairValue 20 w = 2 * pairTwentyOneU w - 1 := by
  have hlower := pairU_lower (s := 20) (w := w) (by norm_num) hw hw1
  rw [pairTwentyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twenty_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyOneU w ≤ 1) : pairValue 20 w = 1 := by
  have hlower := pairU_lower (s := 20) (w := w) (by norm_num) hw hw1
  rw [pairTwentyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-one two-action scalar value is at most the cap. -/
lemma pairValue_twenty_le_pairTwentyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 20 w ≤ pairTwentyOneCap := by
  have huCap : pairTwentyOneU w ≤ pairTwentyOneCapU :=
    pairTwentyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyOneU w
  · rw [pairValue_twenty_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyOneCap]
    linarith
  · rw [pairValue_twenty_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyOneCap

lemma one_le_pairTwentyOneU_lower : 1 ≤ pairTwentyOneU pairTwentyOneLower := by
  norm_num [pairTwentyOneU, pairTwentyOneNum, pairTwentyOneDen, pairTwentyOneLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twenty_lower_eq_witness :
    pairValue 20 pairTwentyOneLower = pairTwentyOneWitnessValue := by
  rw [pairValue_twenty_eq_two_mul_sub_one
    (by norm_num [pairTwentyOneLower]) (by norm_num [pairTwentyOneLower])
    one_le_pairTwentyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyOneWitnessValue_le_sharpMenuConstant :
    pairTwentyOneWitnessValue ≤ sharpMenuConstant 2 21 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 21) (w := pairTwentyOneLower)
    (by norm_num) (by norm_num [pairTwentyOneLower]) (by norm_num [pairTwentyOneLower])
  have hsub : (21 : ℝ) - 1 = 20 := by norm_num
  rw [hsub, pairValue_twenty_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_one_le_pairTwentyOneCap :
    sharpMenuConstant 2 21 ≤ pairTwentyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 21)]
  apply csSup_le (fixedPairValueSet_nonempty 21)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (21 : ℝ) - 1 = 20 := by norm_num
  rw [hsub]
  exact pairValue_twenty_le_pairTwentyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-one menus. -/
lemma universalMenuBound_two_twenty_one_pairTwentyOneCap :
    UniversalMenuBound 2 21 pairTwentyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_one_le_pairTwentyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_one_pairTwentyOneCap :
    MenuMeanBound (Fin 2) 2 21 pairTwentyOneCap :=
  universalMenuBound_two_twenty_one_pairTwentyOneCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_one_pairTwentyOneCapFrac :
    UniversalMenuBound 2 21 pairTwentyOneCapFrac := by
  rw [← pairTwentyOneCap_eq_frac]
  exact universalMenuBound_two_twenty_one_pairTwentyOneCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_one_pairTwentyOneCapFrac :
    MenuMeanBound (Fin 2) 2 21 pairTwentyOneCapFrac :=
  universalMenuBound_two_twenty_one_pairTwentyOneCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-one sharp constant. -/
theorem sharpMenuConstant_two_twenty_one_bracket :
    pairTwentyOneWitnessValue ≤ sharpMenuConstant 2 21 ∧
      sharpMenuConstant 2 21 ≤ pairTwentyOneCap :=
  ⟨pairTwentyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_one_le_pairTwentyOneCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_one_bracket_frac :
    pairTwentyOneWitnessValueFrac ≤ sharpMenuConstant 2 21 ∧
      sharpMenuConstant 2 21 ≤ pairTwentyOneCapFrac := by
  rw [← pairTwentyOneWitnessValue_eq_frac, ← pairTwentyOneCap_eq_frac]
  exact sharpMenuConstant_two_twenty_one_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentyOne_bracket_width_certificate :
    0 < pairTwentyOneCap - pairTwentyOneWitnessValue ∧
      pairTwentyOneCap - pairTwentyOneWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyOneCap_eq_frac, pairTwentyOneWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyOneCapFrac, pairTwentyOneWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentyOne_bracket_width_certificate_1e21 :
    0 < pairTwentyOneCap - pairTwentyOneWitnessValue ∧
      pairTwentyOneCap - pairTwentyOneWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentyOneCap_eq_frac, pairTwentyOneWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyOneCapFrac, pairTwentyOneWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyOneM8
