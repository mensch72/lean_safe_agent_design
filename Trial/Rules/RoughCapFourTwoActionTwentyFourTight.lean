import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-four bracket

At exponent twenty-four the fixed-pair scalar value is `pairValue 23 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 24*w^23 - 23*w^24) / ((1 + w^23) * (1 + w^24))`.
The derivative numerator is `w^22 * Q w`, where
`Q w = 529*w^48 - 576*w^47 - 94*w^24 - 576*w + 529`.
With `y = w + 1/w - 2`, the identity `Q w = w^24 * pairTwentyFourShift y`
reduces the sign classification to a strictly increasing degree-twenty-four
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-24`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyFourM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-four two-action first coefficient. -/
noncomputable def pairTwentyFourNum (w : ℝ) : ℝ := 1 + 24 * w ^ 23 - 23 * w ^ 24

/-- Denominator of the fixed exponent-twenty-four two-action first coefficient. -/
noncomputable def pairTwentyFourDen (w : ℝ) : ℝ := (1 + w ^ 23) * (1 + w ^ 24)

/-- The first coefficient at `pairU 23 w`, as a rational function. -/
noncomputable def pairTwentyFourU (w : ℝ) : ℝ := pairTwentyFourNum w / pairTwentyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyFourCritical (w : ℝ) : ℝ :=
  529 * w ^ 48 - 576 * w ^ 47 - 94 * w ^ 24 - 576 * w + 529

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-four polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyFourShift (y : ℝ) : ℝ :=
  529 * y ^24 +
    24816 * y ^23 +
    544824 * y ^22 +
    7437280 * y ^21 +
    70736316 * y ^20 +
    497813472 * y ^19 +
    2687158448 * y ^18 +
    11380906368 * y ^17 +
    38369522070 * y ^16 +
    103874448832 * y ^15 +
    226799230944 * y ^14 +
    399674169216 * y ^13 +
    566998077360 * y ^12 +
    643732905600 * y ^11 +
    579359615040 * y ^10 +
    407697506880 * y ^9 +
    220082676345 * y ^8 +
    88772844240 * y ^7 +
    25792876200 * y ^6 +
    5119788960 * y ^5 +
    639973620 * y ^4 +
    43758880 * y ^3 +
    1193424 * y ^2 - 188

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyFourLower : ℝ :=
  9029250586771316977458651 / 10000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyFourUpper : ℝ :=
  2257312646692829244364663 / 2500000000000000000000000

lemma pairTwentyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyFourDen w := by
  unfold pairTwentyFourDen
  positivity

lemma pairTwentyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 23 w = pairTwentyFourU w := by
  unfold pairU pairTwentyFourU pairTwentyFourNum pairTwentyFourDen
  norm_num [Real.rpow_natCast]
  have h₂₃ : (1 + w ^ 23 : ℝ) ≠ 0 := by positivity
  have h₂₄ : (1 + w ^ 24 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₃, h₂₄]
  ring

lemma hasDerivAt_pairTwentyFourNum (w : ℝ) :
    HasDerivAt pairTwentyFourNum (552 * w ^ 22 - 552 * w ^ 23) w := by
  unfold pairTwentyFourNum
  convert (((hasDerivAt_pow 23 w).const_mul 24).sub
    ((hasDerivAt_pow 24 w).const_mul 23) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyFourDen (w : ℝ) :
    HasDerivAt pairTwentyFourDen (w ^ 22 * (23 + 24 * w + 47 * w ^ 24)) w := by
  unfold pairTwentyFourDen
  convert ((hasDerivAt_pow 23 w).add_const 1).mul
    ((hasDerivAt_pow 24 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyFourU (w ^ 22 * pairTwentyFourCritical w / (pairTwentyFourDen w) ^ 2) w := by
  have hD := (pairTwentyFourDen_pos hw).ne'
  unfold pairTwentyFourU
  convert (hasDerivAt_pairTwentyFourNum w).div (hasDerivAt_pairTwentyFourDen w) hD using 1
  unfold pairTwentyFourCritical pairTwentyFourNum pairTwentyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyFourU : ContinuousOn pairTwentyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyFourU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyFourCritical w = w ^ 24 * pairTwentyFourShift (pairTwentyFourY w) := by
  unfold pairTwentyFourCritical pairTwentyFourShift pairTwentyFourY
  field_simp [hw]
  ring

lemma pairTwentyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyFourY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyFourY
  field_simp [hw]
  ring

lemma pairTwentyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyFourY w := by
  rw [pairTwentyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyFourShift : StrictMonoOn pairTwentyFourShift (Ici 0) := by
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
  have h₂₂ : a ^22 < b ^22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₃ : a ^23 < b ^23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₄ : a ^24 < b ^24 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentyFourShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyFourY : StrictAntiOn pairTwentyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyFourY a - pairTwentyFourY b := by
    rw [show pairTwentyFourY a - pairTwentyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyFourCritical r = 0) : pairTwentyFourShift (pairTwentyFourY r) = 0 := by
  have hmul : r ^ 24 * pairTwentyFourShift (pairTwentyFourY r) = 0 := by
    rw [← pairTwentyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 24 hr.ne')

lemma pairTwentyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyFourCritical r₀ = 0) : 0 < pairTwentyFourCritical w := by
  have hy : pairTwentyFourY r₀ < pairTwentyFourY w :=
    strictAntiOn_pairTwentyFourY hw hr₀ h
  have hs : pairTwentyFourShift (pairTwentyFourY r₀) < pairTwentyFourShift (pairTwentyFourY w) :=
    strictMonoOn_pairTwentyFourShift (pairTwentyFourY_nonneg hr₀.1) (pairTwentyFourY_nonneg hw.1) hy
  rw [pairTwentyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 24) hs

lemma pairTwentyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyFourCritical r₀ = 0) : pairTwentyFourCritical w < 0 := by
  have hy : pairTwentyFourY w < pairTwentyFourY r₀ :=
    strictAntiOn_pairTwentyFourY hr₀ hw h
  have hs : pairTwentyFourShift (pairTwentyFourY w) < pairTwentyFourShift (pairTwentyFourY r₀) :=
    strictMonoOn_pairTwentyFourShift (pairTwentyFourY_nonneg hw.1) (pairTwentyFourY_nonneg hr₀.1) hy
  rw [pairTwentyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 24) hs

lemma deriv_pairTwentyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyFourCritical r₀ = 0) : 0 < deriv pairTwentyFourU w := by
  rw [(hasDerivAt_pairTwentyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 22)
      (pairTwentyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyFourDen_pos hw.1.le))

lemma deriv_pairTwentyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyFourCritical r₀ = 0) : deriv pairTwentyFourU w < 0 := by
  rw [(hasDerivAt_pairTwentyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 22)
      (pairTwentyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyFourCritical_root :
    ∃ r ∈ Ioo pairTwentyFourLower pairTwentyFourUpper, pairTwentyFourCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyFourCritical (Icc pairTwentyFourLower pairTwentyFourUpper) := by
    unfold pairTwentyFourCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyFourCritical pairTwentyFourLower)
      (-pairTwentyFourCritical pairTwentyFourUpper) := by
    constructor <;> norm_num [pairTwentyFourCritical, pairTwentyFourLower, pairTwentyFourUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyFourLower, pairTwentyFourUpper] : pairTwentyFourLower ≤ pairTwentyFourUpper)
    hcont.neg hzero
  have hroot : pairTwentyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyFourCritical pairTwentyFourLower ≠ 0 := by
    norm_num [pairTwentyFourCritical, pairTwentyFourLower]
  have hupne : pairTwentyFourCritical pairTwentyFourUpper ≠ 0 := by
    norm_num [pairTwentyFourCritical, pairTwentyFourUpper]
  have hrlow : r ≠ pairTwentyFourLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyFourUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyFourLower pairTwentyFourUpper,
      pairTwentyFourCritical r₀ = 0 ∧
      IsMaxOn pairTwentyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyFourU w < pairTwentyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyFourLower] : (0 : ℝ) < pairTwentyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyFourCapU : ℝ :=
  pairTwentyFourNum pairTwentyFourUpper / pairTwentyFourDen pairTwentyFourLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyFourWitnessValue : ℝ := 2 * pairTwentyFourU pairTwentyFourLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyFourCap : ℝ := 2 * pairTwentyFourCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyFourWitnessValueFrac : ℝ :=
  142747232957214842337767467277086143827325599946560684592190695338376703226226569977921162042673446208117698829126788788532086166053261561259628634834059638590229713167086046200014943602619746299899128560299493523192597774675843392152734377709287127193205091491739598538913474066266514052877634101083831072343305718526557222110817722249762724012829358871355139287878759860230038598617350640004027852130271165663495826869049162983673399393292797297971127655096878426994622101600407388135069152453011554610439490690023371457913637159651996973810934088933924748287079321063016036753444473143896756923334238047417663562229880600696335942262517349790317400445991716212264518247106085715694761336675920043209895956061882656157848550005871808681228021764305282321630663401546395518386156531767411962889448821571219528445832101059008722761411123698307479416806999397898220656181195082391610048407611387092363481793985899711726122312594823549085532809402236105148821169202835087457868810529340092708132482448503090828551197162559988265738764242220588253666832593685328864971584952986444239513972151939966775955075840063937380537167026509220191410781124882627489911258583631643378195949 / 118995779604913931443666573722947719919825327626462913986807300416177982698204601271820670132275792865214358379973892352858739909301665900815981275375714630498712800572183529973437706036898263243136948380461732029996865170567710162678504224877735393861087093739125482067705044215198668029403795663399804353902783694569842067911113244397031781423288533086545142250042534095390260201655101517389971241376939651275893818088064404148214508708189324470197101455352879510961396201441778759394652399676910265791648872768886190417744547027360530555383468561534126969799134393588812492480492773092187098895701161952582336437770119399303664057737482650209682599554008283787735481752893914284305238663324079956790104043938117343842151449994128191318771978235694717678369336598453604481613843468232588037110551178428780471554167898940991277238588876301692520583193000602101779343818804917608389951592388612907636518206014100288273877687405176450914467190597763894851178830797164912542131189470659907291867517551496909171448802837440011734261235757779411746333167406314671135028415047013555760486027848060033224044924159936062619462832973490779808589218875117372510088741416368356621804051

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyFourCapFrac : ℝ :=
  142747232957214842337767580625055372105044886967329855616457160819570946687801937766684883778248273372086050387641391363377119642110409211107461835572672665894297743633714831079296983962679951471791562123454386696208505751450612646399337877087120456711824693151095155856944027613856089756541785434753755820111440455329472597589646871550164176255993488556473790432997061615371197722456201428921772281677953179908518478727961135312116262617024036355743758516754088476426623364339797927972198560411007110471073815881345869746071334509328610148772194470142332836080864002177285755067624894233209807409425238047417663562229880600696335942262517349790317400445991716212264518247106085715694761336675920043209895956061882656157848550005871808681228021764305282321630663401546395518386156531767411962889448821571219528445832101059008722761411123698307479416806999397898220656181195082391610048407611387092363481793985899711726122312594823549085532809402236105148821169202835087457868810529340092708132482448503090828551197162559988265738764242220588253666832593685328864971584952986444239513972151939966775955075840063937380537167026509220191410781124882627489911258583631643378195949 / 118995779604913931443666573722947719919825327626462913986807300416177982698204601271820670132275792865214358379973892352858739909301665900815981275375714630498712800572183529973437706036898263243136948380461732029996865170567710162678504224877735393861087093739125482067705044215198668029403795663399804353902783694569842067911113244397031781423288533086545142250042534095390260201655101517389971241376939651275893818088064404148214508708189324470197101455352879510961396201441778759394652399676910265791648872768886190417744547027360530555383468561534126969799134393588812492480492773092187098895701161952582336437770119399303664057737482650209682599554008283787735481752893914284305238663324079956790104043938117343842151449994128191318771978235694717678369336598453604481613843468232588037110551178428780471554167898940991277238588876301692520583193000602101779343818804917608389951592388612907636518206014100288273877687405176450914467190597763894851178830797164912542131189470659907291867517551496909171448802837440011734261235757779411746333167406314671135028415047013555760486027848060033224044924159936062619462832973490779808589218875117372510088741416368356621804051

lemma pairTwentyFourWitnessValue_eq_frac :
    pairTwentyFourWitnessValue = pairTwentyFourWitnessValueFrac := by
  norm_num [pairTwentyFourWitnessValue, pairTwentyFourWitnessValueFrac, pairTwentyFourU,
    pairTwentyFourNum, pairTwentyFourDen, pairTwentyFourLower]

lemma pairTwentyFourCap_eq_frac :
    pairTwentyFourCap = pairTwentyFourCapFrac := by
  norm_num [pairTwentyFourCap, pairTwentyFourCapFrac, pairTwentyFourCapU,
    pairTwentyFourNum, pairTwentyFourDen, pairTwentyFourLower, pairTwentyFourUpper]

lemma pairTwentyFour_root_interval_width :
    pairTwentyFourUpper - pairTwentyFourLower < 1 / 1000000000000000000000000 := by
  norm_num [pairTwentyFourLower, pairTwentyFourUpper]

lemma monotoneOn_pairTwentyFourNum : MonotoneOn pairTwentyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyFourNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 22) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyFourDen a ≤ pairTwentyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyFourDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyFourLower pairTwentyFourUpper,
      pairTwentyFourCritical r₀ = 0 ∧
      IsMaxOn pairTwentyFourU (Icc 0 1) r₀ ∧
      pairTwentyFourWitnessValue < 2 * pairTwentyFourU r₀ - 1 ∧
      2 * pairTwentyFourU r₀ - 1 ≤ pairTwentyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyFourLower] : (0 : ℝ) ≤ pairTwentyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyFourUpper] : pairTwentyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyFourLower
      (by constructor <;> norm_num [pairTwentyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyFourWitnessValue]
    linarith
  · have hN : pairTwentyFourNum r₀ ≤ pairTwentyFourNum pairTwentyFourUpper :=
      monotoneOn_pairTwentyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyFourUpper]) hr₀.2.le
    have hD : pairTwentyFourDen pairTwentyFourLower ≤ pairTwentyFourDen r₀ :=
      pairTwentyFourDen_mono (by norm_num [pairTwentyFourLower]) hr₀.1.le
    have hDr : 0 < pairTwentyFourDen r₀ := pairTwentyFourDen_pos hr₀0
    have hDl : 0 < pairTwentyFourDen pairTwentyFourLower :=
      pairTwentyFourDen_pos (by norm_num [pairTwentyFourLower])
    have hNu : 0 ≤ pairTwentyFourNum pairTwentyFourUpper := by
      norm_num [pairTwentyFourNum, pairTwentyFourUpper]
    have hvalue : pairTwentyFourU r₀ ≤ pairTwentyFourCapU := by
      unfold pairTwentyFourU pairTwentyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyFourCap]
    linarith

lemma pairTwentyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyFourU w ≤ pairTwentyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyFour_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyFourU w ≤ pairTwentyFourU r₀ at h
  dsimp [pairTwentyFourCap] at hup
  dsimp [pairTwentyFourCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyFourCap : (1 : ℝ) ≤ pairTwentyFourCap := by
  rw [pairTwentyFourCap_eq_frac]
  norm_num [pairTwentyFourCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyThree_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyFourU w) : pairValue 23 w = 2 * pairTwentyFourU w - 1 := by
  have hlower := pairU_lower (s := 23) (w := w) (by norm_num) hw hw1
  rw [pairTwentyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyThree_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyFourU w ≤ 1) : pairValue 23 w = 1 := by
  have hlower := pairU_lower (s := 23) (w := w) (by norm_num) hw hw1
  rw [pairTwentyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-four two-action scalar value is at most the cap. -/
lemma pairValue_twentyThree_le_pairTwentyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 23 w ≤ pairTwentyFourCap := by
  have huCap : pairTwentyFourU w ≤ pairTwentyFourCapU :=
    pairTwentyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyFourU w
  · rw [pairValue_twentyThree_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyFourCap]
    linarith
  · rw [pairValue_twentyThree_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyFourCap

lemma one_le_pairTwentyFourU_lower : 1 ≤ pairTwentyFourU pairTwentyFourLower := by
  norm_num [pairTwentyFourU, pairTwentyFourNum, pairTwentyFourDen, pairTwentyFourLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyThree_lower_eq_witness :
    pairValue 23 pairTwentyFourLower = pairTwentyFourWitnessValue := by
  rw [pairValue_twentyThree_eq_two_mul_sub_one
    (by norm_num [pairTwentyFourLower]) (by norm_num [pairTwentyFourLower])
    one_le_pairTwentyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyFourWitnessValue_le_sharpMenuConstant :
    pairTwentyFourWitnessValue ≤ sharpMenuConstant 2 24 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 24) (w := pairTwentyFourLower)
    (by norm_num) (by norm_num [pairTwentyFourLower]) (by norm_num [pairTwentyFourLower])
  have hsub : (24 : ℝ) - 1 = 23 := by norm_num
  rw [hsub, pairValue_twentyThree_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_four_le_pairTwentyFourCap :
    sharpMenuConstant 2 24 ≤ pairTwentyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 24)]
  apply csSup_le (fixedPairValueSet_nonempty 24)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (24 : ℝ) - 1 = 23 := by norm_num
  rw [hsub]
  exact pairValue_twentyThree_le_pairTwentyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-four menus. -/
lemma universalMenuBound_two_twenty_four_pairTwentyFourCap :
    UniversalMenuBound 2 24 pairTwentyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_four_le_pairTwentyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_four_pairTwentyFourCap :
    MenuMeanBound (Fin 2) 2 24 pairTwentyFourCap :=
  universalMenuBound_two_twenty_four_pairTwentyFourCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_four_pairTwentyFourCapFrac :
    UniversalMenuBound 2 24 pairTwentyFourCapFrac := by
  rw [← pairTwentyFourCap_eq_frac]
  exact universalMenuBound_two_twenty_four_pairTwentyFourCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_four_pairTwentyFourCapFrac :
    MenuMeanBound (Fin 2) 2 24 pairTwentyFourCapFrac :=
  universalMenuBound_two_twenty_four_pairTwentyFourCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-four sharp constant. -/
theorem sharpMenuConstant_two_twenty_four_bracket :
    pairTwentyFourWitnessValue ≤ sharpMenuConstant 2 24 ∧
      sharpMenuConstant 2 24 ≤ pairTwentyFourCap :=
  ⟨pairTwentyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_four_le_pairTwentyFourCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_four_bracket_frac :
    pairTwentyFourWitnessValueFrac ≤ sharpMenuConstant 2 24 ∧
      sharpMenuConstant 2 24 ≤ pairTwentyFourCapFrac := by
  rw [← pairTwentyFourWitnessValue_eq_frac, ← pairTwentyFourCap_eq_frac]
  exact sharpMenuConstant_two_twenty_four_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentyFour_bracket_width_certificate :
    0 < pairTwentyFourCap - pairTwentyFourWitnessValue ∧
      pairTwentyFourCap - pairTwentyFourWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyFourCap_eq_frac, pairTwentyFourWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFourCapFrac, pairTwentyFourWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentyFour_bracket_width_certificate_1e21 :
    0 < pairTwentyFourCap - pairTwentyFourWitnessValue ∧
      pairTwentyFourCap - pairTwentyFourWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentyFourCap_eq_frac, pairTwentyFourWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFourCapFrac, pairTwentyFourWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁴`. -/
lemma pairTwentyFour_bracket_width_certificate_1e24 :
    0 < pairTwentyFourCap - pairTwentyFourWitnessValue ∧
      pairTwentyFourCap - pairTwentyFourWitnessValue < 1 / 1000000000000000000000000 := by
  rw [pairTwentyFourCap_eq_frac, pairTwentyFourWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFourCapFrac, pairTwentyFourWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyFourM7
