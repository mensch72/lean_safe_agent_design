import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-six bracket

At exponent twenty-six the fixed-pair scalar value is `pairValue 25 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 26*w^25 - 25*w^26) / ((1 + w^25) * (1 + w^26))`.
The derivative numerator is `w^24 * Q w`, where
`Q w = 625*w^52 - 676*w^51 - 102*w^26 - 676*w + 625`.
With `y = w + 1/w - 2`, the identity `Q w = w^26 * pairTwentySixShift y`
reduces the sign classification to a strictly increasing degree-twenty-six
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-25`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentySixM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-six two-action first coefficient. -/
noncomputable def pairTwentySixNum (w : ℝ) : ℝ := 1 + 26 * w ^ 25 - 25 * w ^ 26

/-- Denominator of the fixed exponent-twenty-six two-action first coefficient. -/
noncomputable def pairTwentySixDen (w : ℝ) : ℝ := (1 + w ^ 25) * (1 + w ^ 26)

/-- The first coefficient at `pairU 25 w`, as a rational function. -/
noncomputable def pairTwentySixU (w : ℝ) : ℝ := pairTwentySixNum w / pairTwentySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentySixCritical (w : ℝ) : ℝ :=
  625 * w ^ 52 - 676 * w ^ 51 - 102 * w ^ 26 - 676 * w + 625

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-six polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentySixShift (y : ℝ) : ℝ :=
  625 * y ^ 26 +
    31824 * y ^ 25 +
    762450 * y ^ 24 +
    11425700 * y ^ 23 +
    120085875 * y ^ 22 +
    940797000 * y ^ 21 +
    5700184490 * y ^ 20 +
    27351534600 * y ^ 19 +
    105580810725 * y ^ 18 +
    331233916000 * y ^ 17 +
    849796769250 * y ^ 16 +
    1788178413840 * y ^ 15 +
    3086736547700 * y ^ 14 +
    4360459975200 * y ^ 13 +
    5015651355000 * y ^ 12 +
    4661009340000 * y ^ 11 +
    3460799434950 * y ^ 10 +
    2022458724000 * y ^ 9 +
    911638591500 * y ^ 8 +
    308449147500 * y ^ 7 +
    75453958125 * y ^ 6 +
    12647520600 * y ^ 5 +
    1338099750 * y ^ 4 +
    77571000 * y ^ 3 +
    1795625 * y ^ 2 - 204

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentySixLower : ℝ :=
  910187639462417161662893858 / 1000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentySixUpper : ℝ :=
  910187639462417161662893859 / 1000000000000000000000000000

lemma pairTwentySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentySixDen w := by
  unfold pairTwentySixDen
  positivity

lemma pairTwentySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 25 w = pairTwentySixU w := by
  unfold pairU pairTwentySixU pairTwentySixNum pairTwentySixDen
  norm_num [Real.rpow_natCast]
  have h₂₅ : (1 + w ^ 25 : ℝ) ≠ 0 := by positivity
  have h₂₆ : (1 + w ^ 26 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₅, h₂₆]
  ring

lemma hasDerivAt_pairTwentySixNum (w : ℝ) :
    HasDerivAt pairTwentySixNum (650 * w ^ 24 - 650 * w ^ 25) w := by
  unfold pairTwentySixNum
  convert (((hasDerivAt_pow 25 w).const_mul 26).sub
    ((hasDerivAt_pow 26 w).const_mul 25) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentySixDen (w : ℝ) :
    HasDerivAt pairTwentySixDen (w ^ 24 * (25 + 26 * w + 51 * w ^ 26)) w := by
  unfold pairTwentySixDen
  convert ((hasDerivAt_pow 25 w).add_const 1).mul
    ((hasDerivAt_pow 26 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentySixU (w ^ 24 * pairTwentySixCritical w / (pairTwentySixDen w) ^ 2) w := by
  have hD := (pairTwentySixDen_pos hw).ne'
  unfold pairTwentySixU
  convert (hasDerivAt_pairTwentySixNum w).div (hasDerivAt_pairTwentySixDen w) hD using 1
  unfold pairTwentySixCritical pairTwentySixNum pairTwentySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentySixU : ContinuousOn pairTwentySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentySixU hw.1).continuousAt.continuousWithinAt

lemma pairTwentySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentySixCritical w = w ^ 26 * pairTwentySixShift (pairTwentySixY w) := by
  unfold pairTwentySixCritical pairTwentySixShift pairTwentySixY
  field_simp [hw]
  ring

lemma pairTwentySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentySixY w = (1 - w) ^ 2 / w := by
  unfold pairTwentySixY
  field_simp [hw]
  ring

lemma pairTwentySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentySixY w := by
  rw [pairTwentySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentySixShift : StrictMonoOn pairTwentySixShift (Ici 0) := by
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
  have h₂₅ : a ^25 < b ^25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₆ : a ^26 < b ^26 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentySixShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentySixY : StrictAntiOn pairTwentySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentySixY a - pairTwentySixY b := by
    rw [show pairTwentySixY a - pairTwentySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentySixCritical r = 0) : pairTwentySixShift (pairTwentySixY r) = 0 := by
  have hmul : r ^ 26 * pairTwentySixShift (pairTwentySixY r) = 0 := by
    rw [← pairTwentySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 26 hr.ne')

lemma pairTwentySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentySixCritical r₀ = 0) : 0 < pairTwentySixCritical w := by
  have hy : pairTwentySixY r₀ < pairTwentySixY w :=
    strictAntiOn_pairTwentySixY hw hr₀ h
  have hs : pairTwentySixShift (pairTwentySixY r₀) < pairTwentySixShift (pairTwentySixY w) :=
    strictMonoOn_pairTwentySixShift (pairTwentySixY_nonneg hr₀.1) (pairTwentySixY_nonneg hw.1) hy
  rw [pairTwentySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 26) hs

lemma pairTwentySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentySixCritical r₀ = 0) : pairTwentySixCritical w < 0 := by
  have hy : pairTwentySixY w < pairTwentySixY r₀ :=
    strictAntiOn_pairTwentySixY hr₀ hw h
  have hs : pairTwentySixShift (pairTwentySixY w) < pairTwentySixShift (pairTwentySixY r₀) :=
    strictMonoOn_pairTwentySixShift (pairTwentySixY_nonneg hw.1) (pairTwentySixY_nonneg hr₀.1) hy
  rw [pairTwentySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 26) hs

lemma deriv_pairTwentySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentySixCritical r₀ = 0) : 0 < deriv pairTwentySixU w := by
  rw [(hasDerivAt_pairTwentySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 24)
      (pairTwentySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentySixDen_pos hw.1.le))

lemma deriv_pairTwentySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentySixCritical r₀ = 0) : deriv pairTwentySixU w < 0 := by
  rw [(hasDerivAt_pairTwentySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 24)
      (pairTwentySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentySixDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentySixCritical_root :
    ∃ r ∈ Ioo pairTwentySixLower pairTwentySixUpper, pairTwentySixCritical r = 0 := by
  have hcont : ContinuousOn pairTwentySixCritical (Icc pairTwentySixLower pairTwentySixUpper) := by
    unfold pairTwentySixCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentySixCritical pairTwentySixLower)
      (-pairTwentySixCritical pairTwentySixUpper) := by
    constructor <;> norm_num [pairTwentySixCritical, pairTwentySixLower, pairTwentySixUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentySixLower, pairTwentySixUpper] : pairTwentySixLower ≤ pairTwentySixUpper)
    hcont.neg hzero
  have hroot : pairTwentySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentySixCritical pairTwentySixLower ≠ 0 := by
    norm_num [pairTwentySixCritical, pairTwentySixLower]
  have hupne : pairTwentySixCritical pairTwentySixUpper ≠ 0 := by
    norm_num [pairTwentySixCritical, pairTwentySixUpper]
  have hrlow : r ≠ pairTwentySixLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentySixUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentySixLower pairTwentySixUpper,
      pairTwentySixCritical r₀ = 0 ∧
      IsMaxOn pairTwentySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentySixU w < pairTwentySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentySixLower] : (0 : ℝ) < pairTwentySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentySixCapU : ℝ :=
  pairTwentySixNum pairTwentySixUpper / pairTwentySixDen pairTwentySixLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentySixWitnessValue : ℝ := 2 * pairTwentySixU pairTwentySixLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentySixCap : ℝ := 2 * pairTwentySixCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentySixWitnessValueFrac : ℝ :=
  633918149617133256138789094886109659941003444503065198188722415197150739952674161245339347540840939924478982549493678904232127809819228864450566552164839192182088881399017095873191347683639497373506703603000650776830199400764058706872468824586323968443745608634120871380956856768996885315885915393077476209857699664040938542966396204540812102654841512564246545403940571761664487973098756752469357629840842426811780460033904380771225401926887157029357499404214395028660120371778170339417436265738707600588027930523092151768479368506573793993210294618133720922594848237350224099256278981537257157538865894552663156155086043690636461727487574667755180566255113747083259233841107696983594025299493706368770394283741322383046524730162168807121827633832010959038750411646308463087221840622882476295502570560688930661964779333457945493153921399659380683615501523028254229514049511446297756334955068908346674138231741050187156306967324729332633544788524159683496415476811891260514211356708390625872449036137820126634559821104327328308761072897103824900610291848246580401104573231271388528779736283191321687033186128232977135225261389973220696696813449330756300085548105797812435156962273083583680992765211122408737517164294425161460733546587952458802115390615548773674367177059605604355018183677455620282069103738091145851038935451177642106134818811023901322866869429071 / 528436378450234312520657960807179889501051764375664712997166804306241949029471220472452855541651676850370109132461241723885377396028409325196470484611840125940842207193597466231646467088168667149355626673088482660028903503763219457066637704664100457579922780786195865660575181308612694940690255176309131748208536924178886807393915246398075657384110060922257717814265602401075643237459649564615543291237477375501669888260760763225603665316094342578719560247758048327502804497635762591654870340618016353922330412236027260196171540409795484186808521533734678227941045788055869986239639483479107509107641410025035390066590747750410440644261768012277903419949521466604672433641502324988344901021296048021946158450633677616953475269837831192878172366167989040961249588353691536912778159377117523704497429439311069338035220666542054506846078600340619316384498476971745770485950488553702243665044931091653325861768258949812843693032675270667366455211475840316503584523188108739485788643291609374127550963862179873365440178895672671691238927102896175099389708151753419598895426768728611471220263716808678312966813871767022864774738610026779303303186550669243699914451894202187564843037726916416319007234788877591262482835705574838539266453412047541197884609384451226325632822940394395644981816322544379717930896261908854148961064548822357893865181188976098677133130570929

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentySixCapFrac : ℝ :=
  57628922692466659648980827300433814834574664743837709242268731211904821291582478206834619905870443625615233999349268745406591019182401950101953348502373763017723608678731571735774208735044326925259639270749171972226071456593791200170944963492312953079028785061280850655990278553149312799019654872574683288810946104072232461510667872342884756798749500728682155016837237219604263025140727302394313282580006060933617818096223848274758893874661393946967377359678783843288713980342315615981669255515194043835634168640061574033936598655204161754363440808811950685282405454488716321738956842916597897652535706706685090102918412967154991676489172798134527349707001198160428956875233512175716807798084241506935800547085632552286474723421836013715620693984728269003522764695118951189747440056625679663227506414608084605633161757587085953923083763605398243965045593002568566319459046495117977848632278991667879467111976459107923300633393157212057594980774923607590583225164717387319473759700762784170222639648892738784959983736757029846251006627009438627328208349840598218282233930115580775343612389381029244275744193475725194111387399088474608790619404484614209098686191436164766832451115734871243726615019192946248865196754038651041884867871632041709283217328686252152215197914509600395910743970677783662006282158008285986458085041016149282375892619183991029351533584461 / 48039670768203119320059814618834535409186524034151337545196982209658359002679201861132077776513788804579100830223749247625943399638946302290588225873803647812803837017599769657422406098924424286305056970280771150911718500342110859733330700424009132507265707344199624150961380118964790449153659561482648340746230629470807891581265022399825059762191823720205247074024145672825058476132695414965049390112497943227424535296432796656873060483281303870792687295250731666136618590694160235604988212783456032174757310203275205472379230946345044016982592866703152566176458708005079089658149043952646137191603764547730490006053704340946403694932888001116173038177229224236788403058318393180758627365572368001995105313693970692450315933621621017534379306015271730996477235304881048810252559943374320336772493585391915394366838242412914046076916236394601756034954406997431433680540953504882022151367721008332120532888023540892076699366606842787942405019225076392409416774835282612680526240299237215829777360351107261215040016263242970153748993372990561372671791650159401781717766069884419224656387610618970755724255806524274805888612600911525391209380595515385790901313808563835233167548884265128756273384980807053751134803245961348958115132128367958290716782671313747847784802085490399604089256029322216337993717841991714013541914958983850717624107380816008970648466415539

lemma pairTwentySixWitnessValue_eq_frac :
    pairTwentySixWitnessValue = pairTwentySixWitnessValueFrac := by
  norm_num [pairTwentySixWitnessValue, pairTwentySixWitnessValueFrac, pairTwentySixU,
    pairTwentySixNum, pairTwentySixDen, pairTwentySixLower]

lemma pairTwentySixCap_eq_frac :
    pairTwentySixCap = pairTwentySixCapFrac := by
  norm_num [pairTwentySixCap, pairTwentySixCapFrac, pairTwentySixCapU,
    pairTwentySixNum, pairTwentySixDen, pairTwentySixLower, pairTwentySixUpper]

lemma pairTwentySix_root_interval_width :
    pairTwentySixUpper - pairTwentySixLower < 1 / 100000000000000000000000000 := by
  norm_num [pairTwentySixLower, pairTwentySixUpper]

lemma monotoneOn_pairTwentySixNum : MonotoneOn pairTwentySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentySixNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 24) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentySixDen a ≤ pairTwentySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentySixDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentySixLower pairTwentySixUpper,
      pairTwentySixCritical r₀ = 0 ∧
      IsMaxOn pairTwentySixU (Icc 0 1) r₀ ∧
      pairTwentySixWitnessValue < 2 * pairTwentySixU r₀ - 1 ∧
      2 * pairTwentySixU r₀ - 1 ≤ pairTwentySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentySixLower] : (0 : ℝ) ≤ pairTwentySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentySixUpper] : pairTwentySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentySixLower
      (by constructor <;> norm_num [pairTwentySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentySixWitnessValue]
    linarith
  · have hN : pairTwentySixNum r₀ ≤ pairTwentySixNum pairTwentySixUpper :=
      monotoneOn_pairTwentySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentySixUpper]) hr₀.2.le
    have hD : pairTwentySixDen pairTwentySixLower ≤ pairTwentySixDen r₀ :=
      pairTwentySixDen_mono (by norm_num [pairTwentySixLower]) hr₀.1.le
    have hDr : 0 < pairTwentySixDen r₀ := pairTwentySixDen_pos hr₀0
    have hDl : 0 < pairTwentySixDen pairTwentySixLower :=
      pairTwentySixDen_pos (by norm_num [pairTwentySixLower])
    have hNu : 0 ≤ pairTwentySixNum pairTwentySixUpper := by
      norm_num [pairTwentySixNum, pairTwentySixUpper]
    have hvalue : pairTwentySixU r₀ ≤ pairTwentySixCapU := by
      unfold pairTwentySixU pairTwentySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentySixCap]
    linarith

lemma pairTwentySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentySixU w ≤ pairTwentySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentySix_maximizer_value_bounds
  have h := hmax hw
  change pairTwentySixU w ≤ pairTwentySixU r₀ at h
  dsimp [pairTwentySixCap] at hup
  dsimp [pairTwentySixCapU] at hup ⊢
  linarith

lemma one_le_pairTwentySixCap : (1 : ℝ) ≤ pairTwentySixCap := by
  rw [pairTwentySixCap_eq_frac]
  norm_num [pairTwentySixCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyFive_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentySixU w) : pairValue 25 w = 2 * pairTwentySixU w - 1 := by
  have hlower := pairU_lower (s := 25) (w := w) (by norm_num) hw hw1
  rw [pairTwentySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyFive_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentySixU w ≤ 1) : pairValue 25 w = 1 := by
  have hlower := pairU_lower (s := 25) (w := w) (by norm_num) hw hw1
  rw [pairTwentySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-six two-action scalar value is at most the cap. -/
lemma pairValue_twentyFive_le_pairTwentySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 25 w ≤ pairTwentySixCap := by
  have huCap : pairTwentySixU w ≤ pairTwentySixCapU :=
    pairTwentySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentySixU w
  · rw [pairValue_twentyFive_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentySixCap]
    linarith
  · rw [pairValue_twentyFive_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentySixCap

lemma one_le_pairTwentySixU_lower : 1 ≤ pairTwentySixU pairTwentySixLower := by
  norm_num [pairTwentySixU, pairTwentySixNum, pairTwentySixDen, pairTwentySixLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyFive_lower_eq_witness :
    pairValue 25 pairTwentySixLower = pairTwentySixWitnessValue := by
  rw [pairValue_twentyFive_eq_two_mul_sub_one
    (by norm_num [pairTwentySixLower]) (by norm_num [pairTwentySixLower])
    one_le_pairTwentySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentySixWitnessValue_le_sharpMenuConstant :
    pairTwentySixWitnessValue ≤ sharpMenuConstant 2 26 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 26) (w := pairTwentySixLower)
    (by norm_num) (by norm_num [pairTwentySixLower]) (by norm_num [pairTwentySixLower])
  have hsub : (26 : ℝ) - 1 = 25 := by norm_num
  rw [hsub, pairValue_twentyFive_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_six_le_pairTwentySixCap :
    sharpMenuConstant 2 26 ≤ pairTwentySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 26)]
  apply csSup_le (fixedPairValueSet_nonempty 26)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (26 : ℝ) - 1 = 25 := by norm_num
  rw [hsub]
  exact pairValue_twentyFive_le_pairTwentySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-six menus. -/
lemma universalMenuBound_two_twenty_six_pairTwentySixCap :
    UniversalMenuBound 2 26 pairTwentySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_six_le_pairTwentySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_six_pairTwentySixCap :
    MenuMeanBound (Fin 2) 2 26 pairTwentySixCap :=
  universalMenuBound_two_twenty_six_pairTwentySixCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_six_pairTwentySixCapFrac :
    UniversalMenuBound 2 26 pairTwentySixCapFrac := by
  rw [← pairTwentySixCap_eq_frac]
  exact universalMenuBound_two_twenty_six_pairTwentySixCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_six_pairTwentySixCapFrac :
    MenuMeanBound (Fin 2) 2 26 pairTwentySixCapFrac :=
  universalMenuBound_two_twenty_six_pairTwentySixCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-six sharp constant. -/
theorem sharpMenuConstant_two_twenty_six_bracket :
    pairTwentySixWitnessValue ≤ sharpMenuConstant 2 26 ∧
      sharpMenuConstant 2 26 ≤ pairTwentySixCap :=
  ⟨pairTwentySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_six_le_pairTwentySixCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_six_bracket_frac :
    pairTwentySixWitnessValueFrac ≤ sharpMenuConstant 2 26 ∧
      sharpMenuConstant 2 26 ≤ pairTwentySixCapFrac := by
  rw [← pairTwentySixWitnessValue_eq_frac, ← pairTwentySixCap_eq_frac]
  exact sharpMenuConstant_two_twenty_six_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentySix_bracket_width_certificate :
    0 < pairTwentySixCap - pairTwentySixWitnessValue ∧
      pairTwentySixCap - pairTwentySixWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentySixCap_eq_frac, pairTwentySixWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentySixCapFrac, pairTwentySixWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentySix_bracket_width_certificate_1e21 :
    0 < pairTwentySixCap - pairTwentySixWitnessValue ∧
      pairTwentySixCap - pairTwentySixWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentySixCap_eq_frac, pairTwentySixWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentySixCapFrac, pairTwentySixWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁵`. -/
lemma pairTwentySix_bracket_width_certificate_1e25 :
    0 < pairTwentySixCap - pairTwentySixWitnessValue ∧
      pairTwentySixCap - pairTwentySixWitnessValue < 1 / 10000000000000000000000000 := by
  rw [pairTwentySixCap_eq_frac, pairTwentySixWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentySixCapFrac, pairTwentySixWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentySixM10
