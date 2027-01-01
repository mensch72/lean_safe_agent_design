import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-five bracket

At exponent twenty-five the fixed-pair scalar value is `pairValue 24 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 25*w^24 - 24*w^25) / ((1 + w^24) * (1 + w^25))`.
The derivative numerator is `w^23 * Q w`, where
`Q w = 576*w^50 - 625*w^49 - 98*w^25 - 625*w + 576`.
With `y = w + 1/w - 2`, the identity `Q w = w^25 * pairTwentyFiveShift y`
reduces the sign classification to a strictly increasing degree-twenty-five
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-24`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyFiveM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-five two-action first coefficient. -/
noncomputable def pairTwentyFiveNum (w : ℝ) : ℝ := 1 + 25 * w ^ 24 - 24 * w ^ 25

/-- Denominator of the fixed exponent-twenty-five two-action first coefficient. -/
noncomputable def pairTwentyFiveDen (w : ℝ) : ℝ := (1 + w ^ 24) * (1 + w ^ 25)

/-- The first coefficient at `pairU 24 w`, as a rational function. -/
noncomputable def pairTwentyFiveU (w : ℝ) : ℝ := pairTwentyFiveNum w / pairTwentyFiveDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyFiveCritical (w : ℝ) : ℝ :=
  576 * w ^ 50 - 625 * w ^ 49 - 98 * w ^ 25 - 625 * w + 576

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyFiveY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-five polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyFiveShift (y : ℝ) : ℝ :=
  576 * y ^ 25 +
    28175 * y ^ 24 +
    646800 * y ^ 23 +
    9261000 * y ^ 22 +
    92708000 * y ^ 21 +
    689368260 * y ^ 20 +
    3948890400 * y ^ 19 +
    17835672400 * y ^ 18 +
    64484784000 * y ^ 17 +
    188416478250 * y ^ 16 +
    447303940160 * y ^ 15 +
    864492064800 * y ^ 14 +
    1358744284800 * y ^ 13 +
    1729882770000 * y ^ 12 +
    1771605360000 * y ^ 11 +
    1444379428800 * y ^ 10 +
    924013776000 * y ^ 9 +
    454788030375 * y ^ 8 +
    167663790000 * y ^ 7 +
    44612295000 * y ^ 6 +
    8122514400 * y ^ 5 +
    932431500 * y ^ 4 +
    58604000 * y ^ 3 +
    1470000 * y ^ 2 - 196

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyFiveLower : ℝ :=
  9066973658033952258360536 / 10000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyFiveUpper : ℝ :=
  9066973658033952258360537 / 10000000000000000000000000

lemma pairTwentyFiveDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyFiveDen w := by
  unfold pairTwentyFiveDen
  positivity

lemma pairTwentyFiveNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 24 w = pairTwentyFiveU w := by
  unfold pairU pairTwentyFiveU pairTwentyFiveNum pairTwentyFiveDen
  norm_num [Real.rpow_natCast]
  have h₂₄ : (1 + w ^ 24 : ℝ) ≠ 0 := by positivity
  have h₂₅ : (1 + w ^ 25 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₄, h₂₅]
  ring

lemma hasDerivAt_pairTwentyFiveNum (w : ℝ) :
    HasDerivAt pairTwentyFiveNum (600 * w ^ 23 - 600 * w ^ 24) w := by
  unfold pairTwentyFiveNum
  convert (((hasDerivAt_pow 24 w).const_mul 25).sub
    ((hasDerivAt_pow 25 w).const_mul 24) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyFiveDen (w : ℝ) :
    HasDerivAt pairTwentyFiveDen (w ^ 23 * (24 + 25 * w + 49 * w ^ 25)) w := by
  unfold pairTwentyFiveDen
  convert ((hasDerivAt_pow 24 w).add_const 1).mul
    ((hasDerivAt_pow 25 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyFiveU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyFiveU (w ^ 23 * pairTwentyFiveCritical w / (pairTwentyFiveDen w) ^ 2) w := by
  have hD := (pairTwentyFiveDen_pos hw).ne'
  unfold pairTwentyFiveU
  convert (hasDerivAt_pairTwentyFiveNum w).div (hasDerivAt_pairTwentyFiveDen w) hD using 1
  unfold pairTwentyFiveCritical pairTwentyFiveNum pairTwentyFiveDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyFiveU : ContinuousOn pairTwentyFiveU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyFiveU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyFiveCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyFiveCritical w = w ^ 25 * pairTwentyFiveShift (pairTwentyFiveY w) := by
  unfold pairTwentyFiveCritical pairTwentyFiveShift pairTwentyFiveY
  field_simp [hw]
  ring

lemma pairTwentyFiveY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyFiveY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyFiveY
  field_simp [hw]
  ring

lemma pairTwentyFiveY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyFiveY w := by
  rw [pairTwentyFiveY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyFiveShift : StrictMonoOn pairTwentyFiveShift (Ici 0) := by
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
  unfold pairTwentyFiveShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyFiveY : StrictAntiOn pairTwentyFiveY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyFiveY a - pairTwentyFiveY b := by
    rw [show pairTwentyFiveY a - pairTwentyFiveY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyFiveY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyFiveShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyFiveCritical r = 0) : pairTwentyFiveShift (pairTwentyFiveY r) = 0 := by
  have hmul : r ^ 25 * pairTwentyFiveShift (pairTwentyFiveY r) = 0 := by
    rw [← pairTwentyFiveCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 25 hr.ne')

lemma pairTwentyFiveCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyFiveCritical r₀ = 0) : 0 < pairTwentyFiveCritical w := by
  have hy : pairTwentyFiveY r₀ < pairTwentyFiveY w :=
    strictAntiOn_pairTwentyFiveY hw hr₀ h
  have hs : pairTwentyFiveShift (pairTwentyFiveY r₀) < pairTwentyFiveShift (pairTwentyFiveY w) :=
    strictMonoOn_pairTwentyFiveShift (pairTwentyFiveY_nonneg hr₀.1) (pairTwentyFiveY_nonneg hw.1) hy
  rw [pairTwentyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 25) hs

lemma pairTwentyFiveCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyFiveCritical r₀ = 0) : pairTwentyFiveCritical w < 0 := by
  have hy : pairTwentyFiveY w < pairTwentyFiveY r₀ :=
    strictAntiOn_pairTwentyFiveY hr₀ hw h
  have hs : pairTwentyFiveShift (pairTwentyFiveY w) < pairTwentyFiveShift (pairTwentyFiveY r₀) :=
    strictMonoOn_pairTwentyFiveShift (pairTwentyFiveY_nonneg hw.1) (pairTwentyFiveY_nonneg hr₀.1) hy
  rw [pairTwentyFiveShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyFiveCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 25) hs

lemma deriv_pairTwentyFiveU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyFiveCritical r₀ = 0) : 0 < deriv pairTwentyFiveU w := by
  rw [(hasDerivAt_pairTwentyFiveU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 23)
      (pairTwentyFiveCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyFiveDen_pos hw.1.le))

lemma deriv_pairTwentyFiveU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyFiveCritical r₀ = 0) : deriv pairTwentyFiveU w < 0 := by
  rw [(hasDerivAt_pairTwentyFiveU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 23)
      (pairTwentyFiveCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyFiveDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyFiveCritical_root :
    ∃ r ∈ Ioo pairTwentyFiveLower pairTwentyFiveUpper, pairTwentyFiveCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyFiveCritical (Icc pairTwentyFiveLower pairTwentyFiveUpper) := by
    unfold pairTwentyFiveCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyFiveCritical pairTwentyFiveLower)
      (-pairTwentyFiveCritical pairTwentyFiveUpper) := by
    constructor <;> norm_num [pairTwentyFiveCritical, pairTwentyFiveLower, pairTwentyFiveUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyFiveLower, pairTwentyFiveUpper] : pairTwentyFiveLower ≤ pairTwentyFiveUpper)
    hcont.neg hzero
  have hroot : pairTwentyFiveCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyFiveCritical pairTwentyFiveLower ≠ 0 := by
    norm_num [pairTwentyFiveCritical, pairTwentyFiveLower]
  have hupne : pairTwentyFiveCritical pairTwentyFiveUpper ≠ 0 := by
    norm_num [pairTwentyFiveCritical, pairTwentyFiveUpper]
  have hrlow : r ≠ pairTwentyFiveLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyFiveUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyFiveLower pairTwentyFiveUpper,
      pairTwentyFiveCritical r₀ = 0 ∧
      IsMaxOn pairTwentyFiveU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyFiveU w < pairTwentyFiveU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyFiveCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyFiveLower] : (0 : ℝ) < pairTwentyFiveLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyFiveUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyFiveU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyFiveU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyFiveU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyFiveU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyFiveU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyFiveU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyFiveCapU : ℝ :=
  pairTwentyFiveNum pairTwentyFiveUpper / pairTwentyFiveDen pairTwentyFiveLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyFiveWitnessValue : ℝ := 2 * pairTwentyFiveU pairTwentyFiveLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyFiveCap : ℝ := 2 * pairTwentyFiveCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyFiveWitnessValueFrac : ℝ :=
  80012128604908614398979244348510717938926834199748985538136350017973131894372736361060261857690243633203551667339230849465476052792077472741412397534888353846087539912214503361671989869573722172251309322798093760272075475069942237000473674811886876997431255796584715179713249465183427044884837361245255201733934628645131931179946909714262939015429531923100396257926556234031839175071728353532288655272386450053274985075352170079850306210283975879309422188620281886457540427202299772868703186375351442626608159508769015081813890158665081963241718489251411066368522022290402468746231215830750043053706386008559014476373758618858753733143233014385561764093620406298524810268126820197366577956325388399281995752068926205876351691710170386614232879973149130083508909318238535238945549046759586638272106828749104357906007329010460904657468315754348276235035319407407079721677393925950861577358587558534943955236346266972958735051237983374710936697461884843322811315505984039259755067380370014889980546829684307836606954668101446666445689350749231999971919702380880624574206185825761361672431684783032529444225412220886146158272341192766598794778529996585422535501748894397533304719967653 / 66698701993703448672703868379650256817022905756564131912748275218552093149781488680904044897499819685197041313816604799026321731266077714897778545324180249104067012937386921192715997947069975965549113839443124150782439117548308261516919870751303938004988640513425755066005823328601022095761353380240711338803380228130886688321833349037238386529523079551255538270079439087287473919664586014734660118444220628709915423596168951844929208146766467797032791912634170823213302056108693717929026767089187799147668544708274726984910502678608414496103993699045528371192620526298582791757011558586853930201794993084517657579121876430879003338709451006610531985906379593701475189731873179802633422043674611600718004247931073794123648308289829613385767120026850869916491090681761464761054450953240413361727893171250895642093992670989539095342531684245651723764964680592592920278322606074049138422641412441465056044763653733027041264948762016625289063302538115156677188684494015960740244932619629985110019453170315692163393045331898553333554310649250768000028080297619119375425793814174238638327568315216967470555774587779113853841727658807233401205221470003414577464498251105602466695280032347

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyFiveCapFrac : ℝ :=
  1632900583773645191815904292070194661344806704811535904632026894127733615704867394932279723516451886464224599057439586899293652840584465344469955197849897558407526034864053130739578938576072284559354256841298856933848960843135144861603898419042317005080975673692942778434431817222303118415095196356088653494928506548468199132596851588674851975014373968998893525805345332268529984918803060735131168448546438013211766802933038623601373098634471953526896124944265601711490213523408538740043932847339319105394051477182182334679961059594095940071309795790820397501395128672803427150834164815491269842537281917877124890984295342923428892558470531842777769062818419380933004095109608429802161402310033248766149420997978256483525672279799395645188426121901002654765487945270174188549909164219583400781063404668349068528694027122662467441989149301109148494592557538926675096360763141345935950558338521602753958270129515652509361939821183334177774218315548670271894108479713959984892960558783061528366949935299679751767488870777580544213177333688759836734120810252671033154575636445423701258621054791490459784576028820834411146087190636587073444791398571358886174193913242742806802137142197 / 1361197999871498952504160579176535853408630729725798610464250514664328431628193646549062140765302442555041659465644995898496361862573014589750582557636331614368714549742590228422775468307550529909165588560063758179233451378536903296263670831659264040918135520682158266653180067930633103995129660821239006914354698533283401802486394878310987480194348562270521189185294675250764773870705837035401226907024910789998273950942223507039371594831968730551689630870085118841087797063442728937327076879371179574442215198128055652753275564869559479512326402021337313697808582169358832484836970583405182249016224348663625664880038294507734762014478591971643509916456726402070922239425983261278233102932134930626898045876144363145380577720200604354811573878098997345234512054729825811450090835780416599218936595331650931471305972877337532558010850698890851505407442461073324903639236858654064049441661478397246041729870484347490638060178816665822225781684451329728105891520286040015107039441216938471633050064700320248232511129222419455786822666311240163265879189747328966845424363554576298741378945208509540215423971179165588853912809363412926555208601428641113825806086757257193197862857803

lemma pairTwentyFiveWitnessValue_eq_frac :
    pairTwentyFiveWitnessValue = pairTwentyFiveWitnessValueFrac := by
  norm_num [pairTwentyFiveWitnessValue, pairTwentyFiveWitnessValueFrac, pairTwentyFiveU,
    pairTwentyFiveNum, pairTwentyFiveDen, pairTwentyFiveLower]

lemma pairTwentyFiveCap_eq_frac :
    pairTwentyFiveCap = pairTwentyFiveCapFrac := by
  norm_num [pairTwentyFiveCap, pairTwentyFiveCapFrac, pairTwentyFiveCapU,
    pairTwentyFiveNum, pairTwentyFiveDen, pairTwentyFiveLower, pairTwentyFiveUpper]

lemma pairTwentyFive_root_interval_width :
    pairTwentyFiveUpper - pairTwentyFiveLower < 1 / 1000000000000000000000000 := by
  norm_num [pairTwentyFiveLower, pairTwentyFiveUpper]

lemma monotoneOn_pairTwentyFiveNum : MonotoneOn pairTwentyFiveNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyFiveNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyFiveNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyFiveNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 23) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyFiveDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyFiveDen a ≤ pairTwentyFiveDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyFiveDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyFiveLower pairTwentyFiveUpper,
      pairTwentyFiveCritical r₀ = 0 ∧
      IsMaxOn pairTwentyFiveU (Icc 0 1) r₀ ∧
      pairTwentyFiveWitnessValue < 2 * pairTwentyFiveU r₀ - 1 ∧
      2 * pairTwentyFiveU r₀ - 1 ≤ pairTwentyFiveCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyFive_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyFiveLower] : (0 : ℝ) ≤ pairTwentyFiveLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyFiveUpper] : pairTwentyFiveUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyFiveLower
      (by constructor <;> norm_num [pairTwentyFiveLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyFiveWitnessValue]
    linarith
  · have hN : pairTwentyFiveNum r₀ ≤ pairTwentyFiveNum pairTwentyFiveUpper :=
      monotoneOn_pairTwentyFiveNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyFiveUpper]) hr₀.2.le
    have hD : pairTwentyFiveDen pairTwentyFiveLower ≤ pairTwentyFiveDen r₀ :=
      pairTwentyFiveDen_mono (by norm_num [pairTwentyFiveLower]) hr₀.1.le
    have hDr : 0 < pairTwentyFiveDen r₀ := pairTwentyFiveDen_pos hr₀0
    have hDl : 0 < pairTwentyFiveDen pairTwentyFiveLower :=
      pairTwentyFiveDen_pos (by norm_num [pairTwentyFiveLower])
    have hNu : 0 ≤ pairTwentyFiveNum pairTwentyFiveUpper := by
      norm_num [pairTwentyFiveNum, pairTwentyFiveUpper]
    have hvalue : pairTwentyFiveU r₀ ≤ pairTwentyFiveCapU := by
      unfold pairTwentyFiveU pairTwentyFiveCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyFiveCap]
    linarith

lemma pairTwentyFiveU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyFiveU w ≤ pairTwentyFiveCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyFive_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyFiveU w ≤ pairTwentyFiveU r₀ at h
  dsimp [pairTwentyFiveCap] at hup
  dsimp [pairTwentyFiveCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyFiveCap : (1 : ℝ) ≤ pairTwentyFiveCap := by
  rw [pairTwentyFiveCap_eq_frac]
  norm_num [pairTwentyFiveCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyFiveU w) : pairValue 24 w = 2 * pairTwentyFiveU w - 1 := by
  have hlower := pairU_lower (s := 24) (w := w) (by norm_num) hw hw1
  rw [pairTwentyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyFiveU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyFiveU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyFiveU w ≤ 1) : pairValue 24 w = 1 := by
  have hlower := pairU_lower (s := 24) (w := w) (by norm_num) hw hw1
  rw [pairTwentyFiveNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyFiveNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyFiveU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-five two-action scalar value is at most the cap. -/
lemma pairValue_twentyFour_le_pairTwentyFiveCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 24 w ≤ pairTwentyFiveCap := by
  have huCap : pairTwentyFiveU w ≤ pairTwentyFiveCapU :=
    pairTwentyFiveU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyFiveU w
  · rw [pairValue_twentyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyFiveCap]
    linarith
  · rw [pairValue_twentyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyFiveCap

lemma one_le_pairTwentyFiveU_lower : 1 ≤ pairTwentyFiveU pairTwentyFiveLower := by
  norm_num [pairTwentyFiveU, pairTwentyFiveNum, pairTwentyFiveDen, pairTwentyFiveLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyFour_lower_eq_witness :
    pairValue 24 pairTwentyFiveLower = pairTwentyFiveWitnessValue := by
  rw [pairValue_twentyFour_eq_two_mul_sub_one
    (by norm_num [pairTwentyFiveLower]) (by norm_num [pairTwentyFiveLower])
    one_le_pairTwentyFiveU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyFiveWitnessValue_le_sharpMenuConstant :
    pairTwentyFiveWitnessValue ≤ sharpMenuConstant 2 25 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 25) (w := pairTwentyFiveLower)
    (by norm_num) (by norm_num [pairTwentyFiveLower]) (by norm_num [pairTwentyFiveLower])
  have hsub : (25 : ℝ) - 1 = 24 := by norm_num
  rw [hsub, pairValue_twentyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_five_le_pairTwentyFiveCap :
    sharpMenuConstant 2 25 ≤ pairTwentyFiveCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 25)]
  apply csSup_le (fixedPairValueSet_nonempty 25)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (25 : ℝ) - 1 = 24 := by norm_num
  rw [hsub]
  exact pairValue_twentyFour_le_pairTwentyFiveCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-five menus. -/
lemma universalMenuBound_two_twenty_five_pairTwentyFiveCap :
    UniversalMenuBound 2 25 pairTwentyFiveCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_five_le_pairTwentyFiveCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_five_pairTwentyFiveCap :
    MenuMeanBound (Fin 2) 2 25 pairTwentyFiveCap :=
  universalMenuBound_two_twenty_five_pairTwentyFiveCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_five_pairTwentyFiveCapFrac :
    UniversalMenuBound 2 25 pairTwentyFiveCapFrac := by
  rw [← pairTwentyFiveCap_eq_frac]
  exact universalMenuBound_two_twenty_five_pairTwentyFiveCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_five_pairTwentyFiveCapFrac :
    MenuMeanBound (Fin 2) 2 25 pairTwentyFiveCapFrac :=
  universalMenuBound_two_twenty_five_pairTwentyFiveCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-five sharp constant. -/
theorem sharpMenuConstant_two_twenty_five_bracket :
    pairTwentyFiveWitnessValue ≤ sharpMenuConstant 2 25 ∧
      sharpMenuConstant 2 25 ≤ pairTwentyFiveCap :=
  ⟨pairTwentyFiveWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_five_le_pairTwentyFiveCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_five_bracket_frac :
    pairTwentyFiveWitnessValueFrac ≤ sharpMenuConstant 2 25 ∧
      sharpMenuConstant 2 25 ≤ pairTwentyFiveCapFrac := by
  rw [← pairTwentyFiveWitnessValue_eq_frac, ← pairTwentyFiveCap_eq_frac]
  exact sharpMenuConstant_two_twenty_five_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentyFive_bracket_width_certificate :
    0 < pairTwentyFiveCap - pairTwentyFiveWitnessValue ∧
      pairTwentyFiveCap - pairTwentyFiveWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyFiveCap_eq_frac, pairTwentyFiveWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFiveCapFrac, pairTwentyFiveWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentyFive_bracket_width_certificate_1e21 :
    0 < pairTwentyFiveCap - pairTwentyFiveWitnessValue ∧
      pairTwentyFiveCap - pairTwentyFiveWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentyFiveCap_eq_frac, pairTwentyFiveWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFiveCapFrac, pairTwentyFiveWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁴`. -/
lemma pairTwentyFive_bracket_width_certificate_1e24 :
    0 < pairTwentyFiveCap - pairTwentyFiveWitnessValue ∧
      pairTwentyFiveCap - pairTwentyFiveWitnessValue < 1 / 1000000000000000000000000 := by
  rw [pairTwentyFiveCap_eq_frac, pairTwentyFiveWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyFiveCapFrac, pairTwentyFiveWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyFiveM1
