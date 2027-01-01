import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-seven bracket

At exponent twenty-seven the fixed-pair scalar value is `pairValue 26 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 27*w^26 - 26*w^27) / ((1 + w^26) * (1 + w^27))`.
The derivative numerator is `w^25 * Q w`, where
`Q w = 676*w^54 - 729*w^53 - 106*w^27 - 729*w + 676`.
With `y = w + 1/w - 2`, the identity `Q w = w^27 * pairTwentySevenShift y`
reduces the sign classification to a strictly increasing degree-twenty-seven
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-26`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentySevenM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-seven two-action first coefficient. -/
noncomputable def pairTwentySevenNum (w : ℝ) : ℝ := 1 + 27 * w ^ 26 - 26 * w ^ 27

/-- Denominator of the fixed exponent-twenty-seven two-action first coefficient. -/
noncomputable def pairTwentySevenDen (w : ℝ) : ℝ := (1 + w ^ 26) * (1 + w ^ 27)

/-- The first coefficient at `pairU 26 w`, as a rational function. -/
noncomputable def pairTwentySevenU (w : ℝ) : ℝ := pairTwentySevenNum w / pairTwentySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentySevenCritical (w : ℝ) : ℝ :=
  676 * w ^ 54 - 729 * w ^ 53 - 106 * w ^ 27 - 729 * w + 676

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-seven polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentySevenShift (y : ℝ) : ℝ :=
  676 * y ^ 27 +
    35775 * y ^ 26 +
    892944 * y ^ 25 +
    13977054 * y ^ 24 +
    153884016 * y ^ 23 +
    1266920109 * y ^ 22 +
    8095281480 * y ^ 21 +
    41127549606 * y ^ 20 +
    168839414172 * y ^ 19 +
    566161570923 * y ^ 18 +
    1561397711328 * y ^ 17 +
    3554968003470 * y ^ 16 +
    6689891007072 * y ^ 15 +
    10393223528844 * y ^ 14 +
    13283646640416 * y ^ 13 +
    13885683257160 * y ^ 12 +
    11770419468600 * y ^ 11 +
    7996961462490 * y ^ 10 +
    4287612494880 * y ^ 9 +
    1777102547220 * y ^ 8 +
    553902092640 * y ^ 7 +
    125012625075 * y ^ 6 +
    19356793560 * y ^ 5 +
    1893599370 * y ^ 4 +
    101572380 * y ^ 3 +
    2176551 * y ^ 2 - 212

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentySevenLower : ℝ :=
  9134263498040285346843047468 / 10000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentySevenUpper : ℝ :=
  9134263498040285346843047469 / 10000000000000000000000000000


lemma pairTwentySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentySevenDen w := by
  unfold pairTwentySevenDen
  positivity

lemma pairTwentySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 26 w = pairTwentySevenU w := by
  unfold pairU pairTwentySevenU pairTwentySevenNum pairTwentySevenDen
  norm_num [Real.rpow_natCast]
  have h₂₆ : (1 + w ^ 26 : ℝ) ≠ 0 := by positivity
  have h₂₇ : (1 + w ^ 27 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₆, h₂₇]
  ring

lemma hasDerivAt_pairTwentySevenNum (w : ℝ) :
    HasDerivAt pairTwentySevenNum (702 * w ^ 25 - 702 * w ^ 26) w := by
  unfold pairTwentySevenNum
  convert (((hasDerivAt_pow 26 w).const_mul 27).sub
    ((hasDerivAt_pow 27 w).const_mul 26) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentySevenDen (w : ℝ) :
    HasDerivAt pairTwentySevenDen (w ^ 25 * (26 + 27 * w + 53 * w ^ 27)) w := by
  unfold pairTwentySevenDen
  convert ((hasDerivAt_pow 26 w).add_const 1).mul
    ((hasDerivAt_pow 27 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentySevenU (w ^ 25 * pairTwentySevenCritical w / (pairTwentySevenDen w) ^ 2) w := by
  have hD := (pairTwentySevenDen_pos hw).ne'
  unfold pairTwentySevenU
  convert (hasDerivAt_pairTwentySevenNum w).div (hasDerivAt_pairTwentySevenDen w) hD using 1
  unfold pairTwentySevenCritical pairTwentySevenNum pairTwentySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentySevenU : ContinuousOn pairTwentySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentySevenU hw.1).continuousAt.continuousWithinAt

lemma pairTwentySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentySevenCritical w = w ^ 27 * pairTwentySevenShift (pairTwentySevenY w) := by
  unfold pairTwentySevenCritical pairTwentySevenShift pairTwentySevenY
  field_simp [hw]
  ring

lemma pairTwentySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentySevenY w = (1 - w) ^ 2 / w := by
  unfold pairTwentySevenY
  field_simp [hw]
  ring

lemma pairTwentySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentySevenY w := by
  rw [pairTwentySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentySevenShift : StrictMonoOn pairTwentySevenShift (Ici 0) := by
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
  have h₂₇ : a ^27 < b ^27 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentySevenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentySevenY : StrictAntiOn pairTwentySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentySevenY a - pairTwentySevenY b := by
    rw [show pairTwentySevenY a - pairTwentySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentySevenCritical r = 0) : pairTwentySevenShift (pairTwentySevenY r) = 0 := by
  have hmul : r ^ 27 * pairTwentySevenShift (pairTwentySevenY r) = 0 := by
    rw [← pairTwentySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 27 hr.ne')

lemma pairTwentySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentySevenCritical r₀ = 0) : 0 < pairTwentySevenCritical w := by
  have hy : pairTwentySevenY r₀ < pairTwentySevenY w :=
    strictAntiOn_pairTwentySevenY hw hr₀ h
  have hs : pairTwentySevenShift (pairTwentySevenY r₀) < pairTwentySevenShift (pairTwentySevenY w) :=
    strictMonoOn_pairTwentySevenShift (pairTwentySevenY_nonneg hr₀.1) (pairTwentySevenY_nonneg hw.1) hy
  rw [pairTwentySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 27) hs

lemma pairTwentySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentySevenCritical r₀ = 0) : pairTwentySevenCritical w < 0 := by
  have hy : pairTwentySevenY w < pairTwentySevenY r₀ :=
    strictAntiOn_pairTwentySevenY hr₀ hw h
  have hs : pairTwentySevenShift (pairTwentySevenY w) < pairTwentySevenShift (pairTwentySevenY r₀) :=
    strictMonoOn_pairTwentySevenShift (pairTwentySevenY_nonneg hw.1) (pairTwentySevenY_nonneg hr₀.1) hy
  rw [pairTwentySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 27) hs

lemma deriv_pairTwentySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentySevenCritical r₀ = 0) : 0 < deriv pairTwentySevenU w := by
  rw [(hasDerivAt_pairTwentySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 25)
      (pairTwentySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentySevenDen_pos hw.1.le))

lemma deriv_pairTwentySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentySevenCritical r₀ = 0) : deriv pairTwentySevenU w < 0 := by
  rw [(hasDerivAt_pairTwentySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 25)
      (pairTwentySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentySevenCritical_root :
    ∃ r ∈ Ioo pairTwentySevenLower pairTwentySevenUpper, pairTwentySevenCritical r = 0 := by
  have hcont : ContinuousOn pairTwentySevenCritical (Icc pairTwentySevenLower pairTwentySevenUpper) := by
    unfold pairTwentySevenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentySevenCritical pairTwentySevenLower)
      (-pairTwentySevenCritical pairTwentySevenUpper) := by
    constructor <;> norm_num [pairTwentySevenCritical, pairTwentySevenLower, pairTwentySevenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentySevenLower, pairTwentySevenUpper] : pairTwentySevenLower ≤ pairTwentySevenUpper)
    hcont.neg hzero
  have hroot : pairTwentySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentySevenCritical pairTwentySevenLower ≠ 0 := by
    norm_num [pairTwentySevenCritical, pairTwentySevenLower]
  have hupne : pairTwentySevenCritical pairTwentySevenUpper ≠ 0 := by
    norm_num [pairTwentySevenCritical, pairTwentySevenUpper]
  have hrlow : r ≠ pairTwentySevenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentySevenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentySevenLower pairTwentySevenUpper,
      pairTwentySevenCritical r₀ = 0 ∧
      IsMaxOn pairTwentySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentySevenU w < pairTwentySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentySevenLower] : (0 : ℝ) < pairTwentySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentySevenCapU : ℝ :=
  pairTwentySevenNum pairTwentySevenUpper / pairTwentySevenDen pairTwentySevenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentySevenWitnessValue : ℝ := 2 * pairTwentySevenU pairTwentySevenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentySevenCap : ℝ := 2 * pairTwentySevenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentySevenWitnessValueFrac : ℝ :=
  5012730233088865361751647226455549511102160247093501166512724091629859718609103553011813395327713011263568181688088425458954846048721655858242814593642418655762699864959579500851099536172502209374320015299881145061613114116463805769063394873456616823835861145670339601455658109819424541315111518726868658038049725570864668972565154014428765473032140763970520438864631941489674081561208161767793589190737770750801119166132226986765110454960693866472149234329074199044335964605983848393165042118393075553647386308157653772970216628946730157208969974077144435839992341409876128523309466343537162863246328801203420479858262772821564404308350810125155101498274002090710886504347706123725469842438243380020919053654133760555846304219798638990913877661116626355572261163781500147207216651213972619468525220673819923084051149235976355944452063971190634253180967501731253480777679990250916828566931949800625206934326738344554696579121576324888490653727906664096019869428692188081815427383563317624533540489703606653707901704832014229964580080110788942338232707277539202674815663320229640966112353655809787214685958380681089584058721927479800211294663720292567609061788420303319748761763307514131002142037756208100885351231539206161820759735940972709280162524926666479381746865008627539983315360724589501395203678837877767658782217903224811142568759509933384980278934256130563380844927647815353701571283042593604254219497640490134140650801092652155914967357563 / 4178611970355211943740621705905085405049681401889756811235138110212530302042642464149553764067055984677998376504930220011998175719401725553946678441241890620645622327196784914552627731516042164561154592961191251225821169910237436812181458364707221079368614204110549524891919753158403447187795680610524115666655089481976292885824785990345442175696230672070519362313480870551241834613964291662570699530075991890060895082655060459770648047100177591424914308887821505508248734185790426725196962707179500988736595973455276118125633143790681486865378258648451951361554253367765106297488580414213273083092576721136529041199219917921467753059484278059797526695190829011085755419039751078355011704072518947661715122994259045313844858728557960167469895212886999119297943761755609227792783348786027380531474779326180076915948850764023644055547936028809365746819032498268746519222320009749083171433068050199374793065673261655445303420878423675111509346272093335903980130571307811918184572616436682375466459510296393346292098295167985770035419919889211057661767292722460797325184336679770359033887646344190212785314041619318910415941278072520199788705336279707432390938211579696680251238236692485868997857962243791899114648768460793838179240264059027290719837475073333520618253134991372460016684639275410498604796321162122232341217782096775188857431240490066615019721065743869436619155072352184646298428716957406395745780502359509865859349198907347844085032642437

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentySevenCapFrac : ℝ :=
  26260721071853608089176539970796107155306821481810929952205950432604949291311548081520258121053316540593757649328519500971075917993020286441880463588327590799684420457151979410935033359557578871898451103768247711771768603168064911442019034332770840729099718782577089054691564288273417850247803126472069260893534472768237896079955515263252639834877314404033393995130178416918667056301871573337900873741878363937389301416249375118579137963431503186783812588339932876626283375747425994944799684182016408848335165674378916798768063027035428029511766810393526678156790991871851672079595375081287379561455108178369307907027059087039764268586676183894910186362721017532834033411807268250679712554722163313206195845152337051851753518048281527028020071736820783064858915198530879825830314452534163727697458326743292310263918239953672541962726484386386755565171934225487611518700980247433907564581986781791335039312666942670726843272711541642326271932216346852204522002529417283831600224054189917704645861371432327394798111916358761115187576240580401772548054929170391942371049221274635880285155763181928885259026438680881529014994199948438953345737715907801361653443100530245749728587745088618805697788884364612588220272869705393474613233840526588372497567854466566183029748501761615918420055098721356940145022257792464126093023260955700130015546784895322658628028446625400414129501038871390882824649557432094852137776771221075180348782554977923980987366306039 / 21890937337234020779894898787652014584663256299452308070799007114695494567417425446514826435634875382417573584376574734689721786231492621931869912430983635938009155773821962761313019906897474623297988987005643719108406427440199109269786446059884098490423635606608998257269609453113427014371884834243193501477551289674234011983947759441958958263722044267115705913015399784529640058947783080202422619926219002289722002597192928677305932306450184098360371976412318633334258294018096116127524386719701564881291719204220924141225331842843719431190265205755322909371724521374411228513708831722221773912917827300282413335237704346125898228714611665656551221940477328102852241075864964604516553852678420158645701614492312312017306647966027522668387062980945323744381765080242072223212939633192471799500711157365510552201463382360780583037273515613613244434828065774512388481299019752566092435418013218208664960687333057329273156727288458357673728067783653147795477997470582716168399775945810082295354138628567672605201888083641238884812423759419598227451945070829608057628950778725364119714844236818071114740973561319118470985005800051561046654262284092198638346556899469754250271412254911381194302211115635387411779727130294606525386766159473411627502432145533433816970251498238384081579944901278643059854977742207535873906976739044299869984453215104677341371971553374599585870498961128609117175350442567905147862223228778924819651217445022076019012633693961


lemma pairTwentySevenWitnessValue_eq_frac :
    pairTwentySevenWitnessValue = pairTwentySevenWitnessValueFrac := by
  norm_num [pairTwentySevenWitnessValue, pairTwentySevenWitnessValueFrac, pairTwentySevenU,
    pairTwentySevenNum, pairTwentySevenDen, pairTwentySevenLower]

lemma pairTwentySevenCap_eq_frac :
    pairTwentySevenCap = pairTwentySevenCapFrac := by
  norm_num [pairTwentySevenCap, pairTwentySevenCapFrac, pairTwentySevenCapU,
    pairTwentySevenNum, pairTwentySevenDen, pairTwentySevenLower, pairTwentySevenUpper]

lemma pairTwentySeven_root_interval_width :
    pairTwentySevenUpper - pairTwentySevenLower < 1 / 1000000000000000000000000000 := by
  norm_num [pairTwentySevenLower, pairTwentySevenUpper]


lemma monotoneOn_pairTwentySevenNum : MonotoneOn pairTwentySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentySevenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 25) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentySevenDen a ≤ pairTwentySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentySevenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentySevenLower pairTwentySevenUpper,
      pairTwentySevenCritical r₀ = 0 ∧
      IsMaxOn pairTwentySevenU (Icc 0 1) r₀ ∧
      pairTwentySevenWitnessValue < 2 * pairTwentySevenU r₀ - 1 ∧
      2 * pairTwentySevenU r₀ - 1 ≤ pairTwentySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentySevenLower] : (0 : ℝ) ≤ pairTwentySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentySevenUpper] : pairTwentySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentySevenLower
      (by constructor <;> norm_num [pairTwentySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentySevenWitnessValue]
    linarith
  · have hN : pairTwentySevenNum r₀ ≤ pairTwentySevenNum pairTwentySevenUpper :=
      monotoneOn_pairTwentySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentySevenUpper]) hr₀.2.le
    have hD : pairTwentySevenDen pairTwentySevenLower ≤ pairTwentySevenDen r₀ :=
      pairTwentySevenDen_mono (by norm_num [pairTwentySevenLower]) hr₀.1.le
    have hDr : 0 < pairTwentySevenDen r₀ := pairTwentySevenDen_pos hr₀0
    have hDl : 0 < pairTwentySevenDen pairTwentySevenLower :=
      pairTwentySevenDen_pos (by norm_num [pairTwentySevenLower])
    have hNu : 0 ≤ pairTwentySevenNum pairTwentySevenUpper := by
      norm_num [pairTwentySevenNum, pairTwentySevenUpper]
    have hvalue : pairTwentySevenU r₀ ≤ pairTwentySevenCapU := by
      unfold pairTwentySevenU pairTwentySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentySevenCap]
    linarith

lemma pairTwentySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentySevenU w ≤ pairTwentySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentySeven_maximizer_value_bounds
  have h := hmax hw
  change pairTwentySevenU w ≤ pairTwentySevenU r₀ at h
  dsimp [pairTwentySevenCap] at hup
  dsimp [pairTwentySevenCapU] at hup ⊢
  linarith

lemma one_le_pairTwentySevenCap : (1 : ℝ) ≤ pairTwentySevenCap := by
  rw [pairTwentySevenCap_eq_frac]
  norm_num [pairTwentySevenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentySevenU w) : pairValue 26 w = 2 * pairTwentySevenU w - 1 := by
  have hlower := pairU_lower (s := 26) (w := w) (by norm_num) hw hw1
  rw [pairTwentySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentySevenU w ≤ 1) : pairValue 26 w = 1 := by
  have hlower := pairU_lower (s := 26) (w := w) (by norm_num) hw hw1
  rw [pairTwentySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-seven two-action scalar value is at most the cap. -/
lemma pairValue_twentySix_le_pairTwentySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 26 w ≤ pairTwentySevenCap := by
  have huCap : pairTwentySevenU w ≤ pairTwentySevenCapU :=
    pairTwentySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentySevenU w
  · rw [pairValue_twentySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentySevenCap]
    linarith
  · rw [pairValue_twentySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentySevenCap

lemma one_le_pairTwentySevenU_lower : 1 ≤ pairTwentySevenU pairTwentySevenLower := by
  norm_num [pairTwentySevenU, pairTwentySevenNum, pairTwentySevenDen, pairTwentySevenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentySix_lower_eq_witness :
    pairValue 26 pairTwentySevenLower = pairTwentySevenWitnessValue := by
  rw [pairValue_twentySix_eq_two_mul_sub_one
    (by norm_num [pairTwentySevenLower]) (by norm_num [pairTwentySevenLower])
    one_le_pairTwentySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentySevenWitnessValue_le_sharpMenuConstant :
    pairTwentySevenWitnessValue ≤ sharpMenuConstant 2 27 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 27) (w := pairTwentySevenLower)
    (by norm_num) (by norm_num [pairTwentySevenLower]) (by norm_num [pairTwentySevenLower])
  have hsub : (27 : ℝ) - 1 = 26 := by norm_num
  rw [hsub, pairValue_twentySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_seven_le_pairTwentySevenCap :
    sharpMenuConstant 2 27 ≤ pairTwentySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 27)]
  apply csSup_le (fixedPairValueSet_nonempty 27)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (27 : ℝ) - 1 = 26 := by norm_num
  rw [hsub]
  exact pairValue_twentySix_le_pairTwentySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-seven menus. -/
lemma universalMenuBound_two_twenty_seven_pairTwentySevenCap :
    UniversalMenuBound 2 27 pairTwentySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_seven_le_pairTwentySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_seven_pairTwentySevenCap :
    MenuMeanBound (Fin 2) 2 27 pairTwentySevenCap :=
  universalMenuBound_two_twenty_seven_pairTwentySevenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_seven_pairTwentySevenCapFrac :
    UniversalMenuBound 2 27 pairTwentySevenCapFrac := by
  rw [← pairTwentySevenCap_eq_frac]
  exact universalMenuBound_two_twenty_seven_pairTwentySevenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_seven_pairTwentySevenCapFrac :
    MenuMeanBound (Fin 2) 2 27 pairTwentySevenCapFrac :=
  universalMenuBound_two_twenty_seven_pairTwentySevenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-seven sharp constant. -/
theorem sharpMenuConstant_two_twenty_seven_bracket :
    pairTwentySevenWitnessValue ≤ sharpMenuConstant 2 27 ∧
      sharpMenuConstant 2 27 ≤ pairTwentySevenCap :=
  ⟨pairTwentySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_seven_le_pairTwentySevenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_seven_bracket_frac :
    pairTwentySevenWitnessValueFrac ≤ sharpMenuConstant 2 27 ∧
      sharpMenuConstant 2 27 ≤ pairTwentySevenCapFrac := by
  rw [← pairTwentySevenWitnessValue_eq_frac, ← pairTwentySevenCap_eq_frac]
  exact sharpMenuConstant_two_twenty_seven_bracket

/-- The exact bracket has positive width below `10⁻²⁶`. -/
lemma pairTwentySeven_bracket_width_certificate_1e26 :
    0 < pairTwentySevenCap - pairTwentySevenWitnessValue ∧
      pairTwentySevenCap - pairTwentySevenWitnessValue < 1 / 100000000000000000000000000 := by
  rw [pairTwentySevenCap_eq_frac, pairTwentySevenWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentySevenCapFrac, pairTwentySevenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentySevenM8
