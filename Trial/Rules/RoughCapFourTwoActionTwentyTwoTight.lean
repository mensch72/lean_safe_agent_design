import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-two bracket

At exponent twenty-two the fixed-pair scalar value is `pairValue 21 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 22*w^21 - 21*w^22) / ((1 + w^21) * (1 + w^22))`.
The derivative numerator is `w^20 * Q w`, where
`Q w = 441*w^44 - 484*w^43 - 86*w^22 - 484*w + 441`.
With `y = w + 1/w - 2`, the identity `Q w = w^22 * pairTwentyTwoShift y`
reduces the sign classification to a strictly increasing degree-twenty-two
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-23`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyTwoM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-two two-action first coefficient. -/
noncomputable def pairTwentyTwoNum (w : ℝ) : ℝ := 1 + 22 * w ^ 21 - 21 * w ^ 22

/-- Denominator of the fixed exponent-twenty-two two-action first coefficient. -/
noncomputable def pairTwentyTwoDen (w : ℝ) : ℝ := (1 + w ^ 21) * (1 + w ^ 22)

/-- The first coefficient at `pairU 21 w`, as a rational function. -/
noncomputable def pairTwentyTwoU (w : ℝ) : ℝ := pairTwentyTwoNum w / pairTwentyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyTwoCritical (w : ℝ) : ℝ :=
  441 * w ^ 44 - 484 * w ^ 43 - 86 * w ^ 22 - 484 * w + 441

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-two polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyTwoShift (y : ℝ) : ℝ :=
  441 * y ^ 22 +
    18920 * y ^ 21 +
    377454 * y ^ 20 +
    4648644 * y ^ 19 +
    39569761 * y ^ 18 +
    246974112 * y ^ 17 +
    1170206730 * y ^ 16 +
    4299426208 * y ^ 15 +
    12404722044 * y ^ 14 +
    28289501856 * y ^ 13 +
    51078267240 * y ^ 12 +
    72818190900 * y ^ 11 +
    81391945635 * y ^ 10 +
    70493309040 * y ^ 9 +
    46489121910 * y ^ 8 +
    22770182160 * y ^ 7 +
    7994161175 * y ^ 6 +
    1909917240 * y ^ 5 +
    286487586 * y ^ 4 +
    23455124 * y ^ 3 +
    764841 * y ^ 2 - 172

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyTwoLower : ℝ :=
  223596431081097790225933 / 250000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyTwoUpper : ℝ :=
  894385724324391160903733 / 1000000000000000000000000

lemma pairTwentyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyTwoDen w := by
  unfold pairTwentyTwoDen
  positivity

lemma pairTwentyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 21 w = pairTwentyTwoU w := by
  unfold pairU pairTwentyTwoU pairTwentyTwoNum pairTwentyTwoDen
  norm_num [Real.rpow_natCast]
  have h₂₁ : (1 + w ^ 21 : ℝ) ≠ 0 := by positivity
  have h₂₂ : (1 + w ^ 22 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₁, h₂₂]
  ring

lemma hasDerivAt_pairTwentyTwoNum (w : ℝ) :
    HasDerivAt pairTwentyTwoNum (462 * w ^ 20 - 462 * w ^ 21) w := by
  unfold pairTwentyTwoNum
  convert (((hasDerivAt_pow 21 w).const_mul 22).sub
    ((hasDerivAt_pow 22 w).const_mul 21) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyTwoDen (w : ℝ) :
    HasDerivAt pairTwentyTwoDen (w ^ 20 * (21 + 22 * w + 43 * w ^ 22)) w := by
  unfold pairTwentyTwoDen
  convert ((hasDerivAt_pow 21 w).add_const 1).mul
    ((hasDerivAt_pow 22 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyTwoU (w ^ 20 * pairTwentyTwoCritical w / (pairTwentyTwoDen w) ^ 2) w := by
  have hD := (pairTwentyTwoDen_pos hw).ne'
  unfold pairTwentyTwoU
  convert (hasDerivAt_pairTwentyTwoNum w).div (hasDerivAt_pairTwentyTwoDen w) hD using 1
  unfold pairTwentyTwoCritical pairTwentyTwoNum pairTwentyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyTwoU : ContinuousOn pairTwentyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyTwoCritical w = w ^ 22 * pairTwentyTwoShift (pairTwentyTwoY w) := by
  unfold pairTwentyTwoCritical pairTwentyTwoShift pairTwentyTwoY
  field_simp [hw]
  ring

lemma pairTwentyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyTwoY
  field_simp [hw]
  ring

lemma pairTwentyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyTwoY w := by
  rw [pairTwentyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyTwoShift : StrictMonoOn pairTwentyTwoShift (Ici 0) := by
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
  have h₁₉ : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₀ : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₁ : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₂ : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairTwentyTwoShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇,
    h₁₈, h₁₉, h₂₀, h₂₁, h₂₂]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyTwoY : StrictAntiOn pairTwentyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyTwoY a - pairTwentyTwoY b := by
    rw [show pairTwentyTwoY a - pairTwentyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyTwoCritical r = 0) : pairTwentyTwoShift (pairTwentyTwoY r) = 0 := by
  have hmul : r ^ 22 * pairTwentyTwoShift (pairTwentyTwoY r) = 0 := by
    rw [← pairTwentyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 22 hr.ne')

lemma pairTwentyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyTwoCritical r₀ = 0) : 0 < pairTwentyTwoCritical w := by
  have hy : pairTwentyTwoY r₀ < pairTwentyTwoY w :=
    strictAntiOn_pairTwentyTwoY hw hr₀ h
  have hs : pairTwentyTwoShift (pairTwentyTwoY r₀) < pairTwentyTwoShift (pairTwentyTwoY w) :=
    strictMonoOn_pairTwentyTwoShift (pairTwentyTwoY_nonneg hr₀.1) (pairTwentyTwoY_nonneg hw.1) hy
  rw [pairTwentyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 22) hs

lemma pairTwentyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyTwoCritical r₀ = 0) : pairTwentyTwoCritical w < 0 := by
  have hy : pairTwentyTwoY w < pairTwentyTwoY r₀ :=
    strictAntiOn_pairTwentyTwoY hr₀ hw h
  have hs : pairTwentyTwoShift (pairTwentyTwoY w) < pairTwentyTwoShift (pairTwentyTwoY r₀) :=
    strictMonoOn_pairTwentyTwoShift (pairTwentyTwoY_nonneg hw.1) (pairTwentyTwoY_nonneg hr₀.1) hy
  rw [pairTwentyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 22) hs

lemma deriv_pairTwentyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyTwoCritical r₀ = 0) : 0 < deriv pairTwentyTwoU w := by
  rw [(hasDerivAt_pairTwentyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 20)
      (pairTwentyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyTwoDen_pos hw.1.le))

lemma deriv_pairTwentyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyTwoCritical r₀ = 0) : deriv pairTwentyTwoU w < 0 := by
  rw [(hasDerivAt_pairTwentyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 20)
      (pairTwentyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyTwoCritical_root :
    ∃ r ∈ Ioo pairTwentyTwoLower pairTwentyTwoUpper, pairTwentyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyTwoCritical (Icc pairTwentyTwoLower pairTwentyTwoUpper) := by
    unfold pairTwentyTwoCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyTwoCritical pairTwentyTwoLower)
      (-pairTwentyTwoCritical pairTwentyTwoUpper) := by
    constructor <;> norm_num [pairTwentyTwoCritical, pairTwentyTwoLower, pairTwentyTwoUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyTwoLower, pairTwentyTwoUpper] : pairTwentyTwoLower ≤ pairTwentyTwoUpper)
    hcont.neg hzero
  have hroot : pairTwentyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyTwoCritical pairTwentyTwoLower ≠ 0 := by
    norm_num [pairTwentyTwoCritical, pairTwentyTwoLower]
  have hupne : pairTwentyTwoCritical pairTwentyTwoUpper ≠ 0 := by
    norm_num [pairTwentyTwoCritical, pairTwentyTwoUpper]
  have hrlow : r ≠ pairTwentyTwoLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyTwoUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyTwoLower pairTwentyTwoUpper,
      pairTwentyTwoCritical r₀ = 0 ∧
      IsMaxOn pairTwentyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyTwoU w < pairTwentyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyTwoLower] : (0 : ℝ) < pairTwentyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyTwoCapU : ℝ :=
  pairTwentyTwoNum pairTwentyTwoUpper / pairTwentyTwoDen pairTwentyTwoLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyTwoWitnessValue : ℝ := 2 * pairTwentyTwoU pairTwentyTwoLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyTwoCap : ℝ := 2 * pairTwentyTwoCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyTwoWitnessValueFrac : ℝ :=
  2635701033666840627467236079960694202559337179009228584965526924024601561648900187081572992963764422947060250222294264711583704551923600814620883546567064374938551368861151612069567128443664815293811955545000435476806491806542729978117623573100928371832021303596024059693463806678453310515360463289414621209018536003392964723506397818690367412295736710461321982054015031664010334227635116577637260580649417055447122575394441014442059957953663598869106376951515981954893488152602208396903740881847596004065028555824047440875214140937202108794878691564036513195821140013293845375263972866358096177097943701968974871805868028525494157044499981313191106067138805044495403121646691133567270967346830190738727559436427588019653682268956490042648557918087896024951006750828338145198367950029566526292053389511092353987403629976431274740177505454907368142366478359395673248630334943602879021438181700018708237635476399645113818496022459327103985619332861622558505481675086561911949564271276911527091634658392906909 / 2197179873908009867746030964794199501906113310482858898174449404897501653354039882770808719080567572635243768948991480068705288320494294487972238947314356687076450896828104786307620053469438570477216240774290562985976076076536343175210576107421643753294266255848551518270980340862577006556993656893526345867249571330315147618924383909148344425145122686330505652776766950179487025030851765271621213829134318162673537407953143803763502331983638011645208947184036428855319698410411383536010350123833687239508907516480102561434838373139030801361371308435963486804178859986706154624736027133641903822902056298031025128194131971474505842955500018686808893932861194955504596878353308866432729032653169809261272440563572411980346317731043509957351442081912103975048993249171661854801632049970433473707946610488907646012596370023568725259822494545092631857633521640604326751369665056397120978561818299981291762364523600354886181503977540672896014380667138377441494518324913438088050435728723088472908365341607093091

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyTwoCapFrac : ℝ :=
  2635701033666840627467255409170574105527780969345057432415908686943921056299935050866927664246871867048490198059073669042322295867658995005560872509764571734496764041584133660568736525329779613896546555328371944895535962189751162414144671845741796585085343906004852800192613600480513057565742029166273762026305457451698115761600038235787225712017220363102469728952333338602921409983809630801981105333921445113871553147929810225774229108008783357003536965355828855811200665837738771284777876589462456228398905731751000716270777623124390086681045007424708584576398248370395524223530574428858096177097943701968974871805868028525494157044499981313191106067138805044495403121646691133567270967346830190738727559436427588019653682268956490042648557918087896024951006750828338145198367950029566526292053389511092353987403629976431274740177505454907368142366478359395673248630334943602879021438181700018708237635476399645113818496022459327103985619332861622558505481675086561911949564271276911527091634658392906909 / 2197179873908009867746030964794199501906113310482858898174449404897501653354039882770808719080567572635243768948991480068705288320494294487972238947314356687076450896828104786307620053469438570477216240774290562985976076076536343175210576107421643753294266255848551518270980340862577006556993656893526345867249571330315147618924383909148344425145122686330505652776766950179487025030851765271621213829134318162673537407953143803763502331983638011645208947184036428855319698410411383536010350123833687239508907516480102561434838373139030801361371308435963486804178859986706154624736027133641903822902056298031025128194131971474505842955500018686808893932861194955504596878353308866432729032653169809261272440563572411980346317731043509957351442081912103975048993249171661854801632049970433473707946610488907646012596370023568725259822494545092631857633521640604326751369665056397120978561818299981291762364523600354886181503977540672896014380667138377441494518324913438088050435728723088472908365341607093091

lemma pairTwentyTwoWitnessValue_eq_frac :
    pairTwentyTwoWitnessValue = pairTwentyTwoWitnessValueFrac := by
  norm_num [pairTwentyTwoWitnessValue, pairTwentyTwoWitnessValueFrac, pairTwentyTwoU,
    pairTwentyTwoNum, pairTwentyTwoDen, pairTwentyTwoLower]

lemma pairTwentyTwoCap_eq_frac :
    pairTwentyTwoCap = pairTwentyTwoCapFrac := by
  norm_num [pairTwentyTwoCap, pairTwentyTwoCapFrac, pairTwentyTwoCapU,
    pairTwentyTwoNum, pairTwentyTwoDen, pairTwentyTwoLower, pairTwentyTwoUpper]

lemma pairTwentyTwo_root_interval_width :
    pairTwentyTwoUpper - pairTwentyTwoLower < 1 / 100000000000000000000000 := by
  norm_num [pairTwentyTwoLower, pairTwentyTwoUpper]

lemma monotoneOn_pairTwentyTwoNum : MonotoneOn pairTwentyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyTwoNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 20) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyTwoDen a ≤ pairTwentyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyTwoDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyTwoLower pairTwentyTwoUpper,
      pairTwentyTwoCritical r₀ = 0 ∧
      IsMaxOn pairTwentyTwoU (Icc 0 1) r₀ ∧
      pairTwentyTwoWitnessValue < 2 * pairTwentyTwoU r₀ - 1 ∧
      2 * pairTwentyTwoU r₀ - 1 ≤ pairTwentyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyTwoLower] : (0 : ℝ) ≤ pairTwentyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyTwoUpper] : pairTwentyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyTwoLower
      (by constructor <;> norm_num [pairTwentyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyTwoWitnessValue]
    linarith
  · have hN : pairTwentyTwoNum r₀ ≤ pairTwentyTwoNum pairTwentyTwoUpper :=
      monotoneOn_pairTwentyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyTwoUpper]) hr₀.2.le
    have hD : pairTwentyTwoDen pairTwentyTwoLower ≤ pairTwentyTwoDen r₀ :=
      pairTwentyTwoDen_mono (by norm_num [pairTwentyTwoLower]) hr₀.1.le
    have hDr : 0 < pairTwentyTwoDen r₀ := pairTwentyTwoDen_pos hr₀0
    have hDl : 0 < pairTwentyTwoDen pairTwentyTwoLower :=
      pairTwentyTwoDen_pos (by norm_num [pairTwentyTwoLower])
    have hNu : 0 ≤ pairTwentyTwoNum pairTwentyTwoUpper := by
      norm_num [pairTwentyTwoNum, pairTwentyTwoUpper]
    have hvalue : pairTwentyTwoU r₀ ≤ pairTwentyTwoCapU := by
      unfold pairTwentyTwoU pairTwentyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyTwoCap]
    linarith

lemma pairTwentyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyTwoU w ≤ pairTwentyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyTwoU w ≤ pairTwentyTwoU r₀ at h
  dsimp [pairTwentyTwoCap] at hup
  dsimp [pairTwentyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyTwoCap : (1 : ℝ) ≤ pairTwentyTwoCap := by
  rw [pairTwentyTwoCap_eq_frac]
  norm_num [pairTwentyTwoCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyTwoU w) : pairValue 21 w = 2 * pairTwentyTwoU w - 1 := by
  have hlower := pairU_lower (s := 21) (w := w) (by norm_num) hw hw1
  rw [pairTwentyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyTwoU w ≤ 1) : pairValue 21 w = 1 := by
  have hlower := pairU_lower (s := 21) (w := w) (by norm_num) hw hw1
  rw [pairTwentyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-two two-action scalar value is at most the cap. -/
lemma pairValue_twentyOne_le_pairTwentyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 21 w ≤ pairTwentyTwoCap := by
  have huCap : pairTwentyTwoU w ≤ pairTwentyTwoCapU :=
    pairTwentyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyTwoU w
  · rw [pairValue_twentyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyTwoCap]
    linarith
  · rw [pairValue_twentyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyTwoCap

lemma one_le_pairTwentyTwoU_lower : 1 ≤ pairTwentyTwoU pairTwentyTwoLower := by
  norm_num [pairTwentyTwoU, pairTwentyTwoNum, pairTwentyTwoDen, pairTwentyTwoLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyOne_lower_eq_witness :
    pairValue 21 pairTwentyTwoLower = pairTwentyTwoWitnessValue := by
  rw [pairValue_twentyOne_eq_two_mul_sub_one
    (by norm_num [pairTwentyTwoLower]) (by norm_num [pairTwentyTwoLower])
    one_le_pairTwentyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyTwoWitnessValue_le_sharpMenuConstant :
    pairTwentyTwoWitnessValue ≤ sharpMenuConstant 2 22 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 22) (w := pairTwentyTwoLower)
    (by norm_num) (by norm_num [pairTwentyTwoLower]) (by norm_num [pairTwentyTwoLower])
  have hsub : (22 : ℝ) - 1 = 21 := by norm_num
  rw [hsub, pairValue_twentyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_two_le_pairTwentyTwoCap :
    sharpMenuConstant 2 22 ≤ pairTwentyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 22)]
  apply csSup_le (fixedPairValueSet_nonempty 22)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (22 : ℝ) - 1 = 21 := by norm_num
  rw [hsub]
  exact pairValue_twentyOne_le_pairTwentyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-two menus. -/
lemma universalMenuBound_two_twenty_two_pairTwentyTwoCap :
    UniversalMenuBound 2 22 pairTwentyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_two_le_pairTwentyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_two_pairTwentyTwoCap :
    MenuMeanBound (Fin 2) 2 22 pairTwentyTwoCap :=
  universalMenuBound_two_twenty_two_pairTwentyTwoCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_two_pairTwentyTwoCapFrac :
    UniversalMenuBound 2 22 pairTwentyTwoCapFrac := by
  rw [← pairTwentyTwoCap_eq_frac]
  exact universalMenuBound_two_twenty_two_pairTwentyTwoCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_two_pairTwentyTwoCapFrac :
    MenuMeanBound (Fin 2) 2 22 pairTwentyTwoCapFrac :=
  universalMenuBound_two_twenty_two_pairTwentyTwoCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-two sharp constant. -/
theorem sharpMenuConstant_two_twenty_two_bracket :
    pairTwentyTwoWitnessValue ≤ sharpMenuConstant 2 22 ∧
      sharpMenuConstant 2 22 ≤ pairTwentyTwoCap :=
  ⟨pairTwentyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_two_le_pairTwentyTwoCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_two_bracket_frac :
    pairTwentyTwoWitnessValueFrac ≤ sharpMenuConstant 2 22 ∧
      sharpMenuConstant 2 22 ≤ pairTwentyTwoCapFrac := by
  rw [← pairTwentyTwoWitnessValue_eq_frac, ← pairTwentyTwoCap_eq_frac]
  exact sharpMenuConstant_two_twenty_two_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwentyTwo_bracket_width_certificate :
    0 < pairTwentyTwoCap - pairTwentyTwoWitnessValue ∧
      pairTwentyTwoCap - pairTwentyTwoWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyTwoCap_eq_frac, pairTwentyTwoWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyTwoCapFrac, pairTwentyTwoWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²¹`. -/
lemma pairTwentyTwo_bracket_width_certificate_1e21 :
    0 < pairTwentyTwoCap - pairTwentyTwoWitnessValue ∧
      pairTwentyTwoCap - pairTwentyTwoWitnessValue < 1 / 1000000000000000000000 := by
  rw [pairTwentyTwoCap_eq_frac, pairTwentyTwoWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyTwoCapFrac, pairTwentyTwoWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²³`. -/
lemma pairTwentyTwo_bracket_width_certificate_1e23 :
    0 < pairTwentyTwoCap - pairTwentyTwoWitnessValue ∧
      pairTwentyTwoCap - pairTwentyTwoWitnessValue < 1 / 100000000000000000000000 := by
  rw [pairTwentyTwoCap_eq_frac, pairTwentyTwoWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyTwoCapFrac, pairTwentyTwoWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyTwoM6
