import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-nineteen bracket

At exponent nineteen the fixed-pair scalar value is `pairValue 18 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 19*w^18 - 18*w^19) / ((1 + w^18) * (1 + w^19))`.
The derivative numerator is `w^17 * Q w`, where
`Q w = 324*w^38 - 361*w^37 - 74*w^19 - 361*w + 324`.
With `y = w + 1/w - 2`, the identity `Q w = w^19 * pairNineteenShift y`
reduces the sign classification to a strictly increasing degree-nineteen
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-20`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionNineteenM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-nineteen two-action first coefficient. -/
noncomputable def pairNineteenNum (w : ℝ) : ℝ := 1 + 19 * w ^ 18 - 18 * w ^ 19

/-- Denominator of the fixed exponent-nineteen two-action first coefficient. -/
noncomputable def pairNineteenDen (w : ℝ) : ℝ := (1 + w ^ 18) * (1 + w ^ 19)

/-- The first coefficient at `pairU 18 w`, as a rational function. -/
noncomputable def pairNineteenU (w : ℝ) : ℝ := pairNineteenNum w / pairNineteenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairNineteenCritical (w : ℝ) : ℝ :=
  324 * w ^ 38 - 361 * w ^ 37 - 74 * w ^ 19 - 361 * w + 324

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairNineteenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-nineteen polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairNineteenShift (y : ℝ) : ℝ :=
  324 * y ^ 19 + 11951 * y ^ 18 + 202464 * y ^ 17 + 2087910 * y ^ 16 +
    14644896 * y ^ 15 + 73943649 * y ^ 14 + 277426296 * y ^ 13 +
    787142070 * y ^ 12 + 1702595700 * y ^ 11 + 2809282905 * y ^ 10 +
    3514493840 * y ^ 9 + 3290229810 * y ^ 8 + 2256157584 * y ^ 7 +
    1096743270 * y ^ 6 + 359677296 * y ^ 5 + 73570356 * y ^ 4 +
    8174484 * y ^ 3 + 360639 * y ^ 2 - 148

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairNineteenLower : ℝ :=
  878335552321245271200 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairNineteenUpper : ℝ :=
  878335552321245271201 / 1000000000000000000000

lemma pairNineteenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairNineteenDen w := by
  unfold pairNineteenDen
  positivity

lemma pairNineteenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 18 w = pairNineteenU w := by
  unfold pairU pairNineteenU pairNineteenNum pairNineteenDen
  norm_num [Real.rpow_natCast]
  have h₁₈ : (1 + w ^ 18 : ℝ) ≠ 0 := by positivity
  have h₁₉ : (1 + w ^ 19 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₈, h₁₉]
  ring

lemma hasDerivAt_pairNineteenNum (w : ℝ) :
    HasDerivAt pairNineteenNum (342 * w ^ 17 - 342 * w ^ 18) w := by
  unfold pairNineteenNum
  convert (((hasDerivAt_pow 18 w).const_mul 19).sub
    ((hasDerivAt_pow 19 w).const_mul 18) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairNineteenDen (w : ℝ) :
    HasDerivAt pairNineteenDen (w ^ 17 * (18 + 19 * w + 37 * w ^ 19)) w := by
  unfold pairNineteenDen
  convert ((hasDerivAt_pow 18 w).add_const 1).mul
    ((hasDerivAt_pow 19 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairNineteenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairNineteenU (w ^ 17 * pairNineteenCritical w / (pairNineteenDen w) ^ 2) w := by
  have hD := (pairNineteenDen_pos hw).ne'
  unfold pairNineteenU
  convert (hasDerivAt_pairNineteenNum w).div (hasDerivAt_pairNineteenDen w) hD using 1
  unfold pairNineteenCritical pairNineteenNum pairNineteenDen
  field_simp [hD]
  ring

lemma continuousOn_pairNineteenU : ContinuousOn pairNineteenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairNineteenU hw.1).continuousAt.continuousWithinAt

lemma pairNineteenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairNineteenCritical w = w ^ 19 * pairNineteenShift (pairNineteenY w) := by
  unfold pairNineteenCritical pairNineteenShift pairNineteenY
  field_simp [hw]
  ring

lemma pairNineteenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairNineteenY w = (1 - w) ^ 2 / w := by
  unfold pairNineteenY
  field_simp [hw]
  ring

lemma pairNineteenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairNineteenY w := by
  rw [pairNineteenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairNineteenShift : StrictMonoOn pairNineteenShift (Ici 0) := by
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
  unfold pairNineteenShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆,
    h₁₇, h₁₈, h₁₉]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairNineteenY : StrictAntiOn pairNineteenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairNineteenY a - pairNineteenY b := by
    rw [show pairNineteenY a - pairNineteenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairNineteenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairNineteenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairNineteenCritical r = 0) : pairNineteenShift (pairNineteenY r) = 0 := by
  have hmul : r ^ 19 * pairNineteenShift (pairNineteenY r) = 0 := by
    rw [← pairNineteenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 19 hr.ne')

lemma pairNineteenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairNineteenCritical r₀ = 0) : 0 < pairNineteenCritical w := by
  have hy : pairNineteenY r₀ < pairNineteenY w :=
    strictAntiOn_pairNineteenY hw hr₀ h
  have hs : pairNineteenShift (pairNineteenY r₀) < pairNineteenShift (pairNineteenY w) :=
    strictMonoOn_pairNineteenShift (pairNineteenY_nonneg hr₀.1) (pairNineteenY_nonneg hw.1) hy
  rw [pairNineteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairNineteenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 19) hs

lemma pairNineteenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairNineteenCritical r₀ = 0) : pairNineteenCritical w < 0 := by
  have hy : pairNineteenY w < pairNineteenY r₀ :=
    strictAntiOn_pairNineteenY hr₀ hw h
  have hs : pairNineteenShift (pairNineteenY w) < pairNineteenShift (pairNineteenY r₀) :=
    strictMonoOn_pairNineteenShift (pairNineteenY_nonneg hw.1) (pairNineteenY_nonneg hr₀.1) hy
  rw [pairNineteenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairNineteenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 19) hs

lemma deriv_pairNineteenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairNineteenCritical r₀ = 0) : 0 < deriv pairNineteenU w := by
  rw [(hasDerivAt_pairNineteenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 17)
      (pairNineteenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairNineteenDen_pos hw.1.le))

lemma deriv_pairNineteenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairNineteenCritical r₀ = 0) : deriv pairNineteenU w < 0 := by
  rw [(hasDerivAt_pairNineteenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 17)
      (pairNineteenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairNineteenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairNineteenCritical_root :
    ∃ r ∈ Ioo pairNineteenLower pairNineteenUpper, pairNineteenCritical r = 0 := by
  have hcont : ContinuousOn pairNineteenCritical (Icc pairNineteenLower pairNineteenUpper) := by
    unfold pairNineteenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairNineteenCritical pairNineteenLower)
      (-pairNineteenCritical pairNineteenUpper) := by
    constructor <;> norm_num [pairNineteenCritical, pairNineteenLower, pairNineteenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairNineteenLower, pairNineteenUpper] : pairNineteenLower ≤ pairNineteenUpper)
    hcont.neg hzero
  have hroot : pairNineteenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairNineteenCritical pairNineteenLower ≠ 0 := by
    norm_num [pairNineteenCritical, pairNineteenLower]
  have hupne : pairNineteenCritical pairNineteenUpper ≠ 0 := by
    norm_num [pairNineteenCritical, pairNineteenUpper]
  have hrlow : r ≠ pairNineteenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairNineteenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairNineteen_unique_maximizer :
    ∃ r₀ ∈ Ioo pairNineteenLower pairNineteenUpper,
      pairNineteenCritical r₀ = 0 ∧
      IsMaxOn pairNineteenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairNineteenU w < pairNineteenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairNineteenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairNineteenLower] : (0 : ℝ) < pairNineteenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairNineteenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairNineteenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairNineteenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairNineteenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairNineteenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairNineteenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairNineteenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairNineteenCapU : ℝ :=
  pairNineteenNum pairNineteenUpper / pairNineteenDen pairNineteenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairNineteenWitnessValue : ℝ := 2 * pairNineteenU pairNineteenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairNineteenCap : ℝ := 2 * pairNineteenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairNineteenWitnessValueFrac : ℝ :=
  5498667434626559935910456432820755220481152573222203085338175933257065936994500687984989629515999464708759318627774406928441445079789605600193763486821604977693250241981803851577331028996699398972681397002382253286284410401461205770808372935357160734413115348171578411327749836178525944789039504370459142290593405958010190197366901762551889788564777994876625137969171279191241540590920555100390398428596164161567469357745872916742549353831177821467870290877164107986625669286477924466279833025610708685078017769953362965918170481532547155847576209931494644517349904136297987815504107006182489517442529770368824382623003552407096651403295602904601947649518777783404840771 / 4583940577695812906352524936106014074708247544622144420080914642090232730995109649114269451179788666163626083344006163480866357740053969067122167172700643944663507742899533070196917914274567542371072416213717346937894392054870786031926415849861835794248714478830843773238774539300994927126475716873295422515715777113062660327659899554671800495343732428439704114005649811507000646909079444899609601571403835838432530642254127083257450646168822178532129709122835892013374330713522075533720166974389291314921982230046637034081829518467452844152423790068505355482650095863702012184495892993817510482557470229631175617376996447592903348596704397095398052350481222216595159229

/-- The cap as an explicit rational fraction. -/
noncomputable def pairNineteenCapFrac : ℝ :=
  5498667434626559935945784357527972355087147783913520067754009107763393449572230502489961541981349177701497416143024246608252318980498553570570480532916801343573603687142060195894153163154575085151936460692429183782530662509568097058440097265403146907685331038123204562925899242493376291782432035114077854302600589243891929582889539860424610006512203037726534294610271325887721360153407409888351688675453643672662679376176953988548170898699092528778644538039208156295951841161477924466279833025610708685078017769953362965918170481532547155847576209931494644517349904136297987815504107006182489517442529770368824382623003552407096651403295602904601947649518777783404840771 / 4583940577695812906352524936106014074708247544622144420080914642090232730995109649114269451179788666163626083344006163480866357740053969067122167172700643944663507742899533070196917914274567542371072416213717346937894392054870786031926415849861835794248714478830843773238774539300994927126475716873295422515715777113062660327659899554671800495343732428439704114005649811507000646909079444899609601571403835838432530642254127083257450646168822178532129709122835892013374330713522075533720166974389291314921982230046637034081829518467452844152423790068505355482650095863702012184495892993817510482557470229631175617376996447592903348596704397095398052350481222216595159229

lemma pairNineteenWitnessValue_eq_frac :
    pairNineteenWitnessValue = pairNineteenWitnessValueFrac := by
  norm_num [pairNineteenWitnessValue, pairNineteenWitnessValueFrac, pairNineteenU,
    pairNineteenNum, pairNineteenDen, pairNineteenLower]

lemma pairNineteenCap_eq_frac :
    pairNineteenCap = pairNineteenCapFrac := by
  norm_num [pairNineteenCap, pairNineteenCapFrac, pairNineteenCapU,
    pairNineteenNum, pairNineteenDen, pairNineteenLower, pairNineteenUpper]

lemma pairNineteen_root_interval_width :
    pairNineteenUpper - pairNineteenLower < 1 / 100000000000000000000 := by
  norm_num [pairNineteenLower, pairNineteenUpper]

lemma monotoneOn_pairNineteenNum : MonotoneOn pairNineteenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairNineteenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairNineteenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairNineteenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 17) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairNineteenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairNineteenDen a ≤ pairNineteenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairNineteenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairNineteen_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairNineteenLower pairNineteenUpper,
      pairNineteenCritical r₀ = 0 ∧
      IsMaxOn pairNineteenU (Icc 0 1) r₀ ∧
      pairNineteenWitnessValue < 2 * pairNineteenU r₀ - 1 ∧
      2 * pairNineteenU r₀ - 1 ≤ pairNineteenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairNineteen_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairNineteenLower] : (0 : ℝ) ≤ pairNineteenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairNineteenUpper] : pairNineteenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairNineteenLower
      (by constructor <;> norm_num [pairNineteenLower]) (ne_of_lt hr₀.1)
    dsimp [pairNineteenWitnessValue]
    linarith
  · have hN : pairNineteenNum r₀ ≤ pairNineteenNum pairNineteenUpper :=
      monotoneOn_pairNineteenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairNineteenUpper]) hr₀.2.le
    have hD : pairNineteenDen pairNineteenLower ≤ pairNineteenDen r₀ :=
      pairNineteenDen_mono (by norm_num [pairNineteenLower]) hr₀.1.le
    have hDr : 0 < pairNineteenDen r₀ := pairNineteenDen_pos hr₀0
    have hDl : 0 < pairNineteenDen pairNineteenLower :=
      pairNineteenDen_pos (by norm_num [pairNineteenLower])
    have hNu : 0 ≤ pairNineteenNum pairNineteenUpper := by
      norm_num [pairNineteenNum, pairNineteenUpper]
    have hvalue : pairNineteenU r₀ ≤ pairNineteenCapU := by
      unfold pairNineteenU pairNineteenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairNineteenCap]
    linarith

lemma pairNineteenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairNineteenU w ≤ pairNineteenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairNineteen_maximizer_value_bounds
  have h := hmax hw
  change pairNineteenU w ≤ pairNineteenU r₀ at h
  dsimp [pairNineteenCap] at hup
  dsimp [pairNineteenCapU] at hup ⊢
  linarith

lemma one_le_pairNineteenCap : (1 : ℝ) ≤ pairNineteenCap := by
  rw [pairNineteenCap_eq_frac]
  norm_num [pairNineteenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eighteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairNineteenU w) : pairValue 18 w = 2 * pairNineteenU w - 1 := by
  have hlower := pairU_lower (s := 18) (w := w) (by norm_num) hw hw1
  rw [pairNineteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairNineteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairNineteenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairNineteenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eighteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairNineteenU w ≤ 1) : pairValue 18 w = 1 := by
  have hlower := pairU_lower (s := 18) (w := w) (by norm_num) hw hw1
  rw [pairNineteenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairNineteenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairNineteenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-nineteen two-action scalar value is at most the cap. -/
lemma pairValue_eighteen_le_pairNineteenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 18 w ≤ pairNineteenCap := by
  have huCap : pairNineteenU w ≤ pairNineteenCapU :=
    pairNineteenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairNineteenU w
  · rw [pairValue_eighteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairNineteenCap]
    linarith
  · rw [pairValue_eighteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairNineteenCap

lemma one_le_pairNineteenU_lower : 1 ≤ pairNineteenU pairNineteenLower := by
  norm_num [pairNineteenU, pairNineteenNum, pairNineteenDen, pairNineteenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_eighteen_lower_eq_witness :
    pairValue 18 pairNineteenLower = pairNineteenWitnessValue := by
  rw [pairValue_eighteen_eq_two_mul_sub_one
    (by norm_num [pairNineteenLower]) (by norm_num [pairNineteenLower])
    one_le_pairNineteenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairNineteenWitnessValue_le_sharpMenuConstant :
    pairNineteenWitnessValue ≤ sharpMenuConstant 2 19 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 19) (w := pairNineteenLower)
    (by norm_num) (by norm_num [pairNineteenLower]) (by norm_num [pairNineteenLower])
  have hsub : (19 : ℝ) - 1 = 18 := by norm_num
  rw [hsub, pairValue_eighteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_nineteen_le_pairNineteenCap :
    sharpMenuConstant 2 19 ≤ pairNineteenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 19)]
  apply csSup_le (fixedPairValueSet_nonempty 19)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (19 : ℝ) - 1 = 18 := by norm_num
  rw [hsub]
  exact pairValue_eighteen_le_pairNineteenCap hw hw1

/-- The cap is universally admissible for two-action exponent-nineteen menus. -/
lemma universalMenuBound_two_nineteen_pairNineteenCap :
    UniversalMenuBound 2 19 pairNineteenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_nineteen_le_pairNineteenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_nineteen_pairNineteenCap :
    MenuMeanBound (Fin 2) 2 19 pairNineteenCap :=
  universalMenuBound_two_nineteen_pairNineteenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_nineteen_pairNineteenCapFrac :
    UniversalMenuBound 2 19 pairNineteenCapFrac := by
  rw [← pairNineteenCap_eq_frac]
  exact universalMenuBound_two_nineteen_pairNineteenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_nineteen_pairNineteenCapFrac :
    MenuMeanBound (Fin 2) 2 19 pairNineteenCapFrac :=
  universalMenuBound_two_nineteen_pairNineteenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-nineteen sharp constant. -/
theorem sharpMenuConstant_two_nineteen_bracket :
    pairNineteenWitnessValue ≤ sharpMenuConstant 2 19 ∧
      sharpMenuConstant 2 19 ≤ pairNineteenCap :=
  ⟨pairNineteenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_nineteen_le_pairNineteenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_nineteen_bracket_frac :
    pairNineteenWitnessValueFrac ≤ sharpMenuConstant 2 19 ∧
      sharpMenuConstant 2 19 ≤ pairNineteenCapFrac := by
  rw [← pairNineteenWitnessValue_eq_frac, ← pairNineteenCap_eq_frac]
  exact sharpMenuConstant_two_nineteen_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairNineteen_bracket_width_certificate :
    0 < pairNineteenCap - pairNineteenWitnessValue ∧
      pairNineteenCap - pairNineteenWitnessValue < 1 / 1000000000000 := by
  rw [pairNineteenCap_eq_frac, pairNineteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairNineteenCapFrac, pairNineteenWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairNineteen_bracket_width_certificate_1e20 :
    0 < pairNineteenCap - pairNineteenWitnessValue ∧
      pairNineteenCap - pairNineteenWitnessValue < 1 / 100000000000000000000 := by
  rw [pairNineteenCap_eq_frac, pairNineteenWitnessValue_eq_frac]
  constructor <;> norm_num [pairNineteenCapFrac, pairNineteenWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionNineteenM1
