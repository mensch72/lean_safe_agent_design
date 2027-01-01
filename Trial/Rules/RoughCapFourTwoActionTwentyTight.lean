import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty bracket

At exponent twenty the fixed-pair scalar value is `pairValue 19 w`.  On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 20*w^19 - 19*w^20) / ((1 + w^19) * (1 + w^20))`.
The derivative numerator is `w^18 * Q w`, where
`Q w = 361*w^40 - 400*w^39 - 78*w^20 - 400*w + 361`.
With `y = w + 1/w - 2`, the identity `Q w = w^20 * pairTwentyShift y`
reduces the sign classification to a strictly increasing degree-twenty
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-20`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyM3

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty two-action first coefficient. -/
noncomputable def pairTwentyNum (w : ℝ) : ℝ := 1 + 20 * w ^ 19 - 19 * w ^ 20

/-- Denominator of the fixed exponent-twenty two-action first coefficient. -/
noncomputable def pairTwentyDen (w : ℝ) : ℝ := (1 + w ^ 19) * (1 + w ^ 20)

/-- The first coefficient at `pairU 19 w`, as a rational function. -/
noncomputable def pairTwentyU (w : ℝ) : ℝ := pairTwentyNum w / pairTwentyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyCritical (w : ℝ) : ℝ :=
  361 * w ^ 40 - 400 * w ^ 39 - 78 * w ^ 20 - 400 * w + 361

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyShift (y : ℝ) : ℝ :=
  361 * y ^ 20 + 14040 * y ^ 19 + 251940 * y ^ 18 + 2766400 * y ^ 17 +
    20785050 * y ^ 16 + 113201088 * y ^ 15 + 461870240 * y ^ 14 +
    1438903440 * y ^ 13 + 3457042875 * y ^ 12 + 6425211000 * y ^ 11 +
    9212423220 * y ^ 10 + 10103090400 * y ^ 9 + 8349081650 * y ^ 8 +
    5081436000 * y ^ 7 + 2201955600 * y ^ 6 + 645906976 * y ^ 5 +
    118474785 * y ^ 4 + 11826360 * y ^ 3 + 469300 * y ^ 2 - 156

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyLower : ℝ :=
  884200936173020510956 / 1000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyUpper : ℝ :=
  884200936173020510957 / 1000000000000000000000

lemma pairTwentyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyDen w := by
  unfold pairTwentyDen
  positivity

lemma pairTwentyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 19 w = pairTwentyU w := by
  unfold pairU pairTwentyU pairTwentyNum pairTwentyDen
  norm_num [Real.rpow_natCast]
  have h₁₉ : (1 + w ^ 19 : ℝ) ≠ 0 := by positivity
  have h₂₀ : (1 + w ^ 20 : ℝ) ≠ 0 := by positivity
  field_simp [h₁₉, h₂₀]
  ring

lemma hasDerivAt_pairTwentyNum (w : ℝ) :
    HasDerivAt pairTwentyNum (380 * w ^ 18 - 380 * w ^ 19) w := by
  unfold pairTwentyNum
  convert (((hasDerivAt_pow 19 w).const_mul 20).sub
    ((hasDerivAt_pow 20 w).const_mul 19) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyDen (w : ℝ) :
    HasDerivAt pairTwentyDen (w ^ 18 * (19 + 20 * w + 39 * w ^ 20)) w := by
  unfold pairTwentyDen
  convert ((hasDerivAt_pow 19 w).add_const 1).mul
    ((hasDerivAt_pow 20 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyU (w ^ 18 * pairTwentyCritical w / (pairTwentyDen w) ^ 2) w := by
  have hD := (pairTwentyDen_pos hw).ne'
  unfold pairTwentyU
  convert (hasDerivAt_pairTwentyNum w).div (hasDerivAt_pairTwentyDen w) hD using 1
  unfold pairTwentyCritical pairTwentyNum pairTwentyDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyU : ContinuousOn pairTwentyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyCritical w = w ^ 20 * pairTwentyShift (pairTwentyY w) := by
  unfold pairTwentyCritical pairTwentyShift pairTwentyY
  field_simp [hw]
  ring

lemma pairTwentyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyY
  field_simp [hw]
  ring

lemma pairTwentyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyY w := by
  rw [pairTwentyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyShift : StrictMonoOn pairTwentyShift (Ici 0) := by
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
  unfold pairTwentyShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆,
    h₁₇, h₁₈, h₁₉, h₂₀]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyY : StrictAntiOn pairTwentyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyY a - pairTwentyY b := by
    rw [show pairTwentyY a - pairTwentyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyCritical r = 0) : pairTwentyShift (pairTwentyY r) = 0 := by
  have hmul : r ^ 20 * pairTwentyShift (pairTwentyY r) = 0 := by
    rw [← pairTwentyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 20 hr.ne')

lemma pairTwentyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyCritical r₀ = 0) : 0 < pairTwentyCritical w := by
  have hy : pairTwentyY r₀ < pairTwentyY w :=
    strictAntiOn_pairTwentyY hw hr₀ h
  have hs : pairTwentyShift (pairTwentyY r₀) < pairTwentyShift (pairTwentyY w) :=
    strictMonoOn_pairTwentyShift (pairTwentyY_nonneg hr₀.1) (pairTwentyY_nonneg hw.1) hy
  rw [pairTwentyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 20) hs

lemma pairTwentyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyCritical r₀ = 0) : pairTwentyCritical w < 0 := by
  have hy : pairTwentyY w < pairTwentyY r₀ :=
    strictAntiOn_pairTwentyY hr₀ hw h
  have hs : pairTwentyShift (pairTwentyY w) < pairTwentyShift (pairTwentyY r₀) :=
    strictMonoOn_pairTwentyShift (pairTwentyY_nonneg hw.1) (pairTwentyY_nonneg hr₀.1) hy
  rw [pairTwentyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 20) hs

lemma deriv_pairTwentyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyCritical r₀ = 0) : 0 < deriv pairTwentyU w := by
  rw [(hasDerivAt_pairTwentyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 18)
      (pairTwentyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyDen_pos hw.1.le))

lemma deriv_pairTwentyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyCritical r₀ = 0) : deriv pairTwentyU w < 0 := by
  rw [(hasDerivAt_pairTwentyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 18)
      (pairTwentyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyCritical_root :
    ∃ r ∈ Ioo pairTwentyLower pairTwentyUpper, pairTwentyCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyCritical (Icc pairTwentyLower pairTwentyUpper) := by
    unfold pairTwentyCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyCritical pairTwentyLower)
      (-pairTwentyCritical pairTwentyUpper) := by
    constructor <;> norm_num [pairTwentyCritical, pairTwentyLower, pairTwentyUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyLower, pairTwentyUpper] : pairTwentyLower ≤ pairTwentyUpper)
    hcont.neg hzero
  have hroot : pairTwentyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyCritical pairTwentyLower ≠ 0 := by
    norm_num [pairTwentyCritical, pairTwentyLower]
  have hupne : pairTwentyCritical pairTwentyUpper ≠ 0 := by
    norm_num [pairTwentyCritical, pairTwentyUpper]
  have hrlow : r ≠ pairTwentyLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwenty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyLower pairTwentyUpper,
      pairTwentyCritical r₀ = 0 ∧
      IsMaxOn pairTwentyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyU w < pairTwentyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ := (by norm_num [pairTwentyLower] : (0 : ℝ) < pairTwentyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyCapU : ℝ :=
  pairTwentyNum pairTwentyUpper / pairTwentyDen pairTwentyLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyWitnessValue : ℝ := 2 * pairTwentyU pairTwentyLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyCap : ℝ := 2 * pairTwentyCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyWitnessValueFrac : ℝ :=
  4723264267331691533462352464062575717429290422480796121089398111742285752230463536657309316332210541857159621854653406911443762028729380391648500938919408390534940737803255003043149431346515566798704287687800390984710903250620159347562916839546135525188501701714225191510969206503469948549359521739803990825488368423282063970515306343409319462988304687538268715740419758292299454132070162963895803458092472424815367555431246397376343819541273704902297235298308108785444453489845268967735513273670091183876484481674835753912952158252478203067967040164398478693730359487449915884406505029561066444097932022954413730919838708318383570845883315596426781662838994167699010340121086006807392498971446201544955502858131559045170106879481789874039168396421549748061093748998381774781545100048403961573741 / 3937486953150371404508446929495972309389072700794542183603637214179314056800253490927981310852233121383320036132584544120692678526629002252191115541467521423153317194881235005835893685729639400400207897414810396009505510095272936333091506903393428187216039940308409829244019608730880719348563713415308484885066404454679027438425013821558962097955475787300782702009660317354014128212094218199958667900258421734414570385404706361412718680458726295097702764701691891214555546510154731032264486726329908816123515518325164246087047841747521796932032959835601521306269640512550084115593494970438933555902067977045586269080161291681616429154116684403573218337161005832300989659878913993192607501028553798455044497141868440954829893120518210125960831603578450251938906251001618225218454899951596038426259

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyCapFrac : ℝ :=
  4723264267331691533494128260592989001771394911522720139712640713446063324045061436952961917574940701228124936893959136797901995945403054342908628698015872012323581328606585866700091258437047646136327453620928134083845472533751132249559188783503187601194330504518145659226112156331614595925815752245786231009408660062473282446810734636453223201368264615839266979554223636289440401777290791992732262413268804960907479160884333714570263425447867222277155728283675883748823359739845268967735513273670091183876484481674835753912952158252478203067967040164398478693730359487449915884406505029561066444097932022954413730919838708318383570845883315596426781662838994167699010340121086006807392498971446201544955502858131559045170106879481789874039168396421549748061093748998381774781545100048403961573741 / 3937486953150371404508446929495972309389072700794542183603637214179314056800253490927981310852233121383320036132584544120692678526629002252191115541467521423153317194881235005835893685729639400400207897414810396009505510095272936333091506903393428187216039940308409829244019608730880719348563713415308484885066404454679027438425013821558962097955475787300782702009660317354014128212094218199958667900258421734414570385404706361412718680458726295097702764701691891214555546510154731032264486726329908816123515518325164246087047841747521796932032959835601521306269640512550084115593494970438933555902067977045586269080161291681616429154116684403573218337161005832300989659878913993192607501028553798455044497141868440954829893120518210125960831603578450251938906251001618225218454899951596038426259

lemma pairTwentyWitnessValue_eq_frac :
    pairTwentyWitnessValue = pairTwentyWitnessValueFrac := by
  norm_num [pairTwentyWitnessValue, pairTwentyWitnessValueFrac, pairTwentyU,
    pairTwentyNum, pairTwentyDen, pairTwentyLower]

lemma pairTwentyCap_eq_frac :
    pairTwentyCap = pairTwentyCapFrac := by
  norm_num [pairTwentyCap, pairTwentyCapFrac, pairTwentyCapU,
    pairTwentyNum, pairTwentyDen, pairTwentyLower, pairTwentyUpper]

lemma pairTwenty_root_interval_width :
    pairTwentyUpper - pairTwentyLower < 1 / 100000000000000000000 := by
  norm_num [pairTwentyLower, pairTwentyUpper]

lemma monotoneOn_pairTwentyNum : MonotoneOn pairTwentyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 18) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyDen a ≤ pairTwentyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwenty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyLower pairTwentyUpper,
      pairTwentyCritical r₀ = 0 ∧
      IsMaxOn pairTwentyU (Icc 0 1) r₀ ∧
      pairTwentyWitnessValue < 2 * pairTwentyU r₀ - 1 ∧
      2 * pairTwentyU r₀ - 1 ≤ pairTwentyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwenty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyLower] : (0 : ℝ) ≤ pairTwentyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyUpper] : pairTwentyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyLower
      (by constructor <;> norm_num [pairTwentyLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyWitnessValue]
    linarith
  · have hN : pairTwentyNum r₀ ≤ pairTwentyNum pairTwentyUpper :=
      monotoneOn_pairTwentyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyUpper]) hr₀.2.le
    have hD : pairTwentyDen pairTwentyLower ≤ pairTwentyDen r₀ :=
      pairTwentyDen_mono (by norm_num [pairTwentyLower]) hr₀.1.le
    have hDr : 0 < pairTwentyDen r₀ := pairTwentyDen_pos hr₀0
    have hDl : 0 < pairTwentyDen pairTwentyLower :=
      pairTwentyDen_pos (by norm_num [pairTwentyLower])
    have hNu : 0 ≤ pairTwentyNum pairTwentyUpper := by
      norm_num [pairTwentyNum, pairTwentyUpper]
    have hvalue : pairTwentyU r₀ ≤ pairTwentyCapU := by
      unfold pairTwentyU pairTwentyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyCap]
    linarith

lemma pairTwentyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyU w ≤ pairTwentyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwenty_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyU w ≤ pairTwentyU r₀ at h
  dsimp [pairTwentyCap] at hup
  dsimp [pairTwentyCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyCap : (1 : ℝ) ≤ pairTwentyCap := by
  rw [pairTwentyCap_eq_frac]
  norm_num [pairTwentyCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_nineteen_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyU w) : pairValue 19 w = 2 * pairTwentyU w - 1 := by
  have hlower := pairU_lower (s := 19) (w := w) (by norm_num) hw hw1
  rw [pairTwentyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_nineteen_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyU w ≤ 1) : pairValue 19 w = 1 := by
  have hlower := pairU_lower (s := 19) (w := w) (by norm_num) hw hw1
  rw [pairTwentyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty two-action scalar value is at most the cap. -/
lemma pairValue_nineteen_le_pairTwentyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 19 w ≤ pairTwentyCap := by
  have huCap : pairTwentyU w ≤ pairTwentyCapU :=
    pairTwentyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyU w
  · rw [pairValue_nineteen_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyCap]
    linarith
  · rw [pairValue_nineteen_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyCap

lemma one_le_pairTwentyU_lower : 1 ≤ pairTwentyU pairTwentyLower := by
  norm_num [pairTwentyU, pairTwentyNum, pairTwentyDen, pairTwentyLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_nineteen_lower_eq_witness :
    pairValue 19 pairTwentyLower = pairTwentyWitnessValue := by
  rw [pairValue_nineteen_eq_two_mul_sub_one
    (by norm_num [pairTwentyLower]) (by norm_num [pairTwentyLower])
    one_le_pairTwentyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyWitnessValue_le_sharpMenuConstant :
    pairTwentyWitnessValue ≤ sharpMenuConstant 2 20 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 20) (w := pairTwentyLower)
    (by norm_num) (by norm_num [pairTwentyLower]) (by norm_num [pairTwentyLower])
  have hsub : (20 : ℝ) - 1 = 19 := by norm_num
  rw [hsub, pairValue_nineteen_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_le_pairTwentyCap :
    sharpMenuConstant 2 20 ≤ pairTwentyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 20)]
  apply csSup_le (fixedPairValueSet_nonempty 20)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (20 : ℝ) - 1 = 19 := by norm_num
  rw [hsub]
  exact pairValue_nineteen_le_pairTwentyCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty menus. -/
lemma universalMenuBound_two_twenty_pairTwentyCap :
    UniversalMenuBound 2 20 pairTwentyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_le_pairTwentyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_pairTwentyCap :
    MenuMeanBound (Fin 2) 2 20 pairTwentyCap :=
  universalMenuBound_two_twenty_pairTwentyCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_pairTwentyCapFrac :
    UniversalMenuBound 2 20 pairTwentyCapFrac := by
  rw [← pairTwentyCap_eq_frac]
  exact universalMenuBound_two_twenty_pairTwentyCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_pairTwentyCapFrac :
    MenuMeanBound (Fin 2) 2 20 pairTwentyCapFrac :=
  universalMenuBound_two_twenty_pairTwentyCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty sharp constant. -/
theorem sharpMenuConstant_two_twenty_bracket :
    pairTwentyWitnessValue ≤ sharpMenuConstant 2 20 ∧
      sharpMenuConstant 2 20 ≤ pairTwentyCap :=
  ⟨pairTwentyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_le_pairTwentyCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_bracket_frac :
    pairTwentyWitnessValueFrac ≤ sharpMenuConstant 2 20 ∧
      sharpMenuConstant 2 20 ≤ pairTwentyCapFrac := by
  rw [← pairTwentyWitnessValue_eq_frac, ← pairTwentyCap_eq_frac]
  exact sharpMenuConstant_two_twenty_bracket

/-- The exact bracket has positive width below `10⁻¹²`. -/
lemma pairTwenty_bracket_width_certificate :
    0 < pairTwentyCap - pairTwentyWitnessValue ∧
      pairTwentyCap - pairTwentyWitnessValue < 1 / 1000000000000 := by
  rw [pairTwentyCap_eq_frac, pairTwentyWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyCapFrac, pairTwentyWitnessValueFrac]

/-- The exact bracket width is in fact below `10⁻²⁰`. -/
lemma pairTwenty_bracket_width_certificate_1e20 :
    0 < pairTwentyCap - pairTwentyWitnessValue ∧
      pairTwentyCap - pairTwentyWitnessValue < 1 / 100000000000000000000 := by
  rw [pairTwentyCap_eq_frac, pairTwentyWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyCapFrac, pairTwentyWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyM3
