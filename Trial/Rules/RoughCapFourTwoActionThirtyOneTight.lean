import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-one bracket

At exponent thirty-one the fixed-pair scalar value is `pairValue 30 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 31*w^30 - 30*w^31) / ((1 + w^30) * (1 + w^31))`.
The derivative numerator is `w^29 * Q w`, where
`Q w = 900*w^62 - 961*w^61 - 122*w^31 - 961*w + 900`.
With `y = w + 1/w - 2`, the identity `Q w = w^31 * pairThirtyOneShift y`
reduces the sign classification to a strictly increasing degree-thirty-one
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-32`.
-/


namespace SafeAgents.Rough.Cap4.TwoActionThirtyOneM4

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-one two-action first coefficient. -/
noncomputable def pairThirtyOneNum (w : ℝ) : ℝ := 1 + 31 * w ^ 30 - 30 * w ^ 31

/-- Denominator of the fixed exponent-thirty-one two-action first coefficient. -/
noncomputable def pairThirtyOneDen (w : ℝ) : ℝ := (1 + w ^ 30) * (1 + w ^ 31)

/-- The first coefficient at `pairU 30 w`, as a rational function. -/
noncomputable def pairThirtyOneU (w : ℝ) : ℝ := pairThirtyOneNum w / pairThirtyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyOneCritical (w : ℝ) : ℝ :=
  900 * w ^ 62 - 961 * w ^ 61 - 122 * w ^ 31 - 961 * w + 900

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-one polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyOneShift (y : ℝ) : ℝ :=
  900 * y ^ 31 +
    54839 * y ^ 30 +
    1588440 * y ^ 29 +
    29102490 * y ^ 28 +
    378578200 * y ^ 27 +
    3720778875 * y ^ 26 +
    28705470768 * y ^ 25 +
    178301728150 * y ^ 24 +
    907451945400 * y ^ 23 +
    3831287496750 * y ^ 22 +
    13536500362000 * y ^ 21 +
    40262474440356 * y ^ 20 +
    101196767121840 * y ^ 19 +
    215349459379115 * y ^ 18 +
    388114169594400 * y ^ 17 +
    591663177017550 * y ^ 16 +
    760835018742568 * y ^ 15 +
    821719257255390 * y ^ 14 +
    740870314233840 * y ^ 13 +
    553176978568500 * y ^ 12 +
    338529592206000 * y ^ 11 +
    167572148141970 * y ^ 10 +
    65969869250400 * y ^ 9 +
    20209876992900 * y ^ 8 +
    4681824786000 * y ^ 7 +
    788974176900 * y ^ 6 +
    91555684704 * y ^ 5 +
    6732035640 * y ^ 4 +
    272001440 * y ^ 3 +
    4396575 * y ^ 2 +
    -244

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyOneLower : ℝ :=
  9243407483399219113833493701837973 / 10000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyOneUpper : ℝ :=
  9243407483399219113833493701837974 / 10000000000000000000000000000000000


lemma pairThirtyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyOneDen w := by
  unfold pairThirtyOneDen
  positivity

lemma pairThirtyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 30 w = pairThirtyOneU w := by
  unfold pairU pairThirtyOneU pairThirtyOneNum pairThirtyOneDen
  norm_num [Real.rpow_natCast]
  have h₃₀ : (1 + w ^ 30 : ℝ) ≠ 0 := by positivity
  have h₃₁ : (1 + w ^ 31 : ℝ) ≠ 0 := by positivity
  field_simp [h₃₀, h₃₁]
  ring

lemma hasDerivAt_pairThirtyOneNum (w : ℝ) :
    HasDerivAt pairThirtyOneNum (930 * w ^ 29 - 930 * w ^ 30) w := by
  unfold pairThirtyOneNum
  convert (((hasDerivAt_pow 30 w).const_mul 31).sub
    ((hasDerivAt_pow 31 w).const_mul 30) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyOneDen (w : ℝ) :
    HasDerivAt pairThirtyOneDen (w ^ 29 * (30 + 31 * w + 61 * w ^ 31)) w := by
  unfold pairThirtyOneDen
  convert ((hasDerivAt_pow 30 w).add_const 1).mul
    ((hasDerivAt_pow 31 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyOneU (w ^ 29 * pairThirtyOneCritical w / (pairThirtyOneDen w) ^ 2) w := by
  have hD := (pairThirtyOneDen_pos hw).ne'
  unfold pairThirtyOneU
  convert (hasDerivAt_pairThirtyOneNum w).div (hasDerivAt_pairThirtyOneDen w) hD using 1
  unfold pairThirtyOneCritical pairThirtyOneNum pairThirtyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyOneU : ContinuousOn pairThirtyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyOneU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyOneCritical w = w ^ 31 * pairThirtyOneShift (pairThirtyOneY w) := by
  unfold pairThirtyOneCritical pairThirtyOneShift pairThirtyOneY
  field_simp [hw]
  ring

lemma pairThirtyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyOneY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyOneY
  field_simp [hw]
  ring

lemma pairThirtyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyOneY w := by
  rw [pairThirtyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyOneShift : StrictMonoOn pairThirtyOneShift (Ici 0) := by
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
  have h₂₃ : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₄ : a ^ 24 < b ^ 24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₅ : a ^ 25 < b ^ 25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₆ : a ^ 26 < b ^ 26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₇ : a ^ 27 < b ^ 27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₈ : a ^ 28 < b ^ 28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₂₉ : a ^ 29 < b ^ 29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃₀ : a ^ 30 < b ^ 30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h₃₁ : a ^ 31 < b ^ 31 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairThirtyOneShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈, h₂₉, h₃₀, h₃₁]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyOneY : StrictAntiOn pairThirtyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyOneY a - pairThirtyOneY b := by
    rw [show pairThirtyOneY a - pairThirtyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyOneCritical r = 0) : pairThirtyOneShift (pairThirtyOneY r) = 0 := by
  have hmul : r ^ 31 * pairThirtyOneShift (pairThirtyOneY r) = 0 := by
    rw [← pairThirtyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 31 hr.ne')

lemma pairThirtyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyOneCritical r₀ = 0) : 0 < pairThirtyOneCritical w := by
  have hy : pairThirtyOneY r₀ < pairThirtyOneY w :=
    strictAntiOn_pairThirtyOneY hw hr₀ h
  have hs : pairThirtyOneShift (pairThirtyOneY r₀) < pairThirtyOneShift (pairThirtyOneY w) :=
    strictMonoOn_pairThirtyOneShift (pairThirtyOneY_nonneg hr₀.1) (pairThirtyOneY_nonneg hw.1) hy
  rw [pairThirtyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 31) hs

lemma pairThirtyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyOneCritical r₀ = 0) : pairThirtyOneCritical w < 0 := by
  have hy : pairThirtyOneY w < pairThirtyOneY r₀ :=
    strictAntiOn_pairThirtyOneY hr₀ hw h
  have hs : pairThirtyOneShift (pairThirtyOneY w) < pairThirtyOneShift (pairThirtyOneY r₀) :=
    strictMonoOn_pairThirtyOneShift (pairThirtyOneY_nonneg hw.1) (pairThirtyOneY_nonneg hr₀.1) hy
  rw [pairThirtyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 31) hs

lemma deriv_pairThirtyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyOneCritical r₀ = 0) : 0 < deriv pairThirtyOneU w := by
  rw [(hasDerivAt_pairThirtyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 29)
      (pairThirtyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyOneDen_pos hw.1.le))

lemma deriv_pairThirtyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyOneCritical r₀ = 0) : deriv pairThirtyOneU w < 0 := by
  rw [(hasDerivAt_pairThirtyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 29)
      (pairThirtyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyOneCritical_root :
    ∃ r ∈ Ioo pairThirtyOneLower pairThirtyOneUpper, pairThirtyOneCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyOneCritical (Icc pairThirtyOneLower pairThirtyOneUpper) := by
    unfold pairThirtyOneCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyOneCritical pairThirtyOneLower)
      (-pairThirtyOneCritical pairThirtyOneUpper) := by
    constructor <;> norm_num [pairThirtyOneCritical, pairThirtyOneLower, pairThirtyOneUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyOneLower, pairThirtyOneUpper] : pairThirtyOneLower ≤ pairThirtyOneUpper)
    hcont.neg hzero
  have hroot : pairThirtyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyOneCritical pairThirtyOneLower ≠ 0 := by
    norm_num [pairThirtyOneCritical, pairThirtyOneLower]
  have hupne : pairThirtyOneCritical pairThirtyOneUpper ≠ 0 := by
    norm_num [pairThirtyOneCritical, pairThirtyOneUpper]
  have hrlow : r ≠ pairThirtyOneLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyOneUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyOneLower pairThirtyOneUpper,
      pairThirtyOneCritical r₀ = 0 ∧
      IsMaxOn pairThirtyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyOneU w < pairThirtyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyOneLower] : (0 : ℝ) < pairThirtyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyOneCapU : ℝ :=
  pairThirtyOneNum pairThirtyOneUpper / pairThirtyOneDen pairThirtyOneLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyOneWitnessValue : ℝ := 2 * pairThirtyOneU pairThirtyOneLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyOneCap : ℝ := 2 * pairThirtyOneCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyOneWitnessValueFrac : ℝ :=
  460461414175142795474274494727064587787185676624179401132491770433249786209902049873309590298582901311047345800818100512616983556571949578226573082548733622067441656614067599499916506442559202375483936082298596915526424533883258308778803911977891980887509536496512607683392969801208455452505989832648646008600487290851970029189293327224172571805164232344917302346522013653739709954380405336781009369060829789430592362974503065616793494846490113886579119363644203843655158220169557860956212230392948143941280266634171599200898514374318027618288930921131080087808942298397693246175056680159593108072268968275407560483994608147087630715614382615685801921043498799174515090572196147270179860902019096557658022417878359780032868041025624322345422962531563992379465171748242249286454517719209945071411192458147214116060271244591586477323621223757639917058411057271537330348326746501441818359181970174926218504462106552532480504457235314552802811044548339816701958600889843958065093633053240271595014403615691561349147360920320466542670838088142052395453904442375910986724613991106634205352731049125305555134211388904418829428826178675847662493641768840477790885647717422661129029876403079784284532730073030822291301003332414109838494054682355069682159295915859872702445043572449365752581490330958081590583953480511338509042663663968801082113374858009982800463572619919881108916324147270474830566786375055396513271977362240394307237360265726869415593012007043073991478757112034099594959975071940439341308094684037691575073618398253690811585839740877415436509125399707919798526197341665311967580274363760801349503632254809691751405866691004090610528606096140982311483355554597331940143336565247146128793616494873962041153227424915446154863037607770815916201507059078791055050508060100334915326827446920594830216143852954550279689962087161768582161708447339805614475459249920191721631335217577995149975443728138485668388966088543979556879057883873188757835722425754766600714141545196273484182462286155232907214714572559985458985592573846047152733610936320684487629881358503531019717 / 383835735323597485154712047398642279952530855754632387375234654307451506505805741488889444818041126425902206590281313761360207948836989238457393252810403711320933533408458863130771448013314809287558621525561776852295490550074624335758354792278546689076192938522596559121829462886635770086245990264959704517845305906645730907851456830418538067472868909138057942722672601173950538516994105687036618696575558252764406779677948454756601865718120428229149416240853820443018759660761898324598026946391468510572894954495149187379938268138572430074953891160111149451863139128606654055756611623914231902586988485965524502455871967414930393039316511389431738249547944896271536479860193889860524059568016160556505179009446753992748983729471377781227414685445983002784572181318566912015598881976224328675232841886175552022538305629242272651435652190448107221158455271764721819733381500507729599219024845024748593542619840460678207702764441666437687746705651381776734260530270411329066391497247445987948708600840541843556570317503385637026495491645416279898520283537624089013275386008893365794647268950874694444865788611095581170571173821324152337506358231159522209114352282577338870970123596920215715467269926969177708698996667585890161505945317644930317840704084140127297554956427550634247418509669041918409416046519488661490957336336031198917886625141990017199536427380080118891083675852729525169433213624944603486728022637759605692762639734273130584406987992956926008521242887965900405040024928059560658691905315962308424926381601746309188414160259122584563490874600292080201473802658334688032419725636239198650496367745190308248594133308995909389471393903859017688516644445402668059856663434752853871206383505126037958846772575084553845136962392229184083798492940921208944949491939899665084673172553079405169783856147045449720310037912838231417838291552660194385524540750079808278368664782422004850024556271861514331611033911456020443120942116126811242164277574245233399285858454803726515817537713844767092785285427440014541014407426153952847266389063679315512370118641496468980283

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyOneCapFrac : ℝ :=
  14274303839429426659702509336539016593026861442611168716765457744445983266444850585053230677345987737607095897733176634242070491912810164297414174602395905792717709365760828348498471889438258723515240640291210354769178317904906935742252415418934557388349665060996012938038470882338285563263263380028279268910453406523906838867434027698907183076272048991462010599064345172110429575753711426024173831295940450508132556905951072647698812643759600509751724636674376728101841604554112639031866650488620481708381849888329227022714532645623396814004924911091681646753208017711355737043707370245349117331645762951953794968791467892321570234082961141548908682043061201523630701571668309419268699505823220429632102435235256786308744890749270631564738458962847217639931064301876287538886555674602469634019906029580710864010525056835016815019599916388945972892530656377644019651047436223089911870406661443178718051824883803133489662964488738439119048678095751905373286323301260263997955112477826672559805365246625013493680821508191893720618411986700707233176524076893653240588463033724305660365934662522884472209160553056036983712293611538951277537302894834054811517455079240102494999926168495473312820514632263955491030331103304837404993315695153007160146938173391656053775796350745930338330026200259700529308102557895851493780322573583032833545514620598309466814370751217516314376406048565384719747570377626717291911431298229452223524358168237532951883383372218335293735841470473057087443759227230153619580550935205168438827282170345864415159161031967199878531782887390945513754312117591624670994988505276584841834612599899100444293581867421126808926386788980370451655984022192517290144443433522661529992602111341092823275750050172378830800754165840895293402246718831442522706565749863110382375131650854538439736700459441591058670388824702014826047012961867533974048739236747525943370571391744917849649238755572293055720057948744863366263250794400068851492907395198397764622138387901084478009656330870812220123656151749359549228553369789227461734741939025941219116526322113609461611227 / 11898907795031522039796073469357910678528456528393604008632274283530996701679977986155572789359274919202968404298720726602166446413946666392179190837122515050948939535662224757053914888412759087914317267292415082421160207052313354408508998560634947361361981094200493332776713349485708872673625698213750840053204483106017658143395161742974680091658936183279796224402850636392466694026817276298135179593842305835696610170016402097454657837261733275103631903466468433733581549483618848062538835338135523827759743589349624808778086312295745332323570625963445633007757312986806275728454960341341188980196643064931259576132030989862842184218811853072383885735986291784417630875666010585676245846608500977251660549292849373775218495613612711218049855248825473086321737620875574272483565341262954188932218098471442112698687474506510452194505217903891323855912113424706376411734826515739617575789770195767206399821215054281024438785697691659568320147875192835078762076438382751201058136414670825626409966626056797150253679842604954747821360241007904676854128789666346759411536966275694339634065337477115527790839446943963016287706388461048722462697105165945188482544920759897505000073831504526687179485367736044508969668896695162595006684304846992839853061826608343946224203649254069661669973799740299470691897442104148506219677426416967166454485379401690533185629248782483685623593951434615280252429622373282708088568701770547776475641831762467048116616627781664706264158529526942912556240772769846380419449064794831561172717829654135584840838968032800121468217112609054486245687882408375329005011494723415158165387400100899555706418132578873191073613211019629548344015977807482709855556566477338470007397888658907176724249949827621169199245834159104706597753281168557477293434250136889617624868349145461560263299540558408941329611175297985173952987038132466025951260763252474056629428608255082150350761244427706944279942051255136633736749205599931148507092604801602235377861612098915521990343669129187779876343848250640450771446630210772538265258060974058780883473677886390538388773

lemma pairThirtyOneWitnessValue_eq_frac :
    pairThirtyOneWitnessValue = pairThirtyOneWitnessValueFrac := by
  norm_num [pairThirtyOneWitnessValue, pairThirtyOneWitnessValueFrac, pairThirtyOneU,
    pairThirtyOneNum, pairThirtyOneDen, pairThirtyOneLower]

lemma pairThirtyOneCap_eq_frac :
    pairThirtyOneCap = pairThirtyOneCapFrac := by
  norm_num [pairThirtyOneCap, pairThirtyOneCapFrac, pairThirtyOneCapU,
    pairThirtyOneNum, pairThirtyOneDen, pairThirtyOneLower, pairThirtyOneUpper]

lemma pairThirtyOne_root_interval_width :
    pairThirtyOneUpper - pairThirtyOneLower = 1 / 10000000000000000000000000000000000 := by
  norm_num [pairThirtyOneLower, pairThirtyOneUpper]


lemma monotoneOn_pairThirtyOneNum : MonotoneOn pairThirtyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyOneNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 29) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyOneDen a ≤ pairThirtyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyOneDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyOneLower pairThirtyOneUpper,
      pairThirtyOneCritical r₀ = 0 ∧
      IsMaxOn pairThirtyOneU (Icc 0 1) r₀ ∧
      pairThirtyOneWitnessValue < 2 * pairThirtyOneU r₀ - 1 ∧
      2 * pairThirtyOneU r₀ - 1 ≤ pairThirtyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyOneLower] : (0 : ℝ) ≤ pairThirtyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyOneUpper] : pairThirtyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyOneLower
      (by constructor <;> norm_num [pairThirtyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyOneWitnessValue]
    linarith
  · have hN : pairThirtyOneNum r₀ ≤ pairThirtyOneNum pairThirtyOneUpper :=
      monotoneOn_pairThirtyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyOneUpper]) hr₀.2.le
    have hD : pairThirtyOneDen pairThirtyOneLower ≤ pairThirtyOneDen r₀ :=
      pairThirtyOneDen_mono (by norm_num [pairThirtyOneLower]) hr₀.1.le
    have hDr : 0 < pairThirtyOneDen r₀ := pairThirtyOneDen_pos hr₀0
    have hDl : 0 < pairThirtyOneDen pairThirtyOneLower :=
      pairThirtyOneDen_pos (by norm_num [pairThirtyOneLower])
    have hNu : 0 ≤ pairThirtyOneNum pairThirtyOneUpper := by
      norm_num [pairThirtyOneNum, pairThirtyOneUpper]
    have hvalue : pairThirtyOneU r₀ ≤ pairThirtyOneCapU := by
      unfold pairThirtyOneU pairThirtyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyOneCap]
    linarith

lemma pairThirtyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyOneU w ≤ pairThirtyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyOne_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyOneU w ≤ pairThirtyOneU r₀ at h
  dsimp [pairThirtyOneCap] at hup
  dsimp [pairThirtyOneCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyOneCap : (1 : ℝ) ≤ pairThirtyOneCap := by
  rw [pairThirtyOneCap_eq_frac]
  norm_num [pairThirtyOneCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirty_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyOneU w) : pairValue 30 w = 2 * pairThirtyOneU w - 1 := by
  have hlower := pairU_lower (s := 30) (w := w) (by norm_num) hw hw1
  rw [pairThirtyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirty_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyOneU w ≤ 1) : pairValue 30 w = 1 := by
  have hlower := pairU_lower (s := 30) (w := w) (by norm_num) hw hw1
  rw [pairThirtyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-one two-action scalar value is at most the cap. -/
lemma pairValue_thirty_le_pairThirtyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 30 w ≤ pairThirtyOneCap := by
  have huCap : pairThirtyOneU w ≤ pairThirtyOneCapU :=
    pairThirtyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyOneU w
  · rw [pairValue_thirty_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyOneCap]
    linarith
  · rw [pairValue_thirty_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyOneCap

lemma one_le_pairThirtyOneU_lower : 1 ≤ pairThirtyOneU pairThirtyOneLower := by
  norm_num [pairThirtyOneU, pairThirtyOneNum, pairThirtyOneDen, pairThirtyOneLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirty_lower_eq_witness :
    pairValue 30 pairThirtyOneLower = pairThirtyOneWitnessValue := by
  rw [pairValue_thirty_eq_two_mul_sub_one
    (by norm_num [pairThirtyOneLower]) (by norm_num [pairThirtyOneLower])
    one_le_pairThirtyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyOneWitnessValue_le_sharpMenuConstant :
    pairThirtyOneWitnessValue ≤ sharpMenuConstant 2 31 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 31) (w := pairThirtyOneLower)
    (by norm_num) (by norm_num [pairThirtyOneLower]) (by norm_num [pairThirtyOneLower])
  have hsub : (31 : ℝ) - 1 = 30 := by norm_num
  rw [hsub, pairValue_thirty_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_one_le_pairThirtyOneCap :
    sharpMenuConstant 2 31 ≤ pairThirtyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 31)]
  apply csSup_le (fixedPairValueSet_nonempty 31)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (31 : ℝ) - 1 = 30 := by norm_num
  rw [hsub]
  exact pairValue_thirty_le_pairThirtyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-one menus. -/
lemma universalMenuBound_two_thirty_one_pairThirtyOneCap :
    UniversalMenuBound 2 31 pairThirtyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_one_le_pairThirtyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_one_pairThirtyOneCap :
    MenuMeanBound (Fin 2) 2 31 pairThirtyOneCap :=
  universalMenuBound_two_thirty_one_pairThirtyOneCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_one_pairThirtyOneCapFrac :
    UniversalMenuBound 2 31 pairThirtyOneCapFrac := by
  rw [← pairThirtyOneCap_eq_frac]
  exact universalMenuBound_two_thirty_one_pairThirtyOneCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_one_pairThirtyOneCapFrac :
    MenuMeanBound (Fin 2) 2 31 pairThirtyOneCapFrac :=
  universalMenuBound_two_thirty_one_pairThirtyOneCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-one sharp constant. -/
theorem sharpMenuConstant_two_thirty_one_bracket :
    pairThirtyOneWitnessValue ≤ sharpMenuConstant 2 31 ∧
      sharpMenuConstant 2 31 ≤ pairThirtyOneCap :=
  ⟨pairThirtyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_one_le_pairThirtyOneCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_one_bracket_frac :
    pairThirtyOneWitnessValueFrac ≤ sharpMenuConstant 2 31 ∧
      sharpMenuConstant 2 31 ≤ pairThirtyOneCapFrac := by
  rw [← pairThirtyOneWitnessValue_eq_frac, ← pairThirtyOneCap_eq_frac]
  exact sharpMenuConstant_two_thirty_one_bracket

/-- The exact bracket has positive width below `10⁻³²`. -/
lemma pairThirtyOne_bracket_width_certificate_1e32 :
    0 < pairThirtyOneCap - pairThirtyOneWitnessValue ∧
      pairThirtyOneCap - pairThirtyOneWitnessValue < 1 / 100000000000000000000000000000000 := by
  rw [pairThirtyOneCap_eq_frac, pairThirtyOneWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyOneCapFrac, pairThirtyOneWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻³⁰`. -/
lemma pairThirtyOne_bracket_width_certificate_1e30 :
    0 < pairThirtyOneCap - pairThirtyOneWitnessValue ∧
      pairThirtyOneCap - pairThirtyOneWitnessValue < 1 / 1000000000000000000000000000000 := by
  obtain ⟨hpos, hwidth⟩ := pairThirtyOne_bracket_width_certificate_1e32
  refine ⟨hpos, ?_⟩
  have h : (1 / 100000000000000000000000000000000 : ℝ) ≤ 1 / 1000000000000000000000000000000 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.TwoActionThirtyOneM4
