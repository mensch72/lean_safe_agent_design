import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty bracket

At exponent thirty the fixed-pair scalar value is `pairValue 29 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 30*w^29 - 29*w^30) / ((1 + w^29) * (1 + w^30))`.
The derivative numerator is `w^28 * Q w`, where
`Q w = 841*w^60 - 900*w^59 - 118*w^30 - 900*w + 841`.
With `y = w + 1/w - 2`, the identity `Q w = w^30 * pairThirtyShift y`
reduces the sign classification to a strictly increasing degree-thirty
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-32`.
-/


namespace SafeAgents.Rough.Cap4.TwoActionThirtyM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty two-action first coefficient. -/
noncomputable def pairThirtyNum (w : ℝ) : ℝ := 1 + 30 * w ^ 29 - 29 * w ^ 30

/-- Denominator of the fixed exponent-thirty two-action first coefficient. -/
noncomputable def pairThirtyDen (w : ℝ) : ℝ := (1 + w ^ 29) * (1 + w ^ 30)

/-- The first coefficient at `pairU 29 w`, as a rational function. -/
noncomputable def pairThirtyU (w : ℝ) : ℝ := pairThirtyNum w / pairThirtyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyCritical (w : ℝ) : ℝ :=
  841 * w ^ 60 - 900 * w ^ 59 - 118 * w ^ 30 - 900 * w + 841

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyShift (y : ℝ) : ℝ :=
  841 * y ^ 30 +
    49560 * y ^ 29 +
    1385910 * y ^ 28 +
    24467300 * y ^ 27 +
    306055125 * y ^ 26 +
    2885895792 * y ^ 25 +
    21307681850 * y ^ 24 +
    126319023600 * y ^ 23 +
    611752223250 * y ^ 22 +
    2449598320400 * y ^ 21 +
    8178158963964 * y ^ 20 +
    22891019109660 * y ^ 19 +
    53894911225285 * y ^ 18 +
    106877966781600 * y ^ 17 +
    178448033822850 * y ^ 16 +
    250331948861792 * y ^ 15 +
    293942518856610 * y ^ 14 +
    287292235624560 * y ^ 13 +
    231948902971500 * y ^ 12 +
    153152864163000 * y ^ 11 +
    81642257588430 * y ^ 10 +
    34557569349600 * y ^ 9 +
    11367062891100 * y ^ 8 +
    2824115004000 * y ^ 7 +
    509909653500 * y ^ 6 +
    63348775776 * y ^ 5 +
    4983732360 * y ^ 4 +
    215346460 * y ^ 3 +
    3721425 * y ^ 2 +
    -236

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyLower : ℝ :=
  9218784152634312156472064367379231 / 10000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyUpper : ℝ :=
  9218784152634312156472064367379232 / 10000000000000000000000000000000000


lemma pairThirtyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyDen w := by
  unfold pairThirtyDen
  positivity

lemma pairThirtyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 29 w = pairThirtyU w := by
  unfold pairU pairThirtyU pairThirtyNum pairThirtyDen
  norm_num [Real.rpow_natCast]
  have h₂₉ : (1 + w ^ 29 : ℝ) ≠ 0 := by positivity
  have h₃₀ : (1 + w ^ 30 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₉, h₃₀]
  ring

lemma hasDerivAt_pairThirtyNum (w : ℝ) :
    HasDerivAt pairThirtyNum (870 * w ^ 28 - 870 * w ^ 29) w := by
  unfold pairThirtyNum
  convert (((hasDerivAt_pow 29 w).const_mul 30).sub
    ((hasDerivAt_pow 30 w).const_mul 29) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyDen (w : ℝ) :
    HasDerivAt pairThirtyDen (w ^ 28 * (29 + 30 * w + 59 * w ^ 30)) w := by
  unfold pairThirtyDen
  convert ((hasDerivAt_pow 29 w).add_const 1).mul
    ((hasDerivAt_pow 30 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyU (w ^ 28 * pairThirtyCritical w / (pairThirtyDen w) ^ 2) w := by
  have hD := (pairThirtyDen_pos hw).ne'
  unfold pairThirtyU
  convert (hasDerivAt_pairThirtyNum w).div (hasDerivAt_pairThirtyDen w) hD using 1
  unfold pairThirtyCritical pairThirtyNum pairThirtyDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyU : ContinuousOn pairThirtyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyCritical w = w ^ 30 * pairThirtyShift (pairThirtyY w) := by
  unfold pairThirtyCritical pairThirtyShift pairThirtyY
  field_simp [hw]
  ring

lemma pairThirtyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyY
  field_simp [hw]
  ring

lemma pairThirtyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyY w := by
  rw [pairThirtyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyShift : StrictMonoOn pairThirtyShift (Ici 0) := by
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
  unfold pairThirtyShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈, h₂₉, h₃₀]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyY : StrictAntiOn pairThirtyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyY a - pairThirtyY b := by
    rw [show pairThirtyY a - pairThirtyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyCritical r = 0) : pairThirtyShift (pairThirtyY r) = 0 := by
  have hmul : r ^ 30 * pairThirtyShift (pairThirtyY r) = 0 := by
    rw [← pairThirtyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 30 hr.ne')

lemma pairThirtyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyCritical r₀ = 0) : 0 < pairThirtyCritical w := by
  have hy : pairThirtyY r₀ < pairThirtyY w :=
    strictAntiOn_pairThirtyY hw hr₀ h
  have hs : pairThirtyShift (pairThirtyY r₀) < pairThirtyShift (pairThirtyY w) :=
    strictMonoOn_pairThirtyShift (pairThirtyY_nonneg hr₀.1) (pairThirtyY_nonneg hw.1) hy
  rw [pairThirtyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 30) hs

lemma pairThirtyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyCritical r₀ = 0) : pairThirtyCritical w < 0 := by
  have hy : pairThirtyY w < pairThirtyY r₀ :=
    strictAntiOn_pairThirtyY hr₀ hw h
  have hs : pairThirtyShift (pairThirtyY w) < pairThirtyShift (pairThirtyY r₀) :=
    strictMonoOn_pairThirtyShift (pairThirtyY_nonneg hw.1) (pairThirtyY_nonneg hr₀.1) hy
  rw [pairThirtyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 30) hs

lemma deriv_pairThirtyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyCritical r₀ = 0) : 0 < deriv pairThirtyU w := by
  rw [(hasDerivAt_pairThirtyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 28)
      (pairThirtyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyDen_pos hw.1.le))

lemma deriv_pairThirtyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyCritical r₀ = 0) : deriv pairThirtyU w < 0 := by
  rw [(hasDerivAt_pairThirtyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 28)
      (pairThirtyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyCritical_root :
    ∃ r ∈ Ioo pairThirtyLower pairThirtyUpper, pairThirtyCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyCritical (Icc pairThirtyLower pairThirtyUpper) := by
    unfold pairThirtyCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyCritical pairThirtyLower)
      (-pairThirtyCritical pairThirtyUpper) := by
    constructor <;> norm_num [pairThirtyCritical, pairThirtyLower, pairThirtyUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyLower, pairThirtyUpper] : pairThirtyLower ≤ pairThirtyUpper)
    hcont.neg hzero
  have hroot : pairThirtyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyCritical pairThirtyLower ≠ 0 := by
    norm_num [pairThirtyCritical, pairThirtyLower]
  have hupne : pairThirtyCritical pairThirtyUpper ≠ 0 := by
    norm_num [pairThirtyCritical, pairThirtyUpper]
  have hrlow : r ≠ pairThirtyLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyLower pairThirtyUpper,
      pairThirtyCritical r₀ = 0 ∧
      IsMaxOn pairThirtyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyU w < pairThirtyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyLower] : (0 : ℝ) < pairThirtyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyCapU : ℝ :=
  pairThirtyNum pairThirtyUpper / pairThirtyDen pairThirtyLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyWitnessValue : ℝ := 2 * pairThirtyU pairThirtyLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyCap : ℝ := 2 * pairThirtyCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyWitnessValueFrac : ℝ :=
  142743460871953815474151216096670918358459304325076358217268223444374330518085361098016835550389222650811311291294835206561132341836838631080354450396427670052140914010420525415115731765610842131330906209580966737404531559051605499220012007127116526349205769804731054991862826903274692367116074283952216398890228830621837495636460859455131130827621930258933186863089728219459679516613723127348333357056242378873515810149139511287121826358921407979974225967771967471446521382668022281077407622898187082648606026932024388835426923208958051307050104214539041597018408417329641823527979947637862195501974132619178631854174353724411905446496734465791927098572251276920082328048229928364938594699510201286170675352264032170131437714973812750048715243810532634155542100010914127461202202845677924311052067185036926180808123931805740318568778627946773464414611628902668545689777515637337594250439152708493282866228058341766052615926830875862114839974083897073424784456543494078517612250721215208207511866086203942893266251965712710955015479503137052787534157741162531573678015300842860945417226786219665050033550360542868174671158470719722336851993158097726255920816609952062733009711358313518170438895882159794647064090840684851584019935493312158709532442850505131946504302446264220620654280353162577280818947118668641745692995632334443651152004059356530770379735399949347935363041968930198859290812500473520531130499418282755525972546037253186011090597037670308751366443167868026986161048483773607875539546589782843196723683262714330957693341115722500096880720431854244440194615242099144718232775412332774161948553656962464112442927781528796159985870998743622150359389790844713332595168338678005835640327160361595919067237213395027831055902101854586611357404579988830935844577687073574129163049182564912523735176797425802918128673919097954946463848907440180860566652144583284072673125939126366408950869637556362817579761965012016927025765419995927058411808503436234745597291392616318216987872170760787312077210529 / 118989752947159126318497165955499222441103566598763065000774424790084666226301158182442318884078440855872114110581564779554882568997880863216596077105691783542810814444283844968132562182255185357412296856329673851583820011093396355233208673610470170433483391394063040533010694062457009008922890008126675834198788167988045167227548348859751318349574644766861859209147605244119186772203543353328753485730501264288235896997821198853051180686629141594547322374356779474304027218859668819425166629737424806338058117127685652542593305045591271652922963798866537450662798469362211752949923370990694364760114486858549913769878929238229151427122390373168590583835841839729551810539761206486224001410660695332539515746657112754330762924719785487567253857941352911541913933705072646183990532315197202961206151662438144245530819825018227681787544603282418430050504035974677531166425001844462835496657531491996306791173907379315615922457354558568273105627373672968295170555050860557691061063865245460951188593764645608057447941115561489044984520496862947212465842258837468426321984699157139054582773213780334949966449639457131825328841529280277663148006841902273744079183390047937266990288641686481829561104117840205352935909159315148415980064506687841290467557149494868053495697553735779379345719646837422719181052881331358254307004367665556348847995940643469229620264600050652064636958031069801140709187499526479468869500581717244474027453962746813988909402962329691248633556832131973013838951516226392124460453410217156803276316737285669042306658884277499903119279568145755559805384757900855281767224587667225838051446343037535887557072218471203840014129001256377849640610209155286667404831661321994164359672839638404080932762786604972168944097898145413388642595420011169064155422312926425870836950817435087476264823202574197081871326080902045053536151092559819139433347855416715927326874060873633591049130362443637182420238034987983072974234580004072941588191496563765254402708607383681783012127829239212687922789471

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyCapFrac : ℝ :=
  142743460871953815474151216096671057732662391487459717779179203466656053788977523187188976788449192203539369640504604673685577729819392228787867830862830976554884088084812701809149165838298434812759686944956454084051892908055014382685300078801574934065612365464633469148367849881939924147643885947431892355252234768424218721491472292391968629071726748857700772065149546791232785465837552629183328434418244730887108450201944385484107263640202157764945659705703696107823033220881278679987501435581671548235502432955650817975050505704413909745489808820551867144972650833160843905939022023086172631765295784994311712583617587381594154806766836866767969094931053734174835587644128263017421621038157225851896663164454966127102680835912003708806127103554598654164026329743073693041073258999113724728038372535900485679759200657033412742629180652786913984979136228895845416388370248020846073284952982628994277864178096030887569450316394465328615875288854356362661964508907924164570975577888817477972651051849547765353588288208419310955015479503137052787534157741162531573678015300842860945417226786219665050033550360542868174671158470719722336851993158097726255920816609952062733009711358313518170438895882159794647064090840684851584019935493312158709532442850505131946504302446264220620654280353162577280818947118668641745692995632334443651152004059356530770379735399949347935363041968930198859290812500473520531130499418282755525972546037253186011090597037670308751366443167868026986161048483773607875539546589782843196723683262714330957693341115722500096880720431854244440194615242099144718232775412332774161948553656962464112442927781528796159985870998743622150359389790844713332595168338678005835640327160361595919067237213395027831055902101854586611357404579988830935844577687073574129163049182564912523735176797425802918128673919097954946463848907440180860566652144583284072673125939126366408950869637556362817579761965012016927025765419995927058411808503436234745597291392616318216987872170760787312077210529 / 118989752947159126318497165955499222441103566598763065000774424790084666226301158182442318884078440855872114110581564779554882568997880863216596077105691783542810814444283844968132562182255185357412296856329673851583820011093396355233208673610470170433483391394063040533010694062457009008922890008126675834198788167988045167227548348859751318349574644766861859209147605244119186772203543353328753485730501264288235896997821198853051180686629141594547322374356779474304027218859668819425166629737424806338058117127685652542593305045591271652922963798866537450662798469362211752949923370990694364760114486858549913769878929238229151427122390373168590583835841839729551810539761206486224001410660695332539515746657112754330762924719785487567253857941352911541913933705072646183990532315197202961206151662438144245530819825018227681787544603282418430050504035974677531166425001844462835496657531491996306791173907379315615922457354558568273105627373672968295170555050860557691061063865245460951188593764645608057447941115561489044984520496862947212465842258837468426321984699157139054582773213780334949966449639457131825328841529280277663148006841902273744079183390047937266990288641686481829561104117840205352935909159315148415980064506687841290467557149494868053495697553735779379345719646837422719181052881331358254307004367665556348847995940643469229620264600050652064636958031069801140709187499526479468869500581717244474027453962746813988909402962329691248633556832131973013838951516226392124460453410217156803276316737285669042306658884277499903119279568145755559805384757900855281767224587667225838051446343037535887557072218471203840014129001256377849640610209155286667404831661321994164359672839638404080932762786604972168944097898145413388642595420011169064155422312926425870836950817435087476264823202574197081871326080902045053536151092559819139433347855416715927326874060873633591049130362443637182420238034987983072974234580004072941588191496563765254402708607383681783012127829239212687922789471

lemma pairThirtyWitnessValue_eq_frac :
    pairThirtyWitnessValue = pairThirtyWitnessValueFrac := by
  norm_num [pairThirtyWitnessValue, pairThirtyWitnessValueFrac, pairThirtyU,
    pairThirtyNum, pairThirtyDen, pairThirtyLower]

lemma pairThirtyCap_eq_frac :
    pairThirtyCap = pairThirtyCapFrac := by
  norm_num [pairThirtyCap, pairThirtyCapFrac, pairThirtyCapU,
    pairThirtyNum, pairThirtyDen, pairThirtyLower, pairThirtyUpper]

lemma pairThirty_root_interval_width :
    pairThirtyUpper - pairThirtyLower = 1 / 10000000000000000000000000000000000 := by
  norm_num [pairThirtyLower, pairThirtyUpper]


lemma monotoneOn_pairThirtyNum : MonotoneOn pairThirtyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 28) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyDen a ≤ pairThirtyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyLower pairThirtyUpper,
      pairThirtyCritical r₀ = 0 ∧
      IsMaxOn pairThirtyU (Icc 0 1) r₀ ∧
      pairThirtyWitnessValue < 2 * pairThirtyU r₀ - 1 ∧
      2 * pairThirtyU r₀ - 1 ≤ pairThirtyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyLower] : (0 : ℝ) ≤ pairThirtyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyUpper] : pairThirtyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyLower
      (by constructor <;> norm_num [pairThirtyLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyWitnessValue]
    linarith
  · have hN : pairThirtyNum r₀ ≤ pairThirtyNum pairThirtyUpper :=
      monotoneOn_pairThirtyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyUpper]) hr₀.2.le
    have hD : pairThirtyDen pairThirtyLower ≤ pairThirtyDen r₀ :=
      pairThirtyDen_mono (by norm_num [pairThirtyLower]) hr₀.1.le
    have hDr : 0 < pairThirtyDen r₀ := pairThirtyDen_pos hr₀0
    have hDl : 0 < pairThirtyDen pairThirtyLower :=
      pairThirtyDen_pos (by norm_num [pairThirtyLower])
    have hNu : 0 ≤ pairThirtyNum pairThirtyUpper := by
      norm_num [pairThirtyNum, pairThirtyUpper]
    have hvalue : pairThirtyU r₀ ≤ pairThirtyCapU := by
      unfold pairThirtyU pairThirtyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyCap]
    linarith

lemma pairThirtyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyU w ≤ pairThirtyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirty_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyU w ≤ pairThirtyU r₀ at h
  dsimp [pairThirtyCap] at hup
  dsimp [pairThirtyCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyCap : (1 : ℝ) ≤ pairThirtyCap := by
  rw [pairThirtyCap_eq_frac]
  norm_num [pairThirtyCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyU w) : pairValue 29 w = 2 * pairThirtyU w - 1 := by
  have hlower := pairU_lower (s := 29) (w := w) (by norm_num) hw hw1
  rw [pairThirtyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyU w ≤ 1) : pairValue 29 w = 1 := by
  have hlower := pairU_lower (s := 29) (w := w) (by norm_num) hw hw1
  rw [pairThirtyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty two-action scalar value is at most the cap. -/
lemma pairValue_twentyNine_le_pairThirtyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 29 w ≤ pairThirtyCap := by
  have huCap : pairThirtyU w ≤ pairThirtyCapU :=
    pairThirtyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyU w
  · rw [pairValue_twentyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyCap]
    linarith
  · rw [pairValue_twentyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyCap

lemma one_le_pairThirtyU_lower : 1 ≤ pairThirtyU pairThirtyLower := by
  norm_num [pairThirtyU, pairThirtyNum, pairThirtyDen, pairThirtyLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentyNine_lower_eq_witness :
    pairValue 29 pairThirtyLower = pairThirtyWitnessValue := by
  rw [pairValue_twentyNine_eq_two_mul_sub_one
    (by norm_num [pairThirtyLower]) (by norm_num [pairThirtyLower])
    one_le_pairThirtyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyWitnessValue_le_sharpMenuConstant :
    pairThirtyWitnessValue ≤ sharpMenuConstant 2 30 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 30) (w := pairThirtyLower)
    (by norm_num) (by norm_num [pairThirtyLower]) (by norm_num [pairThirtyLower])
  have hsub : (30 : ℝ) - 1 = 29 := by norm_num
  rw [hsub, pairValue_twentyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_le_pairThirtyCap :
    sharpMenuConstant 2 30 ≤ pairThirtyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 30)]
  apply csSup_le (fixedPairValueSet_nonempty 30)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (30 : ℝ) - 1 = 29 := by norm_num
  rw [hsub]
  exact pairValue_twentyNine_le_pairThirtyCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty menus. -/
lemma universalMenuBound_two_thirty_pairThirtyCap :
    UniversalMenuBound 2 30 pairThirtyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_le_pairThirtyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_pairThirtyCap :
    MenuMeanBound (Fin 2) 2 30 pairThirtyCap :=
  universalMenuBound_two_thirty_pairThirtyCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_pairThirtyCapFrac :
    UniversalMenuBound 2 30 pairThirtyCapFrac := by
  rw [← pairThirtyCap_eq_frac]
  exact universalMenuBound_two_thirty_pairThirtyCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_pairThirtyCapFrac :
    MenuMeanBound (Fin 2) 2 30 pairThirtyCapFrac :=
  universalMenuBound_two_thirty_pairThirtyCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty sharp constant. -/
theorem sharpMenuConstant_two_thirty_bracket :
    pairThirtyWitnessValue ≤ sharpMenuConstant 2 30 ∧
      sharpMenuConstant 2 30 ≤ pairThirtyCap :=
  ⟨pairThirtyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_le_pairThirtyCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_bracket_frac :
    pairThirtyWitnessValueFrac ≤ sharpMenuConstant 2 30 ∧
      sharpMenuConstant 2 30 ≤ pairThirtyCapFrac := by
  rw [← pairThirtyWitnessValue_eq_frac, ← pairThirtyCap_eq_frac]
  exact sharpMenuConstant_two_thirty_bracket

/-- The exact bracket has positive width below `10⁻³²`. -/
lemma pairThirty_bracket_width_certificate_1e32 :
    0 < pairThirtyCap - pairThirtyWitnessValue ∧
      pairThirtyCap - pairThirtyWitnessValue < 1 / 100000000000000000000000000000000 := by
  rw [pairThirtyCap_eq_frac, pairThirtyWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyCapFrac, pairThirtyWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻³⁰`. -/
lemma pairThirty_bracket_width_certificate_1e30 :
    0 < pairThirtyCap - pairThirtyWitnessValue ∧
      pairThirtyCap - pairThirtyWitnessValue < 1 / 1000000000000000000000000000000 := by
  obtain ⟨hpos, hwidth⟩ := pairThirty_bracket_width_certificate_1e32
  refine ⟨hpos, ?_⟩
  have h : (1 / 100000000000000000000000000000000 : ℝ) ≤ 1 / 1000000000000000000000000000000 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.TwoActionThirtyM10
