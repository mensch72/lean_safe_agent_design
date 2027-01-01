import Trial.Rules.RoughCapFourTwoActionThirtyThreeTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-four bracket

At exponent thirty-four the fixed-pair scalar value is `pairValue 33 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 34*w^33 - 33*w^34) / ((1 + w^33) * (1 + w^34))`.
The derivative numerator is `w^32 * Q w`, where
`Q w = 1089*w^68 - 1156*w^67 - 134*w^34 - 1156*w + 1089`.
With `y = w + 1/w - 2`, the identity `Q w = w^34 * pairThirtyFourShift y`
reduces the sign classification to a strictly increasing degree-thirty-four
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-34`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtyFourM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-four two-action first coefficient. -/
noncomputable def pairThirtyFourNum (w : ℝ) : ℝ := 1 + 34 * w ^ 33 - 33 * w ^ 34

/-- Denominator of the fixed exponent-thirty-four two-action first coefficient. -/
noncomputable def pairThirtyFourDen (w : ℝ) : ℝ := (1 + w ^ 33) * (1 + w ^ 34)

/-- The first coefficient at `pairU 33 w`, as a rational function. -/
noncomputable def pairThirtyFourU (w : ℝ) : ℝ := pairThirtyFourNum w / pairThirtyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyFourCritical (w : ℝ) : ℝ :=
  1089 * w ^ 68 - 1156 * w ^ 67 - 134 * w ^ 34 - 1156 * w + 1089

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-four polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyFourShift (y : ℝ) : ℝ :=
  1089 * y ^34 +
    72896 * y ^33 +
    2330394 * y ^32 +
    47359620 * y ^31 +
    687077831 * y ^30 +
    7575434328 * y ^29 +
    65983452282 * y ^28 +
    465957218584 * y ^27 +
    2716691573475 * y ^26 +
    13249960556976 * y ^25 +
    54578602148070 * y ^24 +
    191194606282680 * y ^23 +
    572398728313230 * y ^22 +
    1469242157059600 * y ^21 +
    3239263133064420 * y ^20 +
    6137551199490480 * y ^19 +
    9987727993615295 * y ^18 +
    13934435733652896 * y ^17 +
    16618236493578390 * y ^16 +
    16870911434416424 * y ^15 +
    14499240754046334 * y ^14 +
    10474367902588656 * y ^13 +
    6304017719150580 * y ^12 +
    3125959199578800 * y ^11 +
    1259470770527970 * y ^10 +
    405163083852384 * y ^9 +
    101765868387876 * y ^8 +
    19383974931024 * y ^7 +
    2692218740420 * y ^6 +
    257983937376 * y ^5 +
    15688212408 * y ^4 +
    524814752 * y ^3 +
    7028769 * y ^2 +
    (-268)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyFourLower : ℝ :=
  930877188031595553182547658143477177 / 1000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyFourUpper : ℝ :=
  930877188031595553182547658143477178 / 1000000000000000000000000000000000000

lemma pairThirtyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyFourDen w := by
  unfold pairThirtyFourDen
  positivity

lemma pairThirtyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 33 w = pairThirtyFourU w := by
  unfold pairU pairThirtyFourU pairThirtyFourNum pairThirtyFourDen
  norm_num [Real.rpow_natCast]
  have h₄₃ : (1 + w ^ 33 : ℝ) ≠ 0 := by positivity
  have h₄₄ : (1 + w ^ 34 : ℝ) ≠ 0 := by positivity
  field_simp [h₄₃, h₄₄]
  ring

lemma hasDerivAt_pairThirtyFourNum (w : ℝ) :
    HasDerivAt pairThirtyFourNum (1122 * w ^ 32 - 1122 * w ^ 33) w := by
  unfold pairThirtyFourNum
  convert (((hasDerivAt_pow 33 w).const_mul 34).sub
    ((hasDerivAt_pow 34 w).const_mul 33) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyFourDen (w : ℝ) :
    HasDerivAt pairThirtyFourDen (w ^ 32 * (33 + 34 * w + 67 * w ^ 34)) w := by
  unfold pairThirtyFourDen
  convert ((hasDerivAt_pow 33 w).add_const 1).mul
    ((hasDerivAt_pow 34 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyFourU (w ^ 32 * pairThirtyFourCritical w / (pairThirtyFourDen w) ^ 2) w := by
  have hD := (pairThirtyFourDen_pos hw).ne'
  unfold pairThirtyFourU
  convert (hasDerivAt_pairThirtyFourNum w).div (hasDerivAt_pairThirtyFourDen w) hD using 1
  unfold pairThirtyFourCritical pairThirtyFourNum pairThirtyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyFourU : ContinuousOn pairThirtyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyFourU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyFourCritical w = w ^ 34 * pairThirtyFourShift (pairThirtyFourY w) := by
  unfold pairThirtyFourCritical pairThirtyFourShift pairThirtyFourY
  field_simp [hw]
  ring

lemma pairThirtyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyFourY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyFourY
  field_simp [hw]
  ring

lemma pairThirtyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyFourY w := by
  rw [pairThirtyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyFourShift : StrictMonoOn pairThirtyFourShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^2 < b ^2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^3 < b ^3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^4 < b ^4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^5 < b ^5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^6 < b ^6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^7 < b ^7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^8 < b ^8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^9 < b ^9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^10 < b ^10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^11 < b ^11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^12 < b ^12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^13 < b ^13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^14 < b ^14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^15 < b ^15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^16 < b ^16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^17 < b ^17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^18 < b ^18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^19 < b ^19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^20 < b ^20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^21 < b ^21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^22 < b ^22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^23 < b ^23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^24 < b ^24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^25 < b ^25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^26 < b ^26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^27 < b ^27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^28 < b ^28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^29 < b ^29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^30 < b ^30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^31 < b ^31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^32 < b ^32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^33 < b ^33 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h34 : a ^34 < b ^34 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairThirtyFourShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyFourY : StrictAntiOn pairThirtyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyFourY a - pairThirtyFourY b := by
    rw [show pairThirtyFourY a - pairThirtyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyFourCritical r = 0) : pairThirtyFourShift (pairThirtyFourY r) = 0 := by
  have hmul : r ^ 34 * pairThirtyFourShift (pairThirtyFourY r) = 0 := by
    rw [← pairThirtyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 34 hr.ne')

lemma pairThirtyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyFourCritical r₀ = 0) : 0 < pairThirtyFourCritical w := by
  have hy : pairThirtyFourY r₀ < pairThirtyFourY w :=
    strictAntiOn_pairThirtyFourY hw hr₀ h
  have hs : pairThirtyFourShift (pairThirtyFourY r₀) < pairThirtyFourShift (pairThirtyFourY w) :=
    strictMonoOn_pairThirtyFourShift (pairThirtyFourY_nonneg hr₀.1) (pairThirtyFourY_nonneg hw.1) hy
  rw [pairThirtyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 34) hs

lemma pairThirtyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyFourCritical r₀ = 0) : pairThirtyFourCritical w < 0 := by
  have hy : pairThirtyFourY w < pairThirtyFourY r₀ :=
    strictAntiOn_pairThirtyFourY hr₀ hw h
  have hs : pairThirtyFourShift (pairThirtyFourY w) < pairThirtyFourShift (pairThirtyFourY r₀) :=
    strictMonoOn_pairThirtyFourShift (pairThirtyFourY_nonneg hw.1) (pairThirtyFourY_nonneg hr₀.1) hy
  rw [pairThirtyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 34) hs

lemma deriv_pairThirtyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyFourCritical r₀ = 0) : 0 < deriv pairThirtyFourU w := by
  rw [(hasDerivAt_pairThirtyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 32)
      (pairThirtyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyFourDen_pos hw.1.le))

lemma deriv_pairThirtyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyFourCritical r₀ = 0) : deriv pairThirtyFourU w < 0 := by
  rw [(hasDerivAt_pairThirtyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 32)
      (pairThirtyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyFourCritical_root :
    ∃ r ∈ Ioo pairThirtyFourLower pairThirtyFourUpper, pairThirtyFourCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyFourCritical (Icc pairThirtyFourLower pairThirtyFourUpper) := by
    unfold pairThirtyFourCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyFourCritical pairThirtyFourLower)
      (-pairThirtyFourCritical pairThirtyFourUpper) := by
    constructor <;> norm_num [pairThirtyFourCritical, pairThirtyFourLower, pairThirtyFourUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyFourLower, pairThirtyFourUpper] : pairThirtyFourLower ≤ pairThirtyFourUpper)
    hcont.neg hzero
  have hroot : pairThirtyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyFourCritical pairThirtyFourLower ≠ 0 := by
    norm_num [pairThirtyFourCritical, pairThirtyFourLower]
  have hupne : pairThirtyFourCritical pairThirtyFourUpper ≠ 0 := by
    norm_num [pairThirtyFourCritical, pairThirtyFourUpper]
  have hrlow : r ≠ pairThirtyFourLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyFourUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyFourLower pairThirtyFourUpper,
      pairThirtyFourCritical r₀ = 0 ∧
      IsMaxOn pairThirtyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyFourU w < pairThirtyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyFourLower] : (0 : ℝ) < pairThirtyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyFourCapU : ℝ :=
  pairThirtyFourNum pairThirtyFourUpper / pairThirtyFourDen pairThirtyFourLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyFourWitnessValue : ℝ := 2 * pairThirtyFourU pairThirtyFourLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyFourCap : ℝ := 2 * pairThirtyFourCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyFourWitnessValueFrac : ℝ :=
  1427419900719439980082784487863897405317583167733765429471894787766355298466609834215337702913661626743426375673002814714924943363409992566470486019313223627636092246826187727683211674824760533094743254357131401849084795590263895762368627420748788938056307919794507774387626860207308140026976384837394919002635265071067977432610275057436303332744536244501213972615602765905357933882511008357944059993139441090737654084184621704412405223533299292900514614663718041210202474975490747805834348672958615178749902246070884194087620588765483258046471547562285294815532913643653779403705619400302410299369109777547470011858966201536619451662741982811438583154628235782242396924260919181425319744323135123523548347594171696562167528016692047584589032113215778434356263766977682669089882263559899542159695686661122480487330075529113151799247053260644775967599512824361658423587400836541303622018802957358145279213619407203227487935031885528887526292332141842728977376445567830668648335035933430885876220315823660978023283178336528846243505107583544772995605163869568566457289005383951908998412047024497690627899370340405519193924014023431572401726445652441699190798955338721090188927419135822052671727703875996741082772302555749311775571883100618990444254962317477258960415646436187116085617508722199024477924832135578781154518696710844024538528359800655712280455288174018613580153300225051394748274491497444764351872712026878351047678246080472158059646029977693482782544535267913618524639858198507530636034975665040632275190549134140584251973790709681306478412351549410023148634772263309971597096887269804362111096063084649004523263710304704312678563818264824793176277246156691037870080777589155457280270195546867055078997546873646199116214031949253596154374753493432417784493168618753140554264781963114499682906927807567734823066163606656952235872675947245404029821009866677333944192974673539132282911771344370815764739513188677567628245686803312369570844954324047370048168856747406542051486096257179262246775369073723310802574369859946695724297249121631474160943531382424650172712729553995084866599609655141690876581763667050237937840561111292936922511652275095826735592703923642870785581932400939788462495289197161705286336544137733172817444561475746942534066096787016853531327275006993042683342460013046039229350504082923673778408033323110261657471186417874012881288223492303676018817168070461847754629692260770625047 / 1189874030310485336030899508842175303806967900974741252471701941974769885258925327308268664756155917883534197054026971389051205535989301584994534784140160465425603366043505854241757477025613691742307073988073392662235277458377825795637272281916285039750673144127876590769014536124826517796091703845740857686354947053127941170708146461386540212892247624963436409200796807444748196144466995095301605424478519127083771175530928538442627949604982553367838444199805389273819606374411085159120984629884083678874653770288281050032041676140012618753725618387662736249438693132311604462125635581218914223882663501961218102165160529155666191950191092512674400079096389600249246248397438956724600742455363860503639264857814327409037141702920796688014992020048324253811058909425205699512502612316661295971411170726522598379694954079492303540555957529214079020014268823413279854727426496547396567255150570518638559307626296193340797524998760980873218981445815198941978858845569522109170990020897809186728475828822818264517732271526521720586912524657070923053564951947519422102605896037942047151426229970138743706536784225022482635859491664786446205569584407152663093280196803889160517195130212901660123047463571591949476590077785006426430428116899381009555745037682522741039584353563812883914382491277800975522075167864421218845481303289155975461471640199344287719544711825981386419846699774948605251725508502555235648127287973121648952321753919527841940353970022306517217455464732086381475360141801492469363965024334959367724809450865859415748026209290318693521587648450589976851365227736690028402903112730195637888903936915350995476736289695295687321436181735175206823722753843308962129919222410844542719729804453132944921002453126353800883785968050746403845625246506567582215506831381246859445735218036885500317093072192432265176933836393343047764127324052754595970178990133322666055807025326460867717088228655629184235260486811322432371754313196687630429155045675952629951831143252593457948513903742820737753224630926276689197425630140053304275702750878368525839056468617575349827287270446004915133400390344858309123418236332949762062159438888707063077488347724904173264407296076357129214418067599060211537504710802838294713663455862266827182555438524253057465933903212983146468672724993006957316657539986953960770649495917076326221591966676889738342528813582125987118711776507696323981182831929538152245370307739229374953

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyFourCapFrac : ℝ :=
  1427419900719439980082784487863897420992334329597163914601318494348021136373116988433231530657327788622354148372158809885956992533793533697350794512313138401315871413470272650983448205821378202294958554424230295054848169945116648069006478443767226755842394967066228327148346244224645008045166869765372274860791361933326410391776726180289182059795398359473950310751498804458051002315029611163388902888434422004700050524521058703530381913132150462822897346508507346535385238261744735018686657087295646485136715853258311738915579475146424006007093066479200230559803978663919507849066230355353404627339659748222017553835334178760354114325620110767622098539993776055459319824960503387504854822878480378189090482340601911818698076624160990505255790930212570539614690194884345045841512736111633592055308586368339584556382719207735821041777645835762649363037010051537680952680197114911530039638697902740830529101331219978280485957550709404452745844524710717274694394873799454685948697445527399359238305654551738873055023699561429057048616524263266957931962524283132273240032913656718074855814604056374924555214395473203555878263009599549163079401099711689946030257626898016676946719153063093429757153440195691205529351219222443177665571883100618990444254962317477258960415646436187116085617508722199024477924832135578781154518696710844024538528359800655712280455288174018613580153300225051394748274491497444764351872712026878351047678246080472158059646029977693482782544535267913618524639858198507530636034975665040632275190549134140584251973790709681306478412351549410023148634772263309971597096887269804362111096063084649004523263710304704312678563818264824793176277246156691037870080777589155457280270195546867055078997546873646199116214031949253596154374753493432417784493168618753140554264781963114499682906927807567734823066163606656952235872675947245404029821009866677333944192974673539132282911771344370815764739513188677567628245686803312369570844954324047370048168856747406542051486096257179262246775369073723310802574369859946695724297249121631474160943531382424650172712729553995084866599609655141690876581763667050237937840561111292936922511652275095826735592703923642870785581932400939788462495289197161705286336544137733172817444561475746942534066096787016853531327275006993042683342460013046039229350504082923673778408033323110261657471186417874012881288223492303676018817168070461847754629692260770625047 / 1189874030310485336030899508842175303806967900974741252471701941974769885258925327308268664756155917883534197054026971389051205535989301584994534784140160465425603366043505854241757477025613691742307073988073392662235277458377825795637272281916285039750673144127876590769014536124826517796091703845740857686354947053127941170708146461386540212892247624963436409200796807444748196144466995095301605424478519127083771175530928538442627949604982553367838444199805389273819606374411085159120984629884083678874653770288281050032041676140012618753725618387662736249438693132311604462125635581218914223882663501961218102165160529155666191950191092512674400079096389600249246248397438956724600742455363860503639264857814327409037141702920796688014992020048324253811058909425205699512502612316661295971411170726522598379694954079492303540555957529214079020014268823413279854727426496547396567255150570518638559307626296193340797524998760980873218981445815198941978858845569522109170990020897809186728475828822818264517732271526521720586912524657070923053564951947519422102605896037942047151426229970138743706536784225022482635859491664786446205569584407152663093280196803889160517195130212901660123047463571591949476590077785006426430428116899381009555745037682522741039584353563812883914382491277800975522075167864421218845481303289155975461471640199344287719544711825981386419846699774948605251725508502555235648127287973121648952321753919527841940353970022306517217455464732086381475360141801492469363965024334959367724809450865859415748026209290318693521587648450589976851365227736690028402903112730195637888903936915350995476736289695295687321436181735175206823722753843308962129919222410844542719729804453132944921002453126353800883785968050746403845625246506567582215506831381246859445735218036885500317093072192432265176933836393343047764127324052754595970178990133322666055807025326460867717088228655629184235260486811322432371754313196687630429155045675952629951831143252593457948513903742820737753224630926276689197425630140053304275702750878368525839056468617575349827287270446004915133400390344858309123418236332949762062159438888707063077488347724904173264407296076357129214418067599060211537504710802838294713663455862266827182555438524253057465933903212983146468672724993006957316657539986953960770649495917076326221591966676889738342528813582125987118711776507696323981182831929538152245370307739229374953

lemma pairThirtyFourWitnessValue_eq_frac :
    pairThirtyFourWitnessValue = pairThirtyFourWitnessValueFrac := by
  norm_num [pairThirtyFourWitnessValue, pairThirtyFourWitnessValueFrac, pairThirtyFourU,
    pairThirtyFourNum, pairThirtyFourDen, pairThirtyFourLower]

lemma pairThirtyFourCap_eq_frac :
    pairThirtyFourCap = pairThirtyFourCapFrac := by
  norm_num [pairThirtyFourCap, pairThirtyFourCapFrac, pairThirtyFourCapU,
    pairThirtyFourNum, pairThirtyFourDen, pairThirtyFourLower, pairThirtyFourUpper]

lemma pairThirtyFour_root_interval_width :
    pairThirtyFourUpper - pairThirtyFourLower = 1 / 1000000000000000000000000000000000000 := by
  norm_num [pairThirtyFourLower, pairThirtyFourUpper]

lemma monotoneOn_pairThirtyFourNum : MonotoneOn pairThirtyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyFourNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 32) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyFourDen a ≤ pairThirtyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyFourDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyFourLower pairThirtyFourUpper,
      pairThirtyFourCritical r₀ = 0 ∧
      IsMaxOn pairThirtyFourU (Icc 0 1) r₀ ∧
      pairThirtyFourWitnessValue < 2 * pairThirtyFourU r₀ - 1 ∧
      2 * pairThirtyFourU r₀ - 1 ≤ pairThirtyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyFourLower] : (0 : ℝ) ≤ pairThirtyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyFourUpper] : pairThirtyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyFourLower
      (by constructor <;> norm_num [pairThirtyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyFourWitnessValue]
    linarith
  · have hN : pairThirtyFourNum r₀ ≤ pairThirtyFourNum pairThirtyFourUpper :=
      monotoneOn_pairThirtyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyFourUpper]) hr₀.2.le
    have hD : pairThirtyFourDen pairThirtyFourLower ≤ pairThirtyFourDen r₀ :=
      pairThirtyFourDen_mono (by norm_num [pairThirtyFourLower]) hr₀.1.le
    have hDr : 0 < pairThirtyFourDen r₀ := pairThirtyFourDen_pos hr₀0
    have hDl : 0 < pairThirtyFourDen pairThirtyFourLower :=
      pairThirtyFourDen_pos (by norm_num [pairThirtyFourLower])
    have hNu : 0 ≤ pairThirtyFourNum pairThirtyFourUpper := by
      norm_num [pairThirtyFourNum, pairThirtyFourUpper]
    have hvalue : pairThirtyFourU r₀ ≤ pairThirtyFourCapU := by
      unfold pairThirtyFourU pairThirtyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyFourCap]
    linarith

lemma pairThirtyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyFourU w ≤ pairThirtyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyFour_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyFourU w ≤ pairThirtyFourU r₀ at h
  dsimp [pairThirtyFourCap] at hup
  dsimp [pairThirtyFourCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyFourCap : (1 : ℝ) ≤ pairThirtyFourCap := by
  rw [pairThirtyFourCap_eq_frac]
  norm_num [pairThirtyFourCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyThree_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyFourU w) : pairValue 33 w = 2 * pairThirtyFourU w - 1 := by
  have hlower := pairU_lower (s := 33) (w := w) (by norm_num) hw hw1
  rw [pairThirtyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyThree_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyFourU w ≤ 1) : pairValue 33 w = 1 := by
  have hlower := pairU_lower (s := 33) (w := w) (by norm_num) hw hw1
  rw [pairThirtyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-four two-action scalar value is at most the cap. -/
lemma pairValue_thirtyThree_le_pairThirtyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 33 w ≤ pairThirtyFourCap := by
  have huCap : pairThirtyFourU w ≤ pairThirtyFourCapU :=
    pairThirtyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyFourU w
  · rw [pairValue_thirtyThree_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyFourCap]
    linarith
  · rw [pairValue_thirtyThree_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyFourCap

lemma one_le_pairThirtyFourU_lower : 1 ≤ pairThirtyFourU pairThirtyFourLower := by
  norm_num [pairThirtyFourU, pairThirtyFourNum, pairThirtyFourDen, pairThirtyFourLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyThree_lower_eq_witness :
    pairValue 33 pairThirtyFourLower = pairThirtyFourWitnessValue := by
  rw [pairValue_thirtyThree_eq_two_mul_sub_one
    (by norm_num [pairThirtyFourLower]) (by norm_num [pairThirtyFourLower])
    one_le_pairThirtyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyFourWitnessValue_le_sharpMenuConstant :
    pairThirtyFourWitnessValue ≤ sharpMenuConstant 2 34 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 34) (w := pairThirtyFourLower)
    (by norm_num) (by norm_num [pairThirtyFourLower]) (by norm_num [pairThirtyFourLower])
  have hsub : (34 : ℝ) - 1 = 33 := by norm_num
  rw [hsub, pairValue_thirtyThree_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_four_le_pairThirtyFourCap :
    sharpMenuConstant 2 34 ≤ pairThirtyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 34)]
  apply csSup_le (fixedPairValueSet_nonempty 34)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (34 : ℝ) - 1 = 33 := by norm_num
  rw [hsub]
  exact pairValue_thirtyThree_le_pairThirtyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-four menus. -/
lemma universalMenuBound_two_thirty_four_pairThirtyFourCap :
    UniversalMenuBound 2 34 pairThirtyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_four_le_pairThirtyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_four_pairThirtyFourCap :
    MenuMeanBound (Fin 2) 2 34 pairThirtyFourCap :=
  universalMenuBound_two_thirty_four_pairThirtyFourCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_four_pairThirtyFourCapFrac :
    UniversalMenuBound 2 34 pairThirtyFourCapFrac := by
  rw [← pairThirtyFourCap_eq_frac]
  exact universalMenuBound_two_thirty_four_pairThirtyFourCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_four_pairThirtyFourCapFrac :
    MenuMeanBound (Fin 2) 2 34 pairThirtyFourCapFrac :=
  universalMenuBound_two_thirty_four_pairThirtyFourCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-four sharp constant. -/
theorem sharpMenuConstant_two_thirty_four_bracket :
    pairThirtyFourWitnessValue ≤ sharpMenuConstant 2 34 ∧
      sharpMenuConstant 2 34 ≤ pairThirtyFourCap :=
  ⟨pairThirtyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_four_le_pairThirtyFourCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_four_bracket_frac :
    pairThirtyFourWitnessValueFrac ≤ sharpMenuConstant 2 34 ∧
      sharpMenuConstant 2 34 ≤ pairThirtyFourCapFrac := by
  rw [← pairThirtyFourWitnessValue_eq_frac, ← pairThirtyFourCap_eq_frac]
  exact sharpMenuConstant_two_thirty_four_bracket

/-- The exact bracket has positive width below `10⁻³⁴`. -/
lemma pairThirtyFour_bracket_width_certificate_1e34 :
    0 < pairThirtyFourCap - pairThirtyFourWitnessValue ∧
      pairThirtyFourCap - pairThirtyFourWitnessValue < 1 / 10000000000000000000000000000000000 := by
  rw [pairThirtyFourCap_eq_frac, pairThirtyFourWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyFourCapFrac, pairThirtyFourWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionThirtyFourM7
