import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A tight fixed-exponent two-action exponent-twenty-eight bracket

At exponent twenty-eight the fixed-pair scalar value is `pairValue 27 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 28*w^27 - 27*w^28) / ((1 + w^27) * (1 + w^28))`.
The derivative numerator is `w^26 * Q w`, where
`Q w = 729*w^56 - 784*w^55 - 110*w^28 - 784*w + 729`.
With `y = w + 1/w - 2`, the identity `Q w = w^28 * pairTwentyEightShift y`
reduces the sign classification to a strictly increasing degree-twenty-eight
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-28`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionTwentyEightM8

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-twenty-eight two-action first coefficient. -/
noncomputable def pairTwentyEightNum (w : ℝ) : ℝ := 1 + 28 * w ^ 27 - 27 * w ^ 28

/-- Denominator of the fixed exponent-twenty-eight two-action first coefficient. -/
noncomputable def pairTwentyEightDen (w : ℝ) : ℝ := (1 + w ^ 27) * (1 + w ^ 28)

/-- The first coefficient at `pairU 27 w`, as a rational function. -/
noncomputable def pairTwentyEightU (w : ℝ) : ℝ := pairTwentyEightNum w / pairTwentyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairTwentyEightCritical (w : ℝ) : ℝ :=
  729 * w ^ 56 - 784 * w ^ 55 - 110 * w ^ 28 - 784 * w + 729

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairTwentyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-twenty-eight polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairTwentyEightShift (y : ℝ) : ℝ :=
  729 * y ^ 28 +
  40040 * y ^ 27 +
  1039500 * y ^ 26 +
  16964640 * y ^ 25 +
  195252750 * y ^ 24 +
  1685353824 * y ^ 23 +
  11326890960 * y ^ 22 +
  60743984400 * y ^ 21 +
  264284798085 * y ^ 20 +
  943442299800 * y ^ 19 +
  2783970104916 * y ^ 18 +
  6821200451520 * y ^ 17 +
  13905136094850 * y ^ 16 +
  23579307702720 * y ^ 15 +
  33185909671200 * y ^ 14 +
  38597765709888 * y ^ 13 +
  36855505452150 * y ^ 12 +
  28629663678000 * y ^ 11 +
  17874195431400 * y ^ 10 +
  8826763176000 * y ^ 9 +
  3376236914820 * y ^ 8 +
  972745329600 * y ^ 7 +
  203213556000 * y ^ 6 +
  29156727600 * y ^ 5 +
  2645267625 * y ^ 4 +
  131675544 * y ^ 3 +
    2619540 * y ^ 2 - 220

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairTwentyEightLower : ℝ :=
  916439732922261967379574699154 / 1000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairTwentyEightUpper : ℝ :=
  916439732922261967379574699155 / 1000000000000000000000000000000


lemma pairTwentyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairTwentyEightDen w := by
  unfold pairTwentyEightDen
  positivity

lemma pairTwentyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 27 w = pairTwentyEightU w := by
  unfold pairU pairTwentyEightU pairTwentyEightNum pairTwentyEightDen
  norm_num [Real.rpow_natCast]
  have h₂₇ : (1 + w ^ 27 : ℝ) ≠ 0 := by positivity
  have h₂₈ : (1 + w ^ 28 : ℝ) ≠ 0 := by positivity
  field_simp [h₂₇, h₂₈]
  ring

lemma hasDerivAt_pairTwentyEightNum (w : ℝ) :
    HasDerivAt pairTwentyEightNum (756 * w ^ 26 - 756 * w ^ 27) w := by
  unfold pairTwentyEightNum
  convert (((hasDerivAt_pow 27 w).const_mul 28).sub
    ((hasDerivAt_pow 28 w).const_mul 27) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairTwentyEightDen (w : ℝ) :
    HasDerivAt pairTwentyEightDen (w ^ 26 * (27 + 28 * w + 55 * w ^ 28)) w := by
  unfold pairTwentyEightDen
  convert ((hasDerivAt_pow 27 w).add_const 1).mul
    ((hasDerivAt_pow 28 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairTwentyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairTwentyEightU (w ^ 26 * pairTwentyEightCritical w / (pairTwentyEightDen w) ^ 2) w := by
  have hD := (pairTwentyEightDen_pos hw).ne'
  unfold pairTwentyEightU
  convert (hasDerivAt_pairTwentyEightNum w).div (hasDerivAt_pairTwentyEightDen w) hD using 1
  unfold pairTwentyEightCritical pairTwentyEightNum pairTwentyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairTwentyEightU : ContinuousOn pairTwentyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairTwentyEightU hw.1).continuousAt.continuousWithinAt

lemma pairTwentyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairTwentyEightCritical w = w ^ 28 * pairTwentyEightShift (pairTwentyEightY w) := by
  unfold pairTwentyEightCritical pairTwentyEightShift pairTwentyEightY
  field_simp [hw]
  ring

lemma pairTwentyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairTwentyEightY w = (1 - w) ^ 2 / w := by
  unfold pairTwentyEightY
  field_simp [hw]
  ring

lemma pairTwentyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairTwentyEightY w := by
  rw [pairTwentyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairTwentyEightShift : StrictMonoOn pairTwentyEightShift (Ici 0) := by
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
  unfold pairTwentyEightShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairTwentyEightY : StrictAntiOn pairTwentyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairTwentyEightY a - pairTwentyEightY b := by
    rw [show pairTwentyEightY a - pairTwentyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairTwentyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairTwentyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairTwentyEightCritical r = 0) : pairTwentyEightShift (pairTwentyEightY r) = 0 := by
  have hmul : r ^ 28 * pairTwentyEightShift (pairTwentyEightY r) = 0 := by
    rw [← pairTwentyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 28 hr.ne')

lemma pairTwentyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyEightCritical r₀ = 0) : 0 < pairTwentyEightCritical w := by
  have hy : pairTwentyEightY r₀ < pairTwentyEightY w :=
    strictAntiOn_pairTwentyEightY hw hr₀ h
  have hs : pairTwentyEightShift (pairTwentyEightY r₀) < pairTwentyEightShift (pairTwentyEightY w) :=
    strictMonoOn_pairTwentyEightShift (pairTwentyEightY_nonneg hr₀.1) (pairTwentyEightY_nonneg hw.1) hy
  rw [pairTwentyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 28) hs

lemma pairTwentyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyEightCritical r₀ = 0) : pairTwentyEightCritical w < 0 := by
  have hy : pairTwentyEightY w < pairTwentyEightY r₀ :=
    strictAntiOn_pairTwentyEightY hr₀ hw h
  have hs : pairTwentyEightShift (pairTwentyEightY w) < pairTwentyEightShift (pairTwentyEightY r₀) :=
    strictMonoOn_pairTwentyEightShift (pairTwentyEightY_nonneg hw.1) (pairTwentyEightY_nonneg hr₀.1) hy
  rw [pairTwentyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairTwentyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 28) hs

lemma deriv_pairTwentyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairTwentyEightCritical r₀ = 0) : 0 < deriv pairTwentyEightU w := by
  rw [(hasDerivAt_pairTwentyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 26)
      (pairTwentyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyEightDen_pos hw.1.le))

lemma deriv_pairTwentyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairTwentyEightCritical r₀ = 0) : deriv pairTwentyEightU w < 0 := by
  rw [(hasDerivAt_pairTwentyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 26)
      (pairTwentyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairTwentyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairTwentyEightCritical_root :
    ∃ r ∈ Ioo pairTwentyEightLower pairTwentyEightUpper, pairTwentyEightCritical r = 0 := by
  have hcont : ContinuousOn pairTwentyEightCritical (Icc pairTwentyEightLower pairTwentyEightUpper) := by
    unfold pairTwentyEightCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairTwentyEightCritical pairTwentyEightLower)
      (-pairTwentyEightCritical pairTwentyEightUpper) := by
    constructor <;> norm_num [pairTwentyEightCritical, pairTwentyEightLower, pairTwentyEightUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairTwentyEightLower, pairTwentyEightUpper] : pairTwentyEightLower ≤ pairTwentyEightUpper)
    hcont.neg hzero
  have hroot : pairTwentyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairTwentyEightCritical pairTwentyEightLower ≠ 0 := by
    norm_num [pairTwentyEightCritical, pairTwentyEightLower]
  have hupne : pairTwentyEightCritical pairTwentyEightUpper ≠ 0 := by
    norm_num [pairTwentyEightCritical, pairTwentyEightUpper]
  have hrlow : r ≠ pairTwentyEightLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairTwentyEightUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairTwentyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairTwentyEightLower pairTwentyEightUpper,
      pairTwentyEightCritical r₀ = 0 ∧
      IsMaxOn pairTwentyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairTwentyEightU w < pairTwentyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairTwentyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairTwentyEightLower] : (0 : ℝ) < pairTwentyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairTwentyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairTwentyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairTwentyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairTwentyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairTwentyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairTwentyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairTwentyEightCapU : ℝ :=
  pairTwentyEightNum pairTwentyEightUpper / pairTwentyEightDen pairTwentyEightLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairTwentyEightWitnessValue : ℝ := 2 * pairTwentyEightU pairTwentyEightLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairTwentyEightCap : ℝ := 2 * pairTwentyEightCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairTwentyEightWitnessValueFrac : ℝ :=
  39619543284344236266676511881434746865703761457283411443324637611657617659988176467543437973744873652331286855196421109078449592636809890420711552151506810188745805916421898353574486530288022116695542868150336038500168926766391350990674619106346153336203445555781300499355795121198636754334233734435261587555946708425431461314042221483908389903972540277201971671883684265172170993722286203425098605580182971438132596557168709005701161931939992816855764122550193570002741321225470889589175081413022567164546331211194009701122530676853992799386265108366027520588131246007015199551290727780975353288166196530419336108140852884529357841169911578861836829270174265935568153919719073616048216891032672532562621744594024452004665103475542324094308308100465433337565582371143190652528193125755256492848647090376425800367622313859704474917906213242640652229476555374660438169146650281937529669401856384704717882523612192864005800104226830054075588365038040669613212647858758100830675208758325216945811454449101783916992381764344321620667570879960893176060541972482901518061036644634947801056995992718660915647515122078090348126711546726125975997969708821283748801737503739850079717360967084393367039123485438827366256179301066551594271680815996957500231775313806519502083906819603809279682156537199046614630245623974701643298397086568294280150011605484712859063566266648868451742181852612277786211176883295750712867429077082954196986691883706858498683358952630817469923936572913969404973170385937474998376018757755860738940689630744635537005311483259074300090976586657981361277139196776995905255317470654443333639120961918612550199003180846407 / 33026728730585600768300935112552117333935964158449027127578977477518662517246960236885036831336449052814636085288278983588749545719326860513938883619291659418731544593973908608023979295509690938421699750124084816981823737637840397263618788984816502473941976971395213768871526884482337011745014468079394561433224556130086361371467501039588084898485341334131593932330676462000622568088101271598390734811158628392633021100914045970311152347962893244753673941547305224061685818633486495677170646787329661030551171426744457363548547231903616328636971717973618289780570947926880246784025893744517446199535691458576235143652440537091535426098248279016023823606569947957149048184807028627114107015084939137515393712527186722265250471296384021820382908210431451841633446744017328231100670649824888191981340271499010774658118193060709012370643329184422336051773444625339561830853349718062470330598143615295282117476387807135994199895773169945924411634961959330386787352141241899169324791241674783054188545550898216083007618235655678379332429120039106823939458027517098481938963355365052198943004007281339084352484877921909651873288453273874024002030291178716251198262496260149920282639032915606632960876514561172633743820698933448405728319184003042499768224686193480497916093180396190720317843462800953385369754376025298356701602913431705719849988394515287140936433733351131548257818147387722213788823116704249287132570922917045803013308116293141501316641047369182530076063427086030595026829614062525001623981242244139261059310369255364462994688516740925699909023413342018638722860803223004094744682529345556666360879038081387449800996819153593

/-- The cap as an explicit rational fraction. -/
noncomputable def pairTwentyEightCapFrac : ℝ :=
  39619543284344236266676511881797493599953015849054481139204930922944309043311252925385040041504938745653007541276908229659323124264270790244471328865074356884138681428965428740305740374995564900402187581100145471649594176382748766474703012980255272850814237275724191450963575652337237927042472843670789302925106415560560712459172703864903972532713384672365097797072638446064304159025998214699366664023750398770472300291649412638250994950542190937294960979447037428014934208975336437840591727334911685548774578700713385168648460454491100352750953669810112679760612238825488058632070118084063857530010986519398162326411009092819206416841334667248973355263917998094342105675236148802734385496041482741944701588353982350205606406161500399864728474080840593068048102186510100317030382330809390006764820853958504690400841906309953077667302855695335646548039304333017116655017011610062529669401856384704717882523612192864005800104226830054075588365038040669613212647858758100830675208758325216945811454449101783916992381764344321620667570879960893176060541972482901518061036644634947801056995992718660915647515122078090348126711546726125975997969708821283748801737503739850079717360967084393367039123485438827366256179301066551594271680815996957500231775313806519502083906819603809279682156537199046614630245623974701643298397086568294280150011605484712859063566266648868451742181852612277786211176883295750712867429077082954196986691883706858498683358952630817469923936572913969404973170385937474998376018757755860738940689630744635537005311483259074300090976586657981361277139196776995905255317470654443333639120961918612550199003180846407 / 33026728730585600768300935112552117333935964158449027127578977477518662517246960236885036831336449052814636085288278983588749545719326860513938883619291659418731544593973908608023979295509690938421699750124084816981823737637840397263618788984816502473941976971395213768871526884482337011745014468079394561433224556130086361371467501039588084898485341334131593932330676462000622568088101271598390734811158628392633021100914045970311152347962893244753673941547305224061685818633486495677170646787329661030551171426744457363548547231903616328636971717973618289780570947926880246784025893744517446199535691458576235143652440537091535426098248279016023823606569947957149048184807028627114107015084939137515393712527186722265250471296384021820382908210431451841633446744017328231100670649824888191981340271499010774658118193060709012370643329184422336051773444625339561830853349718062470330598143615295282117476387807135994199895773169945924411634961959330386787352141241899169324791241674783054188545550898216083007618235655678379332429120039106823939458027517098481938963355365052198943004007281339084352484877921909651873288453273874024002030291178716251198262496260149920282639032915606632960876514561172633743820698933448405728319184003042499768224686193480497916093180396190720317843462800953385369754376025298356701602913431705719849988394515287140936433733351131548257818147387722213788823116704249287132570922917045803013308116293141501316641047369182530076063427086030595026829614062525001623981242244139261059310369255364462994688516740925699909023413342018638722860803223004094744682529345556666360879038081387449800996819153593


lemma pairTwentyEightWitnessValue_eq_frac :
    pairTwentyEightWitnessValue = pairTwentyEightWitnessValueFrac := by
  norm_num [pairTwentyEightWitnessValue, pairTwentyEightWitnessValueFrac, pairTwentyEightU,
    pairTwentyEightNum, pairTwentyEightDen, pairTwentyEightLower]

lemma pairTwentyEightCap_eq_frac :
    pairTwentyEightCap = pairTwentyEightCapFrac := by
  norm_num [pairTwentyEightCap, pairTwentyEightCapFrac, pairTwentyEightCapU,
    pairTwentyEightNum, pairTwentyEightDen, pairTwentyEightLower, pairTwentyEightUpper]

lemma pairTwentyEight_root_interval_width :
    pairTwentyEightUpper - pairTwentyEightLower < 1 / 100000000000000000000000000000 := by
  norm_num [pairTwentyEightLower, pairTwentyEightUpper]


lemma monotoneOn_pairTwentyEightNum : MonotoneOn pairTwentyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairTwentyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairTwentyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairTwentyEightNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 26) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairTwentyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairTwentyEightDen a ≤ pairTwentyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairTwentyEightDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairTwentyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairTwentyEightLower pairTwentyEightUpper,
      pairTwentyEightCritical r₀ = 0 ∧
      IsMaxOn pairTwentyEightU (Icc 0 1) r₀ ∧
      pairTwentyEightWitnessValue < 2 * pairTwentyEightU r₀ - 1 ∧
      2 * pairTwentyEightU r₀ - 1 ≤ pairTwentyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairTwentyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairTwentyEightLower] : (0 : ℝ) ≤ pairTwentyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairTwentyEightUpper] : pairTwentyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairTwentyEightLower
      (by constructor <;> norm_num [pairTwentyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairTwentyEightWitnessValue]
    linarith
  · have hN : pairTwentyEightNum r₀ ≤ pairTwentyEightNum pairTwentyEightUpper :=
      monotoneOn_pairTwentyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairTwentyEightUpper]) hr₀.2.le
    have hD : pairTwentyEightDen pairTwentyEightLower ≤ pairTwentyEightDen r₀ :=
      pairTwentyEightDen_mono (by norm_num [pairTwentyEightLower]) hr₀.1.le
    have hDr : 0 < pairTwentyEightDen r₀ := pairTwentyEightDen_pos hr₀0
    have hDl : 0 < pairTwentyEightDen pairTwentyEightLower :=
      pairTwentyEightDen_pos (by norm_num [pairTwentyEightLower])
    have hNu : 0 ≤ pairTwentyEightNum pairTwentyEightUpper := by
      norm_num [pairTwentyEightNum, pairTwentyEightUpper]
    have hvalue : pairTwentyEightU r₀ ≤ pairTwentyEightCapU := by
      unfold pairTwentyEightU pairTwentyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairTwentyEightCap]
    linarith

lemma pairTwentyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairTwentyEightU w ≤ pairTwentyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairTwentyEight_maximizer_value_bounds
  have h := hmax hw
  change pairTwentyEightU w ≤ pairTwentyEightU r₀ at h
  dsimp [pairTwentyEightCap] at hup
  dsimp [pairTwentyEightCapU] at hup ⊢
  linarith

lemma one_le_pairTwentyEightCap : (1 : ℝ) ≤ pairTwentyEightCap := by
  rw [pairTwentyEightCap_eq_frac]
  norm_num [pairTwentyEightCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_twentySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairTwentyEightU w) : pairValue 27 w = 2 * pairTwentyEightU w - 1 := by
  have hlower := pairU_lower (s := 27) (w := w) (by norm_num) hw hw1
  rw [pairTwentyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairTwentyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_twentySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairTwentyEightU w ≤ 1) : pairValue 27 w = 1 := by
  have hlower := pairU_lower (s := 27) (w := w) (by norm_num) hw hw1
  rw [pairTwentyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairTwentyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairTwentyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-twenty-eight two-action scalar value is at most the cap. -/
lemma pairValue_twentySeven_le_pairTwentyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 27 w ≤ pairTwentyEightCap := by
  have huCap : pairTwentyEightU w ≤ pairTwentyEightCapU :=
    pairTwentyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairTwentyEightU w
  · rw [pairValue_twentySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairTwentyEightCap]
    linarith
  · rw [pairValue_twentySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairTwentyEightCap

lemma one_le_pairTwentyEightU_lower : 1 ≤ pairTwentyEightU pairTwentyEightLower := by
  norm_num [pairTwentyEightU, pairTwentyEightNum, pairTwentyEightDen, pairTwentyEightLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_twentySeven_lower_eq_witness :
    pairValue 27 pairTwentyEightLower = pairTwentyEightWitnessValue := by
  rw [pairValue_twentySeven_eq_two_mul_sub_one
    (by norm_num [pairTwentyEightLower]) (by norm_num [pairTwentyEightLower])
    one_le_pairTwentyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairTwentyEightWitnessValue_le_sharpMenuConstant :
    pairTwentyEightWitnessValue ≤ sharpMenuConstant 2 28 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 28) (w := pairTwentyEightLower)
    (by norm_num) (by norm_num [pairTwentyEightLower]) (by norm_num [pairTwentyEightLower])
  have hsub : (28 : ℝ) - 1 = 27 := by norm_num
  rw [hsub, pairValue_twentySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_twenty_eight_le_pairTwentyEightCap :
    sharpMenuConstant 2 28 ≤ pairTwentyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 28)]
  apply csSup_le (fixedPairValueSet_nonempty 28)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (28 : ℝ) - 1 = 27 := by norm_num
  rw [hsub]
  exact pairValue_twentySeven_le_pairTwentyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-twenty-eight menus. -/
lemma universalMenuBound_two_twenty_eight_pairTwentyEightCap :
    UniversalMenuBound 2 28 pairTwentyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_twenty_eight_le_pairTwentyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_eight_pairTwentyEightCap :
    MenuMeanBound (Fin 2) 2 28 pairTwentyEightCap :=
  universalMenuBound_two_twenty_eight_pairTwentyEightCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_twenty_eight_pairTwentyEightCapFrac :
    UniversalMenuBound 2 28 pairTwentyEightCapFrac := by
  rw [← pairTwentyEightCap_eq_frac]
  exact universalMenuBound_two_twenty_eight_pairTwentyEightCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_twenty_eight_pairTwentyEightCapFrac :
    MenuMeanBound (Fin 2) 2 28 pairTwentyEightCapFrac :=
  universalMenuBound_two_twenty_eight_pairTwentyEightCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-twenty-eight sharp constant. -/
theorem sharpMenuConstant_two_twenty_eight_bracket :
    pairTwentyEightWitnessValue ≤ sharpMenuConstant 2 28 ∧
      sharpMenuConstant 2 28 ≤ pairTwentyEightCap :=
  ⟨pairTwentyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_twenty_eight_le_pairTwentyEightCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_twenty_eight_bracket_frac :
    pairTwentyEightWitnessValueFrac ≤ sharpMenuConstant 2 28 ∧
      sharpMenuConstant 2 28 ≤ pairTwentyEightCapFrac := by
  rw [← pairTwentyEightWitnessValue_eq_frac, ← pairTwentyEightCap_eq_frac]
  exact sharpMenuConstant_two_twenty_eight_bracket

/-- The exact bracket has positive width below `10⁻²⁸`. -/
lemma pairTwentyEight_bracket_width_certificate_1e28 :
    0 < pairTwentyEightCap - pairTwentyEightWitnessValue ∧
      pairTwentyEightCap - pairTwentyEightWitnessValue < 1 / 10000000000000000000000000000 := by
  rw [pairTwentyEightCap_eq_frac, pairTwentyEightWitnessValue_eq_frac]
  constructor <;> norm_num [pairTwentyEightCapFrac, pairTwentyEightWitnessValueFrac]

end SafeAgents.Rough.Cap4.TwoActionTwentyEightM8
