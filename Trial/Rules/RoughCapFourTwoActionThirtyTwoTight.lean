import Trial.Rules.RoughCapFourTwoActionEighteenTight
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-two bracket

At exponent thirty-two the fixed-pair scalar value is `pairValue 31 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 32*w^31 - 31*w^32) / ((1 + w^31) * (1 + w^32))`.
The derivative numerator is `w^30 * Q w`, where
`Q w = 961*w^64 - 1024*w^63 - 126*w^32 - 1024*w + 961`.
With `y = w + 1/w - 2`, the identity `Q w = w^32 * pairThirtyTwoShift y`
reduces the sign classification to a strictly increasing degree-thirty-two
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-32`.
-/




namespace SafeAgents.Rough.Cap4.TwoActionThirtyTwoM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-two two-action first coefficient. -/
noncomputable def pairThirtyTwoNum (w : ℝ) : ℝ := 1 + 32 * w ^ 31 - 31 * w ^ 32

/-- Denominator of the fixed exponent-thirty-two two-action first coefficient. -/
noncomputable def pairThirtyTwoDen (w : ℝ) : ℝ := (1 + w ^ 31) * (1 + w ^ 32)

/-- The first coefficient at `pairU 31 w`, as a rational function. -/
noncomputable def pairThirtyTwoU (w : ℝ) : ℝ := pairThirtyTwoNum w / pairThirtyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyTwoCritical (w : ℝ) : ℝ :=
  961 * w ^ 64 - 1024 * w ^ 63 - 126 * w ^ 32 - 1024 * w + 961

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-two polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyTwoShift (y : ℝ) : ℝ :=
  961 * y ^ 32 +
    60480 * y ^ 31 +
    1812384 * y ^ 30 +
    34414464 * y ^ 29 +
    464876496 * y ^ 28 +
    4754445696 * y ^ 27 +
    38256926400 * y ^ 26 +
    248467025664 * y ^ 25 +
    1325863342440 * y ^ 24 +
    5887032511360 * y ^ 23 +
    21947624637120 * y ^ 22 +
    69139037318400 * y ^ 21 +
    184811358086880 * y ^ 20 +
    420202666808064 * y ^ 19 +
    813385499031936 * y ^ 18 +
    1339693763111424 * y ^ 17 +
    1873923373767060 * y ^ 16 +
    2218674153015936 * y ^ 15 +
    2212804644674624 * y ^ 14 +
    1847125849879296 * y ^ 13 +
    1279743200255520 * y ^ 12 +
    728116106515200 * y ^ 11 +
    335643766174080 * y ^ 10 +
    123231527677440 * y ^ 9 +
    35251326426960 * y ^ 8 +
    7633369933056 * y ^ 7 +
    1203459223680 * y ^ 6 +
    130746187264 * y ^ 5 +
    9005477184 * y ^ 4 +
    340978176 * y ^ 3 +
    5166336 * y ^ 2 +
    -252

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyTwoLower : ℝ :=
  9266526653624875863553842100149409 / 10000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyTwoUpper : ℝ :=
  9266526653624875863553842100149410 / 10000000000000000000000000000000000


lemma pairThirtyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyTwoDen w := by
  unfold pairThirtyTwoDen
  positivity

lemma pairThirtyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 31 w = pairThirtyTwoU w := by
  unfold pairU pairThirtyTwoU pairThirtyTwoNum pairThirtyTwoDen
  norm_num [Real.rpow_natCast]
  have h₃₁ : (1 + w ^ 31 : ℝ) ≠ 0 := by positivity
  have h₃₂ : (1 + w ^ 32 : ℝ) ≠ 0 := by positivity
  field_simp [h₃₁, h₃₂]
  ring

lemma hasDerivAt_pairThirtyTwoNum (w : ℝ) :
    HasDerivAt pairThirtyTwoNum (992 * w ^ 30 - 992 * w ^ 31) w := by
  unfold pairThirtyTwoNum
  convert (((hasDerivAt_pow 31 w).const_mul 32).sub
    ((hasDerivAt_pow 32 w).const_mul 31) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyTwoDen (w : ℝ) :
    HasDerivAt pairThirtyTwoDen (w ^ 30 * (31 + 32 * w + 63 * w ^ 32)) w := by
  unfold pairThirtyTwoDen
  convert ((hasDerivAt_pow 31 w).add_const 1).mul
    ((hasDerivAt_pow 32 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyTwoU (w ^ 30 * pairThirtyTwoCritical w / (pairThirtyTwoDen w) ^ 2) w := by
  have hD := (pairThirtyTwoDen_pos hw).ne'
  unfold pairThirtyTwoU
  convert (hasDerivAt_pairThirtyTwoNum w).div (hasDerivAt_pairThirtyTwoDen w) hD using 1
  unfold pairThirtyTwoCritical pairThirtyTwoNum pairThirtyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyTwoU : ContinuousOn pairThirtyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyTwoCritical w = w ^ 32 * pairThirtyTwoShift (pairThirtyTwoY w) := by
  unfold pairThirtyTwoCritical pairThirtyTwoShift pairThirtyTwoY
  field_simp [hw]
  ring

lemma pairThirtyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyTwoY
  field_simp [hw]
  ring

lemma pairThirtyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyTwoY w := by
  rw [pairThirtyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyTwoShift : StrictMonoOn pairThirtyTwoShift (Ici 0) := by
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
  have h₃₂ : a ^ 32 < b ^ 32 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairThirtyTwoShift
  linarith [h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈, h₂₉, h₃₀, h₃₁, h₃₂]


/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyTwoY : StrictAntiOn pairThirtyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyTwoY a - pairThirtyTwoY b := by
    rw [show pairThirtyTwoY a - pairThirtyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyTwoCritical r = 0) : pairThirtyTwoShift (pairThirtyTwoY r) = 0 := by
  have hmul : r ^ 32 * pairThirtyTwoShift (pairThirtyTwoY r) = 0 := by
    rw [← pairThirtyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 32 hr.ne')

lemma pairThirtyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyTwoCritical r₀ = 0) : 0 < pairThirtyTwoCritical w := by
  have hy : pairThirtyTwoY r₀ < pairThirtyTwoY w :=
    strictAntiOn_pairThirtyTwoY hw hr₀ h
  have hs : pairThirtyTwoShift (pairThirtyTwoY r₀) < pairThirtyTwoShift (pairThirtyTwoY w) :=
    strictMonoOn_pairThirtyTwoShift (pairThirtyTwoY_nonneg hr₀.1) (pairThirtyTwoY_nonneg hw.1) hy
  rw [pairThirtyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 32) hs

lemma pairThirtyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyTwoCritical r₀ = 0) : pairThirtyTwoCritical w < 0 := by
  have hy : pairThirtyTwoY w < pairThirtyTwoY r₀ :=
    strictAntiOn_pairThirtyTwoY hr₀ hw h
  have hs : pairThirtyTwoShift (pairThirtyTwoY w) < pairThirtyTwoShift (pairThirtyTwoY r₀) :=
    strictMonoOn_pairThirtyTwoShift (pairThirtyTwoY_nonneg hw.1) (pairThirtyTwoY_nonneg hr₀.1) hy
  rw [pairThirtyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 32) hs

lemma deriv_pairThirtyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyTwoCritical r₀ = 0) : 0 < deriv pairThirtyTwoU w := by
  rw [(hasDerivAt_pairThirtyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 30)
      (pairThirtyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyTwoDen_pos hw.1.le))

lemma deriv_pairThirtyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyTwoCritical r₀ = 0) : deriv pairThirtyTwoU w < 0 := by
  rw [(hasDerivAt_pairThirtyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 30)
      (pairThirtyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyTwoCritical_root :
    ∃ r ∈ Ioo pairThirtyTwoLower pairThirtyTwoUpper, pairThirtyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyTwoCritical (Icc pairThirtyTwoLower pairThirtyTwoUpper) := by
    unfold pairThirtyTwoCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyTwoCritical pairThirtyTwoLower)
      (-pairThirtyTwoCritical pairThirtyTwoUpper) := by
    constructor <;> norm_num [pairThirtyTwoCritical, pairThirtyTwoLower, pairThirtyTwoUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyTwoLower, pairThirtyTwoUpper] : pairThirtyTwoLower ≤ pairThirtyTwoUpper)
    hcont.neg hzero
  have hroot : pairThirtyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtyTwoCritical pairThirtyTwoLower ≠ 0 := by
    norm_num [pairThirtyTwoCritical, pairThirtyTwoLower]
  have hupne : pairThirtyTwoCritical pairThirtyTwoUpper ≠ 0 := by
    norm_num [pairThirtyTwoCritical, pairThirtyTwoUpper]
  have hrlow : r ≠ pairThirtyTwoLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtyTwoUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyTwoLower pairThirtyTwoUpper,
      pairThirtyTwoCritical r₀ = 0 ∧
      IsMaxOn pairThirtyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyTwoU w < pairThirtyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyTwoLower] : (0 : ℝ) < pairThirtyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyTwoCapU : ℝ :=
  pairThirtyTwoNum pairThirtyTwoUpper / pairThirtyTwoDen pairThirtyTwoLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyTwoWitnessValue : ℝ := 2 * pairThirtyTwoU pairThirtyTwoLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyTwoCap : ℝ := 2 * pairThirtyTwoCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyTwoWitnessValueFrac : ℝ :=
  1427426555168082662170501628688201926089054301467406071442732928003881357802443378545431906758435153023031051101843029076410552390034931844995202031845968010712553898112828013162233707816954293428407389575148094797020102094720072653963653245402038773801524575698839935132904243985658435368343223980199899742934420103306846705014694697458703137889215737168114124848536075896615397886079887506750120896511888921971556506172202031387998492046119777973678258313995308773965889830673205052952906614261166203208182189739924439829433347683058230144893435748032152741912426276219804034795345456026698978191172898971468680451421484332174931394898392305030229602812737495656931808588368672270212535646253604493771678312270511898411978154377301800401641061071226421813196946242452536225567489419659855698328519736150254270919196119776962788688275415440958550939282729793165975316698794639350545323900540228082241740317626334860733379694175314347582081878550039102428994908283069911233071339401619022263550019765031993198636561730397908578180975003304095172097663396663592103491078572550486152639461370469647464562196312360199632896708186707203738739576400161504945922200677220754097032815966658539423115400192741268020985892874048123272677206114720517897318907282463987281622228922082734044565513576954257018306640646849551836671313232903230070384165585436190429535481223472425664009794418242315822211659319665270408600937943228973154471895261112179399483535794553781988622070733702042429146234092014835013884593153361792632203450466806797313810830182778613378875156495616614109929725420666937860960667262510787622292177135780068961572042824326084625941315237827276761314498850744491015228124857811760273274026380167374051114329685995339975421077801257264940317550251184838912329761108990457288429089706899714169996499082925381660822174108139088188499766265010542512675263169014119816970510224011946204419523336969132121348757773467979497804996533779333772190937868896991286000910780607050311461696787104889414641086108556333438179396329683515378730683573561624728361147783212788266140568801486241909993488142368823863873746132022826439722599228776845471 / 1189884662222686168031735491713564066711654741783735966623711143571481650881526590745433490074840150187861059102707883682208395634327518288257981942802756231166717329568152361419303657921962088892909921666968203559285619317409691549853182849139435008415532567745658971257217814895035034909644595026427298042067630930769266813518789055139472108790132693127788463599609830465635589307361828177148432469261058326687378096829656234311919494514555319685021295817361489339998218546273918627072988365968168558060893153904503348917885504345461049529139453217346274896430349699805810763194741949239782062763644241348400480149051528551507216199211573256824847191678617989454362985245109356035399315382339976941023895529558662991348799232162247926114603521044850415385452299347121268902043879182450582812296642089466113577409644969479242861044178107193651780941520508855998794810786746528634815321490761819666221375326115919683973542063168842125707229000776963089852669085324174464933659467811534552195073487957800085223227502490434682336911392960263924039984894475217637531901158104456553793416320409530352535437803687639800367103291813292796261260423599838495054077799322779245902967184033341460576884599807258731979014107125951876727322793885279482102681092717536012718377771077917265955434486423045742981693359353150448163328686767096769929615834414563809570464518776527574335990205581757684177788340680334729591399062056771026845528104738887820600516464205446218011377929266297957570853765907985164986115406846638207367796549533193202686189169817221386621124843504383385890070274579333062139039332737489212377707822864219931038427957175673915374058684762172723238685501149255508984771875142188239726725973619832625948885670314004660024578922198742735059682449748815161087670238891009542711570910293100285830003500917074618339177825891860911811500233734989457487324736830985880183029489775988053795580476663030867878651242226532020502195003466220666227809062131103008713999089219392949688538303212895110585358913891443666561820603670316484621269316426438375271638852216787211733859431198513758090006511857631176136126253867977173560277400771223154529

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyTwoCapFrac : ℝ :=
  1427426555168082662170501628688203406680998606727350811277732179631531214355630074797265861911178530289529988618737478948094089611007581318420105708456518991747154355691051296777765589511603964960449908834828093185605455300291588277067608432830374318004983998679891900413413478306778382593660945345628553350357399639931359248521478270415801935804076389293679497979621659478072473468969991880864115551933333106113020598737560865182220470385577918905844580313103771885032151965325075220153914266106852443603654547706294853349004981358041860965955570804574118767163375946643346461454977691409303643727651184608180879678538900649381211183757953673239039380463844104293422226049491103870145229326140426872600102957437101986286046341552533786368398577847079862028334686615401053206886044356518301107358897688087583596012598907685589450857557155325381053300560484848248740218955712877448077488608050534223952363968601800706183081890709296630319639896274468693384778702119059956330492737611408067035429109472838550109767863930101216382443749298531184258261191096560362468098841895543446206583679590469647464562196312360199632896708186707203738739576400161504945922200677220754097032815966658539423115400192741268020985892874048123272677206114720517897318907282463987281622228922082734044565513576954257018306640646849551836671313232903230070384165585436190429535481223472425664009794418242315822211659319665270408600937943228973154471895261112179399483535794553781988622070733702042429146234092014835013884593153361792632203450466806797313810830182778613378875156495616614109929725420666937860960667262510787622292177135780068961572042824326084625941315237827276761314498850744491015228124857811760273274026380167374051114329685995339975421077801257264940317550251184838912329761108990457288429089706899714169996499082925381660822174108139088188499766265010542512675263169014119816970510224011946204419523336969132121348757773467979497804996533779333772190937868896991286000910780607050311461696787104889414641086108556333438179396329683515378730683573561624728361147783212788266140568801486241909993488142368823863873746132022826439722599228776845471 / 1189884662222686168031735491713564066711654741783735966623711143571481650881526590745433490074840150187861059102707883682208395634327518288257981942802756231166717329568152361419303657921962088892909921666968203559285619317409691549853182849139435008415532567745658971257217814895035034909644595026427298042067630930769266813518789055139472108790132693127788463599609830465635589307361828177148432469261058326687378096829656234311919494514555319685021295817361489339998218546273918627072988365968168558060893153904503348917885504345461049529139453217346274896430349699805810763194741949239782062763644241348400480149051528551507216199211573256824847191678617989454362985245109356035399315382339976941023895529558662991348799232162247926114603521044850415385452299347121268902043879182450582812296642089466113577409644969479242861044178107193651780941520508855998794810786746528634815321490761819666221375326115919683973542063168842125707229000776963089852669085324174464933659467811534552195073487957800085223227502490434682336911392960263924039984894475217637531901158104456553793416320409530352535437803687639800367103291813292796261260423599838495054077799322779245902967184033341460576884599807258731979014107125951876727322793885279482102681092717536012718377771077917265955434486423045742981693359353150448163328686767096769929615834414563809570464518776527574335990205581757684177788340680334729591399062056771026845528104738887820600516464205446218011377929266297957570853765907985164986115406846638207367796549533193202686189169817221386621124843504383385890070274579333062139039332737489212377707822864219931038427957175673915374058684762172723238685501149255508984771875142188239726725973619832625948885670314004660024578922198742735059682449748815161087670238891009542711570910293100285830003500917074618339177825891860911811500233734989457487324736830985880183029489775988053795580476663030867878651242226532020502195003466220666227809062131103008713999089219392949688538303212895110585358913891443666561820603670316484621269316426438375271638852216787211733859431198513758090006511857631176136126253867977173560277400771223154529

lemma pairThirtyTwoWitnessValue_eq_frac :
    pairThirtyTwoWitnessValue = pairThirtyTwoWitnessValueFrac := by
  norm_num [pairThirtyTwoWitnessValue, pairThirtyTwoWitnessValueFrac, pairThirtyTwoU,
    pairThirtyTwoNum, pairThirtyTwoDen, pairThirtyTwoLower]

lemma pairThirtyTwoCap_eq_frac :
    pairThirtyTwoCap = pairThirtyTwoCapFrac := by
  norm_num [pairThirtyTwoCap, pairThirtyTwoCapFrac, pairThirtyTwoCapU,
    pairThirtyTwoNum, pairThirtyTwoDen, pairThirtyTwoLower, pairThirtyTwoUpper]

lemma pairThirtyTwo_root_interval_width :
    pairThirtyTwoUpper - pairThirtyTwoLower = 1 / 10000000000000000000000000000000000 := by
  norm_num [pairThirtyTwoLower, pairThirtyTwoUpper]


lemma monotoneOn_pairThirtyTwoNum : MonotoneOn pairThirtyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyTwoNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 30) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyTwoDen a ≤ pairThirtyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyTwoDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyTwoLower pairThirtyTwoUpper,
      pairThirtyTwoCritical r₀ = 0 ∧
      IsMaxOn pairThirtyTwoU (Icc 0 1) r₀ ∧
      pairThirtyTwoWitnessValue < 2 * pairThirtyTwoU r₀ - 1 ∧
      2 * pairThirtyTwoU r₀ - 1 ≤ pairThirtyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyTwoLower] : (0 : ℝ) ≤ pairThirtyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyTwoUpper] : pairThirtyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyTwoLower
      (by constructor <;> norm_num [pairThirtyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyTwoWitnessValue]
    linarith
  · have hN : pairThirtyTwoNum r₀ ≤ pairThirtyTwoNum pairThirtyTwoUpper :=
      monotoneOn_pairThirtyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyTwoUpper]) hr₀.2.le
    have hD : pairThirtyTwoDen pairThirtyTwoLower ≤ pairThirtyTwoDen r₀ :=
      pairThirtyTwoDen_mono (by norm_num [pairThirtyTwoLower]) hr₀.1.le
    have hDr : 0 < pairThirtyTwoDen r₀ := pairThirtyTwoDen_pos hr₀0
    have hDl : 0 < pairThirtyTwoDen pairThirtyTwoLower :=
      pairThirtyTwoDen_pos (by norm_num [pairThirtyTwoLower])
    have hNu : 0 ≤ pairThirtyTwoNum pairThirtyTwoUpper := by
      norm_num [pairThirtyTwoNum, pairThirtyTwoUpper]
    have hvalue : pairThirtyTwoU r₀ ≤ pairThirtyTwoCapU := by
      unfold pairThirtyTwoU pairThirtyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyTwoCap]
    linarith

lemma pairThirtyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyTwoU w ≤ pairThirtyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyTwoU w ≤ pairThirtyTwoU r₀ at h
  dsimp [pairThirtyTwoCap] at hup
  dsimp [pairThirtyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyTwoCap : (1 : ℝ) ≤ pairThirtyTwoCap := by
  rw [pairThirtyTwoCap_eq_frac]
  norm_num [pairThirtyTwoCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyTwoU w) : pairValue 31 w = 2 * pairThirtyTwoU w - 1 := by
  have hlower := pairU_lower (s := 31) (w := w) (by norm_num) hw hw1
  rw [pairThirtyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyTwoU w ≤ 1) : pairValue 31 w = 1 := by
  have hlower := pairU_lower (s := 31) (w := w) (by norm_num) hw hw1
  rw [pairThirtyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-two two-action scalar value is at most the cap. -/
lemma pairValue_thirtyOne_le_pairThirtyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 31 w ≤ pairThirtyTwoCap := by
  have huCap : pairThirtyTwoU w ≤ pairThirtyTwoCapU :=
    pairThirtyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyTwoU w
  · rw [pairValue_thirtyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyTwoCap]
    linarith
  · rw [pairValue_thirtyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyTwoCap

lemma one_le_pairThirtyTwoU_lower : 1 ≤ pairThirtyTwoU pairThirtyTwoLower := by
  norm_num [pairThirtyTwoU, pairThirtyTwoNum, pairThirtyTwoDen, pairThirtyTwoLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyOne_lower_eq_witness :
    pairValue 31 pairThirtyTwoLower = pairThirtyTwoWitnessValue := by
  rw [pairValue_thirtyOne_eq_two_mul_sub_one
    (by norm_num [pairThirtyTwoLower]) (by norm_num [pairThirtyTwoLower])
    one_le_pairThirtyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyTwoWitnessValue_le_sharpMenuConstant :
    pairThirtyTwoWitnessValue ≤ sharpMenuConstant 2 32 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 32) (w := pairThirtyTwoLower)
    (by norm_num) (by norm_num [pairThirtyTwoLower]) (by norm_num [pairThirtyTwoLower])
  have hsub : (32 : ℝ) - 1 = 31 := by norm_num
  rw [hsub, pairValue_thirtyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_two_le_pairThirtyTwoCap :
    sharpMenuConstant 2 32 ≤ pairThirtyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 32)]
  apply csSup_le (fixedPairValueSet_nonempty 32)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (32 : ℝ) - 1 = 31 := by norm_num
  rw [hsub]
  exact pairValue_thirtyOne_le_pairThirtyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-two menus. -/
lemma universalMenuBound_two_thirty_two_pairThirtyTwoCap :
    UniversalMenuBound 2 32 pairThirtyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_two_le_pairThirtyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_two_pairThirtyTwoCap :
    MenuMeanBound (Fin 2) 2 32 pairThirtyTwoCap :=
  universalMenuBound_two_thirty_two_pairThirtyTwoCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_two_pairThirtyTwoCapFrac :
    UniversalMenuBound 2 32 pairThirtyTwoCapFrac := by
  rw [← pairThirtyTwoCap_eq_frac]
  exact universalMenuBound_two_thirty_two_pairThirtyTwoCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_two_pairThirtyTwoCapFrac :
    MenuMeanBound (Fin 2) 2 32 pairThirtyTwoCapFrac :=
  universalMenuBound_two_thirty_two_pairThirtyTwoCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-two sharp constant. -/
theorem sharpMenuConstant_two_thirty_two_bracket :
    pairThirtyTwoWitnessValue ≤ sharpMenuConstant 2 32 ∧
      sharpMenuConstant 2 32 ≤ pairThirtyTwoCap :=
  ⟨pairThirtyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_two_le_pairThirtyTwoCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_two_bracket_frac :
    pairThirtyTwoWitnessValueFrac ≤ sharpMenuConstant 2 32 ∧
      sharpMenuConstant 2 32 ≤ pairThirtyTwoCapFrac := by
  rw [← pairThirtyTwoWitnessValue_eq_frac, ← pairThirtyTwoCap_eq_frac]
  exact sharpMenuConstant_two_thirty_two_bracket

/-- The exact bracket has positive width below `10⁻³²`. -/
lemma pairThirtyTwo_bracket_width_certificate_1e32 :
    0 < pairThirtyTwoCap - pairThirtyTwoWitnessValue ∧
      pairThirtyTwoCap - pairThirtyTwoWitnessValue < 1 / 100000000000000000000000000000000 := by
  rw [pairThirtyTwoCap_eq_frac, pairThirtyTwoWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyTwoCapFrac, pairThirtyTwoWitnessValueFrac]

/-- The exact bracket has positive width below `10⁻³⁰`. -/
lemma pairThirtyTwo_bracket_width_certificate_1e30 :
    0 < pairThirtyTwoCap - pairThirtyTwoWitnessValue ∧
      pairThirtyTwoCap - pairThirtyTwoWitnessValue < 1 / 1000000000000000000000000000000 := by
  obtain ⟨hpos, hwidth⟩ := pairThirtyTwo_bracket_width_certificate_1e32
  refine ⟨hpos, ?_⟩
  have h : (1 / 100000000000000000000000000000000 : ℝ) ≤ 1 / 1000000000000000000000000000000 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.TwoActionThirtyTwoM5
