import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty-two bracket

At exponent sixty-two the fixed-pair scalar value is `pairValue 61 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 62*w^61 - 61*w^62) / ((1 + w^61) * (1 + w^62))`.
The derivative numerator is `w^60 * Q w`, where
`Q w = 3721*w^124 - 3844*w^123 - 246*w^62 - 3844*w + 3721`.
With `y = w + 1/w - 2`, the identity `Q w = w^62 * pairSixtyTwoShift y`
reduces the sign classification to a strictly increasing degree-sixty-two
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `24 * 10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSixtyTwoM3

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty-two two-action first coefficient. -/
noncomputable def pairSixtyTwoNum (w : ℝ) : ℝ := 1 + 62 * w ^61 - 61 * w ^62

/-- Denominator of the fixed exponent-sixty-two two-action first coefficient. -/
noncomputable def pairSixtyTwoDen (w : ℝ) : ℝ := (1 + w ^61) * (1 + w ^62)

/-- The first coefficient at `pairU 61 w`, as a rational function. -/
noncomputable def pairSixtyTwoU (w : ℝ) : ℝ := pairSixtyTwoNum w / pairSixtyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyTwoCritical (w : ℝ) : ℝ :=
  3721 * w ^124 - 3844 * w ^123 - 246 * w ^62 - 3844 * w + 3721

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty-two polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-492`. -/
noncomputable def pairSixtyTwoShift (y : ℝ) : ℝ :=
    3721 * y ^62 +
    457560 * y ^61 +
    27445974 * y ^60 +
    1070237924 * y ^59 +
    30506200101 * y ^58 +
    677649471408 * y ^57 +
    12213101012090 * y ^56 +
    183587028129072 * y ^55 +
    2348310160329738 * y ^54 +
    25950343062710352 * y ^53 +
    250684023701264076 * y ^52 +
    2136910540718058300 * y ^51 +
    16196819326327243149 * y ^50 +
    109843421490947708640 * y ^49 +
    669998683111738193010 * y ^48 +
    3691592428934021627680 * y ^47 +
    18440617960411859611350 * y ^46 +
    83770299134800788029520 * y ^45 +
    346957721632989843927460 * y ^44 +
    1313023129961057695774440 * y ^43 +
    4548383752665610286645370 * y ^42 +
    14443456775561765807424800 * y ^41 +
    42095006258190466822948980 * y ^40 +
    112703865138985758218499744 * y ^39 +
    277393211931991994094801636 * y ^38 +
    627921534345777795788784288 * y ^37 +
    1307616579640895760086631480 * y ^36 +
    2505227320042160607023117772 * y ^35 +
    4415172297009287695194767157 * y ^34 +
    7155525906818493871115803968 * y ^33 +
    10658752132031714828849582994 * y ^32 +
    14582665903842874561118915520 * y ^31 +
    18308123065495407464679491946 * y ^30 +
    21069327275651977103204821104 * y ^29 +
    22196797885932003354100990716 * y ^28 +
    21374694260527114340986139208 * y ^27 +
    18780815580370309351330659450 * y ^26 +
    15026541169822871773645428192 * y ^25 +
    10922930791015464711621773460 * y ^24 +
    7194974000898226158188828640 * y ^23 +
    4282112812418481531988888020 * y ^22 +
    2295050406814471844571818400 * y ^21 +
    1103607572165724424025584280 * y ^20 +
    474132506524074997347588840 * y ^19 +
    181126377236581648552008510 * y ^18 +
    61195035446446891818476480 * y ^17 +
    18173215107349329286154700 * y ^16 +
    4710519063286067284921920 * y ^15 +
    1057062908844552003818788 * y ^14 +
    203438302622889723336672 * y ^13 +
    33209677254649806435096 * y ^12 +
    4538458567183277171760 * y ^11 +
    511129759543555430124 * y ^10 +
    46535923001270096064 * y ^9 +
    3344066930646824536 * y ^8 +
    183936454550474688 * y ^7 +
    7435242254838840 * y ^6 +
    208708554521792 * y ^5 +
    3736824252048 * y ^4 +
    36946002492 * y ^3 +
    146611121 * y ^2 +
    (-492)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyTwoLower : ℝ :=
  9617364761711650093652631978196504106356223921525484609352862496475849350935810887197802699432813458 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyTwoUpper : ℝ :=
  9617364761711650093652631978196504106356223921525484609352862496475849350935810887197802699432813459 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyTwoDen w := by
  unfold pairSixtyTwoDen
  positivity

lemma pairSixtyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 61 w = pairSixtyTwoU w := by
  unfold pairU pairSixtyTwoU pairSixtyTwoNum pairSixtyTwoDen
  norm_num [Real.rpow_natCast]
  have h61 : (1 + w ^ 61 : ℝ) ≠ 0 := by positivity
  have h62 : (1 + w ^ 62 : ℝ) ≠ 0 := by positivity
  field_simp [h61, h62]
  ring

lemma hasDerivAt_pairSixtyTwoNum (w : ℝ) :
    HasDerivAt pairSixtyTwoNum (3782 * w ^ 60 - 3782 * w ^ 61) w := by
  unfold pairSixtyTwoNum
  convert (((hasDerivAt_pow 61 w).const_mul 62).sub
    ((hasDerivAt_pow 62 w).const_mul 61) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyTwoDen (w : ℝ) :
    HasDerivAt pairSixtyTwoDen (w ^ 60 * (61 + 62 * w + 123 * w ^ 62)) w := by
  unfold pairSixtyTwoDen
  convert ((hasDerivAt_pow 61 w).add_const 1).mul
    ((hasDerivAt_pow 62 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyTwoU
      (w ^ 60 * pairSixtyTwoCritical w / (pairSixtyTwoDen w) ^ 2) w := by
  have hD := (pairSixtyTwoDen_pos hw).ne'
  unfold pairSixtyTwoU
  convert (hasDerivAt_pairSixtyTwoNum w).div (hasDerivAt_pairSixtyTwoDen w) hD using 1
  unfold pairSixtyTwoCritical pairSixtyTwoNum pairSixtyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyTwoU : ContinuousOn pairSixtyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyTwoCritical w = w ^ 62 * pairSixtyTwoShift (pairSixtyTwoY w) := by
  unfold pairSixtyTwoCritical pairSixtyTwoShift pairSixtyTwoY
  field_simp [hw]
  ring

lemma pairSixtyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyTwoY
  field_simp [hw]
  ring

lemma pairSixtyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyTwoY w := by
  rw [pairSixtyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyTwoShift : StrictMonoOn pairSixtyTwoShift (Ici 0) := by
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
  have h35 : a ^35 < b ^35 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h36 : a ^36 < b ^36 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h37 : a ^37 < b ^37 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h38 : a ^38 < b ^38 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h39 : a ^39 < b ^39 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h40 : a ^40 < b ^40 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h41 : a ^41 < b ^41 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h42 : a ^42 < b ^42 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h43 : a ^43 < b ^43 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h44 : a ^44 < b ^44 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h45 : a ^45 < b ^45 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h46 : a ^46 < b ^46 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h47 : a ^47 < b ^47 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h48 : a ^48 < b ^48 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h49 : a ^49 < b ^49 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h50 : a ^50 < b ^50 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h51 : a ^51 < b ^51 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h52 : a ^52 < b ^52 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h53 : a ^53 < b ^53 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h54 : a ^54 < b ^54 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h55 : a ^55 < b ^55 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h56 : a ^56 < b ^56 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h57 : a ^57 < b ^57 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h58 : a ^58 < b ^58 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h59 : a ^59 < b ^59 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h60 : a ^60 < b ^60 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h61 : a ^61 < b ^61 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h62 : a ^62 < b ^62 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSixtyTwoShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62]

lemma strictAntiOn_pairSixtyTwoY : StrictAntiOn pairSixtyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyTwoY a - pairSixtyTwoY b := by
    rw [show pairSixtyTwoY a - pairSixtyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyTwoCritical r = 0) : pairSixtyTwoShift (pairSixtyTwoY r) = 0 := by
  have hmul : r ^ 62 * pairSixtyTwoShift (pairSixtyTwoY r) = 0 := by
    rw [← pairSixtyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 62 hr.ne')

lemma pairSixtyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyTwoCritical r₀ = 0) : 0 < pairSixtyTwoCritical w := by
  have hy : pairSixtyTwoY r₀ < pairSixtyTwoY w :=
    strictAntiOn_pairSixtyTwoY hw hr₀ h
  have hs : pairSixtyTwoShift (pairSixtyTwoY r₀) <
      pairSixtyTwoShift (pairSixtyTwoY w) :=
    strictMonoOn_pairSixtyTwoShift (pairSixtyTwoY_nonneg hr₀.1)
      (pairSixtyTwoY_nonneg hw.1) hy
  rw [pairSixtyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 62) hs

lemma pairSixtyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyTwoCritical r₀ = 0) : pairSixtyTwoCritical w < 0 := by
  have hy : pairSixtyTwoY w < pairSixtyTwoY r₀ :=
    strictAntiOn_pairSixtyTwoY hr₀ hw h
  have hs : pairSixtyTwoShift (pairSixtyTwoY w) <
      pairSixtyTwoShift (pairSixtyTwoY r₀) :=
    strictMonoOn_pairSixtyTwoShift (pairSixtyTwoY_nonneg hw.1)
      (pairSixtyTwoY_nonneg hr₀.1) hy
  rw [pairSixtyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 62) hs

lemma deriv_pairSixtyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyTwoCritical r₀ = 0) : 0 < deriv pairSixtyTwoU w := by
  rw [(hasDerivAt_pairSixtyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 60)
      (pairSixtyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyTwoDen_pos hw.1.le))

lemma deriv_pairSixtyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyTwoCritical r₀ = 0) : deriv pairSixtyTwoU w < 0 := by
  rw [(hasDerivAt_pairSixtyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 60)
      (pairSixtyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyTwoCritical_root :
    ∃ r ∈ Ioo pairSixtyTwoLower pairSixtyTwoUpper, pairSixtyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyTwoCritical (Icc pairSixtyTwoLower pairSixtyTwoUpper) := by
    unfold pairSixtyTwoCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyTwoCritical pairSixtyTwoLower := by
    norm_num [pairSixtyTwoCritical, pairSixtyTwoLower]
  have hupneg : pairSixtyTwoCritical pairSixtyTwoUpper < 0 := by
    norm_num [pairSixtyTwoCritical, pairSixtyTwoUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyTwoCritical pairSixtyTwoLower)
      (-pairSixtyTwoCritical pairSixtyTwoUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyTwoLower, pairSixtyTwoUpper] : pairSixtyTwoLower ≤ pairSixtyTwoUpper)
    hcont.neg hzero
  have hroot : pairSixtyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyTwoLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyTwoUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixtyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyTwoLower pairSixtyTwoUpper,
      pairSixtyTwoCritical r₀ = 0 ∧
      IsMaxOn pairSixtyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyTwoU w < pairSixtyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyTwoLower] : (0 : ℝ) < pairSixtyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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

/-- Rational upper value for the first coefficient at the maximizer. -/
noncomputable def pairSixtyTwoCapU : ℝ :=
  pairSixtyTwoNum pairSixtyTwoUpper / pairSixtyTwoDen pairSixtyTwoLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyTwoWitnessValue : ℝ :=
  2 * pairSixtyTwoU pairSixtyTwoLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyTwoCap : ℝ := 2 * pairSixtyTwoCapU - 1

lemma monotoneOn_pairSixtyTwoNum : MonotoneOn pairSixtyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyTwoNum w).deriv]
    have hw60 : w ^ 61 = w ^ 60 * w := by rw [pow_succ]
    rw [hw60]
    have h := mul_nonneg (pow_nonneg hw.1.le 60) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairSixtyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyTwoDen a ≤ pairSixtyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyTwoDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixtyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyTwoLower pairSixtyTwoUpper,
      pairSixtyTwoCritical r₀ = 0 ∧
      IsMaxOn pairSixtyTwoU (Icc 0 1) r₀ ∧
      pairSixtyTwoWitnessValue < 2 * pairSixtyTwoU r₀ - 1 ∧
      2 * pairSixtyTwoU r₀ - 1 ≤ pairSixtyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixtyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyTwoLower] : (0 : ℝ) ≤ pairSixtyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyTwoUpper] : pairSixtyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyTwoLower
      (by constructor <;> norm_num [pairSixtyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyTwoWitnessValue]
    linarith
  · have hN : pairSixtyTwoNum r₀ ≤ pairSixtyTwoNum pairSixtyTwoUpper :=
      monotoneOn_pairSixtyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyTwoUpper]) hr₀.2.le
    have hD : pairSixtyTwoDen pairSixtyTwoLower ≤ pairSixtyTwoDen r₀ :=
      pairSixtyTwoDen_mono (by norm_num [pairSixtyTwoLower]) hr₀.1.le
    have hDr : 0 < pairSixtyTwoDen r₀ := pairSixtyTwoDen_pos hr₀0
    have hDl : 0 < pairSixtyTwoDen pairSixtyTwoLower :=
      pairSixtyTwoDen_pos (by norm_num [pairSixtyTwoLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyTwoUpper := by norm_num [pairSixtyTwoUpper]
    have hU1 : pairSixtyTwoUpper ≤ 1 := by norm_num [pairSixtyTwoUpper]
    have hNu : 0 ≤ pairSixtyTwoNum pairSixtyTwoUpper := by
      have hw61 : 0 ≤ pairSixtyTwoUpper ^ 61 := pow_nonneg hU0 61
      have hlin : 0 ≤ 62 - 61 * pairSixtyTwoUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyTwoUpper ^ 61 * (62 - 61 * pairSixtyTwoUpper) :=
        mul_nonneg hw61 hlin
      have hid : pairSixtyTwoNum pairSixtyTwoUpper =
          1 + pairSixtyTwoUpper ^ 61 * (62 - 61 * pairSixtyTwoUpper) := by
        unfold pairSixtyTwoNum
        ring
      linarith

    have hvalue : pairSixtyTwoU r₀ ≤ pairSixtyTwoCapU := by
      unfold pairSixtyTwoU pairSixtyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyTwoCap]
    linarith

lemma pairSixtyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyTwoU w ≤ pairSixtyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixtyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyTwoU w ≤ pairSixtyTwoU r₀ at h
  dsimp [pairSixtyTwoCap] at hup
  dsimp [pairSixtyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyTwoCap : (1 : ℝ) ≤ pairSixtyTwoCap := by
  norm_num [pairSixtyTwoCap, pairSixtyTwoCapU, pairSixtyTwoNum, pairSixtyTwoDen,
    pairSixtyTwoLower, pairSixtyTwoUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixtyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyTwoU w) : pairValue 61 w = 2 * pairSixtyTwoU w - 1 := by
  have hlower := pairU_lower (s := 61) (w := w) (by norm_num) hw hw1
  rw [pairSixtyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixtyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyTwoU w ≤ 1) : pairValue 61 w = 1 := by
  have hlower := pairU_lower (s := 61) (w := w) (by norm_num) hw hw1
  rw [pairSixtyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty-two two-action scalar value is at most the cap. -/
lemma pairValue_sixtyTwo_le_pairSixtyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 61 w ≤ pairSixtyTwoCap := by
  have huCap : pairSixtyTwoU w ≤ pairSixtyTwoCapU :=
    pairSixtyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyTwoU w
  · rw [pairValue_sixtyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyTwoCap]
    linarith
  · rw [pairValue_sixtyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyTwoCap

lemma one_le_pairSixtyTwoU_lower : 1 ≤ pairSixtyTwoU pairSixtyTwoLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyTwoLower := by norm_num [pairSixtyTwoLower]
  have hLle : pairSixtyTwoLower ≤ 26 / 27 := by norm_num [pairSixtyTwoLower]
  have hL62 : pairSixtyTwoLower ^ 62 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 61 - 62 * pairSixtyTwoLower - pairSixtyTwoLower ^ 62 := by
    nlinarith [hLle, hL62]
  have hnon : 0 ≤ pairSixtyTwoLower ^ 61 *
      (61 - 62 * pairSixtyTwoLower - pairSixtyTwoLower ^ 62) :=
    mul_nonneg (pow_nonneg hL0 61) hpos
  have hden : 0 < pairSixtyTwoDen pairSixtyTwoLower := pairSixtyTwoDen_pos hL0
  rw [pairSixtyTwoU, le_div_iff₀ hden]
  unfold pairSixtyTwoNum pairSixtyTwoDen
  have hid : (1 + 62 * pairSixtyTwoLower ^ 61 - 61 * pairSixtyTwoLower ^ 62) -
      (1 + pairSixtyTwoLower ^ 61) * (1 + pairSixtyTwoLower ^ 62) =
      pairSixtyTwoLower ^ 61 *
        (61 - 62 * pairSixtyTwoLower - pairSixtyTwoLower ^ 62) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixtyTwo_lower_eq_witness :
    pairValue 61 pairSixtyTwoLower = pairSixtyTwoWitnessValue := by
  rw [pairValue_sixtyTwo_eq_two_mul_sub_one
    (by norm_num [pairSixtyTwoLower]) (by norm_num [pairSixtyTwoLower])
    one_le_pairSixtyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyTwoWitnessValue_le_sharpMenuConstant :
    pairSixtyTwoWitnessValue ≤ sharpMenuConstant 2 62 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 62) (w := pairSixtyTwoLower)
    (by norm_num) (by norm_num [pairSixtyTwoLower]) (by norm_num [pairSixtyTwoLower])
  have hsub : (62 : ℝ) - 1 = 61 := by norm_num
  rw [hsub, pairValue_sixtyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixtyTwo_le_pairSixtyTwoCap :
    sharpMenuConstant 2 62 ≤ pairSixtyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 62)]
  apply csSup_le (fixedPairValueSet_nonempty 62)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (62 : ℝ) - 1 = 61 := by norm_num
  rw [hsub]
  exact pairValue_sixtyTwo_le_pairSixtyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty-two menus. -/
lemma universalMenuBound_two_sixtyTwo_pairSixtyTwoCap :
    UniversalMenuBound 2 62 pairSixtyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixtyTwo_le_pairSixtyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyTwo_pairSixtyTwoCap :
    MenuMeanBound (Fin 2) 2 62 pairSixtyTwoCap :=
  universalMenuBound_two_sixtyTwo_pairSixtyTwoCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty-two sharp constant. -/
theorem sharpMenuConstant_two_sixtyTwo_bracket :
    pairSixtyTwoWitnessValue ≤ sharpMenuConstant 2 62 ∧
      sharpMenuConstant 2 62 ≤ pairSixtyTwoCap :=
  ⟨pairSixtyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixtyTwo_le_pairSixtyTwoCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyTwoCompactWitness : ℝ :=
  11996670303997115059461538662989630033585674385786879876590662170379355215747376295191434737764477315 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyTwoCompactCap : ℝ :=
  11996670303997115059461538662989630033585674385786879876590662170379355215747376295191434737764477339 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyTwoCompactWitness_le_witness :
    pairSixtyTwoCompactWitness ≤ pairSixtyTwoWitnessValue := by
  norm_num [pairSixtyTwoCompactWitness, pairSixtyTwoWitnessValue, pairSixtyTwoU,
    pairSixtyTwoNum, pairSixtyTwoDen, pairSixtyTwoLower]

lemma pairSixtyTwoCap_le_compactCap :
    pairSixtyTwoCap ≤ pairSixtyTwoCompactCap := by
  norm_num [pairSixtyTwoCompactCap, pairSixtyTwoCap, pairSixtyTwoCapU,
    pairSixtyTwoNum, pairSixtyTwoDen, pairSixtyTwoLower, pairSixtyTwoUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixtyTwo_compact_bracket :
    pairSixtyTwoCompactWitness ≤ sharpMenuConstant 2 62 ∧
      sharpMenuConstant 2 62 ≤ pairSixtyTwoCompactCap := by
  constructor
  · exact pairSixtyTwoCompactWitness_le_witness.trans
      pairSixtyTwoWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixtyTwo_le_pairSixtyTwoCap.trans
      pairSixtyTwoCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixtyTwo_compactCap :
    UniversalMenuBound 2 62 pairSixtyTwoCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixtyTwo_le_pairSixtyTwoCap.trans
      pairSixtyTwoCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixtyTwo_compactCap :
    MenuMeanBound (Fin 2) 2 62 pairSixtyTwoCompactCap :=
  universalMenuBound_two_sixtyTwo_compactCap (Fin 2)

/-- The compact rational bracket has width `24 * 10⁻^100`. -/
lemma pairSixtyTwo_compact_bracket_width :
    pairSixtyTwoCompactCap - pairSixtyTwoCompactWitness =
      24 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyTwoCompactCap, pairSixtyTwoCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^98`. -/
lemma pairSixtyTwo_compact_bracket_width_certificate :
    0 < pairSixtyTwoCompactCap - pairSixtyTwoCompactWitness ∧
      pairSixtyTwoCompactCap - pairSixtyTwoCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixtyTwo_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyTwoM3
