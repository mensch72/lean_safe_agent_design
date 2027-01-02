import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-seven bracket

At exponent fifty-seven the fixed-pair scalar value is `pairValue 56 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 57*w^56 - 56*w^57) / ((1 + w^56) * (1 + w^57))`.
The derivative numerator is `w^55 * Q w`, where
`Q w = 3136*w^114 - 3249*w^113 - 226*w^57 - 3249*w + 3136`.
With `y = w + 1/w - 2`, the identity `Q w = w^57 * pairFiftySevenShift y`
reduces the sign classification to a strictly increasing degree-fifty-seven polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `22 * 10^-90`.
-/



namespace SafeAgents.Rough.Cap4.TwoActionFiftySevenM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-seven two-action first coefficient. -/
noncomputable def pairFiftySevenNum (w : ℝ) : ℝ := 1 + 57 * w ^56 - 56 * w ^57

/-- Denominator of the fixed exponent-fifty-seven two-action first coefficient. -/
noncomputable def pairFiftySevenDen (w : ℝ) : ℝ := (1 + w ^56) * (1 + w ^57)

/-- The first coefficient at `pairU 56 w`, as a rational function. -/
noncomputable def pairFiftySevenU (w : ℝ) : ℝ := pairFiftySevenNum w / pairFiftySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftySevenCritical (w : ℝ) : ℝ :=
  3136 * w ^114 - 3249 * w ^113 - 226 * w ^57 - 3249 * w + 3136

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-seven polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-452`. -/
noncomputable def pairFiftySevenShift (y : ℝ) : ℝ :=
    3136 * y ^57 +
    354255 * y ^56 +
    19477584 * y ^55 +
    694580264 * y ^54 +
    18062212896 * y ^53 +
    365123002356 * y ^52 +
    5972753040800 * y ^51 +
    81267757129104 * y ^50 +
    938251656650880 * y ^49 +
    9330349707571970 * y ^48 +
    80856606265659840 * y ^47 +
    616294279215064800 * y ^46 +
    4162506253133388160 * y ^45 +
    25064545957460365104 * y ^44 +
    135231968886762900096 * y ^43 +
    656468632896853073984 * y ^42 +
    2877105424036245682560 * y ^41 +
    11416661072786473791651 * y ^40 +
    41112990302000293084464 * y ^39 +
    134617359151457375048856 * y ^38 +
    401387417870953986632160 * y ^37 +
    1091130651841230593693100 * y ^36 +
    2706539693666627758364640 * y ^35 +
    6129516365068539335119920 * y ^34 +
    12677823883442181459905280 * y ^33 +
    23949201679814995914102318 * y ^32 +
    41312219206389177515898240 * y ^31 +
    65045098738420215497971392 * y ^30 +
    93411622529009153291204352 * y ^29 +
    122245312136177794995887328 * y ^28 +
    145610658870520866031097088 * y ^27 +
    157635457274492646077059200 * y ^26 +
    154833049145168332369022592 * y ^25 +
    137702688120742353677310970 * y ^24 +
    110629347288819393598243680 * y ^23 +
    80070891219530120541386160 * y ^22 +
    52049105403473850087371200 * y ^21 +
    30279918751615530354882840 * y ^20 +
    15701941247375144826687168 * y ^19 +
    7224682368806512505726432 * y ^18 +
    2934117577661951895959808 * y ^17 +
    1045503024052562889757020 * y ^16 +
    324613145496132202390912 * y ^15 +
    87123271845307432582848 * y ^14 +
    20025902558544365774592 * y ^13 +
    3899379174662097366240 * y ^12 +
    634905700080667142400 * y ^11 +
    85104381074642616960 * y ^10 +
    9213579717482676480 * y ^9 +
    786650500432393695 * y ^8 +
    51373093905788976 * y ^7 +
    2464132166048280 * y ^6 +
    82034160382944 * y ^5 +
    1741291140204 * y ^4 +
    20404332256 * y ^3 +
    95945136 * y ^2 +
    (-452)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftySevenLower : ℝ :=
  958421509083522614107212723720593722272396337154099396201560948946578817177312375939120793 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftySevenUpper : ℝ :=
  479210754541761307053606361860296861136198168577049698100780474473289408588656187969560397 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000


lemma pairFiftySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftySevenDen w := by
  unfold pairFiftySevenDen
  positivity

lemma pairFiftySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 56 w = pairFiftySevenU w := by
  unfold pairU pairFiftySevenU pairFiftySevenNum pairFiftySevenDen
  norm_num [Real.rpow_natCast]
  have h56 : (1 + w ^ 56 : ℝ) ≠ 0 := by positivity
  have h57 : (1 + w ^ 57 : ℝ) ≠ 0 := by positivity
  field_simp [h56, h57]
  ring

lemma hasDerivAt_pairFiftySevenNum (w : ℝ) :
    HasDerivAt pairFiftySevenNum (3192 * w ^ 55 - 3192 * w ^ 56) w := by
  unfold pairFiftySevenNum
  convert (((hasDerivAt_pow 56 w).const_mul 57).sub
    ((hasDerivAt_pow 57 w).const_mul 56) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftySevenDen (w : ℝ) :
    HasDerivAt pairFiftySevenDen (w ^ 55 * (56 + 57 * w + 113 * w ^ 57)) w := by
  unfold pairFiftySevenDen
  convert ((hasDerivAt_pow 56 w).add_const 1).mul
    ((hasDerivAt_pow 57 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftySevenU
      (w ^ 55 * pairFiftySevenCritical w / (pairFiftySevenDen w) ^ 2) w := by
  have hD := (pairFiftySevenDen_pos hw).ne'
  unfold pairFiftySevenU
  convert (hasDerivAt_pairFiftySevenNum w).div (hasDerivAt_pairFiftySevenDen w) hD using 1
  unfold pairFiftySevenCritical pairFiftySevenNum pairFiftySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftySevenU : ContinuousOn pairFiftySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftySevenU hw.1).continuousAt.continuousWithinAt

lemma pairFiftySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftySevenCritical w = w ^ 57 * pairFiftySevenShift (pairFiftySevenY w) := by
  unfold pairFiftySevenCritical pairFiftySevenShift pairFiftySevenY
  field_simp [hw]
  ring

lemma pairFiftySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftySevenY w = (1 - w) ^ 2 / w := by
  unfold pairFiftySevenY
  field_simp [hw]
  ring

lemma pairFiftySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftySevenY w := by
  rw [pairFiftySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftySevenShift : StrictMonoOn pairFiftySevenShift (Ici 0) := by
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
  unfold pairFiftySevenShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57]

lemma strictAntiOn_pairFiftySevenY : StrictAntiOn pairFiftySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftySevenY a - pairFiftySevenY b := by
    rw [show pairFiftySevenY a - pairFiftySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftySevenCritical r = 0) : pairFiftySevenShift (pairFiftySevenY r) = 0 := by
  have hmul : r ^ 57 * pairFiftySevenShift (pairFiftySevenY r) = 0 := by
    rw [← pairFiftySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 57 hr.ne')

lemma pairFiftySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftySevenCritical r₀ = 0) : 0 < pairFiftySevenCritical w := by
  have hy : pairFiftySevenY r₀ < pairFiftySevenY w :=
    strictAntiOn_pairFiftySevenY hw hr₀ h
  have hs : pairFiftySevenShift (pairFiftySevenY r₀) <
      pairFiftySevenShift (pairFiftySevenY w) :=
    strictMonoOn_pairFiftySevenShift (pairFiftySevenY_nonneg hr₀.1)
      (pairFiftySevenY_nonneg hw.1) hy
  rw [pairFiftySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 57) hs

lemma pairFiftySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftySevenCritical r₀ = 0) : pairFiftySevenCritical w < 0 := by
  have hy : pairFiftySevenY w < pairFiftySevenY r₀ :=
    strictAntiOn_pairFiftySevenY hr₀ hw h
  have hs : pairFiftySevenShift (pairFiftySevenY w) <
      pairFiftySevenShift (pairFiftySevenY r₀) :=
    strictMonoOn_pairFiftySevenShift (pairFiftySevenY_nonneg hw.1)
      (pairFiftySevenY_nonneg hr₀.1) hy
  rw [pairFiftySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 57) hs

lemma deriv_pairFiftySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftySevenCritical r₀ = 0) : 0 < deriv pairFiftySevenU w := by
  rw [(hasDerivAt_pairFiftySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 55)
      (pairFiftySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftySevenDen_pos hw.1.le))

lemma deriv_pairFiftySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftySevenCritical r₀ = 0) : deriv pairFiftySevenU w < 0 := by
  rw [(hasDerivAt_pairFiftySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 55)
      (pairFiftySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftySevenCritical_root :
    ∃ r ∈ Ioo pairFiftySevenLower pairFiftySevenUpper, pairFiftySevenCritical r = 0 := by
  have hcont : ContinuousOn pairFiftySevenCritical (Icc pairFiftySevenLower pairFiftySevenUpper) := by
    unfold pairFiftySevenCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftySevenCritical pairFiftySevenLower := by
    norm_num [pairFiftySevenCritical, pairFiftySevenLower]
  have hupneg : pairFiftySevenCritical pairFiftySevenUpper < 0 := by
    norm_num [pairFiftySevenCritical, pairFiftySevenUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftySevenCritical pairFiftySevenLower)
      (-pairFiftySevenCritical pairFiftySevenUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftySevenLower, pairFiftySevenUpper] : pairFiftySevenLower ≤ pairFiftySevenUpper)
    hcont.neg hzero
  have hroot : pairFiftySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftySevenLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftySevenUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftySevenLower pairFiftySevenUpper,
      pairFiftySevenCritical r₀ = 0 ∧
      IsMaxOn pairFiftySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftySevenU w < pairFiftySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftySevenLower] : (0 : ℝ) < pairFiftySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftySevenCapU : ℝ :=
  pairFiftySevenNum pairFiftySevenUpper / pairFiftySevenDen pairFiftySevenLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftySevenWitnessValue : ℝ :=
  2 * pairFiftySevenU pairFiftySevenLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftySevenCap : ℝ := 2 * pairFiftySevenCapU - 1

lemma monotoneOn_pairFiftySevenNum : MonotoneOn pairFiftySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftySevenNum w).deriv]
    have hw56 : w ^ 56 = w ^ 55 * w := by rw [pow_succ]
    rw [hw56]
    have h := mul_nonneg (pow_nonneg hw.1.le 55) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftySevenDen a ≤ pairFiftySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftySevenDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftySevenLower pairFiftySevenUpper,
      pairFiftySevenCritical r₀ = 0 ∧
      IsMaxOn pairFiftySevenU (Icc 0 1) r₀ ∧
      pairFiftySevenWitnessValue < 2 * pairFiftySevenU r₀ - 1 ∧
      2 * pairFiftySevenU r₀ - 1 ≤ pairFiftySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftySevenLower] : (0 : ℝ) ≤ pairFiftySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftySevenUpper] : pairFiftySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftySevenLower
      (by constructor <;> norm_num [pairFiftySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftySevenWitnessValue]
    linarith
  · have hN : pairFiftySevenNum r₀ ≤ pairFiftySevenNum pairFiftySevenUpper :=
      monotoneOn_pairFiftySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftySevenUpper]) hr₀.2.le
    have hD : pairFiftySevenDen pairFiftySevenLower ≤ pairFiftySevenDen r₀ :=
      pairFiftySevenDen_mono (by norm_num [pairFiftySevenLower]) hr₀.1.le
    have hDr : 0 < pairFiftySevenDen r₀ := pairFiftySevenDen_pos hr₀0
    have hDl : 0 < pairFiftySevenDen pairFiftySevenLower :=
      pairFiftySevenDen_pos (by norm_num [pairFiftySevenLower])
    have hU0 : (0 : ℝ) ≤ pairFiftySevenUpper := by norm_num [pairFiftySevenUpper]
    have hU1 : pairFiftySevenUpper ≤ 1 := by norm_num [pairFiftySevenUpper]
    have hNu : 0 ≤ pairFiftySevenNum pairFiftySevenUpper := by
      have hw56 : 0 ≤ pairFiftySevenUpper ^ 56 := pow_nonneg hU0 56
      have hlin : 0 ≤ 57 - 56 * pairFiftySevenUpper := by nlinarith
      have hprod : 0 ≤ pairFiftySevenUpper ^ 56 * (57 - 56 * pairFiftySevenUpper) :=
        mul_nonneg hw56 hlin
      have hid : pairFiftySevenNum pairFiftySevenUpper =
          1 + pairFiftySevenUpper ^ 56 * (57 - 56 * pairFiftySevenUpper) := by
        unfold pairFiftySevenNum
        ring
      linarith

    have hvalue : pairFiftySevenU r₀ ≤ pairFiftySevenCapU := by
      unfold pairFiftySevenU pairFiftySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftySevenCap]
    linarith

lemma pairFiftySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftySevenU w ≤ pairFiftySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftySeven_maximizer_value_bounds
  have h := hmax hw
  change pairFiftySevenU w ≤ pairFiftySevenU r₀ at h
  dsimp [pairFiftySevenCap] at hup
  dsimp [pairFiftySevenCapU] at hup ⊢
  linarith

lemma one_le_pairFiftySevenCap : (1 : ℝ) ≤ pairFiftySevenCap := by
  norm_num [pairFiftySevenCap, pairFiftySevenCapU, pairFiftySevenNum, pairFiftySevenDen,
    pairFiftySevenLower, pairFiftySevenUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftySevenU w) : pairValue 56 w = 2 * pairFiftySevenU w - 1 := by
  have hlower := pairU_lower (s := 56) (w := w) (by norm_num) hw hw1
  rw [pairFiftySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftySevenU w ≤ 1) : pairValue 56 w = 1 := by
  have hlower := pairU_lower (s := 56) (w := w) (by norm_num) hw hw1
  rw [pairFiftySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-seven two-action scalar value is at most the cap. -/
lemma pairValue_fiftySeven_le_pairFiftySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 56 w ≤ pairFiftySevenCap := by
  have huCap : pairFiftySevenU w ≤ pairFiftySevenCapU :=
    pairFiftySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftySevenU w
  · rw [pairValue_fiftySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftySevenCap]
    linarith
  · rw [pairValue_fiftySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftySevenCap

lemma one_le_pairFiftySevenU_lower : 1 ≤ pairFiftySevenU pairFiftySevenLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftySevenLower := by norm_num [pairFiftySevenLower]
  have hLle : pairFiftySevenLower ≤ 24 / 25 := by norm_num [pairFiftySevenLower]
  have hL57 : pairFiftySevenLower ^ 57 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 56 - 57 * pairFiftySevenLower - pairFiftySevenLower ^ 57 := by
    nlinarith [hLle, hL57]
  have hnon : 0 ≤ pairFiftySevenLower ^ 56 *
      (56 - 57 * pairFiftySevenLower - pairFiftySevenLower ^ 57) :=
    mul_nonneg (pow_nonneg hL0 56) hpos
  have hden : 0 < pairFiftySevenDen pairFiftySevenLower := pairFiftySevenDen_pos hL0
  rw [pairFiftySevenU, le_div_iff₀ hden]
  unfold pairFiftySevenNum pairFiftySevenDen
  have hid : (1 + 57 * pairFiftySevenLower ^ 56 - 56 * pairFiftySevenLower ^ 57) -
      (1 + pairFiftySevenLower ^ 56) * (1 + pairFiftySevenLower ^ 57) =
      pairFiftySevenLower ^ 56 *
        (56 - 57 * pairFiftySevenLower - pairFiftySevenLower ^ 57) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftySeven_lower_eq_witness :
    pairValue 56 pairFiftySevenLower = pairFiftySevenWitnessValue := by
  rw [pairValue_fiftySeven_eq_two_mul_sub_one
    (by norm_num [pairFiftySevenLower]) (by norm_num [pairFiftySevenLower])
    one_le_pairFiftySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftySevenWitnessValue_le_sharpMenuConstant :
    pairFiftySevenWitnessValue ≤ sharpMenuConstant 2 57 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 57) (w := pairFiftySevenLower)
    (by norm_num) (by norm_num [pairFiftySevenLower]) (by norm_num [pairFiftySevenLower])
  have hsub : (57 : ℝ) - 1 = 56 := by norm_num
  rw [hsub, pairValue_fiftySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftySeven_le_pairFiftySevenCap :
    sharpMenuConstant 2 57 ≤ pairFiftySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 57)]
  apply csSup_le (fixedPairValueSet_nonempty 57)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (57 : ℝ) - 1 = 56 := by norm_num
  rw [hsub]
  exact pairValue_fiftySeven_le_pairFiftySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-seven menus. -/
lemma universalMenuBound_two_fiftySeven_pairFiftySevenCap :
    UniversalMenuBound 2 57 pairFiftySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftySeven_le_pairFiftySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftySeven_pairFiftySevenCap :
    MenuMeanBound (Fin 2) 2 57 pairFiftySevenCap :=
  universalMenuBound_two_fiftySeven_pairFiftySevenCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-seven sharp constant. -/
theorem sharpMenuConstant_two_fiftySeven_bracket :
    pairFiftySevenWitnessValue ≤ sharpMenuConstant 2 57 ∧
      sharpMenuConstant 2 57 ≤ pairFiftySevenCap :=
  ⟨pairFiftySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftySeven_le_pairFiftySevenCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftySevenCompactWitness : ℝ :=
  23993297692401545285561463196699927171275459846551753829459962533457031617272648904216187 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftySevenCompactCap : ℝ :=
  299916221155019316069518289958749089640943248081896922868249531668212895215908111302702343 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftySevenCompactWitness_le_witness :
    pairFiftySevenCompactWitness ≤ pairFiftySevenWitnessValue := by
  norm_num [pairFiftySevenCompactWitness, pairFiftySevenWitnessValue, pairFiftySevenU,
    pairFiftySevenNum, pairFiftySevenDen, pairFiftySevenLower]

lemma pairFiftySevenCap_le_compactCap :
    pairFiftySevenCap ≤ pairFiftySevenCompactCap := by
  norm_num [pairFiftySevenCompactCap, pairFiftySevenCap, pairFiftySevenCapU,
    pairFiftySevenNum, pairFiftySevenDen, pairFiftySevenLower, pairFiftySevenUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftySeven_compact_bracket :
    pairFiftySevenCompactWitness ≤ sharpMenuConstant 2 57 ∧
      sharpMenuConstant 2 57 ≤ pairFiftySevenCompactCap := by
  constructor
  · exact pairFiftySevenCompactWitness_le_witness.trans
      pairFiftySevenWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftySeven_le_pairFiftySevenCap.trans
      pairFiftySevenCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftySeven_compactCap :
    UniversalMenuBound 2 57 pairFiftySevenCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftySeven_le_pairFiftySevenCap.trans
      pairFiftySevenCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftySeven_compactCap :
    MenuMeanBound (Fin 2) 2 57 pairFiftySevenCompactCap :=
  universalMenuBound_two_fiftySeven_compactCap (Fin 2)

/-- The compact rational bracket has width `22 * 10⁻^90`. -/
lemma pairFiftySeven_compact_bracket_width :
    pairFiftySevenCompactCap - pairFiftySevenCompactWitness =
      22 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftySevenCompactCap, pairFiftySevenCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^87`. -/
lemma pairFiftySeven_compact_bracket_width_certificate_1e87 :
    0 < pairFiftySevenCompactCap - pairFiftySevenCompactWitness ∧
      pairFiftySevenCompactCap - pairFiftySevenCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftySeven_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftySevenM9
