import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-sixty bracket

At exponent sixty the fixed-pair scalar value is `pairValue 59 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 60*w^59 - 59*w^60) / ((1 + w^59) * (1 + w^60))`.
The derivative numerator is `w^58 * Q w`, where
`Q w = 3481*w^120 - 3600*w^119 - 238*w^60 - 3600*w + 3481`.
With `y = w + 1/w - 2`, the identity `Q w = w^60 * pairSixtyShift y`
reduces the sign classification to a strictly increasing degree-sixty polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `23 * 10^-92`.
-/





namespace SafeAgents.Rough.Cap4.TwoActionSixtyM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-sixty two-action first coefficient. -/
noncomputable def pairSixtyNum (w : ℝ) : ℝ := 1 + 60 * w ^59 - 59 * w ^60

/-- Denominator of the fixed exponent-sixty two-action first coefficient. -/
noncomputable def pairSixtyDen (w : ℝ) : ℝ := (1 + w ^59) * (1 + w ^60)

/-- The first coefficient at `pairU 59 w`, as a rational function. -/
noncomputable def pairSixtyU (w : ℝ) : ℝ := pairSixtyNum w / pairSixtyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSixtyCritical (w : ℝ) : ℝ :=
  3481 * w ^120 - 3600 * w ^119 - 238 * w ^60 - 3600 * w + 3481

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSixtyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-sixty polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-476`. -/
noncomputable def pairSixtyShift (y : ℝ) : ℝ :=
    3481 * y ^60 +
    414120 * y ^59 +
    24011820 * y ^58 +
    904304800 * y ^57 +
    24872243550 * y ^56 +
    532613509344 * y ^55 +
    9244507450640 * y ^54 +
    133691169165840 * y ^53 +
    1643432050277325 * y ^52 +
    17433594892623000 * y ^51 +
    161476033662501012 * y ^50 +
    1318171703367355200 * y ^49 +
    9555675460375676450 * y ^48 +
    61896627383763144000 * y ^47 +
    360093378386551068000 * y ^46 +
    1889556661103946493120 * y ^45 +
    8975342023169024308050 * y ^44 +
    38706568737883185862800 * y ^43 +
    151929720210998083123000 * y ^42 +
    543904497720707900145600 * y ^41 +
    1778938551522433497953484 * y ^40 +
    5322940900222117924653120 * y ^39 +
    14586822038291810406109920 * y ^38 +
    36638463110280546114054000 * y ^37 +
    84396128414482734573394125 * y ^36 +
    178343128115068876969391928 * y ^35 +
    345765961055087192869062660 * y ^34 +
    614965000172537842467749760 * y ^33 +
    1003043997411521385275044650 * y ^32 +
    1499545197465055330155350400 * y ^31 +
    2053272386611389993767522112 * y ^30 +
    2572559901922855902799029120 * y ^29 +
    2945810780550055977981923970 * y ^28 +
    3078596394258456434066667600 * y ^27 +
    2931508810343260019396727000 * y ^26 +
    2538566976336432839653916736 * y ^25 +
    1994760278845353504497130300 * y ^24 +
    1418760456273144724072132800 * y ^23 +
    910767278548549842805476000 * y ^22 +
    525998684680664317029292000 * y ^21 +
    272304192490221125388676830 * y ^20 +
    125840191651450070782957200 * y ^19 +
    51670313008537064382846200 * y ^18 +
    18749973184752451903632000 * y ^17 +
    5976553952639844044282700 * y ^16 +
    1661709335220463545285248 * y ^15 +
    399768837346708131906240 * y ^14 +
    82440054837455359443840 * y ^13 +
    14413301840957693173500 * y ^12 +
    2108704642514881164000 * y ^11 +
    254144750828315242896 * y ^10 +
    24753301375050568320 * y ^9 +
    1902323892987884520 * y ^8 +
    111873985375420800 * y ^7 +
    4834061096468800 * y ^6 +
    145021832894064 * y ^5 +
    2774652415065 * y ^4 +
    29311551640 * y ^3 +
    124271700 * y ^2 +
    (-476)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSixtyLower : ℝ :=
  96047600228278176904692974940536983001380804854486642784428707009288224540739299824659678622 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSixtyUpper : ℝ :=
  96047600228278176904692974940536983001380804854486642784428707009288224540739299824659678623 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSixtyDen w := by
  unfold pairSixtyDen
  positivity

lemma pairSixtyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 59 w = pairSixtyU w := by
  unfold pairU pairSixtyU pairSixtyNum pairSixtyDen
  norm_num [Real.rpow_natCast]
  have h58 : (1 + w ^ 59 : ℝ) ≠ 0 := by positivity
  have h59 : (1 + w ^ 60 : ℝ) ≠ 0 := by positivity
  field_simp [h58, h59]
  ring

lemma hasDerivAt_pairSixtyNum (w : ℝ) :
    HasDerivAt pairSixtyNum (3540 * w ^ 58 - 3540 * w ^ 59) w := by
  unfold pairSixtyNum
  convert (((hasDerivAt_pow 59 w).const_mul 60).sub
    ((hasDerivAt_pow 60 w).const_mul 59) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSixtyDen (w : ℝ) :
    HasDerivAt pairSixtyDen (w ^ 58 * (59 + 60 * w + 119 * w ^ 60)) w := by
  unfold pairSixtyDen
  convert ((hasDerivAt_pow 59 w).add_const 1).mul
    ((hasDerivAt_pow 60 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSixtyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSixtyU
      (w ^ 58 * pairSixtyCritical w / (pairSixtyDen w) ^ 2) w := by
  have hD := (pairSixtyDen_pos hw).ne'
  unfold pairSixtyU
  convert (hasDerivAt_pairSixtyNum w).div (hasDerivAt_pairSixtyDen w) hD using 1
  unfold pairSixtyCritical pairSixtyNum pairSixtyDen
  field_simp [hD]
  ring

lemma continuousOn_pairSixtyU : ContinuousOn pairSixtyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSixtyU hw.1).continuousAt.continuousWithinAt

lemma pairSixtyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSixtyCritical w = w ^ 60 * pairSixtyShift (pairSixtyY w) := by
  unfold pairSixtyCritical pairSixtyShift pairSixtyY
  field_simp [hw]
  ring

lemma pairSixtyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSixtyY w = (1 - w) ^ 2 / w := by
  unfold pairSixtyY
  field_simp [hw]
  ring

lemma pairSixtyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSixtyY w := by
  rw [pairSixtyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSixtyShift : StrictMonoOn pairSixtyShift (Ici 0) := by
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
  unfold pairSixtyShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60]

lemma strictAntiOn_pairSixtyY : StrictAntiOn pairSixtyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSixtyY a - pairSixtyY b := by
    rw [show pairSixtyY a - pairSixtyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSixtyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSixtyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSixtyCritical r = 0) : pairSixtyShift (pairSixtyY r) = 0 := by
  have hmul : r ^ 60 * pairSixtyShift (pairSixtyY r) = 0 := by
    rw [← pairSixtyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 60 hr.ne')

lemma pairSixtyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyCritical r₀ = 0) : 0 < pairSixtyCritical w := by
  have hy : pairSixtyY r₀ < pairSixtyY w :=
    strictAntiOn_pairSixtyY hw hr₀ h
  have hs : pairSixtyShift (pairSixtyY r₀) <
      pairSixtyShift (pairSixtyY w) :=
    strictMonoOn_pairSixtyShift (pairSixtyY_nonneg hr₀.1)
      (pairSixtyY_nonneg hw.1) hy
  rw [pairSixtyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 60) hs

lemma pairSixtyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyCritical r₀ = 0) : pairSixtyCritical w < 0 := by
  have hy : pairSixtyY w < pairSixtyY r₀ :=
    strictAntiOn_pairSixtyY hr₀ hw h
  have hs : pairSixtyShift (pairSixtyY w) <
      pairSixtyShift (pairSixtyY r₀) :=
    strictMonoOn_pairSixtyShift (pairSixtyY_nonneg hw.1)
      (pairSixtyY_nonneg hr₀.1) hy
  rw [pairSixtyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSixtyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 60) hs

lemma deriv_pairSixtyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSixtyCritical r₀ = 0) : 0 < deriv pairSixtyU w := by
  rw [(hasDerivAt_pairSixtyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 58)
      (pairSixtyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyDen_pos hw.1.le))

lemma deriv_pairSixtyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSixtyCritical r₀ = 0) : deriv pairSixtyU w < 0 := by
  rw [(hasDerivAt_pairSixtyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 58)
      (pairSixtyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSixtyDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSixtyCritical_root :
    ∃ r ∈ Ioo pairSixtyLower pairSixtyUpper, pairSixtyCritical r = 0 := by
  have hcont : ContinuousOn pairSixtyCritical (Icc pairSixtyLower pairSixtyUpper) := by
    unfold pairSixtyCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSixtyCritical pairSixtyLower := by
    norm_num [pairSixtyCritical, pairSixtyLower]
  have hupneg : pairSixtyCritical pairSixtyUpper < 0 := by
    norm_num [pairSixtyCritical, pairSixtyUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSixtyCritical pairSixtyLower)
      (-pairSixtyCritical pairSixtyUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSixtyLower, pairSixtyUpper] : pairSixtyLower ≤ pairSixtyUpper)
    hcont.neg hzero
  have hroot : pairSixtyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSixtyLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSixtyUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSixty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSixtyLower pairSixtyUpper,
      pairSixtyCritical r₀ = 0 ∧
      IsMaxOn pairSixtyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSixtyU w < pairSixtyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSixtyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSixtyLower] : (0 : ℝ) < pairSixtyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSixtyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSixtyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSixtyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSixtyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSixtyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSixtyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSixtyCapU : ℝ :=
  pairSixtyNum pairSixtyUpper / pairSixtyDen pairSixtyLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSixtyWitnessValue : ℝ :=
  2 * pairSixtyU pairSixtyLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSixtyCap : ℝ := 2 * pairSixtyCapU - 1

lemma monotoneOn_pairSixtyNum : MonotoneOn pairSixtyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSixtyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSixtyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSixtyNum w).deriv]
    have hw58 : w ^ 59 = w ^ 58 * w := by rw [pow_succ]
    rw [hw58]
    have h := mul_nonneg (pow_nonneg hw.1.le 58) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairSixtyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSixtyDen a ≤ pairSixtyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSixtyDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSixty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSixtyLower pairSixtyUpper,
      pairSixtyCritical r₀ = 0 ∧
      IsMaxOn pairSixtyU (Icc 0 1) r₀ ∧
      pairSixtyWitnessValue < 2 * pairSixtyU r₀ - 1 ∧
      2 * pairSixtyU r₀ - 1 ≤ pairSixtyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSixty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSixtyLower] : (0 : ℝ) ≤ pairSixtyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSixtyUpper] : pairSixtyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSixtyLower
      (by constructor <;> norm_num [pairSixtyLower]) (ne_of_lt hr₀.1)
    dsimp [pairSixtyWitnessValue]
    linarith
  · have hN : pairSixtyNum r₀ ≤ pairSixtyNum pairSixtyUpper :=
      monotoneOn_pairSixtyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSixtyUpper]) hr₀.2.le
    have hD : pairSixtyDen pairSixtyLower ≤ pairSixtyDen r₀ :=
      pairSixtyDen_mono (by norm_num [pairSixtyLower]) hr₀.1.le
    have hDr : 0 < pairSixtyDen r₀ := pairSixtyDen_pos hr₀0
    have hDl : 0 < pairSixtyDen pairSixtyLower :=
      pairSixtyDen_pos (by norm_num [pairSixtyLower])
    have hU0 : (0 : ℝ) ≤ pairSixtyUpper := by norm_num [pairSixtyUpper]
    have hU1 : pairSixtyUpper ≤ 1 := by norm_num [pairSixtyUpper]
    have hNu : 0 ≤ pairSixtyNum pairSixtyUpper := by
      have hw58 : 0 ≤ pairSixtyUpper ^ 59 := pow_nonneg hU0 59
      have hlin : 0 ≤ 60 - 59 * pairSixtyUpper := by nlinarith
      have hprod : 0 ≤ pairSixtyUpper ^ 59 * (60 - 59 * pairSixtyUpper) :=
        mul_nonneg hw58 hlin
      have hid : pairSixtyNum pairSixtyUpper =
          1 + pairSixtyUpper ^ 59 * (60 - 59 * pairSixtyUpper) := by
        unfold pairSixtyNum
        ring
      linarith

    have hvalue : pairSixtyU r₀ ≤ pairSixtyCapU := by
      unfold pairSixtyU pairSixtyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSixtyCap]
    linarith

lemma pairSixtyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSixtyU w ≤ pairSixtyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSixty_maximizer_value_bounds
  have h := hmax hw
  change pairSixtyU w ≤ pairSixtyU r₀ at h
  dsimp [pairSixtyCap] at hup
  dsimp [pairSixtyCapU] at hup ⊢
  linarith

lemma one_le_pairSixtyCap : (1 : ℝ) ≤ pairSixtyCap := by
  norm_num [pairSixtyCap, pairSixtyCapU, pairSixtyNum, pairSixtyDen,
    pairSixtyLower, pairSixtyUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_sixty_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSixtyU w) : pairValue 59 w = 2 * pairSixtyU w - 1 := by
  have hlower := pairU_lower (s := 59) (w := w) (by norm_num) hw hw1
  rw [pairSixtyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSixtyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_sixty_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSixtyU w ≤ 1) : pairValue 59 w = 1 := by
  have hlower := pairU_lower (s := 59) (w := w) (by norm_num) hw hw1
  rw [pairSixtyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSixtyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSixtyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-sixty two-action scalar value is at most the cap. -/
lemma pairValue_sixty_le_pairSixtyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 59 w ≤ pairSixtyCap := by
  have huCap : pairSixtyU w ≤ pairSixtyCapU :=
    pairSixtyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSixtyU w
  · rw [pairValue_sixty_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSixtyCap]
    linarith
  · rw [pairValue_sixty_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSixtyCap

lemma one_le_pairSixtyU_lower : 1 ≤ pairSixtyU pairSixtyLower := by
  have hL0 : (0 : ℝ) ≤ pairSixtyLower := by norm_num [pairSixtyLower]
  have hLle : pairSixtyLower ≤ 25 / 26 := by norm_num [pairSixtyLower]
  have hL59 : pairSixtyLower ^ 60 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 59 - 60 * pairSixtyLower - pairSixtyLower ^ 60 := by
    nlinarith [hLle, hL59]
  have hnon : 0 ≤ pairSixtyLower ^ 59 *
      (59 - 60 * pairSixtyLower - pairSixtyLower ^ 60) :=
    mul_nonneg (pow_nonneg hL0 59) hpos
  have hden : 0 < pairSixtyDen pairSixtyLower := pairSixtyDen_pos hL0
  rw [pairSixtyU, le_div_iff₀ hden]
  unfold pairSixtyNum pairSixtyDen
  have hid : (1 + 60 * pairSixtyLower ^ 59 - 59 * pairSixtyLower ^ 60) -
      (1 + pairSixtyLower ^ 59) * (1 + pairSixtyLower ^ 60) =
      pairSixtyLower ^ 59 *
        (59 - 60 * pairSixtyLower - pairSixtyLower ^ 60) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_sixty_lower_eq_witness :
    pairValue 59 pairSixtyLower = pairSixtyWitnessValue := by
  rw [pairValue_sixty_eq_two_mul_sub_one
    (by norm_num [pairSixtyLower]) (by norm_num [pairSixtyLower])
    one_le_pairSixtyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSixtyWitnessValue_le_sharpMenuConstant :
    pairSixtyWitnessValue ≤ sharpMenuConstant 2 60 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 60) (w := pairSixtyLower)
    (by norm_num) (by norm_num [pairSixtyLower]) (by norm_num [pairSixtyLower])
  have hsub : (60 : ℝ) - 1 = 59 := by norm_num
  rw [hsub, pairValue_sixty_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_sixty_le_pairSixtyCap :
    sharpMenuConstant 2 60 ≤ pairSixtyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 60)]
  apply csSup_le (fixedPairValueSet_nonempty 60)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (60 : ℝ) - 1 = 59 := by norm_num
  rw [hsub]
  exact pairValue_sixty_le_pairSixtyCap hw hw1

/-- The cap is universally admissible for two-action exponent-sixty menus. -/
lemma universalMenuBound_two_sixty_pairSixtyCap :
    UniversalMenuBound 2 60 pairSixtyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_sixty_le_pairSixtyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixty_pairSixtyCap :
    MenuMeanBound (Fin 2) 2 60 pairSixtyCap :=
  universalMenuBound_two_sixty_pairSixtyCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-sixty sharp constant. -/
theorem sharpMenuConstant_two_sixty_bracket :
    pairSixtyWitnessValue ≤ sharpMenuConstant 2 60 ∧
      sharpMenuConstant 2 60 ≤ pairSixtyCap :=
  ⟨pairSixtyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_sixty_le_pairSixtyCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSixtyCompactWitness : ℝ :=
  119966623678239870479318340362288879517154174852086119837721172037800985650970474189454899683 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSixtyCompactCap : ℝ :=
  119966623678239870479318340362288879517154174852086119837721172037800985650970474189454899706 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSixtyCompactWitness_le_witness :
    pairSixtyCompactWitness ≤ pairSixtyWitnessValue := by
  norm_num [pairSixtyCompactWitness, pairSixtyWitnessValue, pairSixtyU,
    pairSixtyNum, pairSixtyDen, pairSixtyLower]

lemma pairSixtyCap_le_compactCap :
    pairSixtyCap ≤ pairSixtyCompactCap := by
  norm_num [pairSixtyCompactCap, pairSixtyCap, pairSixtyCapU,
    pairSixtyNum, pairSixtyDen, pairSixtyLower, pairSixtyUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_sixty_compact_bracket :
    pairSixtyCompactWitness ≤ sharpMenuConstant 2 60 ∧
      sharpMenuConstant 2 60 ≤ pairSixtyCompactCap := by
  constructor
  · exact pairSixtyCompactWitness_le_witness.trans
      pairSixtyWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_sixty_le_pairSixtyCap.trans
      pairSixtyCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_sixty_compactCap :
    UniversalMenuBound 2 60 pairSixtyCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_sixty_le_pairSixtyCap.trans
      pairSixtyCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_sixty_compactCap :
    MenuMeanBound (Fin 2) 2 60 pairSixtyCompactCap :=
  universalMenuBound_two_sixty_compactCap (Fin 2)

/-- The compact rational bracket has width `23 * 10⁻^92`. -/
lemma pairSixty_compact_bracket_width :
    pairSixtyCompactCap - pairSixtyCompactWitness =
      23 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSixtyCompactCap, pairSixtyCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^89`. -/
lemma pairSixty_compact_bracket_width_certificate_1e89 :
    0 < pairSixtyCompactCap - pairSixtyCompactWitness ∧
      pairSixtyCompactCap - pairSixtyCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSixty_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSixtyM7
