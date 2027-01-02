import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-seventy-two bracket

At exponent seventy-two the fixed-pair scalar value is `pairValue 71 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 72*w^71 - 71*w^72) / ((1 + w^71) * (1 + w^72))`.
The derivative numerator is `w^70 * Q w`, where
`Q w = 5041*w^144 - 5184*w^143 - 286*w^72 - 5184*w + 5041`.
With `y = w + 1/w - 2`, the identity `Q w = w^72 * pairSeventyTwoShift y`
reduces the sign classification to a strictly increasing degree-seventy-two
polynomial and a strictly decreasing change of variables.
The compact rational bracket has width exactly `10^-100`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionSeventyTwoM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-seventy-two two-action first coefficient. -/
noncomputable def pairSeventyTwoNum (w : ℝ) : ℝ := 1 + 72 * w ^71 - 71 * w ^72

/-- Denominator of the fixed exponent-seventy-two two-action first coefficient. -/
noncomputable def pairSeventyTwoDen (w : ℝ) : ℝ := (1 + w ^71) * (1 + w ^72)

/-- The first coefficient at `pairU 71 w`, as a rational function. -/
noncomputable def pairSeventyTwoU (w : ℝ) : ℝ := pairSeventyTwoNum w / pairSeventyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairSeventyTwoCritical (w : ℝ) : ℝ :=
  5041 * w ^144 - 5184 * w ^143 - 286 * w ^72 - 5184 * w + 5041

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairSeventyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-seventy-two polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-572`. -/
noncomputable def pairSeventyTwoShift (y : ℝ) : ℝ :=
    5041 * y ^72 +
    720720 * y ^71 +
    50440104 * y ^70 +
    2303187744 * y ^69 +
    77164952436 * y ^68 +
    2022613081632 * y ^67 +
    43188374108880 * y ^66 +
    772399084773888 * y ^65 +
    11806240698125874 * y ^64 +
    156613485810386176 * y ^63 +
    1824719942909635200 * y ^62 +
    18852884818627392000 * y ^61 +
    174088961576145844800 * y ^60 +
    1446068012594795251200 * y ^59 +
    10863898632597981484800 * y ^58 +
    74157226192397625076800 * y ^57 +
    461729614819808434188375 * y ^56 +
    2631118061775336189685200 * y ^55 +
    13761288845402245995549416 * y ^54 +
    66224521916490649691494944 * y ^53 +
    293863550464802904036767316 * y ^52 +
    1204583716986946743522160800 * y ^51 +
    4568530812679013840995490064 * y ^50 +
    16052690344462195927544046720 * y ^49 +
    52317147361399311543679857330 * y ^48 +
    158298519012291663749041281984 * y ^47 +
    445023685749116839623784051680 * y ^46 +
    1163136689882437008503860391296 * y ^45 +
    2827633893959682233476740786096 * y ^44 +
    6395920974342096410605895927424 * y ^43 +
    13463418143138570833141544236608 * y ^42 +
    26376011940531110444156133083520 * y ^41 +
    48088326161678616182666922872247 * y ^40 +
    81577257971242046072114771469936 * y ^39 +
    128726257710720524059402169636664 * y ^38 +
    188864779652794591284064959312480 * y ^37 +
    257504499026147119635385383186300 * y ^36 +
    326046054977318995917440538215520 * y ^35 +
    383078878835580677865847319668080 * y ^34 +
    417263133578364848091996984856320 * y ^33 +
    420902792282969820598867407585270 * y ^32 +
    392715337271470892917719578697600 * y ^31 +
    338458531834515044738563947449280 * y ^30 +
    269029748800618534358351711877888 * y ^29 +
    196888802287819851222412358205792 * y ^28 +
    132416690074818289123127417864448 * y ^27 +
    81667535900193502282175695171200 * y ^26 +
    46081341533470886819644668849792 * y ^25 +
    23727006537016488233616384225930 * y ^24 +
    11116113089214468311756389415520 * y ^23 +
    4723533098613420699042524417328 * y ^22 +
    1814014659720008111595919335360 * y ^21 +
    627123115349949549822435427032 * y ^20 +
    194302295917759939964845931712 * y ^19 +
    53685364093798239296247138528 * y ^18 +
    13153827663234959944243343616 * y ^17 +
    2839938931294185856188622140 * y ^16 +
    536394286383974611325276544 * y ^15 +
    87896542726785755637335232 * y ^14 +
    12376566642102818264448768 * y ^13 +
    1480797381041418182577120 * y ^12 +
    148558786364520162259200 * y ^11 +
    12300028548460271498880 * y ^10 +
    824340537639312728320 * y ^9 +
    43654505330879347905 * y ^8 +
    1771273250957065680 * y ^7 +
    52861690225991400 * y ^6 +
    1096267574207520 * y ^5 +
    14509423776276 * y ^4 +
    106087965984 * y ^3 +
    311412816 * y ^2 +
    (-572)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairSeventyTwoLower : ℝ :=
  966998831884512472557168505256988630834168315321056862329315858976402363340521341508142812882443253895072 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairSeventyTwoUpper : ℝ :=
  966998831884512472557168505256988630834168315321056862329315858976402363340521341508142812882443253895073 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairSeventyTwoDen w := by
  unfold pairSeventyTwoDen
  positivity

lemma pairSeventyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 71 w = pairSeventyTwoU w := by
  unfold pairU pairSeventyTwoU pairSeventyTwoNum pairSeventyTwoDen
  norm_num [Real.rpow_natCast]
  have h71 : (1 + w ^ 71 : ℝ) ≠ 0 := by positivity
  have h72 : (1 + w ^ 72 : ℝ) ≠ 0 := by positivity
  field_simp [h71, h72]
  ring

lemma hasDerivAt_pairSeventyTwoNum (w : ℝ) :
    HasDerivAt pairSeventyTwoNum (5112 * w ^ 70 - 5112 * w ^ 71) w := by
  unfold pairSeventyTwoNum
  convert (((hasDerivAt_pow 71 w).const_mul 72).sub
    ((hasDerivAt_pow 72 w).const_mul 71) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairSeventyTwoDen (w : ℝ) :
    HasDerivAt pairSeventyTwoDen (w ^ 70 * (71 + 72 * w + 143 * w ^ 72)) w := by
  unfold pairSeventyTwoDen
  convert ((hasDerivAt_pow 71 w).add_const 1).mul
    ((hasDerivAt_pow 72 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairSeventyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairSeventyTwoU
      (w ^ 70 * pairSeventyTwoCritical w / (pairSeventyTwoDen w) ^ 2) w := by
  have hD := (pairSeventyTwoDen_pos hw).ne'
  unfold pairSeventyTwoU
  convert (hasDerivAt_pairSeventyTwoNum w).div (hasDerivAt_pairSeventyTwoDen w) hD using 1
  unfold pairSeventyTwoCritical pairSeventyTwoNum pairSeventyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairSeventyTwoU : ContinuousOn pairSeventyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairSeventyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairSeventyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairSeventyTwoCritical w = w ^ 72 * pairSeventyTwoShift (pairSeventyTwoY w) := by
  unfold pairSeventyTwoCritical pairSeventyTwoShift pairSeventyTwoY
  field_simp [hw]
  ring

lemma pairSeventyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairSeventyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairSeventyTwoY
  field_simp [hw]
  ring

lemma pairSeventyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairSeventyTwoY w := by
  rw [pairSeventyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairSeventyTwoShift : StrictMonoOn pairSeventyTwoShift (Ici 0) := by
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
  have h63 : a ^63 < b ^63 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h64 : a ^64 < b ^64 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h65 : a ^65 < b ^65 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h66 : a ^66 < b ^66 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h67 : a ^67 < b ^67 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h68 : a ^68 < b ^68 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h69 : a ^69 < b ^69 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h70 : a ^70 < b ^70 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h71 : a ^71 < b ^71 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h72 : a ^72 < b ^72 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairSeventyTwoShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72]
lemma strictAntiOn_pairSeventyTwoY : StrictAntiOn pairSeventyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairSeventyTwoY a - pairSeventyTwoY b := by
    rw [show pairSeventyTwoY a - pairSeventyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairSeventyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairSeventyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairSeventyTwoCritical r = 0) : pairSeventyTwoShift (pairSeventyTwoY r) = 0 := by
  have hmul : r ^ 72 * pairSeventyTwoShift (pairSeventyTwoY r) = 0 := by
    rw [← pairSeventyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 72 hr.ne')

lemma pairSeventyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyTwoCritical r₀ = 0) : 0 < pairSeventyTwoCritical w := by
  have hy : pairSeventyTwoY r₀ < pairSeventyTwoY w :=
    strictAntiOn_pairSeventyTwoY hw hr₀ h
  have hs : pairSeventyTwoShift (pairSeventyTwoY r₀) <
      pairSeventyTwoShift (pairSeventyTwoY w) :=
    strictMonoOn_pairSeventyTwoShift (pairSeventyTwoY_nonneg hr₀.1)
      (pairSeventyTwoY_nonneg hw.1) hy
  rw [pairSeventyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 72) hs

lemma pairSeventyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyTwoCritical r₀ = 0) : pairSeventyTwoCritical w < 0 := by
  have hy : pairSeventyTwoY w < pairSeventyTwoY r₀ :=
    strictAntiOn_pairSeventyTwoY hr₀ hw h
  have hs : pairSeventyTwoShift (pairSeventyTwoY w) <
      pairSeventyTwoShift (pairSeventyTwoY r₀) :=
    strictMonoOn_pairSeventyTwoShift (pairSeventyTwoY_nonneg hw.1)
      (pairSeventyTwoY_nonneg hr₀.1) hy
  rw [pairSeventyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairSeventyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 72) hs

lemma deriv_pairSeventyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairSeventyTwoCritical r₀ = 0) : 0 < deriv pairSeventyTwoU w := by
  rw [(hasDerivAt_pairSeventyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 70)
      (pairSeventyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyTwoDen_pos hw.1.le))

lemma deriv_pairSeventyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairSeventyTwoCritical r₀ = 0) : deriv pairSeventyTwoU w < 0 := by
  rw [(hasDerivAt_pairSeventyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 70)
      (pairSeventyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairSeventyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairSeventyTwoCritical_root :
    ∃ r ∈ Ioo pairSeventyTwoLower pairSeventyTwoUpper, pairSeventyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairSeventyTwoCritical (Icc pairSeventyTwoLower pairSeventyTwoUpper) := by
    unfold pairSeventyTwoCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairSeventyTwoCritical pairSeventyTwoLower := by
    norm_num [pairSeventyTwoCritical, pairSeventyTwoLower]
  have hupneg : pairSeventyTwoCritical pairSeventyTwoUpper < 0 := by
    norm_num [pairSeventyTwoCritical, pairSeventyTwoUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairSeventyTwoCritical pairSeventyTwoLower)
      (-pairSeventyTwoCritical pairSeventyTwoUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairSeventyTwoLower, pairSeventyTwoUpper] : pairSeventyTwoLower ≤ pairSeventyTwoUpper)
    hcont.neg hzero
  have hroot : pairSeventyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairSeventyTwoLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairSeventyTwoUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairSeventyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairSeventyTwoLower pairSeventyTwoUpper,
      pairSeventyTwoCritical r₀ = 0 ∧
      IsMaxOn pairSeventyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairSeventyTwoU w < pairSeventyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairSeventyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairSeventyTwoLower] : (0 : ℝ) < pairSeventyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairSeventyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairSeventyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairSeventyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairSeventyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairSeventyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairSeventyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairSeventyTwoCapU : ℝ :=
  pairSeventyTwoNum pairSeventyTwoUpper / pairSeventyTwoDen pairSeventyTwoLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairSeventyTwoWitnessValue : ℝ :=
  2 * pairSeventyTwoU pairSeventyTwoLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairSeventyTwoCap : ℝ := 2 * pairSeventyTwoCapU - 1

lemma monotoneOn_pairSeventyTwoNum : MonotoneOn pairSeventyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairSeventyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairSeventyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairSeventyTwoNum w).deriv]
    have hw70 : w ^ 71 = w ^ 70 * w := by rw [pow_succ]
    rw [hw70]
    have hfac : (5112 : ℝ) * w ^ 70 - 5112 * (w ^ 70 * w) =
        5112 * (w ^ 70 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 70) (sub_nonneg.mpr hw.2.le))

lemma pairSeventyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSeventyTwoDen a ≤ pairSeventyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairSeventyTwoDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairSeventyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairSeventyTwoLower pairSeventyTwoUpper,
      pairSeventyTwoCritical r₀ = 0 ∧
      IsMaxOn pairSeventyTwoU (Icc 0 1) r₀ ∧
      pairSeventyTwoWitnessValue < 2 * pairSeventyTwoU r₀ - 1 ∧
      2 * pairSeventyTwoU r₀ - 1 ≤ pairSeventyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairSeventyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairSeventyTwoLower] : (0 : ℝ) ≤ pairSeventyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairSeventyTwoUpper] : pairSeventyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairSeventyTwoLower
      (by constructor <;> norm_num [pairSeventyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairSeventyTwoWitnessValue]
    linarith
  · have hN : pairSeventyTwoNum r₀ ≤ pairSeventyTwoNum pairSeventyTwoUpper :=
      monotoneOn_pairSeventyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairSeventyTwoUpper]) hr₀.2.le
    have hD : pairSeventyTwoDen pairSeventyTwoLower ≤ pairSeventyTwoDen r₀ :=
      pairSeventyTwoDen_mono (by norm_num [pairSeventyTwoLower]) hr₀.1.le
    have hDr : 0 < pairSeventyTwoDen r₀ := pairSeventyTwoDen_pos hr₀0
    have hDl : 0 < pairSeventyTwoDen pairSeventyTwoLower :=
      pairSeventyTwoDen_pos (by norm_num [pairSeventyTwoLower])
    have hU0 : (0 : ℝ) ≤ pairSeventyTwoUpper := by norm_num [pairSeventyTwoUpper]
    have hU1 : pairSeventyTwoUpper ≤ 1 := by norm_num [pairSeventyTwoUpper]
    have hNu : 0 ≤ pairSeventyTwoNum pairSeventyTwoUpper := by
      have hw71 : 0 ≤ pairSeventyTwoUpper ^ 71 := pow_nonneg hU0 71
      have hlin : 0 ≤ 72 - 71 * pairSeventyTwoUpper := by nlinarith
      have hprod : 0 ≤ pairSeventyTwoUpper ^ 71 * (72 - 71 * pairSeventyTwoUpper) :=
        mul_nonneg hw71 hlin
      have hid : pairSeventyTwoNum pairSeventyTwoUpper =
          1 + pairSeventyTwoUpper ^ 71 * (72 - 71 * pairSeventyTwoUpper) := by
        unfold pairSeventyTwoNum
        ring
      linarith

    have hvalue : pairSeventyTwoU r₀ ≤ pairSeventyTwoCapU := by
      unfold pairSeventyTwoU pairSeventyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairSeventyTwoCap]
    linarith

lemma pairSeventyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairSeventyTwoU w ≤ pairSeventyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairSeventyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairSeventyTwoU w ≤ pairSeventyTwoU r₀ at h
  dsimp [pairSeventyTwoCap] at hup
  dsimp [pairSeventyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairSeventyTwoCap : (1 : ℝ) ≤ pairSeventyTwoCap := by
  norm_num [pairSeventyTwoCap, pairSeventyTwoCapU, pairSeventyTwoNum, pairSeventyTwoDen,
    pairSeventyTwoLower, pairSeventyTwoUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_seventyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairSeventyTwoU w) : pairValue 71 w = 2 * pairSeventyTwoU w - 1 := by
  have hlower := pairU_lower (s := 71) (w := w) (by norm_num) hw hw1
  rw [pairSeventyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairSeventyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_seventyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairSeventyTwoU w ≤ 1) : pairValue 71 w = 1 := by
  have hlower := pairU_lower (s := 71) (w := w) (by norm_num) hw hw1
  rw [pairSeventyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairSeventyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairSeventyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-seventy-two two-action scalar value is at most the cap. -/
lemma pairValue_seventyTwo_le_pairSeventyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 71 w ≤ pairSeventyTwoCap := by
  have huCap : pairSeventyTwoU w ≤ pairSeventyTwoCapU :=
    pairSeventyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairSeventyTwoU w
  · rw [pairValue_seventyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairSeventyTwoCap]
    linarith
  · rw [pairValue_seventyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairSeventyTwoCap

lemma one_le_pairSeventyTwoU_lower : 1 ≤ pairSeventyTwoU pairSeventyTwoLower := by
  have hL0 : (0 : ℝ) ≤ pairSeventyTwoLower := by norm_num [pairSeventyTwoLower]
  have hLle : pairSeventyTwoLower ≤ 97 / 100 := by norm_num [pairSeventyTwoLower]
  have hL72 : pairSeventyTwoLower ^ 72 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 71 - 72 * pairSeventyTwoLower - pairSeventyTwoLower ^ 72 := by
    nlinarith [hLle, hL72]
  have hnon : 0 ≤ pairSeventyTwoLower ^ 71 *
      (71 - 72 * pairSeventyTwoLower - pairSeventyTwoLower ^ 72) :=
    mul_nonneg (pow_nonneg hL0 71) hpos
  have hden : 0 < pairSeventyTwoDen pairSeventyTwoLower := pairSeventyTwoDen_pos hL0
  rw [pairSeventyTwoU, le_div_iff₀ hden]
  unfold pairSeventyTwoNum pairSeventyTwoDen
  have hid : (1 + 72 * pairSeventyTwoLower ^ 71 - 71 * pairSeventyTwoLower ^ 72) -
      (1 + pairSeventyTwoLower ^ 71) * (1 + pairSeventyTwoLower ^ 72) =
      pairSeventyTwoLower ^ 71 *
        (71 - 72 * pairSeventyTwoLower - pairSeventyTwoLower ^ 72) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_seventyTwo_lower_eq_witness :
    pairValue 71 pairSeventyTwoLower = pairSeventyTwoWitnessValue := by
  rw [pairValue_seventyTwo_eq_two_mul_sub_one
    (by norm_num [pairSeventyTwoLower]) (by norm_num [pairSeventyTwoLower])
    one_le_pairSeventyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairSeventyTwoWitnessValue_le_sharpMenuConstant :
    pairSeventyTwoWitnessValue ≤ sharpMenuConstant 2 72 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 72) (w := pairSeventyTwoLower)
    (by norm_num) (by norm_num [pairSeventyTwoLower]) (by norm_num [pairSeventyTwoLower])
  have hsub : (72 : ℝ) - 1 = 71 := by norm_num
  rw [hsub, pairValue_seventyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_seventyTwo_le_pairSeventyTwoCap :
    sharpMenuConstant 2 72 ≤ pairSeventyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 72)]
  apply csSup_le (fixedPairValueSet_nonempty 72)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (72 : ℝ) - 1 = 71 := by norm_num
  rw [hsub]
  exact pairValue_seventyTwo_le_pairSeventyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-seventy-two menus. -/
lemma universalMenuBound_two_seventyTwo_pairSeventyTwoCap :
    UniversalMenuBound 2 72 pairSeventyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_seventyTwo_le_pairSeventyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyTwo_pairSeventyTwoCap :
    MenuMeanBound (Fin 2) 2 72 pairSeventyTwoCap :=
  universalMenuBound_two_seventyTwo_pairSeventyTwoCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-seventy-two sharp constant. -/
theorem sharpMenuConstant_two_seventyTwo_bracket :
    pairSeventyTwoWitnessValue ≤ sharpMenuConstant 2 72 ∧
      sharpMenuConstant 2 72 ≤ pairSeventyTwoCap :=
  ⟨pairSeventyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_seventyTwo_le_pairSeventyTwoCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairSeventyTwoCompactWitness : ℝ :=
  11996700508270902257925587656995595418782952972005551448591994162655353720111208466995345077120642500 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairSeventyTwoCompactCap : ℝ :=
  11996700508270902257925587656995595418782952972005551448591994162655353720111208466995345077120642501 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairSeventyTwoCompactWitness_le_witness :
    pairSeventyTwoCompactWitness ≤ pairSeventyTwoWitnessValue := by
  norm_num [pairSeventyTwoCompactWitness, pairSeventyTwoWitnessValue, pairSeventyTwoU,
    pairSeventyTwoNum, pairSeventyTwoDen, pairSeventyTwoLower]

lemma pairSeventyTwoCap_le_compactCap :
    pairSeventyTwoCap ≤ pairSeventyTwoCompactCap := by
  norm_num [pairSeventyTwoCompactCap, pairSeventyTwoCap, pairSeventyTwoCapU,
    pairSeventyTwoNum, pairSeventyTwoDen, pairSeventyTwoLower, pairSeventyTwoUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_seventyTwo_compact_bracket :
    pairSeventyTwoCompactWitness ≤ sharpMenuConstant 2 72 ∧
      sharpMenuConstant 2 72 ≤ pairSeventyTwoCompactCap := by
  constructor
  · exact pairSeventyTwoCompactWitness_le_witness.trans
      pairSeventyTwoWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_seventyTwo_le_pairSeventyTwoCap.trans
      pairSeventyTwoCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_seventyTwo_compactCap :
    UniversalMenuBound 2 72 pairSeventyTwoCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_seventyTwo_le_pairSeventyTwoCap.trans
      pairSeventyTwoCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_seventyTwo_compactCap :
    MenuMeanBound (Fin 2) 2 72 pairSeventyTwoCompactCap :=
  universalMenuBound_two_seventyTwo_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairSeventyTwo_compact_bracket_width :
    pairSeventyTwoCompactCap - pairSeventyTwoCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairSeventyTwoCompactCap, pairSeventyTwoCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairSeventyTwo_compact_bracket_width_certificate :
    0 < pairSeventyTwoCompactCap - pairSeventyTwoCompactWitness ∧
      pairSeventyTwoCompactCap - pairSeventyTwoCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairSeventyTwo_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionSeventyTwoM6
