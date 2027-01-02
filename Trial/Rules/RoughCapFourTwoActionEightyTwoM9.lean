import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# An explicit rational two-action exponent-eighty-two bracket

At exponent eighty-two the fixed-pair scalar value is `pairValue 81 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 82*w^81 - 81*w^82) / ((1 + w^81) * (1 + w^82))`.
The derivative numerator is `w^80 * Q w`, where
`Q w = 6561*w^164 - 6724*w^163 - 326*w^82 - 6724*w + 6561`.
With `y = w + 1/w - 2`, the identity `Q w = w^82 * pairEightyTwoShift y`
reduces the sign classification to a strictly increasing degree-eighty-two
polynomial and a strictly decreasing change of variables.
The explicit rational endpoints of the compact bracket differ by exactly `10^-100`.
This is a finite rational bracket, not a claim of optimality beyond these inequalities.
-/

namespace SafeAgents.Rough.Cap4.TwoActionEightyTwoM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-eighty-two two-action first coefficient. -/
noncomputable def pairEightyTwoNum (w : ℝ) : ℝ := 1 + 82 * w ^81 - 81 * w ^82

/-- Denominator of the fixed exponent-eighty-two two-action first coefficient. -/
noncomputable def pairEightyTwoDen (w : ℝ) : ℝ := (1 + w ^81) * (1 + w ^82)

/-- The first coefficient at `pairU 81 w`, as a rational function. -/
noncomputable def pairEightyTwoU (w : ℝ) : ℝ := pairEightyTwoNum w / pairEightyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairEightyTwoCritical (w : ℝ) : ℝ :=
  6561 * w ^164 - 6724 * w ^163 - 326 * w ^82 - 6724 * w + 6561

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairEightyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-eighty-two polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-652`. -/
noncomputable def pairEightyTwoShift (y : ℝ) : ℝ :=
    6561 * y ^82 +
    1069280 * y ^81 +
    85529034 * y ^80 +
    4475658564 * y ^79 +
    172326748671 * y ^78 +
    5206007225016 * y ^77 +
    128503124199450 * y ^76 +
    2664906889991544 * y ^75 +
    47383705714534695 * y ^74 +
    733591817488288080 * y ^73 +
    10009439479957526910 * y ^72 +
    121537893759602884200 * y ^71 +
    1323768431969245170090 * y ^70 +
    13019073137541900770544 * y ^69 +
    116260264377859404361356 * y ^68 +
    947153004992032485067344 * y ^67 +
    7068197636910689752606185 * y ^66 +
    48486267317903783678994816 * y ^65 +
    306670415972452864551573354 * y ^64 +
    1793166512850343529549123616 * y ^63 +
    9715681971695057218668624600 * y ^62 +
    48878049092025270540994776000 * y ^61 +
    228727315071417072747924608400 * y ^60 +
    997163445808771851419839339200 * y ^59 +
    4055599294900182638199946297800 * y ^58 +
    15406533929632506677044942193280 * y ^57 +
    54722885189319439849969479392400 * y ^56 +
    181902381998293924121609777488320 * y ^55 +
    566301718050440133066624364591920 * y ^54 +
    1652266471790977195551187038986880 * y ^53 +
    4520320114626529716168885188645280 * y ^52 +
    11601227902334393824296354949104000 * y ^51 +
    27940251157645979645597096305333020 * y ^50 +
    63161635270031727927252462605462400 * y ^49 +
    134041465882045692101733307435560600 * y ^48 +
    267064379591735413898742197641367700 * y ^47 +
    499545704893647506911760589648415875 * y ^46 +
    877146919396840387177994303291899800 * y ^45 +
    1445529729415568107922088889391526546 * y ^44 +
    2235236576225954355120335500036663704 * y ^43 +
    3241980034168993320620962798664288031 * y ^42 +
    4408594571581361880880692139200401040 * y ^41 +
    5617835107405021737994749755776237134 * y ^40 +
    6704329553738769730654040455909466856 * y ^39 +
    7487885097558084149639148899285882874 * y ^38 +
    7820603766574636674840705217760793840 * y ^37 +
    7631619565972307672241484658336601900 * y ^36 +
    6951244804121763189901205143570737360 * y ^35 +
    5903446874088703297305802897664854155 * y ^34 +
    4669006535099329661387275635280595520 * y ^33 +
    3434353866719357586658704572654681406 * y ^32 +
    2346048182199181653125490789669232080 * y ^31 +
    1485965999810821467726366244105694364 * y ^30 +
    871171407708337516301161779829398624 * y ^29 +
    471836938709659867118551907620575336 * y ^28 +
    235594850055303417875381199415486176 * y ^27 +
    108200751780944846647989144617040900 * y ^26 +
    45592594831867445213182476508344384 * y ^25 +
    17577604808263071550101481604031240 * y ^24 +
    6181705131821557502229442314574560 * y ^23 +
    1976454266551067259649263440824920 * y ^22 +
    572385463610631898372351017134400 * y ^21 +
    149531360574997240905034977472080 * y ^20 +
    35078033458194841475466851858112 * y ^19 +
    7351598938322224860993692946063 * y ^18 +
    1368623461045120077547629973152 * y ^17 +
    224870478457800012741395388630 * y ^16 +
    32369415472864081436074825428 * y ^15 +
    4047966486047023010194673547 * y ^14 +
    435531582359859018815508888 * y ^13 +
    39862401611277419156821410 * y ^12 +
    3062412415719135914736600 * y ^11 +
    194345403305252856127515 * y ^10 +
    9991713614881932735120 * y ^9 +
    406207306465933417830 * y ^8 +
    12661006954782340296 * y ^7 +
    290419346865596130 * y ^6 +
    4631271976594224 * y ^5 +
    47150959037724 * y ^4 +
    265265592336 * y ^3 +
    599244561 * y ^2 +
    (-652)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairEightyTwoLower : ℝ :=
  9709888089966854675389878215627442649615516084666665330216484244396861674307846112787897675541707707634653897 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairEightyTwoUpper : ℝ :=
  9709888089966854675389878215627442649615516084666665330216484244396861674307846112787897675541707707634653898 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairEightyTwoDen w := by
  unfold pairEightyTwoDen
  positivity

lemma pairEightyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 81 w = pairEightyTwoU w := by
  unfold pairU pairEightyTwoU pairEightyTwoNum pairEightyTwoDen
  norm_num [Real.rpow_natCast]
  have h81 : (1 + w ^ 81 : ℝ) ≠ 0 := by positivity
  have h82 : (1 + w ^ 82 : ℝ) ≠ 0 := by positivity
  field_simp [h81, h82]
  ring

lemma hasDerivAt_pairEightyTwoNum (w : ℝ) :
    HasDerivAt pairEightyTwoNum (6642 * w ^ 80 - 6642 * w ^ 81) w := by
  unfold pairEightyTwoNum
  convert (((hasDerivAt_pow 81 w).const_mul 82).sub
    ((hasDerivAt_pow 82 w).const_mul 81) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairEightyTwoDen (w : ℝ) :
    HasDerivAt pairEightyTwoDen (w ^ 80 * (81 + 82 * w + 163 * w ^ 82)) w := by
  unfold pairEightyTwoDen
  convert ((hasDerivAt_pow 81 w).add_const 1).mul
    ((hasDerivAt_pow 82 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairEightyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairEightyTwoU
      (w ^ 80 * pairEightyTwoCritical w / (pairEightyTwoDen w) ^ 2) w := by
  have hD := (pairEightyTwoDen_pos hw).ne'
  unfold pairEightyTwoU
  convert (hasDerivAt_pairEightyTwoNum w).div (hasDerivAt_pairEightyTwoDen w) hD using 1
  unfold pairEightyTwoCritical pairEightyTwoNum pairEightyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairEightyTwoU : ContinuousOn pairEightyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairEightyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairEightyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairEightyTwoCritical w = w ^ 82 * pairEightyTwoShift (pairEightyTwoY w) := by
  unfold pairEightyTwoCritical pairEightyTwoShift pairEightyTwoY
  field_simp [hw]
  ring

lemma pairEightyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairEightyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairEightyTwoY
  field_simp [hw]
  ring

lemma pairEightyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairEightyTwoY w := by
  rw [pairEightyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairEightyTwoShift : StrictMonoOn pairEightyTwoShift (Ici 0) := by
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
  have h73 : a ^73 < b ^73 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h74 : a ^74 < b ^74 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h75 : a ^75 < b ^75 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h76 : a ^76 < b ^76 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h77 : a ^77 < b ^77 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h78 : a ^78 < b ^78 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h79 : a ^79 < b ^79 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h80 : a ^80 < b ^80 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h81 : a ^81 < b ^81 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h82 : a ^82 < b ^82 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairEightyTwoShift
  linarith [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82]

lemma strictAntiOn_pairEightyTwoY : StrictAntiOn pairEightyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairEightyTwoY a - pairEightyTwoY b := by
    rw [show pairEightyTwoY a - pairEightyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairEightyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairEightyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairEightyTwoCritical r = 0) : pairEightyTwoShift (pairEightyTwoY r) = 0 := by
  have hmul : r ^ 82 * pairEightyTwoShift (pairEightyTwoY r) = 0 := by
    rw [← pairEightyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 82 hr.ne')

lemma pairEightyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyTwoCritical r₀ = 0) : 0 < pairEightyTwoCritical w := by
  have hy : pairEightyTwoY r₀ < pairEightyTwoY w :=
    strictAntiOn_pairEightyTwoY hw hr₀ h
  have hs : pairEightyTwoShift (pairEightyTwoY r₀) <
      pairEightyTwoShift (pairEightyTwoY w) :=
    strictMonoOn_pairEightyTwoShift (pairEightyTwoY_nonneg hr₀.1)
      (pairEightyTwoY_nonneg hw.1) hy
  rw [pairEightyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 82) hs

lemma pairEightyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyTwoCritical r₀ = 0) : pairEightyTwoCritical w < 0 := by
  have hy : pairEightyTwoY w < pairEightyTwoY r₀ :=
    strictAntiOn_pairEightyTwoY hr₀ hw h
  have hs : pairEightyTwoShift (pairEightyTwoY w) <
      pairEightyTwoShift (pairEightyTwoY r₀) :=
    strictMonoOn_pairEightyTwoShift (pairEightyTwoY_nonneg hw.1)
      (pairEightyTwoY_nonneg hr₀.1) hy
  rw [pairEightyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairEightyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 82) hs

lemma deriv_pairEightyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairEightyTwoCritical r₀ = 0) : 0 < deriv pairEightyTwoU w := by
  rw [(hasDerivAt_pairEightyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 80)
      (pairEightyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyTwoDen_pos hw.1.le))

lemma deriv_pairEightyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairEightyTwoCritical r₀ = 0) : deriv pairEightyTwoU w < 0 := by
  rw [(hasDerivAt_pairEightyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 80)
      (pairEightyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairEightyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairEightyTwoCritical_root :
    ∃ r ∈ Ioo pairEightyTwoLower pairEightyTwoUpper, pairEightyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairEightyTwoCritical (Icc pairEightyTwoLower pairEightyTwoUpper) := by
    unfold pairEightyTwoCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairEightyTwoCritical pairEightyTwoLower := by
    norm_num [pairEightyTwoCritical, pairEightyTwoLower]
  have hupneg : pairEightyTwoCritical pairEightyTwoUpper < 0 := by
    norm_num [pairEightyTwoCritical, pairEightyTwoUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairEightyTwoCritical pairEightyTwoLower)
      (-pairEightyTwoCritical pairEightyTwoUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairEightyTwoLower, pairEightyTwoUpper] : pairEightyTwoLower ≤ pairEightyTwoUpper)
    hcont.neg hzero
  have hroot : pairEightyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairEightyTwoLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairEightyTwoUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairEightyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairEightyTwoLower pairEightyTwoUpper,
      pairEightyTwoCritical r₀ = 0 ∧
      IsMaxOn pairEightyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairEightyTwoU w < pairEightyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairEightyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairEightyTwoLower] : (0 : ℝ) < pairEightyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairEightyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairEightyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairEightyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairEightyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairEightyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairEightyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairEightyTwoCapU : ℝ :=
  pairEightyTwoNum pairEightyTwoUpper / pairEightyTwoDen pairEightyTwoLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairEightyTwoWitnessValue : ℝ :=
  2 * pairEightyTwoU pairEightyTwoLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairEightyTwoCap : ℝ := 2 * pairEightyTwoCapU - 1

lemma monotoneOn_pairEightyTwoNum : MonotoneOn pairEightyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairEightyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairEightyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairEightyTwoNum w).deriv]
    have hw81 : w ^ 81 = w ^ 80 * w := by rw [pow_succ]
    rw [hw81]
    have hfac : (6642 : ℝ) * w ^ 80 - 6642 * (w ^ 80 * w) =
        6642 * (w ^ 80 * (1 - w)) := by ring
    rw [hfac]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg hw.1.le 80) (sub_nonneg.mpr hw.2.le))

lemma pairEightyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairEightyTwoDen a ≤ pairEightyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairEightyTwoDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairEightyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairEightyTwoLower pairEightyTwoUpper,
      pairEightyTwoCritical r₀ = 0 ∧
      IsMaxOn pairEightyTwoU (Icc 0 1) r₀ ∧
      pairEightyTwoWitnessValue < 2 * pairEightyTwoU r₀ - 1 ∧
      2 * pairEightyTwoU r₀ - 1 ≤ pairEightyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairEightyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairEightyTwoLower] : (0 : ℝ) ≤ pairEightyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairEightyTwoUpper] : pairEightyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairEightyTwoLower
      (by constructor <;> norm_num [pairEightyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairEightyTwoWitnessValue]
    linarith
  · have hN : pairEightyTwoNum r₀ ≤ pairEightyTwoNum pairEightyTwoUpper :=
      monotoneOn_pairEightyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairEightyTwoUpper]) hr₀.2.le
    have hD : pairEightyTwoDen pairEightyTwoLower ≤ pairEightyTwoDen r₀ :=
      pairEightyTwoDen_mono (by norm_num [pairEightyTwoLower]) hr₀.1.le
    have hDr : 0 < pairEightyTwoDen r₀ := pairEightyTwoDen_pos hr₀0
    have hDl : 0 < pairEightyTwoDen pairEightyTwoLower :=
      pairEightyTwoDen_pos (by norm_num [pairEightyTwoLower])
    have hU0 : (0 : ℝ) ≤ pairEightyTwoUpper := by norm_num [pairEightyTwoUpper]
    have hU1 : pairEightyTwoUpper ≤ 1 := by norm_num [pairEightyTwoUpper]
    have hNu : 0 ≤ pairEightyTwoNum pairEightyTwoUpper := by
      have hw81 : 0 ≤ pairEightyTwoUpper ^ 81 := pow_nonneg hU0 81
      have hlin : 0 ≤ 82 - 81 * pairEightyTwoUpper := by nlinarith
      have hprod : 0 ≤ pairEightyTwoUpper ^ 81 * (82 - 81 * pairEightyTwoUpper) :=
        mul_nonneg hw81 hlin
      have hid : pairEightyTwoNum pairEightyTwoUpper =
          1 + pairEightyTwoUpper ^ 81 * (82 - 81 * pairEightyTwoUpper) := by
        unfold pairEightyTwoNum
        ring
      linarith

    have hvalue : pairEightyTwoU r₀ ≤ pairEightyTwoCapU := by
      unfold pairEightyTwoU pairEightyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairEightyTwoCap]
    linarith

lemma pairEightyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairEightyTwoU w ≤ pairEightyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairEightyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairEightyTwoU w ≤ pairEightyTwoU r₀ at h
  dsimp [pairEightyTwoCap] at hup
  dsimp [pairEightyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairEightyTwoCap : (1 : ℝ) ≤ pairEightyTwoCap := by
  norm_num [pairEightyTwoCap, pairEightyTwoCapU, pairEightyTwoNum, pairEightyTwoDen,
    pairEightyTwoLower, pairEightyTwoUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_eightyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairEightyTwoU w) : pairValue 81 w = 2 * pairEightyTwoU w - 1 := by
  have hlower := pairU_lower (s := 81) (w := w) (by norm_num) hw hw1
  rw [pairEightyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairEightyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_eightyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairEightyTwoU w ≤ 1) : pairValue 81 w = 1 := by
  have hlower := pairU_lower (s := 81) (w := w) (by norm_num) hw hw1
  rw [pairEightyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairEightyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairEightyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-eighty-two two-action scalar value is at most the cap. -/
lemma pairValue_eightyTwo_le_pairEightyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 81 w ≤ pairEightyTwoCap := by
  have huCap : pairEightyTwoU w ≤ pairEightyTwoCapU :=
    pairEightyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairEightyTwoU w
  · rw [pairValue_eightyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairEightyTwoCap]
    linarith
  · rw [pairValue_eightyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairEightyTwoCap

lemma one_le_pairEightyTwoU_lower : 1 ≤ pairEightyTwoU pairEightyTwoLower := by
  have hL0 : (0 : ℝ) ≤ pairEightyTwoLower := by norm_num [pairEightyTwoLower]
  have hLle : pairEightyTwoLower ≤ 39 / 40 := by norm_num [pairEightyTwoLower]
  have hL82 : pairEightyTwoLower ^ 82 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 81 - 82 * pairEightyTwoLower - pairEightyTwoLower ^ 82 := by
    nlinarith [hLle, hL82]
  have hnon : 0 ≤ pairEightyTwoLower ^ 81 *
      (81 - 82 * pairEightyTwoLower - pairEightyTwoLower ^ 82) :=
    mul_nonneg (pow_nonneg hL0 81) hpos
  have hden : 0 < pairEightyTwoDen pairEightyTwoLower := pairEightyTwoDen_pos hL0
  rw [pairEightyTwoU, le_div_iff₀ hden]
  unfold pairEightyTwoNum pairEightyTwoDen
  have hid : (1 + 82 * pairEightyTwoLower ^ 81 - 81 * pairEightyTwoLower ^ 82) -
      (1 + pairEightyTwoLower ^ 81) * (1 + pairEightyTwoLower ^ 82) =
      pairEightyTwoLower ^ 81 *
        (81 - 82 * pairEightyTwoLower - pairEightyTwoLower ^ 82) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_eightyTwo_lower_eq_witness :
    pairValue 81 pairEightyTwoLower = pairEightyTwoWitnessValue := by
  rw [pairValue_eightyTwo_eq_two_mul_sub_one
    (by norm_num [pairEightyTwoLower]) (by norm_num [pairEightyTwoLower])
    one_le_pairEightyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairEightyTwoWitnessValue_le_sharpMenuConstant :
    pairEightyTwoWitnessValue ≤ sharpMenuConstant 2 82 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 82) (w := pairEightyTwoLower)
    (by norm_num) (by norm_num [pairEightyTwoLower]) (by norm_num [pairEightyTwoLower])
  have hsub : (82 : ℝ) - 1 = 81 := by norm_num
  rw [hsub, pairValue_eightyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_eightyTwo_le_pairEightyTwoCap :
    sharpMenuConstant 2 82 ≤ pairEightyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 82)]
  apply csSup_le (fixedPairValueSet_nonempty 82)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (82 : ℝ) - 1 = 81 := by norm_num
  rw [hsub]
  exact pairValue_eightyTwo_le_pairEightyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-eighty-two menus. -/
lemma universalMenuBound_two_eightyTwo_pairEightyTwoCap :
    UniversalMenuBound 2 82 pairEightyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_eightyTwo_le_pairEightyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eightyTwo_pairEightyTwoCap :
    MenuMeanBound (Fin 2) 2 82 pairEightyTwoCap :=
  universalMenuBound_two_eightyTwo_pairEightyTwoCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-eighty-two sharp constant. -/
theorem sharpMenuConstant_two_eightyTwo_bracket :
    pairEightyTwoWitnessValue ≤ sharpMenuConstant 2 82 ∧
      sharpMenuConstant 2 82 ≤ pairEightyTwoCap :=
  ⟨pairEightyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_eightyTwo_le_pairEightyTwoCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairEightyTwoCompactWitness : ℝ :=
  11996720293545296507055297744346198940663865027115859506019261911202375126112766989821568043986239357 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairEightyTwoCompactCap : ℝ :=
  11996720293545296507055297744346198940663865027115859506019261911202375126112766989821568043986239358 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairEightyTwoCompactWitness_le_witness :
    pairEightyTwoCompactWitness ≤ pairEightyTwoWitnessValue := by
  norm_num [pairEightyTwoCompactWitness, pairEightyTwoWitnessValue, pairEightyTwoU,
    pairEightyTwoNum, pairEightyTwoDen, pairEightyTwoLower]

lemma pairEightyTwoCap_le_compactCap :
    pairEightyTwoCap ≤ pairEightyTwoCompactCap := by
  norm_num [pairEightyTwoCompactCap, pairEightyTwoCap, pairEightyTwoCapU,
    pairEightyTwoNum, pairEightyTwoDen, pairEightyTwoLower, pairEightyTwoUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_eightyTwo_compact_bracket :
    pairEightyTwoCompactWitness ≤ sharpMenuConstant 2 82 ∧
      sharpMenuConstant 2 82 ≤ pairEightyTwoCompactCap := by
  constructor
  · exact pairEightyTwoCompactWitness_le_witness.trans
      pairEightyTwoWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_eightyTwo_le_pairEightyTwoCap.trans
      pairEightyTwoCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_eightyTwo_compactCap :
    UniversalMenuBound 2 82 pairEightyTwoCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_eightyTwo_le_pairEightyTwoCap.trans
      pairEightyTwoCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_eightyTwo_compactCap :
    MenuMeanBound (Fin 2) 2 82 pairEightyTwoCompactCap :=
  universalMenuBound_two_eightyTwo_compactCap (Fin 2)

/-- The compact rational bracket has width `10⁻^100`. -/
lemma pairEightyTwo_compact_bracket_width :
    pairEightyTwoCompactCap - pairEightyTwoCompactWitness =
      1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairEightyTwoCompactCap, pairEightyTwoCompactWitness]

/-- The compact rational bracket has positive width below `10⁻^99`. -/
lemma pairEightyTwo_compact_bracket_width_certificate :
    0 < pairEightyTwoCompactCap - pairEightyTwoCompactWitness ∧
      pairEightyTwoCompactCap - pairEightyTwoCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairEightyTwo_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionEightyTwoM9
