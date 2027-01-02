import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-six bracket

At exponent fifty-six the fixed-pair scalar value is `pairValue 55 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 56*w^55 - 55*w^56) / ((1 + w^55) * (1 + w^56))`.
The derivative numerator is `w^54 * Q w`, where
`Q w = 3025*w^112 - 3136*w^111 - 222*w^56 - 3136*w + 3025`.
With `y = w + 1/w - 2`, the identity `Q w = w^56 * pairFiftySixShift y`
reduces the sign classification to a strictly increasing degree-fifty-six polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `22 * 10^-85`.
-/


namespace SafeAgents.Rough.Cap4.TwoActionFiftySixM3

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-six two-action first coefficient. -/
noncomputable def pairFiftySixNum (w : ℝ) : ℝ := 1 + 56 * w ^ 55 - 55 * w ^ 56

/-- Denominator of the fixed exponent-fifty-six two-action first coefficient. -/
noncomputable def pairFiftySixDen (w : ℝ) : ℝ := (1 + w ^ 55) * (1 + w ^ 56)

/-- The first coefficient at `pairU 55 w`, as a rational function. -/
noncomputable def pairFiftySixU (w : ℝ) : ℝ := pairFiftySixNum w / pairFiftySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftySixCritical (w : ℝ) : ℝ :=
  3025 * w ^ 112 - 3136 * w ^ 111 - 222 * w ^ 56 - 3136 * w + 3025

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-six polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-444`. -/
noncomputable def pairFiftySixShift (y : ℝ) : ℝ :=
    3025 * y ^ 56 +
    335664 * y ^ 55 +
    18119640 * y ^ 54 +
    634073440 * y ^ 53 +
    16171778700 * y ^ 52 +
    320444124000 * y ^ 51 +
    5135223901808 * y ^ 50 +
    68408230492800 * y ^ 49 +
    772743882383550 * y ^ 48 +
    7513593694376000 * y ^ 47 +
    63619729303284000 * y ^ 46 +
    473443887757416576 * y ^ 45 +
    3119610465646751440 * y ^ 44 +
    18311069045482899840 * y ^ 43 +
    96220115429232062400 * y ^ 42 +
    454503146864909172800 * y ^ 41 +
    1936407667065663524733 * y ^ 40 +
    7462014462348604860240 * y ^ 39 +
    26067782460102365422440 * y ^ 38 +
    82706242822886470788000 * y ^ 37 +
    238664061821171322220500 * y ^ 36 +
    627085763522511642819360 * y ^ 35 +
    1501399985697487393333200 * y ^ 34 +
    3277220426320638430483200 * y ^ 33 +
    6522951755513375611679250 * y ^ 32 +
    11838203216007470577475200 * y ^ 31 +
    19583566400079447330261312 * y ^ 30 +
    29512909772788949999627520 * y ^ 29 +
    40484099952954992237317920 * y ^ 28 +
    50493205062340525470585600 * y ^ 27 +
    57182475818462560896176000 * y ^ 26 +
    58702422917637178643867904 * y ^ 25 +
    54520726717577383580266950 * y ^ 24 +
    45707454282740459813111200 * y ^ 23 +
    34497240045675529343634000 * y ^ 22 +
    23368699665742249021896000 * y ^ 21 +
    14158835475254720435155432 * y ^ 20 +
    7642537775271088189980480 * y ^ 19 +
    3658414201404501119861280 * y ^ 18 +
    1545031638602202584556800 * y ^ 17 +
    572246533399539381560100 * y ^ 16 +
    184607662156859533823616 * y ^ 15 +
    51461911145471786639680 * y ^ 14 +
    12281975636949385678080 * y ^ 13 +
    2482364478861038772000 * y ^ 12 +
    419426137842452832000 * y ^ 11 +
    58326885657154477440 * y ^ 10 +
    6549709382304580800 * y ^ 9 +
    579922184891551425 * y ^ 8 +
    39268689280722000 * y ^ 7 +
    1952705313959400 * y ^ 6 +
    67387477501344 * y ^ 5 +
    1482612363540 * y ^ 4 +
    18006135840 * y ^ 3 +
    87749200 * y ^ 2 +
    (-444)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftySixLower : ℝ :=
  2394220958152250609567163137346837715963116569624513146728258862136476905950253131893 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftySixUpper : ℝ :=
  9576883832609002438268652549387350863852466278498052586913035448545907623801012527573 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftySixDen w := by
  unfold pairFiftySixDen
  positivity

lemma pairFiftySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 55 w = pairFiftySixU w := by
  unfold pairU pairFiftySixU pairFiftySixNum pairFiftySixDen
  norm_num [Real.rpow_natCast]
  have h55 : (1 + w ^ 55 : ℝ) ≠ 0 := by positivity
  have h56 : (1 + w ^ 56 : ℝ) ≠ 0 := by positivity
  field_simp [h55, h56]
  ring

lemma hasDerivAt_pairFiftySixNum (w : ℝ) :
    HasDerivAt pairFiftySixNum (3080 * w ^ 54 - 3080 * w ^ 55) w := by
  unfold pairFiftySixNum
  convert (((hasDerivAt_pow 55 w).const_mul 56).sub
    ((hasDerivAt_pow 56 w).const_mul 55) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftySixDen (w : ℝ) :
    HasDerivAt pairFiftySixDen (w ^ 54 * (55 + 56 * w + 111 * w ^ 56)) w := by
  unfold pairFiftySixDen
  convert ((hasDerivAt_pow 55 w).add_const 1).mul
    ((hasDerivAt_pow 56 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftySixU
      (w ^ 54 * pairFiftySixCritical w / (pairFiftySixDen w) ^ 2) w := by
  have hD := (pairFiftySixDen_pos hw).ne'
  unfold pairFiftySixU
  convert (hasDerivAt_pairFiftySixNum w).div (hasDerivAt_pairFiftySixDen w) hD using 1
  unfold pairFiftySixCritical pairFiftySixNum pairFiftySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftySixU : ContinuousOn pairFiftySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftySixU hw.1).continuousAt.continuousWithinAt

lemma pairFiftySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftySixCritical w = w ^ 56 * pairFiftySixShift (pairFiftySixY w) := by
  unfold pairFiftySixCritical pairFiftySixShift pairFiftySixY
  field_simp [hw]
  ring

lemma pairFiftySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftySixY w = (1 - w) ^ 2 / w := by
  unfold pairFiftySixY
  field_simp [hw]
  ring

lemma pairFiftySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftySixY w := by
  rw [pairFiftySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftySixShift : StrictMonoOn pairFiftySixShift (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h9 : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h10 : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h11 : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h12 : a ^ 12 < b ^ 12 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h13 : a ^ 13 < b ^ 13 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h14 : a ^ 14 < b ^ 14 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h15 : a ^ 15 < b ^ 15 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h16 : a ^ 16 < b ^ 16 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h17 : a ^ 17 < b ^ 17 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h18 : a ^ 18 < b ^ 18 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h19 : a ^ 19 < b ^ 19 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h20 : a ^ 20 < b ^ 20 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h21 : a ^ 21 < b ^ 21 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h22 : a ^ 22 < b ^ 22 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h23 : a ^ 23 < b ^ 23 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h24 : a ^ 24 < b ^ 24 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h25 : a ^ 25 < b ^ 25 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h26 : a ^ 26 < b ^ 26 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h27 : a ^ 27 < b ^ 27 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h28 : a ^ 28 < b ^ 28 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h29 : a ^ 29 < b ^ 29 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h30 : a ^ 30 < b ^ 30 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h31 : a ^ 31 < b ^ 31 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h32 : a ^ 32 < b ^ 32 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h33 : a ^ 33 < b ^ 33 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h34 : a ^ 34 < b ^ 34 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h35 : a ^ 35 < b ^ 35 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h36 : a ^ 36 < b ^ 36 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h37 : a ^ 37 < b ^ 37 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h38 : a ^ 38 < b ^ 38 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h39 : a ^ 39 < b ^ 39 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h40 : a ^ 40 < b ^ 40 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h41 : a ^ 41 < b ^ 41 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h42 : a ^ 42 < b ^ 42 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h43 : a ^ 43 < b ^ 43 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h44 : a ^ 44 < b ^ 44 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h45 : a ^ 45 < b ^ 45 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h46 : a ^ 46 < b ^ 46 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h47 : a ^ 47 < b ^ 47 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h48 : a ^ 48 < b ^ 48 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h49 : a ^ 49 < b ^ 49 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h50 : a ^ 50 < b ^ 50 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h51 : a ^ 51 < b ^ 51 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h52 : a ^ 52 < b ^ 52 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h53 : a ^ 53 < b ^ 53 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h54 : a ^ 54 < b ^ 54 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h55 : a ^ 55 < b ^ 55 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h56 : a ^ 56 < b ^ 56 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold pairFiftySixShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56]

lemma strictAntiOn_pairFiftySixY : StrictAntiOn pairFiftySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftySixY a - pairFiftySixY b := by
    rw [show pairFiftySixY a - pairFiftySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftySixCritical r = 0) : pairFiftySixShift (pairFiftySixY r) = 0 := by
  have hmul : r ^ 56 * pairFiftySixShift (pairFiftySixY r) = 0 := by
    rw [← pairFiftySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 56 hr.ne')

lemma pairFiftySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftySixCritical r₀ = 0) : 0 < pairFiftySixCritical w := by
  have hy : pairFiftySixY r₀ < pairFiftySixY w :=
    strictAntiOn_pairFiftySixY hw hr₀ h
  have hs : pairFiftySixShift (pairFiftySixY r₀) <
      pairFiftySixShift (pairFiftySixY w) :=
    strictMonoOn_pairFiftySixShift (pairFiftySixY_nonneg hr₀.1)
      (pairFiftySixY_nonneg hw.1) hy
  rw [pairFiftySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 56) hs

lemma pairFiftySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftySixCritical r₀ = 0) : pairFiftySixCritical w < 0 := by
  have hy : pairFiftySixY w < pairFiftySixY r₀ :=
    strictAntiOn_pairFiftySixY hr₀ hw h
  have hs : pairFiftySixShift (pairFiftySixY w) <
      pairFiftySixShift (pairFiftySixY r₀) :=
    strictMonoOn_pairFiftySixShift (pairFiftySixY_nonneg hw.1)
      (pairFiftySixY_nonneg hr₀.1) hy
  rw [pairFiftySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 56) hs

lemma deriv_pairFiftySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftySixCritical r₀ = 0) : 0 < deriv pairFiftySixU w := by
  rw [(hasDerivAt_pairFiftySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 54)
      (pairFiftySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftySixDen_pos hw.1.le))

lemma deriv_pairFiftySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftySixCritical r₀ = 0) : deriv pairFiftySixU w < 0 := by
  rw [(hasDerivAt_pairFiftySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 54)
      (pairFiftySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftySixDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftySixCritical_root :
    ∃ r ∈ Ioo pairFiftySixLower pairFiftySixUpper, pairFiftySixCritical r = 0 := by
  have hcont : ContinuousOn pairFiftySixCritical (Icc pairFiftySixLower pairFiftySixUpper) := by
    unfold pairFiftySixCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftySixCritical pairFiftySixLower := by
    norm_num [pairFiftySixCritical, pairFiftySixLower]
  have hupneg : pairFiftySixCritical pairFiftySixUpper < 0 := by
    norm_num [pairFiftySixCritical, pairFiftySixUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftySixCritical pairFiftySixLower)
      (-pairFiftySixCritical pairFiftySixUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftySixLower, pairFiftySixUpper] : pairFiftySixLower ≤ pairFiftySixUpper)
    hcont.neg hzero
  have hroot : pairFiftySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftySixLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftySixUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftySixLower pairFiftySixUpper,
      pairFiftySixCritical r₀ = 0 ∧
      IsMaxOn pairFiftySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftySixU w < pairFiftySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftySixLower] : (0 : ℝ) < pairFiftySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftySixCapU : ℝ :=
  pairFiftySixNum pairFiftySixUpper / pairFiftySixDen pairFiftySixLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftySixWitnessValue : ℝ :=
  2 * pairFiftySixU pairFiftySixLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftySixCap : ℝ := 2 * pairFiftySixCapU - 1

lemma monotoneOn_pairFiftySixNum : MonotoneOn pairFiftySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftySixNum w).deriv]
    have hw55 : w ^ 55 = w ^ 54 * w := by rw [pow_succ]
    rw [hw55]
    have h := mul_nonneg (pow_nonneg hw.1.le 54) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftySixDen a ≤ pairFiftySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftySixDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftySixLower pairFiftySixUpper,
      pairFiftySixCritical r₀ = 0 ∧
      IsMaxOn pairFiftySixU (Icc 0 1) r₀ ∧
      pairFiftySixWitnessValue < 2 * pairFiftySixU r₀ - 1 ∧
      2 * pairFiftySixU r₀ - 1 ≤ pairFiftySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftySixLower] : (0 : ℝ) ≤ pairFiftySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftySixUpper] : pairFiftySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftySixLower
      (by constructor <;> norm_num [pairFiftySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftySixWitnessValue]
    linarith
  · have hN : pairFiftySixNum r₀ ≤ pairFiftySixNum pairFiftySixUpper :=
      monotoneOn_pairFiftySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftySixUpper]) hr₀.2.le
    have hD : pairFiftySixDen pairFiftySixLower ≤ pairFiftySixDen r₀ :=
      pairFiftySixDen_mono (by norm_num [pairFiftySixLower]) hr₀.1.le
    have hDr : 0 < pairFiftySixDen r₀ := pairFiftySixDen_pos hr₀0
    have hDl : 0 < pairFiftySixDen pairFiftySixLower :=
      pairFiftySixDen_pos (by norm_num [pairFiftySixLower])
    have hU0 : (0 : ℝ) ≤ pairFiftySixUpper := by norm_num [pairFiftySixUpper]
    have hU1 : pairFiftySixUpper ≤ 1 := by norm_num [pairFiftySixUpper]
    have hNu : 0 ≤ pairFiftySixNum pairFiftySixUpper := by
      have hw55 : 0 ≤ pairFiftySixUpper ^ 55 := pow_nonneg hU0 55
      have hlin : 0 ≤ 56 - 55 * pairFiftySixUpper := by nlinarith
      have hprod : 0 ≤ pairFiftySixUpper ^ 55 * (56 - 55 * pairFiftySixUpper) :=
        mul_nonneg hw55 hlin
      have hid : pairFiftySixNum pairFiftySixUpper =
          1 + pairFiftySixUpper ^ 55 * (56 - 55 * pairFiftySixUpper) := by
        unfold pairFiftySixNum
        ring
      linarith

    have hvalue : pairFiftySixU r₀ ≤ pairFiftySixCapU := by
      unfold pairFiftySixU pairFiftySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftySixCap]
    linarith

lemma pairFiftySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftySixU w ≤ pairFiftySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftySix_maximizer_value_bounds
  have h := hmax hw
  change pairFiftySixU w ≤ pairFiftySixU r₀ at h
  dsimp [pairFiftySixCap] at hup
  dsimp [pairFiftySixCapU] at hup ⊢
  linarith

lemma one_le_pairFiftySixCap : (1 : ℝ) ≤ pairFiftySixCap := by
  norm_num [pairFiftySixCap, pairFiftySixCapU, pairFiftySixNum, pairFiftySixDen,
    pairFiftySixLower, pairFiftySixUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftySixU w) : pairValue 55 w = 2 * pairFiftySixU w - 1 := by
  have hlower := pairU_lower (s := 55) (w := w) (by norm_num) hw hw1
  rw [pairFiftySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftySixU w ≤ 1) : pairValue 55 w = 1 := by
  have hlower := pairU_lower (s := 55) (w := w) (by norm_num) hw hw1
  rw [pairFiftySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-six two-action scalar value is at most the cap. -/
lemma pairValue_fiftySix_le_pairFiftySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 55 w ≤ pairFiftySixCap := by
  have huCap : pairFiftySixU w ≤ pairFiftySixCapU :=
    pairFiftySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftySixU w
  · rw [pairValue_fiftySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftySixCap]
    linarith
  · rw [pairValue_fiftySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftySixCap

lemma one_le_pairFiftySixU_lower : 1 ≤ pairFiftySixU pairFiftySixLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftySixLower := by norm_num [pairFiftySixLower]
  have hLle : pairFiftySixLower ≤ 24 / 25 := by norm_num [pairFiftySixLower]
  have hL56 : pairFiftySixLower ^ 56 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 55 - 56 * pairFiftySixLower - pairFiftySixLower ^ 56 := by
    nlinarith [hLle, hL56]
  have hnon : 0 ≤ pairFiftySixLower ^ 55 *
      (55 - 56 * pairFiftySixLower - pairFiftySixLower ^ 56) :=
    mul_nonneg (pow_nonneg hL0 55) hpos
  have hden : 0 < pairFiftySixDen pairFiftySixLower := pairFiftySixDen_pos hL0
  rw [pairFiftySixU, le_div_iff₀ hden]
  unfold pairFiftySixNum pairFiftySixDen
  have hid : (1 + 56 * pairFiftySixLower ^ 55 - 55 * pairFiftySixLower ^ 56) -
      (1 + pairFiftySixLower ^ 55) * (1 + pairFiftySixLower ^ 56) =
      pairFiftySixLower ^ 55 *
        (55 - 56 * pairFiftySixLower - pairFiftySixLower ^ 56) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftySix_lower_eq_witness :
    pairValue 55 pairFiftySixLower = pairFiftySixWitnessValue := by
  rw [pairValue_fiftySix_eq_two_mul_sub_one
    (by norm_num [pairFiftySixLower]) (by norm_num [pairFiftySixLower])
    one_le_pairFiftySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftySixWitnessValue_le_sharpMenuConstant :
    pairFiftySixWitnessValue ≤ sharpMenuConstant 2 56 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 56) (w := pairFiftySixLower)
    (by norm_num) (by norm_num [pairFiftySixLower]) (by norm_num [pairFiftySixLower])
  have hsub : (56 : ℝ) - 1 = 55 := by norm_num
  rw [hsub, pairValue_fiftySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftySix_le_pairFiftySixCap :
    sharpMenuConstant 2 56 ≤ pairFiftySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 56)]
  apply csSup_le (fixedPairValueSet_nonempty 56)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (56 : ℝ) - 1 = 55 := by norm_num
  rw [hsub]
  exact pairValue_fiftySix_le_pairFiftySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-six menus. -/
lemma universalMenuBound_two_fiftySix_pairFiftySixCap :
    UniversalMenuBound 2 56 pairFiftySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftySix_le_pairFiftySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftySix_pairFiftySixCap :
    MenuMeanBound (Fin 2) 2 56 pairFiftySixCap :=
  universalMenuBound_two_fiftySix_pairFiftySixCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-six sharp constant. -/
theorem sharpMenuConstant_two_fiftySix_bracket :
    pairFiftySixWitnessValue ≤ sharpMenuConstant 2 56 ∧
      sharpMenuConstant 2 56 ≤ pairFiftySixCap :=
  ⟨pairFiftySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftySix_le_pairFiftySixCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftySixCompactWitness : ℝ :=
  11996643844519761261697496131309688794252634201842083272734419422508978578792540242075 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftySixCompactCap : ℝ :=
  11996643844519761261697496131309688794252634201842083272734419422508978578792540242097 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftySixCompactWitness_le_witness :
    pairFiftySixCompactWitness ≤ pairFiftySixWitnessValue := by
  norm_num [pairFiftySixCompactWitness, pairFiftySixWitnessValue, pairFiftySixU,
    pairFiftySixNum, pairFiftySixDen, pairFiftySixLower]

lemma pairFiftySixCap_le_compactCap :
    pairFiftySixCap ≤ pairFiftySixCompactCap := by
  norm_num [pairFiftySixCompactCap, pairFiftySixCap, pairFiftySixCapU,
    pairFiftySixNum, pairFiftySixDen, pairFiftySixLower, pairFiftySixUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftySix_compact_bracket :
    pairFiftySixCompactWitness ≤ sharpMenuConstant 2 56 ∧
      sharpMenuConstant 2 56 ≤ pairFiftySixCompactCap := by
  constructor
  · exact pairFiftySixCompactWitness_le_witness.trans
      pairFiftySixWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftySix_le_pairFiftySixCap.trans
      pairFiftySixCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftySix_compactCap :
    UniversalMenuBound 2 56 pairFiftySixCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftySix_le_pairFiftySixCap.trans
      pairFiftySixCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftySix_compactCap :
    MenuMeanBound (Fin 2) 2 56 pairFiftySixCompactCap :=
  universalMenuBound_two_fiftySix_compactCap (Fin 2)

/-- The compact rational bracket has width `22 * 10⁻⁸⁵`. -/
lemma pairFiftySix_compact_bracket_width :
    pairFiftySixCompactCap - pairFiftySixCompactWitness =
      22 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftySixCompactCap, pairFiftySixCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁸²`. -/
lemma pairFiftySix_compact_bracket_width_certificate_1e82 :
    0 < pairFiftySixCompactCap - pairFiftySixCompactWitness ∧
      pairFiftySixCompactCap - pairFiftySixCompactWitness <
        1 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftySix_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftySixM3
