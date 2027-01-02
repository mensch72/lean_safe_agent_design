import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-three bracket

At exponent fifty-three the fixed-pair scalar value is `pairValue 52 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 53*w^52 - 52*w^53) / ((1 + w^52) * (1 + w^53))`.
The derivative numerator is `w^51 * Q w`, where
`Q w = 2704*w^106 - 2809*w^105 - 210*w^53 - 2809*w + 2704`.
With `y = w + 1/w - 2`, the identity `Q w = w^53 * pairFiftyThreeShift y`
reduces the sign classification to a strictly increasing degree-fifty-three polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `3 * 10^-67`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiftyThreeM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-three two-action first coefficient. -/
noncomputable def pairFiftyThreeNum (w : ℝ) : ℝ := 1 + 53 * w ^ 52 - 52 * w ^ 53

/-- Denominator of the fixed exponent-fifty-three two-action first coefficient. -/
noncomputable def pairFiftyThreeDen (w : ℝ) : ℝ := (1 + w ^ 52) * (1 + w ^ 53)

/-- The first coefficient at `pairU 52 w`, as a rational function. -/
noncomputable def pairFiftyThreeU (w : ℝ) : ℝ := pairFiftyThreeNum w / pairFiftyThreeDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyThreeCritical (w : ℝ) : ℝ :=
  2704 * w ^ 106 - 2809 * w ^ 105 - 210 * w ^ 53 - 2809 * w + 2704

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyThreeY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-three polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-420`. -/
noncomputable def pairFiftyThreeShift (y : ℝ) : ℝ :=
    2704 * y ^ 53 +
    283815 * y ^ 52 +
    14469000 * y ^ 51 +
    477380540 * y ^ 50 +
    11459448000 * y ^ 49 +
    213328129014 * y ^ 48 +
    3205652864960 * y ^ 47 +
    39962979482400 * y ^ 46 +
    421565945760960 * y ^ 45 +
    3819443358018925 * y ^ 44 +
    30064862929197096 * y ^ 43 +
    207486876404846220 * y ^ 42 +
    1264619724009605600 * y ^ 41 +
    6847503429515054670 * y ^ 40 +
    33097782547042135200 * y ^ 39 +
    143373400256701703088 * y ^ 38 +
    558385623532401865200 * y ^ 37 +
    1960300984872088915875 * y ^ 36 +
    6216310775016384424200 * y ^ 35 +
    17834577263119402285500 * y ^ 34 +
    46348283214700604242560 * y ^ 33 +
    109195333487865528596550 * y ^ 32 +
    233336881932873093648000 * y ^ 31 +
    452313936667261491076800 * y ^ 30 +
    795256091288118330416000 * y ^ 29 +
    1267609807510000328742732 * y ^ 28 +
    1830397659226817164804320 * y ^ 27 +
    2391791813092241364266000 * y ^ 26 +
    2824355571793969913781120 * y ^ 25 +
    3008780181310310886297000 * y ^ 24 +
    2885638221425958452341888 * y ^ 23 +
    2485509500780423514371520 * y ^ 22 +
    1917230909767025965912800 * y ^ 21 +
    1320032847343382903045770 * y ^ 20 +
    808148134858112587047600 * y ^ 19 +
    438012624022190636181672 * y ^ 18 +
    209110886148701411987840 * y ^ 17 +
    87423892435479053153700 * y ^ 16 +
    31792171200417205818240 * y ^ 15 +
    9978062389741330830400 * y ^ 14 +
    2678135562122288558976 * y ^ 13 +
    608125929534246798675 * y ^ 12 +
    115332066619564431000 * y ^ 11 +
    17987649400005585300 * y ^ 10 +
    2263721401557252000 * y ^ 9 +
    224485705654427490 * y ^ 8 +
    17015444580607200 * y ^ 7 +
    946689567642000 * y ^ 6 +
    36538895593200 * y ^ 5 +
    898824873375 * y ^ 4 +
    12202228584 * y ^ 3 +
    66460940 * y ^ 2 +
    (-420)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyThreeLower : ℝ :=
  95532524549855094527813173838049658520207675133190131801544815562548 / 100000000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyThreeUpper : ℝ :=
  95532524549855094527813173838049658520207675133190131801544815562549 / 100000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyThreeDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyThreeDen w := by
  unfold pairFiftyThreeDen
  positivity

lemma pairFiftyThreeNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 52 w = pairFiftyThreeU w := by
  unfold pairU pairFiftyThreeU pairFiftyThreeNum pairFiftyThreeDen
  norm_num [Real.rpow_natCast]
  have h51 : (1 + w ^ 52 : ℝ) ≠ 0 := by positivity
  have h52 : (1 + w ^ 53 : ℝ) ≠ 0 := by positivity
  field_simp [h51, h52]
  ring

lemma hasDerivAt_pairFiftyThreeNum (w : ℝ) :
    HasDerivAt pairFiftyThreeNum (2756 * w ^ 51 - 2756 * w ^ 52) w := by
  unfold pairFiftyThreeNum
  convert (((hasDerivAt_pow 52 w).const_mul 53).sub
    ((hasDerivAt_pow 53 w).const_mul 52) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyThreeDen (w : ℝ) :
    HasDerivAt pairFiftyThreeDen (w ^ 51 * (52 + 53 * w + 105 * w ^ 53)) w := by
  unfold pairFiftyThreeDen
  convert ((hasDerivAt_pow 52 w).add_const 1).mul
    ((hasDerivAt_pow 53 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyThreeU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyThreeU
      (w ^ 51 * pairFiftyThreeCritical w / (pairFiftyThreeDen w) ^ 2) w := by
  have hD := (pairFiftyThreeDen_pos hw).ne'
  unfold pairFiftyThreeU
  convert (hasDerivAt_pairFiftyThreeNum w).div (hasDerivAt_pairFiftyThreeDen w) hD using 1
  unfold pairFiftyThreeCritical pairFiftyThreeNum pairFiftyThreeDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyThreeU : ContinuousOn pairFiftyThreeU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyThreeU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyThreeCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyThreeCritical w = w ^ 53 * pairFiftyThreeShift (pairFiftyThreeY w) := by
  unfold pairFiftyThreeCritical pairFiftyThreeShift pairFiftyThreeY
  field_simp [hw]
  ring

lemma pairFiftyThreeY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyThreeY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyThreeY
  field_simp [hw]
  ring

lemma pairFiftyThreeY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyThreeY w := by
  rw [pairFiftyThreeY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyThreeShift : StrictMonoOn pairFiftyThreeShift (Ici 0) := by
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
  unfold pairFiftyThreeShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53]

lemma strictAntiOn_pairFiftyThreeY : StrictAntiOn pairFiftyThreeY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyThreeY a - pairFiftyThreeY b := by
    rw [show pairFiftyThreeY a - pairFiftyThreeY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyThreeY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyThreeShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyThreeCritical r = 0) : pairFiftyThreeShift (pairFiftyThreeY r) = 0 := by
  have hmul : r ^ 53 * pairFiftyThreeShift (pairFiftyThreeY r) = 0 := by
    rw [← pairFiftyThreeCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 53 hr.ne')

lemma pairFiftyThreeCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyThreeCritical r₀ = 0) : 0 < pairFiftyThreeCritical w := by
  have hy : pairFiftyThreeY r₀ < pairFiftyThreeY w :=
    strictAntiOn_pairFiftyThreeY hw hr₀ h
  have hs : pairFiftyThreeShift (pairFiftyThreeY r₀) <
      pairFiftyThreeShift (pairFiftyThreeY w) :=
    strictMonoOn_pairFiftyThreeShift (pairFiftyThreeY_nonneg hr₀.1)
      (pairFiftyThreeY_nonneg hw.1) hy
  rw [pairFiftyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 53) hs

lemma pairFiftyThreeCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyThreeCritical r₀ = 0) : pairFiftyThreeCritical w < 0 := by
  have hy : pairFiftyThreeY w < pairFiftyThreeY r₀ :=
    strictAntiOn_pairFiftyThreeY hr₀ hw h
  have hs : pairFiftyThreeShift (pairFiftyThreeY w) <
      pairFiftyThreeShift (pairFiftyThreeY r₀) :=
    strictMonoOn_pairFiftyThreeShift (pairFiftyThreeY_nonneg hw.1)
      (pairFiftyThreeY_nonneg hr₀.1) hy
  rw [pairFiftyThreeShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyThreeCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 53) hs

lemma deriv_pairFiftyThreeU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyThreeCritical r₀ = 0) : 0 < deriv pairFiftyThreeU w := by
  rw [(hasDerivAt_pairFiftyThreeU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 51)
      (pairFiftyThreeCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyThreeDen_pos hw.1.le))

lemma deriv_pairFiftyThreeU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyThreeCritical r₀ = 0) : deriv pairFiftyThreeU w < 0 := by
  rw [(hasDerivAt_pairFiftyThreeU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 51)
      (pairFiftyThreeCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyThreeDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyThreeCritical_root :
    ∃ r ∈ Ioo pairFiftyThreeLower pairFiftyThreeUpper, pairFiftyThreeCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyThreeCritical (Icc pairFiftyThreeLower pairFiftyThreeUpper) := by
    unfold pairFiftyThreeCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyThreeCritical pairFiftyThreeLower := by
    norm_num [pairFiftyThreeCritical, pairFiftyThreeLower]
  have hupneg : pairFiftyThreeCritical pairFiftyThreeUpper < 0 := by
    norm_num [pairFiftyThreeCritical, pairFiftyThreeUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyThreeCritical pairFiftyThreeLower)
      (-pairFiftyThreeCritical pairFiftyThreeUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyThreeLower, pairFiftyThreeUpper] : pairFiftyThreeLower ≤ pairFiftyThreeUpper)
    hcont.neg hzero
  have hroot : pairFiftyThreeCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyThreeLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyThreeUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyThreeLower pairFiftyThreeUpper,
      pairFiftyThreeCritical r₀ = 0 ∧
      IsMaxOn pairFiftyThreeU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyThreeU w < pairFiftyThreeU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyThreeCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyThreeLower] : (0 : ℝ) < pairFiftyThreeLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyThreeUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyThreeU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyThreeU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyThreeU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyThreeU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyThreeU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyThreeU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyThreeCapU : ℝ :=
  pairFiftyThreeNum pairFiftyThreeUpper / pairFiftyThreeDen pairFiftyThreeLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyThreeWitnessValue : ℝ :=
  2 * pairFiftyThreeU pairFiftyThreeLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyThreeCap : ℝ := 2 * pairFiftyThreeCapU - 1

lemma monotoneOn_pairFiftyThreeNum : MonotoneOn pairFiftyThreeNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyThreeNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyThreeNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyThreeNum w).deriv]
    have hw51 : w ^ 52 = w ^ 51 * w := by rw [pow_succ]
    rw [hw51]
    have h := mul_nonneg (pow_nonneg hw.1.le 51) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyThreeDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyThreeDen a ≤ pairFiftyThreeDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyThreeDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyThreeLower pairFiftyThreeUpper,
      pairFiftyThreeCritical r₀ = 0 ∧
      IsMaxOn pairFiftyThreeU (Icc 0 1) r₀ ∧
      pairFiftyThreeWitnessValue < 2 * pairFiftyThreeU r₀ - 1 ∧
      2 * pairFiftyThreeU r₀ - 1 ≤ pairFiftyThreeCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyThree_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyThreeLower] : (0 : ℝ) ≤ pairFiftyThreeLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyThreeUpper] : pairFiftyThreeUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyThreeLower
      (by constructor <;> norm_num [pairFiftyThreeLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyThreeWitnessValue]
    linarith
  · have hN : pairFiftyThreeNum r₀ ≤ pairFiftyThreeNum pairFiftyThreeUpper :=
      monotoneOn_pairFiftyThreeNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyThreeUpper]) hr₀.2.le
    have hD : pairFiftyThreeDen pairFiftyThreeLower ≤ pairFiftyThreeDen r₀ :=
      pairFiftyThreeDen_mono (by norm_num [pairFiftyThreeLower]) hr₀.1.le
    have hDr : 0 < pairFiftyThreeDen r₀ := pairFiftyThreeDen_pos hr₀0
    have hDl : 0 < pairFiftyThreeDen pairFiftyThreeLower :=
      pairFiftyThreeDen_pos (by norm_num [pairFiftyThreeLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyThreeUpper := by norm_num [pairFiftyThreeUpper]
    have hU1 : pairFiftyThreeUpper ≤ 1 := by norm_num [pairFiftyThreeUpper]
    have hNu : 0 ≤ pairFiftyThreeNum pairFiftyThreeUpper := by
      have hw51 : 0 ≤ pairFiftyThreeUpper ^ 52 := pow_nonneg hU0 52
      have hlin : 0 ≤ 53 - 52 * pairFiftyThreeUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyThreeUpper ^ 52 * (53 - 52 * pairFiftyThreeUpper) :=
        mul_nonneg hw51 hlin
      have hid : pairFiftyThreeNum pairFiftyThreeUpper =
          1 + pairFiftyThreeUpper ^ 52 * (53 - 52 * pairFiftyThreeUpper) := by
        unfold pairFiftyThreeNum
        ring
      linarith

    have hvalue : pairFiftyThreeU r₀ ≤ pairFiftyThreeCapU := by
      unfold pairFiftyThreeU pairFiftyThreeCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyThreeCap]
    linarith

lemma pairFiftyThreeU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyThreeU w ≤ pairFiftyThreeCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyThree_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyThreeU w ≤ pairFiftyThreeU r₀ at h
  dsimp [pairFiftyThreeCap] at hup
  dsimp [pairFiftyThreeCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyThreeCap : (1 : ℝ) ≤ pairFiftyThreeCap := by
  norm_num [pairFiftyThreeCap, pairFiftyThreeCapU, pairFiftyThreeNum, pairFiftyThreeDen,
    pairFiftyThreeLower, pairFiftyThreeUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyThree_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyThreeU w) : pairValue 52 w = 2 * pairFiftyThreeU w - 1 := by
  have hlower := pairU_lower (s := 52) (w := w) (by norm_num) hw hw1
  rw [pairFiftyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyThreeU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyThreeU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyThree_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyThreeU w ≤ 1) : pairValue 52 w = 1 := by
  have hlower := pairU_lower (s := 52) (w := w) (by norm_num) hw hw1
  rw [pairFiftyThreeNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyThreeNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyThreeU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-three two-action scalar value is at most the cap. -/
lemma pairValue_fiftyThree_le_pairFiftyThreeCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 52 w ≤ pairFiftyThreeCap := by
  have huCap : pairFiftyThreeU w ≤ pairFiftyThreeCapU :=
    pairFiftyThreeU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyThreeU w
  · rw [pairValue_fiftyThree_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyThreeCap]
    linarith
  · rw [pairValue_fiftyThree_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyThreeCap

lemma one_le_pairFiftyThreeU_lower : 1 ≤ pairFiftyThreeU pairFiftyThreeLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyThreeLower := by norm_num [pairFiftyThreeLower]
  have hLle : pairFiftyThreeLower ≤ 24 / 25 := by norm_num [pairFiftyThreeLower]
  have hL52 : pairFiftyThreeLower ^ 53 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 52 - 53 * pairFiftyThreeLower - pairFiftyThreeLower ^ 53 := by
    nlinarith [hLle, hL52]
  have hnon : 0 ≤ pairFiftyThreeLower ^ 52 *
      (52 - 53 * pairFiftyThreeLower - pairFiftyThreeLower ^ 53) :=
    mul_nonneg (pow_nonneg hL0 52) hpos
  have hden : 0 < pairFiftyThreeDen pairFiftyThreeLower := pairFiftyThreeDen_pos hL0
  rw [pairFiftyThreeU, le_div_iff₀ hden]
  unfold pairFiftyThreeNum pairFiftyThreeDen
  have hid : (1 + 53 * pairFiftyThreeLower ^ 52 - 52 * pairFiftyThreeLower ^ 53) -
      (1 + pairFiftyThreeLower ^ 52) * (1 + pairFiftyThreeLower ^ 53) =
      pairFiftyThreeLower ^ 52 *
        (52 - 53 * pairFiftyThreeLower - pairFiftyThreeLower ^ 53) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyThree_lower_eq_witness :
    pairValue 52 pairFiftyThreeLower = pairFiftyThreeWitnessValue := by
  rw [pairValue_fiftyThree_eq_two_mul_sub_one
    (by norm_num [pairFiftyThreeLower]) (by norm_num [pairFiftyThreeLower])
    one_le_pairFiftyThreeU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyThreeWitnessValue_le_sharpMenuConstant :
    pairFiftyThreeWitnessValue ≤ sharpMenuConstant 2 53 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 53) (w := pairFiftyThreeLower)
    (by norm_num) (by norm_num [pairFiftyThreeLower]) (by norm_num [pairFiftyThreeLower])
  have hsub : (53 : ℝ) - 1 = 52 := by norm_num
  rw [hsub, pairValue_fiftyThree_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyThree_le_pairFiftyThreeCap :
    sharpMenuConstant 2 53 ≤ pairFiftyThreeCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 53)]
  apply csSup_le (fixedPairValueSet_nonempty 53)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (53 : ℝ) - 1 = 52 := by norm_num
  rw [hsub]
  exact pairValue_fiftyThree_le_pairFiftyThreeCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-three menus. -/
lemma universalMenuBound_two_fiftyThree_pairFiftyThreeCap :
    UniversalMenuBound 2 53 pairFiftyThreeCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyThree_le_pairFiftyThreeCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyThree_pairFiftyThreeCap :
    MenuMeanBound (Fin 2) 2 53 pairFiftyThreeCap :=
  universalMenuBound_two_fiftyThree_pairFiftyThreeCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-three sharp constant. -/
theorem sharpMenuConstant_two_fiftyThree_bracket :
    pairFiftyThreeWitnessValue ≤ sharpMenuConstant 2 53 ∧
      sharpMenuConstant 2 53 ≤ pairFiftyThreeCap :=
  ⟨pairFiftyThreeWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyThree_le_pairFiftyThreeCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyThreeCompactWitness : ℝ :=
  11996627086536339937150004090850408166691361952826050376795705609282 / 10000000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyThreeCompactCap : ℝ :=
  11996627086536339937150004090850408166691361952826050376795705609285 / 10000000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyThreeCompactWitness_le_witness :
    pairFiftyThreeCompactWitness ≤ pairFiftyThreeWitnessValue := by
  norm_num [pairFiftyThreeCompactWitness, pairFiftyThreeWitnessValue, pairFiftyThreeU,
    pairFiftyThreeNum, pairFiftyThreeDen, pairFiftyThreeLower]

lemma pairFiftyThreeCap_le_compactCap :
    pairFiftyThreeCap ≤ pairFiftyThreeCompactCap := by
  norm_num [pairFiftyThreeCompactCap, pairFiftyThreeCap, pairFiftyThreeCapU,
    pairFiftyThreeNum, pairFiftyThreeDen, pairFiftyThreeLower, pairFiftyThreeUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyThree_compact_bracket :
    pairFiftyThreeCompactWitness ≤ sharpMenuConstant 2 53 ∧
      sharpMenuConstant 2 53 ≤ pairFiftyThreeCompactCap := by
  constructor
  · exact pairFiftyThreeCompactWitness_le_witness.trans
      pairFiftyThreeWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyThree_le_pairFiftyThreeCap.trans
      pairFiftyThreeCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyThree_compactCap :
    UniversalMenuBound 2 53 pairFiftyThreeCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyThree_le_pairFiftyThreeCap.trans
      pairFiftyThreeCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyThree_compactCap :
    MenuMeanBound (Fin 2) 2 53 pairFiftyThreeCompactCap :=
  universalMenuBound_two_fiftyThree_compactCap (Fin 2)

/-- The compact rational bracket has width `3 * 10⁻⁶⁷`. -/
lemma pairFiftyThree_compact_bracket_width :
    pairFiftyThreeCompactCap - pairFiftyThreeCompactWitness =
      3 / 10000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyThreeCompactCap, pairFiftyThreeCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁶⁶`. -/
lemma pairFiftyThree_compact_bracket_width_certificate_1e66 :
    0 < pairFiftyThreeCompactCap - pairFiftyThreeCompactWitness ∧
      pairFiftyThreeCompactCap - pairFiftyThreeCompactWitness <
        1 / 1000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyThree_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyThreeM7
