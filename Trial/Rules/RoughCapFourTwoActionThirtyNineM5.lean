import Trial.Rules.RoughCapFourTwoActionThirtyEightM5
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-nine bracket

At exponent thirty-nine the fixed-pair scalar value is `pairValue 38 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 39*w^38 - 38*w^39) / ((1 + w^38) * (1 + w^39))`.
The derivative numerator is `w^37 * Q w`, where
`Q w = 1444*w^78 - 1521*w^77 - 154*w^39 - 1521*w + 1444`.
With `y = w + 1/w - 2`, the identity `Q w = w^39 * pairThirtyNineShift y`
reduces the sign classification to a strictly increasing degree-thirty-nine
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-39`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtyNineM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-nine two-action first coefficient. -/
noncomputable def pairThirtyNineNum (w : ℝ) : ℝ := 1 + 39 * w ^ 38 - 38 * w ^ 39

/-- Denominator of the fixed exponent-thirty-nine two-action first coefficient. -/
noncomputable def pairThirtyNineDen (w : ℝ) : ℝ := (1 + w ^ 38) * (1 + w ^ 39)

/-- The first coefficient at `pairU 38 w`, as a rational function. -/
noncomputable def pairThirtyNineU (w : ℝ) : ℝ := pairThirtyNineNum w / pairThirtyNineDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyNineCritical (w : ℝ) : ℝ :=
  1444 * w ^ 78 - 1521 * w ^ 77 - 154 * w ^ 39 - 1521 * w + 1444

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyNineY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-eight polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyNineShift (y : ℝ) : ℝ :=
    1444 * y ^ 39
 +

    111111 * y ^ 38
 +

    4108104 * y ^ 37
 +

    97187090 * y ^ 36
 +

    1652827176 * y ^ 35
 +

    21523212711 * y ^ 34
 +

    223211852864 * y ^ 33
 +

    1893172468902 * y ^ 32
 +

    13382313104160 * y ^ 31
 +

    79942556461768 * y ^ 30
 +

    407818126427712 * y ^ 29
 +

    1790764541577648 * y ^ 28
 +

    6809326898838464 * y ^ 27
 +

    22522528643301225 * y ^ 26
 +

    65011968394051536 * y ^ 25
 +

    164131918414193730 * y ^ 24
 +

    362891811062600820 * y ^ 23
 +

    702981596563781535 * y ^ 22
 +

    1192755071920612200 * y ^ 21
 +

    1770624339523529490 * y ^ 20
 +

    2295435431847678120 * y ^ 19
 +

    2591907487340476305 * y ^ 18
 +

    2540245743548079840 * y ^ 17
 +

    2151385661428853850 * y ^ 16
 +

    1565956187941505360 * y ^ 15
 +

    973129916792221188 * y ^ 14
 +

    512137986143347872 * y ^ 13
 +

    226036209933638104 * y ^ 12
 +

    82674256482486240 * y ^ 11
 +

    24695370578604726 * y ^ 10
 +

    5915991060595616 * y ^ 9
 +

    1110804071861484 * y ^ 8
 +

    158686295980212 * y ^ 7
 +

    16575359199035 * y ^ 6
 +

    1197235247208 * y ^ 5
 +

    54975087882 * y ^ 4
 +

    1390517128 * y ^ 3
 +

    14093079 * y ^ 2
 +

    (-308)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyNineLower : ℝ :=
  93957797020694666876044335956273345382095 / 100000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyNineUpper : ℝ :=
  93957797020694666876044335956273345382096 / 100000000000000000000000000000000000000000

lemma pairThirtyNineDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyNineDen w := by
  unfold pairThirtyNineDen
  positivity

lemma pairThirtyNineNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 38 w = pairThirtyNineU w := by
  unfold pairU pairThirtyNineU pairThirtyNineNum pairThirtyNineDen
  norm_num [Real.rpow_natCast]
  have h38 : (1 + w ^ 38 : ℝ) ≠ 0 := by positivity
  have h39 : (1 + w ^ 39 : ℝ) ≠ 0 := by positivity
  field_simp [h38, h39]
  ring

lemma hasDerivAt_pairThirtyNineNum (w : ℝ) :
    HasDerivAt pairThirtyNineNum (1482 * w ^ 37 - 1482 * w ^ 38) w := by
  unfold pairThirtyNineNum
  convert (((hasDerivAt_pow 38 w).const_mul 39).sub
    ((hasDerivAt_pow 39 w).const_mul 38) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyNineDen (w : ℝ) :
    HasDerivAt pairThirtyNineDen (w ^ 37 * (38 + 39 * w + 77 * w ^ 39)) w := by
  unfold pairThirtyNineDen
  convert ((hasDerivAt_pow 38 w).add_const 1).mul
    ((hasDerivAt_pow 39 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyNineU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyNineU
      (w ^ 37 * pairThirtyNineCritical w / (pairThirtyNineDen w) ^ 2) w := by
  have hD := (pairThirtyNineDen_pos hw).ne'
  unfold pairThirtyNineU
  convert (hasDerivAt_pairThirtyNineNum w).div (hasDerivAt_pairThirtyNineDen w) hD using 1
  unfold pairThirtyNineCritical pairThirtyNineNum pairThirtyNineDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyNineU : ContinuousOn pairThirtyNineU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyNineU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyNineCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyNineCritical w = w ^ 39 * pairThirtyNineShift (pairThirtyNineY w) := by
  unfold pairThirtyNineCritical pairThirtyNineShift pairThirtyNineY
  field_simp [hw]
  ring

lemma pairThirtyNineY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyNineY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyNineY
  field_simp [hw]
  ring

lemma pairThirtyNineY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyNineY w := by
  rw [pairThirtyNineY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyNineShift : StrictMonoOn pairThirtyNineShift (Ici 0) := by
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
  unfold pairThirtyNineShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyNineY : StrictAntiOn pairThirtyNineY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyNineY a - pairThirtyNineY b := by
    rw [show pairThirtyNineY a - pairThirtyNineY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyNineY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyNineShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyNineCritical r = 0) : pairThirtyNineShift (pairThirtyNineY r) = 0 := by
  have hmul : r ^ 39 * pairThirtyNineShift (pairThirtyNineY r) = 0 := by
    rw [← pairThirtyNineCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 39 hr.ne')

lemma pairThirtyNineCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyNineCritical r₀ = 0) : 0 < pairThirtyNineCritical w := by
  have hy : pairThirtyNineY r₀ < pairThirtyNineY w :=
    strictAntiOn_pairThirtyNineY hw hr₀ h
  have hs : pairThirtyNineShift (pairThirtyNineY r₀) <
      pairThirtyNineShift (pairThirtyNineY w) :=
    strictMonoOn_pairThirtyNineShift (pairThirtyNineY_nonneg hr₀.1)
      (pairThirtyNineY_nonneg hw.1) hy
  rw [pairThirtyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 39) hs

lemma pairThirtyNineCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyNineCritical r₀ = 0) : pairThirtyNineCritical w < 0 := by
  have hy : pairThirtyNineY w < pairThirtyNineY r₀ :=
    strictAntiOn_pairThirtyNineY hr₀ hw h
  have hs : pairThirtyNineShift (pairThirtyNineY w) <
      pairThirtyNineShift (pairThirtyNineY r₀) :=
    strictMonoOn_pairThirtyNineShift (pairThirtyNineY_nonneg hw.1)
      (pairThirtyNineY_nonneg hr₀.1) hy
  rw [pairThirtyNineShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyNineCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 39) hs

lemma deriv_pairThirtyNineU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyNineCritical r₀ = 0) : 0 < deriv pairThirtyNineU w := by
  rw [(hasDerivAt_pairThirtyNineU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 37)
      (pairThirtyNineCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyNineDen_pos hw.1.le))

lemma deriv_pairThirtyNineU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyNineCritical r₀ = 0) : deriv pairThirtyNineU w < 0 := by
  rw [(hasDerivAt_pairThirtyNineU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 37)
      (pairThirtyNineCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyNineDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyNineCritical_root :
    ∃ r ∈ Ioo pairThirtyNineLower pairThirtyNineUpper, pairThirtyNineCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyNineCritical (Icc pairThirtyNineLower pairThirtyNineUpper) := by
    unfold pairThirtyNineCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairThirtyNineCritical pairThirtyNineLower := by
    norm_num [pairThirtyNineCritical, pairThirtyNineLower]
  have hupneg : pairThirtyNineCritical pairThirtyNineUpper < 0 := by
    norm_num [pairThirtyNineCritical, pairThirtyNineUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyNineCritical pairThirtyNineLower)
      (-pairThirtyNineCritical pairThirtyNineUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyNineLower, pairThirtyNineUpper] : pairThirtyNineLower ≤ pairThirtyNineUpper)
    hcont.neg hzero
  have hroot : pairThirtyNineCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairThirtyNineLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairThirtyNineUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyNineLower pairThirtyNineUpper,
      pairThirtyNineCritical r₀ = 0 ∧
      IsMaxOn pairThirtyNineU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyNineU w < pairThirtyNineU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyNineCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyNineLower] : (0 : ℝ) < pairThirtyNineLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyNineUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyNineU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyNineU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyNineU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyNineU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyNineU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyNineU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyNineCapU : ℝ :=
  pairThirtyNineNum pairThirtyNineUpper / pairThirtyNineDen pairThirtyNineLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyNineWitnessValue : ℝ :=
  2 * pairThirtyNineU pairThirtyNineLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyNineCap : ℝ := 2 * pairThirtyNineCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyNineWitnessValueFrac : ℝ :=
  7190124420049684358652026939937571338081866711460232342799154731681638330940208632946373734667136611055076587049466222073809313412280017500695128226893432735285018851233977517070433436544947641514415024356036766974610069058634364962139389613242744209262740572410493796558754378741606835973356262698013146768205557372298965894768682992465876320279015088923786289381811494047937457372880059639133336541656035504441608617238901948552020867684417294752458959598366257543630289069848410691425056485856070970950342964343400208309901807337483648018769694005370507956494018593179786955105575519645786428376815138760383498027196856013956613717085028699681732979894705630722775448083252091567641140080345057630540344909804168997745067170112761330887005956419378473467547333042270224482898137078531736232332486126091901760100433490686150641288392255644197577651653296216041414784405842106061015509462505020279997643738335486758744933011151079638611245643312204781336765359361753644249919073557875395996135003926997130922497095464418810645160396483002652191338372424660480477482917777077956827403898801266881423858368065454137539204832006092350540650227353422067450667566273560621684251886419445463634111919771060055471571755972336696111435858586408271164407671085747200358797387123839228700832333072155365695541555025081652214370777374555901513570536692128891388732331925797901878170831343096390648446209740612349167655954238063963171750637751242790139546991849384644581669506686369670683257916336467173265740031920975650942819861104691056422071564909969513742688406701917947722775102461275931481157755480239437778581203211414178443597254450024865131494547639286865438148550778998813845461442935969922217980451057070767394377206416855609260749719051545253223866491198163977707395234905515054172547843837869458820877776002210470988288429992492391156891536004888440909237830174454618855959818384904476861767863095501827779606736975895714920955816773313592230861109379002748342295829190863769386382433617952691642764828993875310643260661856216718122983237609490845400940432123296958006353662768080028704095310170187097933686830275142117801068517434439487996795981741627814068786174033260150577178498248681045586722754496544792111425601807421920173095041631578010398188278897743864130216523542603891131174798039109494639276423374767005152234192043369507479247212873900082424087093099388928613300570836688899180343491284422190216046772429780292248462709607956596879126320764976360192554662914769714258805382189308225501116568116242731213617382232684514867356506998561153684819693491784341392085656412872830398983979478497946358703616048976741450416553780050597945551574901551831425238068174206147344275471006317777794500282219190164278782223055628117048189103639457757826777969594532722897532205868577347741432237970859327714079617132277557574375084902888600053181825113951277046130194674784428138536591516897463700424396312921792586921012152681441370392869777208092153860357175988308745146268143994672106910621276598255409458457339332349608157362103066338048034256321495976871353300068679186309723194640054118489300687 / 5993523379892092211714642728251570342836825702236937946042299202318839693812351043651164260444315100248865104917030737297932451795622876798478377101104481953636394247217441308461068759037555925958575503748973784989002352100137442111751156351698773109553626615726662215354496115281800054179882041602972578894600130875103609914852130568188422731904944920185094609666050601070850448057622579788090430338349645160844375956419435051492839246282881851336272756287362377833220773359569143905868479372382917706733521590675475331049127118936672280450867149604703013346432249839891284918732769120945123829981468589110510665341961278027903268826948903751632737635135048704742080471468900988112177338339283907462270973196167151579143768004843887729809004448988868001744160909629733532557388086087568635146732874705968021529523739062062115103161651442003481527209693991151447160518700677718904793894810878750432144873116298613416077787760865758798734151141130546799072391536703198507887702279251906563988226121380407620216178929109558651204664584760413391063492781265226693654733863172563963207596124208975431175930477408924868339481369489988307603288703382854397519747366033318149809166928308825442055931690060193060926656167980390660013442956162967687587278772213205136050725143229753312592404735922295436052097387697397800004478819973581595624630157331282723612843216857642329977211549758137462555718058419035072997605802173351151850569405847901684607911487188413161756634138446249360278088612779669051095972691103851207788207139376766186191585650034376665063083321264914959595367496508333489318842244519760562221418796788585821556402745549975134868505452360713134561851449221001186154538557064030077782019548942929232605622793583144390739250280948454746776133508801836022292604765094484945827452156162130541179122223997789529011711570007507608843108463995111559090762169825545381144040181615095523138232136904498172220393263024104285079044183226686407769138890620997251657704170809136230613617566382047308357235171006124689356739338143783281877016762390509154599059567876703041993646337231919971295904689829812902066313169724857882198931482565560512003204018258372185931213825966739849422821501751318954413277245503455207888574398192578079826904958368421989601811721102256135869783476457396108868825201960890505360723576625232994847765807956630492520752787126099917575912906900611071386699429163311100819656508715577809783953227570219707751537290392043403120873679235023639807445337085230285741194617810691774498883431883757268786382617767315485132643493001438846315180306508215658607914343587127169601016020521502053641296383951023258549583446219949402054448425098448168574761931825793852655724528993682222205499717780809835721217776944371882951810896360542242173222030405467277102467794131422652258567762029140672285920382867722442425624915097111399946818174886048722953869805325215571861463408483102536299575603687078207413078987847318558629607130222791907846139642824011691254853731856005327893089378723401744590541542660667650391842637896933661951965743678504023128646699931320813690276805359945881510699313

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyNineCapFrac : ℝ :=
  21570373260149053075956080819812714014248297238556698569440622083370741295359689004306472887025933993883102030605304341032699745009534912417226592810383685201842826649425392201472352776713119825191330321540734310028474945265607110869310863725222780463962353154127318156948562735809808809491693238169518620270902952998879266285134217210981443061515140442748315002678953106747692891744586870811136270355852989324894694004666560601464944882958385696688497689871887561007481429608385151466507584211919669215311582660186470631057385550617633271837832979062334582945258238785005471252372063994940984779058669546148043796604982460728760175044537178170611545201659407836875475592181082358705673863759065341142669065218003699269922327148870032351274590188645298369229916182751325897438288635285640762131139260241168933430460820881913683954461586218950290081928393380460624614612765007358137172691790460902198873032909875252254141817296662367377132142421563459424750332103410464222306245100307657077545137930140462886360733083275965988941589713828860808241148828852537815545034483975487440303798842027683419028367132189075901527894246623764420571341682544510285580151232822927941405738473392581432745637760240441755908589033792751423181076266989156685936492331021085893150167457566415675743759823382858416654694856170768309586745221505131503409656975038156638374284968158283799020088165568752853479386679398431523573916762735915246342625554396366081516155524674496949542695518593821530306064356503564001463156945858379173766460991041068700626845788615627681890250655340689018989595736279702685126554449064280359868410455325010717807591763350074595394483642917860596314445652336996441536384328807909766653941353171212302183131619250566827782249157154635759671599473594491933122185704716545162517643531513608376462633328006631412964865289977477173470674608014665322727713490523363856567879455154713430585303589286505483338820210927687144762867450319940776692583328137008245026887487572591308159147300853858074928294486981625931929781985568650154368949712828472536202821296369890874019060988304240086112285930510561293801060490825426353403205552303318463990387945224883442206358522099780451731535494746043136760168263489634376334276805422265760519285124894734031194564836693231592390649570627811673393524394117328483917829270124301015456702576130108522437741638621700247272261279298166785839901712510066697541030473853266570648140317289340876745388128823869790637378962294929080577663988744309142776416146567924676503349704348728193640852146698053544602069520995683461054459080475353024176256969238618491196951938435493839076110848146930224351249661340151793836654724704655494275714204522618442032826413018953333383500846657570492836346669166884351144567310918373273480333908783598168692596617605732043224296713912577983142238851396832672723125254708665800159545475341853831138390584024353284415609774550692391101273188938765377760763036458044324111178609331624276461581071527964926235438804431984016320731863829794766228375372017997048824472086309199014144102768964487930614059900206037558929169583920162355467902061 / 17980570139676276635143928184754711028510477106710813838126897606956519081437053130953492781332945300746595314751092211893797355386868630395435131303313445860909182741652323925383206277112667777875726511246921354967007056300412326335253469055096319328660879847179986646063488345845400162539646124808917736683800392625310829744556391704565268195714834760555283828998151803212551344172867739364271291015048935482533127869258305154478517738848645554008818268862087133499662320078707431717605438117148753120200564772026425993147381356810016841352601448814109040039296749519673854756198307362835371489944405767331531996025883834083709806480846711254898212905405146114226241414406702964336532015017851722386812919588501454737431304014531663189427013346966604005232482728889200597672164258262705905440198624117904064588571217186186345309484954326010444581629081973454341481556102033156714381684432636251296434619348895840248233363282597276396202453423391640397217174610109595523663106837755719691964678364141222860648536787328675953613993754281240173190478343795680080964201589517691889622788372626926293527791432226774605018444108469964922809866110148563192559242098099954449427500784926476326167795070180579182779968503941171980040328868488903062761836316639615408152175429689259937777214207766886308156292163092193400013436459920744786873890471993848170838529650572926989931634649274412387667154175257105218992817406520053455551708217543705053823734461565239485269902415338748080834265838339007153287918073311553623364621418130298558574756950103129995189249963794744878786102489525000467956526733559281686664256390365757464669208236649925404605516357082139403685554347663003558463615671192090233346058646828787697816868380749433172217750842845364240328400526405508066877814295283454837482356468486391623537366671993368587035134710022522826529325391985334677272286509476636143432120544845286569414696410713494516661179789072312855237132549680059223307416671862991754973112512427408691840852699146141925071705513018374068070218014431349845631050287171527463797178703630109125980939011695759913887714069489438706198939509174573646596794447696681536009612054775116557793641477900219548268464505253956863239831736510365623665723194577734239480714875105265968805435163306768407609350429372188326606475605882671516082170729875698984543297423869891477562258361378299752727738720701833214160098287489933302458969526146733429351859682710659123254611871176130209362621037705070919422336011255690857223583853432075323496650295651271806359147853301946455397930479004316538945540919524646975823743030761381508803048061564506160923889151853069775648750338659848206163345275295344505724285795477381557967173586981046666616499153342429507163653330833115648855432689081626726519666091216401831307403382394267956775703286087422016857761148603167327276874745291334199840454524658146168861609415975646715584390225449307608898726811061234622239236963541955675888821390668375723538418928472035073764561195568015983679268136170205233771624627982002951175527913690800985855897231035512069385940099793962441070830416079837644532097939

lemma pairThirtyNineWitnessValue_eq_frac :
    pairThirtyNineWitnessValue = pairThirtyNineWitnessValueFrac := by
  norm_num [pairThirtyNineWitnessValue, pairThirtyNineWitnessValueFrac, pairThirtyNineU,
    pairThirtyNineNum, pairThirtyNineDen, pairThirtyNineLower]

lemma pairThirtyNineCap_eq_frac :
    pairThirtyNineCap = pairThirtyNineCapFrac := by
  norm_num [pairThirtyNineCap, pairThirtyNineCapFrac, pairThirtyNineCapU,
    pairThirtyNineNum, pairThirtyNineDen, pairThirtyNineLower, pairThirtyNineUpper]

lemma pairThirtyNine_root_interval_width :
    pairThirtyNineUpper - pairThirtyNineLower = 1 / 100000000000000000000000000000000000000000 := by
  norm_num [pairThirtyNineLower, pairThirtyNineUpper]

lemma monotoneOn_pairThirtyNineNum : MonotoneOn pairThirtyNineNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyNineNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyNineNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyNineNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 37) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyNineDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyNineDen a ≤ pairThirtyNineDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyNineDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyNine_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyNineLower pairThirtyNineUpper,
      pairThirtyNineCritical r₀ = 0 ∧
      IsMaxOn pairThirtyNineU (Icc 0 1) r₀ ∧
      pairThirtyNineWitnessValue < 2 * pairThirtyNineU r₀ - 1 ∧
      2 * pairThirtyNineU r₀ - 1 ≤ pairThirtyNineCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyNine_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyNineLower] : (0 : ℝ) ≤ pairThirtyNineLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyNineUpper] : pairThirtyNineUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyNineLower
      (by constructor <;> norm_num [pairThirtyNineLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyNineWitnessValue]
    linarith
  · have hN : pairThirtyNineNum r₀ ≤ pairThirtyNineNum pairThirtyNineUpper :=
      monotoneOn_pairThirtyNineNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyNineUpper]) hr₀.2.le
    have hD : pairThirtyNineDen pairThirtyNineLower ≤ pairThirtyNineDen r₀ :=
      pairThirtyNineDen_mono (by norm_num [pairThirtyNineLower]) hr₀.1.le
    have hDr : 0 < pairThirtyNineDen r₀ := pairThirtyNineDen_pos hr₀0
    have hDl : 0 < pairThirtyNineDen pairThirtyNineLower :=
      pairThirtyNineDen_pos (by norm_num [pairThirtyNineLower])
    have hU0 : (0 : ℝ) ≤ pairThirtyNineUpper := by norm_num [pairThirtyNineUpper]
    have hU1 : pairThirtyNineUpper ≤ 1 := by norm_num [pairThirtyNineUpper]
    have hNu : 0 ≤ pairThirtyNineNum pairThirtyNineUpper := by
      have hw38 : 0 ≤ pairThirtyNineUpper ^ 38 := pow_nonneg hU0 38
      have hlin : 0 ≤ 39 - 38 * pairThirtyNineUpper := by nlinarith
      have hprod : 0 ≤ pairThirtyNineUpper ^ 38 * (39 - 38 * pairThirtyNineUpper) :=
        mul_nonneg hw38 hlin
      have hid : pairThirtyNineNum pairThirtyNineUpper =
          1 + pairThirtyNineUpper ^ 38 * (39 - 38 * pairThirtyNineUpper) := by
        unfold pairThirtyNineNum
        ring
      linarith
    have hvalue : pairThirtyNineU r₀ ≤ pairThirtyNineCapU := by
      unfold pairThirtyNineU pairThirtyNineCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyNineCap]
    linarith

lemma pairThirtyNineU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyNineU w ≤ pairThirtyNineCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyNine_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyNineU w ≤ pairThirtyNineU r₀ at h
  dsimp [pairThirtyNineCap] at hup
  dsimp [pairThirtyNineCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyNineCap : (1 : ℝ) ≤ pairThirtyNineCap := by
  rw [pairThirtyNineCap_eq_frac]
  norm_num [pairThirtyNineCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyEight_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyNineU w) : pairValue 38 w = 2 * pairThirtyNineU w - 1 := by
  have hlower := pairU_lower (s := 38) (w := w) (by norm_num) hw hw1
  rw [pairThirtyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyNineU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyNineU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyEight_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyNineU w ≤ 1) : pairValue 38 w = 1 := by
  have hlower := pairU_lower (s := 38) (w := w) (by norm_num) hw hw1
  rw [pairThirtyNineNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyNineNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyNineU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-nine two-action scalar value is at most the cap. -/
lemma pairValue_thirtyEight_le_pairThirtyNineCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 38 w ≤ pairThirtyNineCap := by
  have huCap : pairThirtyNineU w ≤ pairThirtyNineCapU :=
    pairThirtyNineU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyNineU w
  · rw [pairValue_thirtyEight_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyNineCap]
    linarith
  · rw [pairValue_thirtyEight_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyNineCap

lemma one_le_pairThirtyNineU_lower : 1 ≤ pairThirtyNineU pairThirtyNineLower := by
  have hL0 : (0 : ℝ) ≤ pairThirtyNineLower := by norm_num [pairThirtyNineLower]
  have hLle : pairThirtyNineLower ≤ 47 / 50 := by norm_num [pairThirtyNineLower]
  have hL39 : pairThirtyNineLower ^ 39 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 38 - 39 * pairThirtyNineLower - pairThirtyNineLower ^ 39 := by
    nlinarith
  have hnon : 0 ≤ pairThirtyNineLower ^ 38 *
      (38 - 39 * pairThirtyNineLower - pairThirtyNineLower ^ 39) :=
    mul_nonneg (pow_nonneg hL0 38) hpos
  have hden : 0 < pairThirtyNineDen pairThirtyNineLower := pairThirtyNineDen_pos hL0
  rw [pairThirtyNineU, le_div_iff₀ hden]
  unfold pairThirtyNineNum pairThirtyNineDen
  have hid : (1 + 39 * pairThirtyNineLower ^ 38 - 38 * pairThirtyNineLower ^ 39) -
      (1 + pairThirtyNineLower ^ 38) * (1 + pairThirtyNineLower ^ 39) =
      pairThirtyNineLower ^ 38 *
        (38 - 39 * pairThirtyNineLower - pairThirtyNineLower ^ 39) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyEight_lower_eq_witness :
    pairValue 38 pairThirtyNineLower = pairThirtyNineWitnessValue := by
  rw [pairValue_thirtyEight_eq_two_mul_sub_one
    (by norm_num [pairThirtyNineLower]) (by norm_num [pairThirtyNineLower])
    one_le_pairThirtyNineU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyNineWitnessValue_le_sharpMenuConstant :
    pairThirtyNineWitnessValue ≤ sharpMenuConstant 2 39 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 39) (w := pairThirtyNineLower)
    (by norm_num) (by norm_num [pairThirtyNineLower]) (by norm_num [pairThirtyNineLower])
  have hsub : (39 : ℝ) - 1 = 38 := by norm_num
  rw [hsub, pairValue_thirtyEight_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_nine_le_pairThirtyNineCap :
    sharpMenuConstant 2 39 ≤ pairThirtyNineCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 39)]
  apply csSup_le (fixedPairValueSet_nonempty 39)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (39 : ℝ) - 1 = 38 := by norm_num
  rw [hsub]
  exact pairValue_thirtyEight_le_pairThirtyNineCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-nine menus. -/
lemma universalMenuBound_two_thirty_nine_pairThirtyNineCap :
    UniversalMenuBound 2 39 pairThirtyNineCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_nine_le_pairThirtyNineCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_nine_pairThirtyNineCap :
    MenuMeanBound (Fin 2) 2 39 pairThirtyNineCap :=
  universalMenuBound_two_thirty_nine_pairThirtyNineCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_nine_pairThirtyNineCapFrac :
    UniversalMenuBound 2 39 pairThirtyNineCapFrac := by
  rw [← pairThirtyNineCap_eq_frac]
  exact universalMenuBound_two_thirty_nine_pairThirtyNineCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_nine_pairThirtyNineCapFrac :
    MenuMeanBound (Fin 2) 2 39 pairThirtyNineCapFrac :=
  universalMenuBound_two_thirty_nine_pairThirtyNineCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-nine sharp constant. -/
theorem sharpMenuConstant_two_thirty_nine_bracket :
    pairThirtyNineWitnessValue ≤ sharpMenuConstant 2 39 ∧
      sharpMenuConstant 2 39 ≤ pairThirtyNineCap :=
  ⟨pairThirtyNineWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_nine_le_pairThirtyNineCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_nine_bracket_frac :
    pairThirtyNineWitnessValueFrac ≤ sharpMenuConstant 2 39 ∧
      sharpMenuConstant 2 39 ≤ pairThirtyNineCapFrac := by
  rw [← pairThirtyNineWitnessValue_eq_frac, ← pairThirtyNineCap_eq_frac]
  exact sharpMenuConstant_two_thirty_nine_bracket

/-- The exact bracket has positive width below `10⁻³⁹`. -/
lemma pairThirtyNine_bracket_width_certificate_1e39 :
    0 < pairThirtyNineCap - pairThirtyNineWitnessValue ∧
      pairThirtyNineCap - pairThirtyNineWitnessValue < 1 / 1000000000000000000000000000000000000000 := by
  rw [pairThirtyNineCap_eq_frac, pairThirtyNineWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyNineCapFrac, pairThirtyNineWitnessValueFrac]

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairThirtyNineCompactWitness : ℝ :=
  119964901516395450026543089874736352060943 / 100000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairThirtyNineCompactCap : ℝ :=
  119964901516395450026543089874736352060959 / 100000000000000000000000000000000000000000

lemma pairThirtyNineCompactWitness_le_witness :
    pairThirtyNineCompactWitness ≤ pairThirtyNineWitnessValue := by
  rw [pairThirtyNineWitnessValue_eq_frac]
  norm_num [pairThirtyNineCompactWitness, pairThirtyNineWitnessValueFrac]

lemma pairThirtyNineCap_le_compactCap :
    pairThirtyNineCap ≤ pairThirtyNineCompactCap := by
  rw [pairThirtyNineCap_eq_frac]
  norm_num [pairThirtyNineCompactCap, pairThirtyNineCapFrac]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_thirty_nine_compact_bracket :
    pairThirtyNineCompactWitness ≤ sharpMenuConstant 2 39 ∧
      sharpMenuConstant 2 39 ≤ pairThirtyNineCompactCap := by
  constructor
  · exact pairThirtyNineCompactWitness_le_witness.trans
      pairThirtyNineWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_thirty_nine_le_pairThirtyNineCap.trans
      pairThirtyNineCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_nine_compactCap :
    UniversalMenuBound 2 39 pairThirtyNineCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_thirty_nine_le_pairThirtyNineCap.trans
      pairThirtyNineCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_nine_compactCap :
    MenuMeanBound (Fin 2) 2 39 pairThirtyNineCompactCap :=
  universalMenuBound_two_thirty_nine_compactCap (Fin 2)

/-- The compact exact rational bracket has positive width below `10⁻³⁹`. -/
lemma pairThirtyNine_compact_bracket_width_certificate_1e39 :
    0 < pairThirtyNineCompactCap - pairThirtyNineCompactWitness ∧
      pairThirtyNineCompactCap - pairThirtyNineCompactWitness <
        1 / 1000000000000000000000000000000000000000 := by
  constructor <;> norm_num [pairThirtyNineCompactCap, pairThirtyNineCompactWitness]

end SafeAgents.Rough.Cap4.TwoActionThirtyNineM5
