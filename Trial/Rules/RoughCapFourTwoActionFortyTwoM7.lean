import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-two bracket

At exponent forty-two the fixed-pair scalar value is `pairValue 41 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 42*w^41 - 41*w^42) / ((1 + w^41) * (1 + w^42))`.
The derivative numerator is `w^40 * Q w`, where
`Q w = 1681*w^84 - 1764*w^83 - 166*w^42 - 1764*w + 1681`.
With `y = w + 1/w - 2`, the identity `Q w = w^42 * pairFortyTwoShift y`
reduces the sign classification to a strictly increasing degree-forty-two
polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-48`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyTwoM7

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-two two-action first coefficient. -/
noncomputable def pairFortyTwoNum (w : ℝ) : ℝ := 1 + 42 * w ^ 41 - 41 * w ^ 42

/-- Denominator of the fixed exponent-forty-two two-action first coefficient. -/
noncomputable def pairFortyTwoDen (w : ℝ) : ℝ := (1 + w ^ 41) * (1 + w ^ 42)

/-- The first coefficient at `pairU 41 w`, as a rational function. -/
noncomputable def pairFortyTwoU (w : ℝ) : ℝ := pairFortyTwoNum w / pairFortyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyTwoCritical (w : ℝ) : ℝ :=
  1681 * w ^ 84 - 1764 * w ^ 83 - 166 * w ^ 42 - 1764 * w + 1681

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-two polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-332`. -/
noncomputable def pairFortyTwoShift (y : ℝ) : ℝ :=
    1681 * y ^ 42 +
    139440 * y ^ 41 +
    5574114 * y ^ 40 +
    143021284 * y ^ 39 +
    2646775131 * y ^ 38 +
    37638132840 * y ^ 37 +
    427864464650 * y ^ 36 +
    3993891883560 * y ^ 35 +
    31205217025521 * y ^ 34 +
    207001137527744 * y ^ 33 +
    1178470945197546 * y ^ 32 +
    5805956562850080 * y ^ 31 +
    24913368697193704 * y ^ 30 +
    93573819828186432 * y ^ 29 +
    308806059801226608 * y ^ 28 +
    897937155732833216 * y ^ 27 +
    2305087668365535900 * y ^ 26 +
    5230453472945797824 * y ^ 25 +
    10496298190900844280 * y ^ 24 +
    18626725965774839220 * y ^ 23 +
    29210092991783270595 * y ^ 22 +
    40425349967415659400 * y ^ 21 +
    49278561856702889130 * y ^ 20 +
    52774295077658929320 * y ^ 19 +
    49490395517349487155 * y ^ 18 +
    40475714954554387872 * y ^ 17 +
    28728335133483061230 * y ^ 16 +
    17591671884206911568 * y ^ 15 +
    9228284276919302868 * y ^ 14 +
    4112338882022394912 * y ^ 13 +
    1541049423818664760 * y ^ 12 +
    479731153816773600 * y ^ 11 +
    122225621174641215 * y ^ 10 +
    25021271944168976 * y ^ 9 +
    4021275848170014 * y ^ 8 +
    492401124265716 * y ^ 7 +
    44137610626655 * y ^ 6 +
    2738502750984 * y ^ 5 +
    108098792802 * y ^ 4 +
    2351799688 * y ^ 3 +
    20509881 * y ^ 2 +
    (-332)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyTwoLower : ℝ :=
  47191055363200339483994711059347141134480214238583 / 50000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyTwoUpper : ℝ :=
  94382110726400678967989422118694282268960428477167 / 100000000000000000000000000000000000000000000000000

lemma pairFortyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyTwoDen w := by
  unfold pairFortyTwoDen
  positivity

lemma pairFortyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 41 w = pairFortyTwoU w := by
  unfold pairU pairFortyTwoU pairFortyTwoNum pairFortyTwoDen
  norm_num [Real.rpow_natCast]
  have h41 : (1 + w ^ 41 : ℝ) ≠ 0 := by positivity
  have h42 : (1 + w ^ 42 : ℝ) ≠ 0 := by positivity
  field_simp [h41, h42]
  ring

lemma hasDerivAt_pairFortyTwoNum (w : ℝ) :
    HasDerivAt pairFortyTwoNum (1722 * w ^ 40 - 1722 * w ^ 41) w := by
  unfold pairFortyTwoNum
  convert (((hasDerivAt_pow 41 w).const_mul 42).sub
    ((hasDerivAt_pow 42 w).const_mul 41) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyTwoDen (w : ℝ) :
    HasDerivAt pairFortyTwoDen (w ^ 40 * (41 + 42 * w + 83 * w ^ 42)) w := by
  unfold pairFortyTwoDen
  convert ((hasDerivAt_pow 41 w).add_const 1).mul
    ((hasDerivAt_pow 42 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyTwoU
      (w ^ 40 * pairFortyTwoCritical w / (pairFortyTwoDen w) ^ 2) w := by
  have hD := (pairFortyTwoDen_pos hw).ne'
  unfold pairFortyTwoU
  convert (hasDerivAt_pairFortyTwoNum w).div (hasDerivAt_pairFortyTwoDen w) hD using 1
  unfold pairFortyTwoCritical pairFortyTwoNum pairFortyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyTwoU : ContinuousOn pairFortyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairFortyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyTwoCritical w = w ^ 42 * pairFortyTwoShift (pairFortyTwoY w) := by
  unfold pairFortyTwoCritical pairFortyTwoShift pairFortyTwoY
  field_simp [hw]
  ring

lemma pairFortyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairFortyTwoY
  field_simp [hw]
  ring

lemma pairFortyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyTwoY w := by
  rw [pairFortyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyTwoShift : StrictMonoOn pairFortyTwoShift (Ici 0) := by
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
  unfold pairFortyTwoShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42]

lemma strictAntiOn_pairFortyTwoY : StrictAntiOn pairFortyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyTwoY a - pairFortyTwoY b := by
    rw [show pairFortyTwoY a - pairFortyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyTwoCritical r = 0) : pairFortyTwoShift (pairFortyTwoY r) = 0 := by
  have hmul : r ^ 42 * pairFortyTwoShift (pairFortyTwoY r) = 0 := by
    rw [← pairFortyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 42 hr.ne')

lemma pairFortyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyTwoCritical r₀ = 0) : 0 < pairFortyTwoCritical w := by
  have hy : pairFortyTwoY r₀ < pairFortyTwoY w :=
    strictAntiOn_pairFortyTwoY hw hr₀ h
  have hs : pairFortyTwoShift (pairFortyTwoY r₀) <
      pairFortyTwoShift (pairFortyTwoY w) :=
    strictMonoOn_pairFortyTwoShift (pairFortyTwoY_nonneg hr₀.1)
      (pairFortyTwoY_nonneg hw.1) hy
  rw [pairFortyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 42) hs

lemma pairFortyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyTwoCritical r₀ = 0) : pairFortyTwoCritical w < 0 := by
  have hy : pairFortyTwoY w < pairFortyTwoY r₀ :=
    strictAntiOn_pairFortyTwoY hr₀ hw h
  have hs : pairFortyTwoShift (pairFortyTwoY w) <
      pairFortyTwoShift (pairFortyTwoY r₀) :=
    strictMonoOn_pairFortyTwoShift (pairFortyTwoY_nonneg hw.1)
      (pairFortyTwoY_nonneg hr₀.1) hy
  rw [pairFortyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 42) hs

lemma deriv_pairFortyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyTwoCritical r₀ = 0) : 0 < deriv pairFortyTwoU w := by
  rw [(hasDerivAt_pairFortyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 40)
      (pairFortyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyTwoDen_pos hw.1.le))

lemma deriv_pairFortyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyTwoCritical r₀ = 0) : deriv pairFortyTwoU w < 0 := by
  rw [(hasDerivAt_pairFortyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 40)
      (pairFortyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortyTwoCritical_root :
    ∃ r ∈ Ioo pairFortyTwoLower pairFortyTwoUpper, pairFortyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairFortyTwoCritical (Icc pairFortyTwoLower pairFortyTwoUpper) := by
    unfold pairFortyTwoCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyTwoCritical pairFortyTwoLower := by
    norm_num [pairFortyTwoCritical, pairFortyTwoLower]
  have hupneg : pairFortyTwoCritical pairFortyTwoUpper < 0 := by
    norm_num [pairFortyTwoCritical, pairFortyTwoUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyTwoCritical pairFortyTwoLower)
      (-pairFortyTwoCritical pairFortyTwoUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyTwoLower, pairFortyTwoUpper] : pairFortyTwoLower ≤ pairFortyTwoUpper)
    hcont.neg hzero
  have hroot : pairFortyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyTwoLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyTwoUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyTwoLower pairFortyTwoUpper,
      pairFortyTwoCritical r₀ = 0 ∧
      IsMaxOn pairFortyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyTwoU w < pairFortyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyTwoLower] : (0 : ℝ) < pairFortyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyTwoCapU : ℝ :=
  pairFortyTwoNum pairFortyTwoUpper / pairFortyTwoDen pairFortyTwoLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyTwoWitnessValue : ℝ :=
  2 * pairFortyTwoU pairFortyTwoLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyTwoCap : ℝ := 2 * pairFortyTwoCapU - 1

lemma monotoneOn_pairFortyTwoNum : MonotoneOn pairFortyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyTwoNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 40) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyTwoDen a ≤ pairFortyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyTwoDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyTwoLower pairFortyTwoUpper,
      pairFortyTwoCritical r₀ = 0 ∧
      IsMaxOn pairFortyTwoU (Icc 0 1) r₀ ∧
      pairFortyTwoWitnessValue < 2 * pairFortyTwoU r₀ - 1 ∧
      2 * pairFortyTwoU r₀ - 1 ≤ pairFortyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyTwoLower] : (0 : ℝ) ≤ pairFortyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyTwoUpper] : pairFortyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyTwoLower
      (by constructor <;> norm_num [pairFortyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyTwoWitnessValue]
    linarith
  · have hN : pairFortyTwoNum r₀ ≤ pairFortyTwoNum pairFortyTwoUpper :=
      monotoneOn_pairFortyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyTwoUpper]) hr₀.2.le
    have hD : pairFortyTwoDen pairFortyTwoLower ≤ pairFortyTwoDen r₀ :=
      pairFortyTwoDen_mono (by norm_num [pairFortyTwoLower]) hr₀.1.le
    have hDr : 0 < pairFortyTwoDen r₀ := pairFortyTwoDen_pos hr₀0
    have hDl : 0 < pairFortyTwoDen pairFortyTwoLower :=
      pairFortyTwoDen_pos (by norm_num [pairFortyTwoLower])
    have hU0 : (0 : ℝ) ≤ pairFortyTwoUpper := by norm_num [pairFortyTwoUpper]
    have hU1 : pairFortyTwoUpper ≤ 1 := by norm_num [pairFortyTwoUpper]
    have hNu : 0 ≤ pairFortyTwoNum pairFortyTwoUpper := by
      have hw41 : 0 ≤ pairFortyTwoUpper ^ 41 := pow_nonneg hU0 41
      have hlin : 0 ≤ 42 - 41 * pairFortyTwoUpper := by nlinarith
      have hprod : 0 ≤ pairFortyTwoUpper ^ 41 * (42 - 41 * pairFortyTwoUpper) :=
        mul_nonneg hw41 hlin
      have hid : pairFortyTwoNum pairFortyTwoUpper =
          1 + pairFortyTwoUpper ^ 41 * (42 - 41 * pairFortyTwoUpper) := by
        unfold pairFortyTwoNum
        ring
      linarith

    have hvalue : pairFortyTwoU r₀ ≤ pairFortyTwoCapU := by
      unfold pairFortyTwoU pairFortyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyTwoCap]
    linarith

lemma pairFortyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyTwoU w ≤ pairFortyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairFortyTwoU w ≤ pairFortyTwoU r₀ at h
  dsimp [pairFortyTwoCap] at hup
  dsimp [pairFortyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairFortyTwoCap : (1 : ℝ) ≤ pairFortyTwoCap := by
  norm_num [pairFortyTwoCap, pairFortyTwoCapU, pairFortyTwoNum, pairFortyTwoDen,
    pairFortyTwoLower, pairFortyTwoUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyTwoU w) : pairValue 41 w = 2 * pairFortyTwoU w - 1 := by
  have hlower := pairU_lower (s := 41) (w := w) (by norm_num) hw hw1
  rw [pairFortyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyTwoU w ≤ 1) : pairValue 41 w = 1 := by
  have hlower := pairU_lower (s := 41) (w := w) (by norm_num) hw hw1
  rw [pairFortyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-two two-action scalar value is at most the cap. -/
lemma pairValue_fortyTwo_le_pairFortyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 41 w ≤ pairFortyTwoCap := by
  have huCap : pairFortyTwoU w ≤ pairFortyTwoCapU :=
    pairFortyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyTwoU w
  · rw [pairValue_fortyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyTwoCap]
    linarith
  · rw [pairValue_fortyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyTwoCap

lemma one_le_pairFortyTwoU_lower : 1 ≤ pairFortyTwoU pairFortyTwoLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyTwoLower := by norm_num [pairFortyTwoLower]
  have hLle : pairFortyTwoLower ≤ 19 / 20 := by norm_num [pairFortyTwoLower]
  have hL42 : pairFortyTwoLower ^ 42 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 41 - 42 * pairFortyTwoLower - pairFortyTwoLower ^ 42 := by
    nlinarith
  have hnon : 0 ≤ pairFortyTwoLower ^ 41 *
      (41 - 42 * pairFortyTwoLower - pairFortyTwoLower ^ 42) :=
    mul_nonneg (pow_nonneg hL0 41) hpos
  have hden : 0 < pairFortyTwoDen pairFortyTwoLower := pairFortyTwoDen_pos hL0
  rw [pairFortyTwoU, le_div_iff₀ hden]
  unfold pairFortyTwoNum pairFortyTwoDen
  have hid : (1 + 42 * pairFortyTwoLower ^ 41 - 41 * pairFortyTwoLower ^ 42) -
      (1 + pairFortyTwoLower ^ 41) * (1 + pairFortyTwoLower ^ 42) =
      pairFortyTwoLower ^ 41 *
        (41 - 42 * pairFortyTwoLower - pairFortyTwoLower ^ 42) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortyTwo_lower_eq_witness :
    pairValue 41 pairFortyTwoLower = pairFortyTwoWitnessValue := by
  rw [pairValue_fortyTwo_eq_two_mul_sub_one
    (by norm_num [pairFortyTwoLower]) (by norm_num [pairFortyTwoLower])
    one_le_pairFortyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyTwoWitnessValue_le_sharpMenuConstant :
    pairFortyTwoWitnessValue ≤ sharpMenuConstant 2 42 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 42) (w := pairFortyTwoLower)
    (by norm_num) (by norm_num [pairFortyTwoLower]) (by norm_num [pairFortyTwoLower])
  have hsub : (42 : ℝ) - 1 = 41 := by norm_num
  rw [hsub, pairValue_fortyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyTwo_le_pairFortyTwoCap :
    sharpMenuConstant 2 42 ≤ pairFortyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 42)]
  apply csSup_le (fixedPairValueSet_nonempty 42)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (42 : ℝ) - 1 = 41 := by norm_num
  rw [hsub]
  exact pairValue_fortyTwo_le_pairFortyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-two menus. -/
lemma universalMenuBound_two_fortyTwo_pairFortyTwoCap :
    UniversalMenuBound 2 42 pairFortyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyTwo_le_pairFortyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyTwo_pairFortyTwoCap :
    MenuMeanBound (Fin 2) 2 42 pairFortyTwoCap :=
  universalMenuBound_two_fortyTwo_pairFortyTwoCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-two sharp constant. -/
theorem sharpMenuConstant_two_fortyTwo_bracket :
    pairFortyTwoWitnessValue ≤ sharpMenuConstant 2 42 ∧
      sharpMenuConstant 2 42 ≤ pairFortyTwoCap :=
  ⟨pairFortyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyTwo_le_pairFortyTwoCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyTwoCompactWitness : ℝ :=
  1199653143552055388172081388360494113053430953473 / 1000000000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortyTwoCompactCap : ℝ :=
  599826571776027694086040694180247056526715476737 / 500000000000000000000000000000000000000000000000

lemma pairFortyTwoCompactWitness_le_witness :
    pairFortyTwoCompactWitness ≤ pairFortyTwoWitnessValue := by
  norm_num [pairFortyTwoCompactWitness, pairFortyTwoWitnessValue, pairFortyTwoU,
    pairFortyTwoNum, pairFortyTwoDen, pairFortyTwoLower]

lemma pairFortyTwoCap_le_compactCap :
    pairFortyTwoCap ≤ pairFortyTwoCompactCap := by
  norm_num [pairFortyTwoCompactCap, pairFortyTwoCap, pairFortyTwoCapU,
    pairFortyTwoNum, pairFortyTwoDen, pairFortyTwoLower, pairFortyTwoUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortyTwo_compact_bracket :
    pairFortyTwoCompactWitness ≤ sharpMenuConstant 2 42 ∧
      sharpMenuConstant 2 42 ≤ pairFortyTwoCompactCap := by
  constructor
  · exact pairFortyTwoCompactWitness_le_witness.trans
      pairFortyTwoWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyTwo_le_pairFortyTwoCap.trans
      pairFortyTwoCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyTwo_compactCap :
    UniversalMenuBound 2 42 pairFortyTwoCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyTwo_le_pairFortyTwoCap.trans
      pairFortyTwoCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyTwo_compactCap :
    MenuMeanBound (Fin 2) 2 42 pairFortyTwoCompactCap :=
  universalMenuBound_two_fortyTwo_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁴⁸`. -/
lemma pairFortyTwo_compact_bracket_width :
    pairFortyTwoCompactCap - pairFortyTwoCompactWitness =
      1 / 1000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyTwoCompactCap, pairFortyTwoCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁷`. -/
lemma pairFortyTwo_compact_bracket_width_certificate_1e47 :
    0 < pairFortyTwoCompactCap - pairFortyTwoCompactWitness ∧
      pairFortyTwoCompactCap - pairFortyTwoCompactWitness <
        1 / 100000000000000000000000000000000000000000000000 := by
  rw [pairFortyTwo_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyTwoM7
