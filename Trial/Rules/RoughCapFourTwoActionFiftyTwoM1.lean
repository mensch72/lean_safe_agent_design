import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-fifty-two bracket

At exponent fifty-two the fixed-pair scalar value is `pairValue 51 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 52*w^51 - 51*w^52) / ((1 + w^51) * (1 + w^52))`.
The derivative numerator is `w^50 * Q w`, where
`Q w = 2601*w^104 - 2704*w^103 - 206*w^52 - 2704*w + 2601`.
With `y = w + 1/w - 2`, the identity `Q w = w^52 * pairFiftyTwoShift y`
reduces the sign classification to a strictly increasing degree-fifty-two polynomial and a strictly decreasing change of variables.
The compact rational bracket has width `3 * 10^-63`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFiftyTwoM1

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-fifty-two two-action first coefficient. -/
noncomputable def pairFiftyTwoNum (w : ℝ) : ℝ := 1 + 52 * w ^ 51 - 51 * w ^ 52

/-- Denominator of the fixed exponent-fifty-two two-action first coefficient. -/
noncomputable def pairFiftyTwoDen (w : ℝ) : ℝ := (1 + w ^ 51) * (1 + w ^ 52)

/-- The first coefficient at `pairU 51 w`, as a rational function. -/
noncomputable def pairFiftyTwoU (w : ℝ) : ℝ := pairFiftyTwoNum w / pairFiftyTwoDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFiftyTwoCritical (w : ℝ) : ℝ :=
  2601 * w ^ 104 - 2704 * w ^ 103 - 206 * w ^ 52 - 2704 * w + 2601

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFiftyTwoY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-fifty-two polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-412`. -/
noncomputable def pairFiftyTwoShift (y : ℝ) : ℝ :=
    2601 * y ^ 52 +
    267800 * y ^ 51 +
    13384644 * y ^ 50 +
    432679104 * y ^ 49 +
    10170098666 * y ^ 48 +
    185260954944 * y ^ 47 +
    2722239917280 * y ^ 46 +
    33160915140496 * y ^ 45 +
    341555442638787 * y ^ 44 +
    3019072947698808 * y ^ 43 +
    23165549235914228 * y ^ 42 +
    155702505806221920 * y ^ 41 +
    923371467468683922 * y ^ 40 +
    4859892431016417504 * y ^ 39 +
    22809305901101003856 * y ^ 38 +
    95832710297009131680 * y ^ 37 +
    361571889684217682925 * y ^ 36 +
    1228143189412439066520 * y ^ 35 +
    3763047730881366067140 * y ^ 34 +
    10416614543568317036160 * y ^ 33 +
    26078794581121055772570 * y ^ 32 +
    59092783944633076809600 * y ^ 31 +
    121234163065459532329280 * y ^ 30 +
    225201091511400840413760 * y ^ 29 +
    378652422967349717770740 * y ^ 28 +
    575925660612067718880928 * y ^ 27 +
    791659898117141421769200 * y ^ 26 +
    982213824470951602588032 * y ^ 25 +
    1098169623193216722338008 * y ^ 24 +
    1104265868518289484239232 * y ^ 23 +
    996314597436489080113728 * y ^ 22 +
    804329756933707688844160 * y ^ 21 +
    579138666095005461346902 * y ^ 20 +
    370522072088123794819344 * y ^ 19 +
    209723845956482308983896 * y ^ 18 +
    104499078954094991327616 * y ^ 17 +
    45572126316268104893340 * y ^ 16 +
    17278342622995671328384 * y ^ 15 +
    5651187248874524081088 * y ^ 14 +
    1579991701238587354032 * y ^ 13 +
    373576080153964933245 * y ^ 12 +
    73747942294896160200 * y ^ 11 +
    11968928339663475180 * y ^ 10 +
    1566991479439145760 * y ^ 9 +
    161618631979904190 * y ^ 8 +
    12738414343243680 * y ^ 7 +
    736839375308400 * y ^ 6 +
    29563160346720 * y ^ 5 +
    755876258865 * y ^ 4 +
    10664920760 * y ^ 3 +
    60367476 * y ^ 2 +
    (-412)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFiftyTwoLower : ℝ :=
  9544777700927124498058028834376688289572731809620610510376995370 / 10000000000000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFiftyTwoUpper : ℝ :=
  9544777700927124498058028834376688289572731809620610510376995371 / 10000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyTwoDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFiftyTwoDen w := by
  unfold pairFiftyTwoDen
  positivity

lemma pairFiftyTwoNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 51 w = pairFiftyTwoU w := by
  unfold pairU pairFiftyTwoU pairFiftyTwoNum pairFiftyTwoDen
  norm_num [Real.rpow_natCast]
  have h51 : (1 + w ^ 51 : ℝ) ≠ 0 := by positivity
  have h52 : (1 + w ^ 52 : ℝ) ≠ 0 := by positivity
  field_simp [h51, h52]
  ring

lemma hasDerivAt_pairFiftyTwoNum (w : ℝ) :
    HasDerivAt pairFiftyTwoNum (2652 * w ^ 50 - 2652 * w ^ 51) w := by
  unfold pairFiftyTwoNum
  convert (((hasDerivAt_pow 51 w).const_mul 52).sub
    ((hasDerivAt_pow 52 w).const_mul 51) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFiftyTwoDen (w : ℝ) :
    HasDerivAt pairFiftyTwoDen (w ^ 50 * (51 + 52 * w + 103 * w ^ 52)) w := by
  unfold pairFiftyTwoDen
  convert ((hasDerivAt_pow 51 w).add_const 1).mul
    ((hasDerivAt_pow 52 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFiftyTwoU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFiftyTwoU
      (w ^ 50 * pairFiftyTwoCritical w / (pairFiftyTwoDen w) ^ 2) w := by
  have hD := (pairFiftyTwoDen_pos hw).ne'
  unfold pairFiftyTwoU
  convert (hasDerivAt_pairFiftyTwoNum w).div (hasDerivAt_pairFiftyTwoDen w) hD using 1
  unfold pairFiftyTwoCritical pairFiftyTwoNum pairFiftyTwoDen
  field_simp [hD]
  ring

lemma continuousOn_pairFiftyTwoU : ContinuousOn pairFiftyTwoU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFiftyTwoU hw.1).continuousAt.continuousWithinAt

lemma pairFiftyTwoCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFiftyTwoCritical w = w ^ 52 * pairFiftyTwoShift (pairFiftyTwoY w) := by
  unfold pairFiftyTwoCritical pairFiftyTwoShift pairFiftyTwoY
  field_simp [hw]
  ring

lemma pairFiftyTwoY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFiftyTwoY w = (1 - w) ^ 2 / w := by
  unfold pairFiftyTwoY
  field_simp [hw]
  ring

lemma pairFiftyTwoY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFiftyTwoY w := by
  rw [pairFiftyTwoY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFiftyTwoShift : StrictMonoOn pairFiftyTwoShift (Ici 0) := by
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
  unfold pairFiftyTwoShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52]

lemma strictAntiOn_pairFiftyTwoY : StrictAntiOn pairFiftyTwoY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFiftyTwoY a - pairFiftyTwoY b := by
    rw [show pairFiftyTwoY a - pairFiftyTwoY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFiftyTwoY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFiftyTwoShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFiftyTwoCritical r = 0) : pairFiftyTwoShift (pairFiftyTwoY r) = 0 := by
  have hmul : r ^ 52 * pairFiftyTwoShift (pairFiftyTwoY r) = 0 := by
    rw [← pairFiftyTwoCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 52 hr.ne')

lemma pairFiftyTwoCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyTwoCritical r₀ = 0) : 0 < pairFiftyTwoCritical w := by
  have hy : pairFiftyTwoY r₀ < pairFiftyTwoY w :=
    strictAntiOn_pairFiftyTwoY hw hr₀ h
  have hs : pairFiftyTwoShift (pairFiftyTwoY r₀) <
      pairFiftyTwoShift (pairFiftyTwoY w) :=
    strictMonoOn_pairFiftyTwoShift (pairFiftyTwoY_nonneg hr₀.1)
      (pairFiftyTwoY_nonneg hw.1) hy
  rw [pairFiftyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 52) hs

lemma pairFiftyTwoCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyTwoCritical r₀ = 0) : pairFiftyTwoCritical w < 0 := by
  have hy : pairFiftyTwoY w < pairFiftyTwoY r₀ :=
    strictAntiOn_pairFiftyTwoY hr₀ hw h
  have hs : pairFiftyTwoShift (pairFiftyTwoY w) <
      pairFiftyTwoShift (pairFiftyTwoY r₀) :=
    strictMonoOn_pairFiftyTwoShift (pairFiftyTwoY_nonneg hw.1)
      (pairFiftyTwoY_nonneg hr₀.1) hy
  rw [pairFiftyTwoShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFiftyTwoCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 52) hs

lemma deriv_pairFiftyTwoU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFiftyTwoCritical r₀ = 0) : 0 < deriv pairFiftyTwoU w := by
  rw [(hasDerivAt_pairFiftyTwoU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 50)
      (pairFiftyTwoCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyTwoDen_pos hw.1.le))

lemma deriv_pairFiftyTwoU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFiftyTwoCritical r₀ = 0) : deriv pairFiftyTwoU w < 0 := by
  rw [(hasDerivAt_pairFiftyTwoU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 50)
      (pairFiftyTwoCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFiftyTwoDen_pos hw.1.le))

/-- The unique critical point lies between the two rational endpoints. -/
lemma exists_pairFiftyTwoCritical_root :
    ∃ r ∈ Ioo pairFiftyTwoLower pairFiftyTwoUpper, pairFiftyTwoCritical r = 0 := by
  have hcont : ContinuousOn pairFiftyTwoCritical (Icc pairFiftyTwoLower pairFiftyTwoUpper) := by
    unfold pairFiftyTwoCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFiftyTwoCritical pairFiftyTwoLower := by
    norm_num [pairFiftyTwoCritical, pairFiftyTwoLower]
  have hupneg : pairFiftyTwoCritical pairFiftyTwoUpper < 0 := by
    norm_num [pairFiftyTwoCritical, pairFiftyTwoUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFiftyTwoCritical pairFiftyTwoLower)
      (-pairFiftyTwoCritical pairFiftyTwoUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFiftyTwoLower, pairFiftyTwoUpper] : pairFiftyTwoLower ≤ pairFiftyTwoUpper)
    hcont.neg hzero
  have hroot : pairFiftyTwoCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFiftyTwoLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFiftyTwoUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the rational interval. -/
theorem exists_pairFiftyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFiftyTwoLower pairFiftyTwoUpper,
      pairFiftyTwoCritical r₀ = 0 ∧
      IsMaxOn pairFiftyTwoU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFiftyTwoU w < pairFiftyTwoU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFiftyTwoCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFiftyTwoLower] : (0 : ℝ) < pairFiftyTwoLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFiftyTwoUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFiftyTwoU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFiftyTwoU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyTwoU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFiftyTwoU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFiftyTwoU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFiftyTwoU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFiftyTwoCapU : ℝ :=
  pairFiftyTwoNum pairFiftyTwoUpper / pairFiftyTwoDen pairFiftyTwoLower

/-- Rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFiftyTwoWitnessValue : ℝ :=
  2 * pairFiftyTwoU pairFiftyTwoLower - 1

/-- Rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFiftyTwoCap : ℝ := 2 * pairFiftyTwoCapU - 1

lemma monotoneOn_pairFiftyTwoNum : MonotoneOn pairFiftyTwoNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFiftyTwoNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFiftyTwoNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFiftyTwoNum w).deriv]
    have hw51 : w ^ 51 = w ^ 50 * w := by rw [pow_succ]
    rw [hw51]
    have h := mul_nonneg (pow_nonneg hw.1.le 50) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFiftyTwoDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFiftyTwoDen a ≤ pairFiftyTwoDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFiftyTwoDen
  gcongr

/-- Value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFiftyTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFiftyTwoLower pairFiftyTwoUpper,
      pairFiftyTwoCritical r₀ = 0 ∧
      IsMaxOn pairFiftyTwoU (Icc 0 1) r₀ ∧
      pairFiftyTwoWitnessValue < 2 * pairFiftyTwoU r₀ - 1 ∧
      2 * pairFiftyTwoU r₀ - 1 ≤ pairFiftyTwoCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFiftyTwo_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFiftyTwoLower] : (0 : ℝ) ≤ pairFiftyTwoLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFiftyTwoUpper] : pairFiftyTwoUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFiftyTwoLower
      (by constructor <;> norm_num [pairFiftyTwoLower]) (ne_of_lt hr₀.1)
    dsimp [pairFiftyTwoWitnessValue]
    linarith
  · have hN : pairFiftyTwoNum r₀ ≤ pairFiftyTwoNum pairFiftyTwoUpper :=
      monotoneOn_pairFiftyTwoNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFiftyTwoUpper]) hr₀.2.le
    have hD : pairFiftyTwoDen pairFiftyTwoLower ≤ pairFiftyTwoDen r₀ :=
      pairFiftyTwoDen_mono (by norm_num [pairFiftyTwoLower]) hr₀.1.le
    have hDr : 0 < pairFiftyTwoDen r₀ := pairFiftyTwoDen_pos hr₀0
    have hDl : 0 < pairFiftyTwoDen pairFiftyTwoLower :=
      pairFiftyTwoDen_pos (by norm_num [pairFiftyTwoLower])
    have hU0 : (0 : ℝ) ≤ pairFiftyTwoUpper := by norm_num [pairFiftyTwoUpper]
    have hU1 : pairFiftyTwoUpper ≤ 1 := by norm_num [pairFiftyTwoUpper]
    have hNu : 0 ≤ pairFiftyTwoNum pairFiftyTwoUpper := by
      have hw51 : 0 ≤ pairFiftyTwoUpper ^ 51 := pow_nonneg hU0 51
      have hlin : 0 ≤ 52 - 51 * pairFiftyTwoUpper := by nlinarith
      have hprod : 0 ≤ pairFiftyTwoUpper ^ 51 * (52 - 51 * pairFiftyTwoUpper) :=
        mul_nonneg hw51 hlin
      have hid : pairFiftyTwoNum pairFiftyTwoUpper =
          1 + pairFiftyTwoUpper ^ 51 * (52 - 51 * pairFiftyTwoUpper) := by
        unfold pairFiftyTwoNum
        ring
      linarith

    have hvalue : pairFiftyTwoU r₀ ≤ pairFiftyTwoCapU := by
      unfold pairFiftyTwoU pairFiftyTwoCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFiftyTwoCap]
    linarith

lemma pairFiftyTwoU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFiftyTwoU w ≤ pairFiftyTwoCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFiftyTwo_maximizer_value_bounds
  have h := hmax hw
  change pairFiftyTwoU w ≤ pairFiftyTwoU r₀ at h
  dsimp [pairFiftyTwoCap] at hup
  dsimp [pairFiftyTwoCapU] at hup ⊢
  linarith

lemma one_le_pairFiftyTwoCap : (1 : ℝ) ≤ pairFiftyTwoCap := by
  norm_num [pairFiftyTwoCap, pairFiftyTwoCapU, pairFiftyTwoNum, pairFiftyTwoDen,
    pairFiftyTwoLower, pairFiftyTwoUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fiftyTwo_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFiftyTwoU w) : pairValue 51 w = 2 * pairFiftyTwoU w - 1 := by
  have hlower := pairU_lower (s := 51) (w := w) (by norm_num) hw hw1
  rw [pairFiftyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyTwoU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFiftyTwoU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fiftyTwo_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFiftyTwoU w ≤ 1) : pairValue 51 w = 1 := by
  have hlower := pairU_lower (s := 51) (w := w) (by norm_num) hw hw1
  rw [pairFiftyTwoNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFiftyTwoNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFiftyTwoU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-fifty-two two-action scalar value is at most the cap. -/
lemma pairValue_fiftyTwo_le_pairFiftyTwoCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 51 w ≤ pairFiftyTwoCap := by
  have huCap : pairFiftyTwoU w ≤ pairFiftyTwoCapU :=
    pairFiftyTwoU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFiftyTwoU w
  · rw [pairValue_fiftyTwo_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFiftyTwoCap]
    linarith
  · rw [pairValue_fiftyTwo_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFiftyTwoCap

lemma one_le_pairFiftyTwoU_lower : 1 ≤ pairFiftyTwoU pairFiftyTwoLower := by
  have hL0 : (0 : ℝ) ≤ pairFiftyTwoLower := by norm_num [pairFiftyTwoLower]
  have hLle : pairFiftyTwoLower ≤ 24 / 25 := by norm_num [pairFiftyTwoLower]
  have hL52 : pairFiftyTwoLower ^ 52 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 51 - 52 * pairFiftyTwoLower - pairFiftyTwoLower ^ 52 := by
    nlinarith [hLle, hL52]
  have hnon : 0 ≤ pairFiftyTwoLower ^ 51 *
      (51 - 52 * pairFiftyTwoLower - pairFiftyTwoLower ^ 52) :=
    mul_nonneg (pow_nonneg hL0 51) hpos
  have hden : 0 < pairFiftyTwoDen pairFiftyTwoLower := pairFiftyTwoDen_pos hL0
  rw [pairFiftyTwoU, le_div_iff₀ hden]
  unfold pairFiftyTwoNum pairFiftyTwoDen
  have hid : (1 + 52 * pairFiftyTwoLower ^ 51 - 51 * pairFiftyTwoLower ^ 52) -
      (1 + pairFiftyTwoLower ^ 51) * (1 + pairFiftyTwoLower ^ 52) =
      pairFiftyTwoLower ^ 51 *
        (51 - 52 * pairFiftyTwoLower - pairFiftyTwoLower ^ 52) := by ring
  nlinarith

/-- Evaluation of the rational witness. -/
lemma pairValue_fiftyTwo_lower_eq_witness :
    pairValue 51 pairFiftyTwoLower = pairFiftyTwoWitnessValue := by
  rw [pairValue_fiftyTwo_eq_two_mul_sub_one
    (by norm_num [pairFiftyTwoLower]) (by norm_num [pairFiftyTwoLower])
    one_le_pairFiftyTwoU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFiftyTwoWitnessValue_le_sharpMenuConstant :
    pairFiftyTwoWitnessValue ≤ sharpMenuConstant 2 52 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 52) (w := pairFiftyTwoLower)
    (by norm_num) (by norm_num [pairFiftyTwoLower]) (by norm_num [pairFiftyTwoLower])
  have hsub : (52 : ℝ) - 1 = 51 := by norm_num
  rw [hsub, pairValue_fiftyTwo_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fiftyTwo_le_pairFiftyTwoCap :
    sharpMenuConstant 2 52 ≤ pairFiftyTwoCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 52)]
  apply csSup_le (fixedPairValueSet_nonempty 52)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (52 : ℝ) - 1 = 51 := by norm_num
  rw [hsub]
  exact pairValue_fiftyTwo_le_pairFiftyTwoCap hw hw1

/-- The cap is universally admissible for two-action exponent-fifty-two menus. -/
lemma universalMenuBound_two_fiftyTwo_pairFiftyTwoCap :
    UniversalMenuBound 2 52 pairFiftyTwoCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fiftyTwo_le_pairFiftyTwoCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyTwo_pairFiftyTwoCap :
    MenuMeanBound (Fin 2) 2 52 pairFiftyTwoCap :=
  universalMenuBound_two_fiftyTwo_pairFiftyTwoCap (Fin 2)

/-- Tight rational bracket for the two-action exponent-fifty-two sharp constant. -/
theorem sharpMenuConstant_two_fiftyTwo_bracket :
    pairFiftyTwoWitnessValue ≤ sharpMenuConstant 2 52 ∧
      sharpMenuConstant 2 52 ≤ pairFiftyTwoCap :=
  ⟨pairFiftyTwoWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fiftyTwo_le_pairFiftyTwoCap⟩

/-- A compact rational lower endpoint for the sharp constant. -/
noncomputable def pairFiftyTwoCompactWitness : ℝ :=
  1199662083938378954644879244151165730490306637349723656580227438 / 1000000000000000000000000000000000000000000000000000000000000000

/-- A compact rational upper cap for the sharp constant. -/
noncomputable def pairFiftyTwoCompactCap : ℝ :=
  1199662083938378954644879244151165730490306637349723656580227441 / 1000000000000000000000000000000000000000000000000000000000000000

lemma pairFiftyTwoCompactWitness_le_witness :
    pairFiftyTwoCompactWitness ≤ pairFiftyTwoWitnessValue := by
  norm_num [pairFiftyTwoCompactWitness, pairFiftyTwoWitnessValue, pairFiftyTwoU,
    pairFiftyTwoNum, pairFiftyTwoDen, pairFiftyTwoLower]

lemma pairFiftyTwoCap_le_compactCap :
    pairFiftyTwoCap ≤ pairFiftyTwoCompactCap := by
  norm_num [pairFiftyTwoCompactCap, pairFiftyTwoCap, pairFiftyTwoCapU,
    pairFiftyTwoNum, pairFiftyTwoDen, pairFiftyTwoLower, pairFiftyTwoUpper]

/-- The sharp constant bracketed by compact rational endpoints. -/
theorem sharpMenuConstant_two_fiftyTwo_compact_bracket :
    pairFiftyTwoCompactWitness ≤ sharpMenuConstant 2 52 ∧
      sharpMenuConstant 2 52 ≤ pairFiftyTwoCompactCap := by
  constructor
  · exact pairFiftyTwoCompactWitness_le_witness.trans
      pairFiftyTwoWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fiftyTwo_le_pairFiftyTwoCap.trans
      pairFiftyTwoCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fiftyTwo_compactCap :
    UniversalMenuBound 2 52 pairFiftyTwoCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fiftyTwo_le_pairFiftyTwoCap.trans
      pairFiftyTwoCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fiftyTwo_compactCap :
    MenuMeanBound (Fin 2) 2 52 pairFiftyTwoCompactCap :=
  universalMenuBound_two_fiftyTwo_compactCap (Fin 2)

/-- The compact rational bracket has width `3 * 10⁻⁶³`. -/
lemma pairFiftyTwo_compact_bracket_width :
    pairFiftyTwoCompactCap - pairFiftyTwoCompactWitness =
      3 / 1000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFiftyTwoCompactCap, pairFiftyTwoCompactWitness]

/-- The compact rational bracket has positive width below `10⁻⁶²`. -/
lemma pairFiftyTwo_compact_bracket_width_certificate_1e62 :
    0 < pairFiftyTwoCompactCap - pairFiftyTwoCompactWitness ∧
      pairFiftyTwoCompactCap - pairFiftyTwoCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000000000000 := by
  rw [pairFiftyTwo_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFiftyTwoM1
