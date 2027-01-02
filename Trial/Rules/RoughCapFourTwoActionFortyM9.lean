import Trial.Rules.RoughCapFourTwoActionThirtyNineM5
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty bracket

At exponent forty the fixed-pair scalar value is `pairValue 39 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 40*w^39 - 39*w^40) / ((1 + w^39) * (1 + w^40))`.
The derivative numerator is `w^38 * Q w`, where
`Q w = 1521*w^80 - 1600*w^79 - 158*w^40 - 1600*w + 1521`.
With `y = w + 1/w - 2`, the identity `Q w = w^40 * pairFortyShift y`
reduces the sign classification to a strictly increasing degree-forty
polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-42`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyM9

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty two-action first coefficient. -/
noncomputable def pairFortyNum (w : ℝ) : ℝ := 1 + 40 * w ^ 39 - 39 * w ^ 40

/-- Denominator of the fixed exponent-forty two-action first coefficient. -/
noncomputable def pairFortyDen (w : ℝ) : ℝ := (1 + w ^ 39) * (1 + w ^ 40)

/-- The first coefficient at `pairU 39 w`, as a rational function. -/
noncomputable def pairFortyU (w : ℝ) : ℝ := pairFortyNum w / pairFortyDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyCritical (w : ℝ) : ℝ :=
  1521 * w ^ 80 - 1600 * w ^ 79 - 158 * w ^ 40 - 1600 * w + 1521

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairFortyShift (y : ℝ) : ℝ :=
    1521 * y ^ 40 +
    120080 * y ^ 39 +
    4559880 * y ^ 38 +
    110916000 * y ^ 37 +
    1941748900 * y ^ 36 +
    26061119136 * y ^ 35 +
    278933775120 * y ^ 34 +
    2445064510720 * y ^ 33 +
    17890026919050 * y ^ 32 +
    110802747369600 * y ^ 31 +
    587083271787584 * y ^ 30 +
    2682633869610240 * y ^ 29 +
    10636872089070240 * y ^ 28 +
    36769434381971200 * y ^ 27 +
    111194126374896000 * y ^ 26 +
    294886823146224192 * y ^ 25 +
    686874689330759475 * y ^ 24 +
    1406276898806379600 * y ^ 23 +
    2530669680042777000 * y ^ 22 +
    4000022585330772000 * y ^ 21 +
    5545455040120855860 * y ^ 20 +
    6728734661074826400 * y ^ 19 +
    7125208925616272400 * y ^ 18 +
    6560294662971504000 * y ^ 17 +
    5227734809555417250 * y ^ 16 +
    3585322520252130112 * y ^ 15 +
    2101907407425440160 * y ^ 14 +
    1044735042744005760 * y ^ 13 +
    435915940453994000 * y ^ 12 +
    150862444595990400 * y ^ 11 +
    42672520042865856 * y ^ 10 +
    9686713032430720 * y ^ 9 +
    1724479663851945 * y ^ 8 +
    233695719550800 * y ^ 7 +
    23165915554600 * y ^ 6 +
    1588519923744 * y ^ 5 +
    69266857140 * y ^ 4 +
    1664068640 * y ^ 3 +
    16021200 * y ^ 2 +
    (-316)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyLower : ℝ :=
  94106179985004390812824166173257176940075389 / 100000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyUpper : ℝ :=
  941061799850043908128241661732571769400753891 / 1000000000000000000000000000000000000000000000

lemma pairFortyDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyDen w := by
  unfold pairFortyDen
  positivity

lemma pairFortyNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 39 w = pairFortyU w := by
  unfold pairU pairFortyU pairFortyNum pairFortyDen
  norm_num [Real.rpow_natCast]
  have h39 : (1 + w ^ 39 : ℝ) ≠ 0 := by positivity
  have h40 : (1 + w ^ 40 : ℝ) ≠ 0 := by positivity
  field_simp [h39, h40]
  ring

lemma hasDerivAt_pairFortyNum (w : ℝ) :
    HasDerivAt pairFortyNum (1560 * w ^ 38 - 1560 * w ^ 39) w := by
  unfold pairFortyNum
  convert (((hasDerivAt_pow 39 w).const_mul 40).sub
    ((hasDerivAt_pow 40 w).const_mul 39) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyDen (w : ℝ) :
    HasDerivAt pairFortyDen (w ^ 38 * (39 + 40 * w + 79 * w ^ 40)) w := by
  unfold pairFortyDen
  convert ((hasDerivAt_pow 39 w).add_const 1).mul
    ((hasDerivAt_pow 40 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyU
      (w ^ 38 * pairFortyCritical w / (pairFortyDen w) ^ 2) w := by
  have hD := (pairFortyDen_pos hw).ne'
  unfold pairFortyU
  convert (hasDerivAt_pairFortyNum w).div (hasDerivAt_pairFortyDen w) hD using 1
  unfold pairFortyCritical pairFortyNum pairFortyDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyU : ContinuousOn pairFortyU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyU hw.1).continuousAt.continuousWithinAt

lemma pairFortyCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyCritical w = w ^ 40 * pairFortyShift (pairFortyY w) := by
  unfold pairFortyCritical pairFortyShift pairFortyY
  field_simp [hw]
  ring

lemma pairFortyY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyY w = (1 - w) ^ 2 / w := by
  unfold pairFortyY
  field_simp [hw]
  ring

lemma pairFortyY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyY w := by
  rw [pairFortyY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyShift : StrictMonoOn pairFortyShift (Ici 0) := by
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
  unfold pairFortyShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairFortyY : StrictAntiOn pairFortyY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyY a - pairFortyY b := by
    rw [show pairFortyY a - pairFortyY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyCritical r = 0) : pairFortyShift (pairFortyY r) = 0 := by
  have hmul : r ^ 40 * pairFortyShift (pairFortyY r) = 0 := by
    rw [← pairFortyCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 40 hr.ne')

lemma pairFortyCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyCritical r₀ = 0) : 0 < pairFortyCritical w := by
  have hy : pairFortyY r₀ < pairFortyY w :=
    strictAntiOn_pairFortyY hw hr₀ h
  have hs : pairFortyShift (pairFortyY r₀) <
      pairFortyShift (pairFortyY w) :=
    strictMonoOn_pairFortyShift (pairFortyY_nonneg hr₀.1)
      (pairFortyY_nonneg hw.1) hy
  rw [pairFortyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 40) hs

lemma pairFortyCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyCritical r₀ = 0) : pairFortyCritical w < 0 := by
  have hy : pairFortyY w < pairFortyY r₀ :=
    strictAntiOn_pairFortyY hr₀ hw h
  have hs : pairFortyShift (pairFortyY w) <
      pairFortyShift (pairFortyY r₀) :=
    strictMonoOn_pairFortyShift (pairFortyY_nonneg hw.1)
      (pairFortyY_nonneg hr₀.1) hy
  rw [pairFortyShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 40) hs

lemma deriv_pairFortyU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyCritical r₀ = 0) : 0 < deriv pairFortyU w := by
  rw [(hasDerivAt_pairFortyU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 38)
      (pairFortyCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyDen_pos hw.1.le))

lemma deriv_pairFortyU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyCritical r₀ = 0) : deriv pairFortyU w < 0 := by
  rw [(hasDerivAt_pairFortyU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 38)
      (pairFortyCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortyCritical_root :
    ∃ r ∈ Ioo pairFortyLower pairFortyUpper, pairFortyCritical r = 0 := by
  have hcont : ContinuousOn pairFortyCritical (Icc pairFortyLower pairFortyUpper) := by
    unfold pairFortyCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyCritical pairFortyLower := by
    norm_num [pairFortyCritical, pairFortyLower]
  have hupneg : pairFortyCritical pairFortyUpper < 0 := by
    norm_num [pairFortyCritical, pairFortyUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyCritical pairFortyLower)
      (-pairFortyCritical pairFortyUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyLower, pairFortyUpper] : pairFortyLower ≤ pairFortyUpper)
    hcont.neg hzero
  have hroot : pairFortyCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairForty_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyLower pairFortyUpper,
      pairFortyCritical r₀ = 0 ∧
      IsMaxOn pairFortyU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyU w < pairFortyU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyLower] : (0 : ℝ) < pairFortyLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyCapU : ℝ :=
  pairFortyNum pairFortyUpper / pairFortyDen pairFortyLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyWitnessValue : ℝ :=
  2 * pairFortyU pairFortyLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyCap : ℝ := 2 * pairFortyCapU - 1

lemma monotoneOn_pairFortyNum : MonotoneOn pairFortyNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 38) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyDen a ≤ pairFortyDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairForty_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyLower pairFortyUpper,
      pairFortyCritical r₀ = 0 ∧
      IsMaxOn pairFortyU (Icc 0 1) r₀ ∧
      pairFortyWitnessValue < 2 * pairFortyU r₀ - 1 ∧
      2 * pairFortyU r₀ - 1 ≤ pairFortyCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairForty_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyLower] : (0 : ℝ) ≤ pairFortyLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyUpper] : pairFortyUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyLower
      (by constructor <;> norm_num [pairFortyLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyWitnessValue]
    linarith
  · have hN : pairFortyNum r₀ ≤ pairFortyNum pairFortyUpper :=
      monotoneOn_pairFortyNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyUpper]) hr₀.2.le
    have hD : pairFortyDen pairFortyLower ≤ pairFortyDen r₀ :=
      pairFortyDen_mono (by norm_num [pairFortyLower]) hr₀.1.le
    have hDr : 0 < pairFortyDen r₀ := pairFortyDen_pos hr₀0
    have hDl : 0 < pairFortyDen pairFortyLower :=
      pairFortyDen_pos (by norm_num [pairFortyLower])
    have hU0 : (0 : ℝ) ≤ pairFortyUpper := by norm_num [pairFortyUpper]
    have hU1 : pairFortyUpper ≤ 1 := by norm_num [pairFortyUpper]
    have hNu : 0 ≤ pairFortyNum pairFortyUpper := by
      have hw38 : 0 ≤ pairFortyUpper ^ 39 := pow_nonneg hU0 39
      have hlin : 0 ≤ 40 - 39 * pairFortyUpper := by nlinarith
      have hprod : 0 ≤ pairFortyUpper ^ 39 * (40 - 39 * pairFortyUpper) :=
        mul_nonneg hw38 hlin
      have hid : pairFortyNum pairFortyUpper =
          1 + pairFortyUpper ^ 39 * (40 - 39 * pairFortyUpper) := by
        unfold pairFortyNum
        ring
      linarith
    have hvalue : pairFortyU r₀ ≤ pairFortyCapU := by
      unfold pairFortyU pairFortyCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyCap]
    linarith

lemma pairFortyU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyU w ≤ pairFortyCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairForty_maximizer_value_bounds
  have h := hmax hw
  change pairFortyU w ≤ pairFortyU r₀ at h
  dsimp [pairFortyCap] at hup
  dsimp [pairFortyCapU] at hup ⊢
  linarith

lemma one_le_pairFortyCap : (1 : ℝ) ≤ pairFortyCap := by
  norm_num [pairFortyCap, pairFortyCapU, pairFortyNum, pairFortyDen,
    pairFortyLower, pairFortyUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtyNine_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyU w) : pairValue 39 w = 2 * pairFortyU w - 1 := by
  have hlower := pairU_lower (s := 39) (w := w) (by norm_num) hw hw1
  rw [pairFortyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtyNine_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyU w ≤ 1) : pairValue 39 w = 1 := by
  have hlower := pairU_lower (s := 39) (w := w) (by norm_num) hw hw1
  rw [pairFortyNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty two-action scalar value is at most the cap. -/
lemma pairValue_thirtyNine_le_pairFortyCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 39 w ≤ pairFortyCap := by
  have huCap : pairFortyU w ≤ pairFortyCapU :=
    pairFortyU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyU w
  · rw [pairValue_thirtyNine_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyCap]
    linarith
  · rw [pairValue_thirtyNine_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyCap

lemma one_le_pairFortyU_lower : 1 ≤ pairFortyU pairFortyLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyLower := by norm_num [pairFortyLower]
  have hLle : pairFortyLower ≤ 19 / 20 := by norm_num [pairFortyLower]
  have hL40 : pairFortyLower ^ 40 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 39 - 40 * pairFortyLower - pairFortyLower ^ 40 := by
    nlinarith
  have hnon : 0 ≤ pairFortyLower ^ 39 *
      (39 - 40 * pairFortyLower - pairFortyLower ^ 40) :=
    mul_nonneg (pow_nonneg hL0 39) hpos
  have hden : 0 < pairFortyDen pairFortyLower := pairFortyDen_pos hL0
  rw [pairFortyU, le_div_iff₀ hden]
  unfold pairFortyNum pairFortyDen
  have hid : (1 + 40 * pairFortyLower ^ 39 - 39 * pairFortyLower ^ 40) -
      (1 + pairFortyLower ^ 39) * (1 + pairFortyLower ^ 40) =
      pairFortyLower ^ 39 *
        (39 - 40 * pairFortyLower - pairFortyLower ^ 40) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtyNine_lower_eq_witness :
    pairValue 39 pairFortyLower = pairFortyWitnessValue := by
  rw [pairValue_thirtyNine_eq_two_mul_sub_one
    (by norm_num [pairFortyLower]) (by norm_num [pairFortyLower])
    one_le_pairFortyU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyWitnessValue_le_sharpMenuConstant :
    pairFortyWitnessValue ≤ sharpMenuConstant 2 40 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 40) (w := pairFortyLower)
    (by norm_num) (by norm_num [pairFortyLower]) (by norm_num [pairFortyLower])
  have hsub : (40 : ℝ) - 1 = 39 := by norm_num
  rw [hsub, pairValue_thirtyNine_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_forty_le_pairFortyCap :
    sharpMenuConstant 2 40 ≤ pairFortyCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 40)]
  apply csSup_le (fixedPairValueSet_nonempty 40)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (40 : ℝ) - 1 = 39 := by norm_num
  rw [hsub]
  exact pairValue_thirtyNine_le_pairFortyCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty menus. -/
lemma universalMenuBound_two_forty_pairFortyCap :
    UniversalMenuBound 2 40 pairFortyCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_forty_le_pairFortyCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_forty_pairFortyCap :
    MenuMeanBound (Fin 2) 2 40 pairFortyCap :=
  universalMenuBound_two_forty_pairFortyCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty sharp constant. -/
theorem sharpMenuConstant_two_forty_bracket :
    pairFortyWitnessValue ≤ sharpMenuConstant 2 40 ∧
      sharpMenuConstant 2 40 ≤ pairFortyCap :=
  ⟨pairFortyWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_forty_le_pairFortyCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyCompactWitness : ℝ :=
  1199650496202891162537120004708444751225177 / 1000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortyCompactCap : ℝ :=
  599825248101445581268560002354222375612589 / 500000000000000000000000000000000000000000

lemma pairFortyCompactWitness_le_witness :
    pairFortyCompactWitness ≤ pairFortyWitnessValue := by
  norm_num [pairFortyCompactWitness, pairFortyWitnessValue, pairFortyU,
    pairFortyNum, pairFortyDen, pairFortyLower]

lemma pairFortyCap_le_compactCap :
    pairFortyCap ≤ pairFortyCompactCap := by
  norm_num [pairFortyCompactCap, pairFortyCap, pairFortyCapU,
    pairFortyNum, pairFortyDen, pairFortyLower, pairFortyUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_forty_compact_bracket :
    pairFortyCompactWitness ≤ sharpMenuConstant 2 40 ∧
      sharpMenuConstant 2 40 ≤ pairFortyCompactCap := by
  constructor
  · exact pairFortyCompactWitness_le_witness.trans
      pairFortyWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_forty_le_pairFortyCap.trans
      pairFortyCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_forty_compactCap :
    UniversalMenuBound 2 40 pairFortyCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_forty_le_pairFortyCap.trans
      pairFortyCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_forty_compactCap :
    MenuMeanBound (Fin 2) 2 40 pairFortyCompactCap :=
  universalMenuBound_two_forty_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁴²`. -/
lemma pairForty_compact_bracket_width :
    pairFortyCompactCap - pairFortyCompactWitness =
      1 / 1000000000000000000000000000000000000000000 := by
  norm_num [pairFortyCompactCap, pairFortyCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁰`. -/
lemma pairForty_compact_bracket_width_certificate_1e40 :
    0 < pairFortyCompactCap - pairFortyCompactWitness ∧
      pairFortyCompactCap - pairFortyCompactWitness <
        1 / 10000000000000000000000000000000000000000 := by
  rw [pairForty_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyM9
