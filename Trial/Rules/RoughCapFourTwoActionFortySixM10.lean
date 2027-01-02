import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-six bracket

At exponent forty-six the fixed-pair scalar value is `pairValue 45 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 46*w^45 - 45*w^46) / ((1 + w^45) * (1 + w^46))`.
The derivative numerator is `w^44 * Q w`, where
`Q w = 2025*w^92 - 2116*w^91 - 182*w^46 - 2116*w + 2025`.
With `y = w + 1/w - 2`, the identity `Q w = w^46 * pairFortySixShift y`
reduces the sign classification to a strictly increasing degree-forty-six polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-50`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortySixM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-six two-action first coefficient. -/
noncomputable def pairFortySixNum (w : ℝ) : ℝ := 1 + 46 * w ^ 45 - 45 * w ^ 46

/-- Denominator of the fixed exponent-forty-six two-action first coefficient. -/
noncomputable def pairFortySixDen (w : ℝ) : ℝ := (1 + w ^ 45) * (1 + w ^ 46)

/-- The first coefficient at `pairU 45 w`, as a rational function. -/
noncomputable def pairFortySixU (w : ℝ) : ℝ := pairFortySixNum w / pairFortySixDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortySixCritical (w : ℝ) : ℝ :=
  2025 * w ^ 92 - 2116 * w ^ 91 - 182 * w ^ 46 - 2116 * w + 2025

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortySixY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-six polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-364`. -/
noncomputable def pairFortySixShift (y : ℝ) : ℝ :=
    2025 * y ^46 +
    184184 * y ^45 +
    8099910 * y ^44 +
    229434660 * y ^43 +
    4704697725 * y ^42 +
    74421219600 * y ^41 +
    944996268762 * y ^40 +
    9896664220560 * y ^39 +
    87161402838510 * y ^38 +
    655003290942000 * y ^37 +
    4246964067846500 * y ^36 +
    23966114633255340 * y ^35 +
    118514489060392425 * y ^34 +
    516360779065588800 * y ^33 +
    1990689355517528250 * y ^32 +
    6813632836542168000 * y ^31 +
    20758489506840886164 * y ^30 +
    56399908993971510240 * y ^29 +
    136833243004454363640 * y ^28 +
    296664665903094689200 * y ^27 +
    574928408596057015500 * y ^26 +
    995729070757056787008 * y ^25 +
    1540111252117922429400 * y ^24 +
    2124952787310039086400 * y ^23 +
    2611140255098580933000 * y ^22 +
    2851530945250513780800 * y ^21 +
    2760248209074151179888 * y ^20 +
    2360738599866050351220 * y ^19 +
    1777096687263741984595 * y ^18 +
    1172095439875581967200 * y ^17 +
    673714694436681847950 * y ^16 +
    335360203452926075424 * y ^15 +
    143497423617304551795 * y ^14 +
    52319292141153721320 * y ^13 +
    16085437685296229250 * y ^12 +
    4118349537237253500 * y ^11 +
    864853402819823235 * y ^10 +
    146210340594609200 * y ^9 +
    19437844436050950 * y ^8 +
    1971717102558000 * y ^7 +
    146590078703250 * y ^6 +
    7551176737104 * y ^5 +
    247669790940 * y ^4 +
    4479815340 * y ^3 +
    32493825 * y ^2 +
    (-364)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortySixLower : ℝ :=
  9486311294768590534669507248964962729320498725221563 / 10000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortySixUpper : ℝ :=
  9486311294768590534669507248964962729320498725221564 / 10000000000000000000000000000000000000000000000000000

lemma pairFortySixDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortySixDen w := by
  unfold pairFortySixDen
  positivity

lemma pairFortySixNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 45 w = pairFortySixU w := by
  unfold pairU pairFortySixU pairFortySixNum pairFortySixDen
  norm_num [Real.rpow_natCast]
  have h44' : (1 + w ^ 45 : ℝ) ≠ 0 := by positivity
  have h45 : (1 + w ^ 46 : ℝ) ≠ 0 := by positivity
  field_simp [h44', h45]
  ring

lemma hasDerivAt_pairFortySixNum (w : ℝ) :
    HasDerivAt pairFortySixNum (2070 * w ^ 44 - 2070 * w ^ 45) w := by
  unfold pairFortySixNum
  convert (((hasDerivAt_pow 45 w).const_mul 46).sub
    ((hasDerivAt_pow 46 w).const_mul 45) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortySixDen (w : ℝ) :
    HasDerivAt pairFortySixDen (w ^ 44 * (45 + 46 * w + 91 * w ^ 46)) w := by
  unfold pairFortySixDen
  convert ((hasDerivAt_pow 45 w).add_const 1).mul
    ((hasDerivAt_pow 46 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortySixU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortySixU
      (w ^ 44 * pairFortySixCritical w / (pairFortySixDen w) ^ 2) w := by
  have hD := (pairFortySixDen_pos hw).ne'
  unfold pairFortySixU
  convert (hasDerivAt_pairFortySixNum w).div (hasDerivAt_pairFortySixDen w) hD using 1
  unfold pairFortySixCritical pairFortySixNum pairFortySixDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortySixU : ContinuousOn pairFortySixU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortySixU hw.1).continuousAt.continuousWithinAt

lemma pairFortySixCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortySixCritical w = w ^ 46 * pairFortySixShift (pairFortySixY w) := by
  unfold pairFortySixCritical pairFortySixShift pairFortySixY
  field_simp [hw]
  ring

lemma pairFortySixY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortySixY w = (1 - w) ^ 2 / w := by
  unfold pairFortySixY
  field_simp [hw]
  ring

lemma pairFortySixY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortySixY w := by
  rw [pairFortySixY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortySixShift : StrictMonoOn pairFortySixShift (Ici 0) := by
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
  unfold pairFortySixShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46]

lemma strictAntiOn_pairFortySixY : StrictAntiOn pairFortySixY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortySixY a - pairFortySixY b := by
    rw [show pairFortySixY a - pairFortySixY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortySixY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortySixShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortySixCritical r = 0) : pairFortySixShift (pairFortySixY r) = 0 := by
  have hmul : r ^ 46 * pairFortySixShift (pairFortySixY r) = 0 := by
    rw [← pairFortySixCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 46 hr.ne')

lemma pairFortySixCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortySixCritical r₀ = 0) : 0 < pairFortySixCritical w := by
  have hy : pairFortySixY r₀ < pairFortySixY w :=
    strictAntiOn_pairFortySixY hw hr₀ h
  have hs : pairFortySixShift (pairFortySixY r₀) <
      pairFortySixShift (pairFortySixY w) :=
    strictMonoOn_pairFortySixShift (pairFortySixY_nonneg hr₀.1)
      (pairFortySixY_nonneg hw.1) hy
  rw [pairFortySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortySixCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 46) hs

lemma pairFortySixCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortySixCritical r₀ = 0) : pairFortySixCritical w < 0 := by
  have hy : pairFortySixY w < pairFortySixY r₀ :=
    strictAntiOn_pairFortySixY hr₀ hw h
  have hs : pairFortySixShift (pairFortySixY w) <
      pairFortySixShift (pairFortySixY r₀) :=
    strictMonoOn_pairFortySixShift (pairFortySixY_nonneg hw.1)
      (pairFortySixY_nonneg hr₀.1) hy
  rw [pairFortySixShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortySixCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 46) hs

lemma deriv_pairFortySixU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortySixCritical r₀ = 0) : 0 < deriv pairFortySixU w := by
  rw [(hasDerivAt_pairFortySixU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 44)
      (pairFortySixCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortySixDen_pos hw.1.le))

lemma deriv_pairFortySixU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortySixCritical r₀ = 0) : deriv pairFortySixU w < 0 := by
  rw [(hasDerivAt_pairFortySixU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 44)
      (pairFortySixCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortySixDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortySixCritical_root :
    ∃ r ∈ Ioo pairFortySixLower pairFortySixUpper, pairFortySixCritical r = 0 := by
  have hcont : ContinuousOn pairFortySixCritical (Icc pairFortySixLower pairFortySixUpper) := by
    unfold pairFortySixCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortySixCritical pairFortySixLower := by
    norm_num [pairFortySixCritical, pairFortySixLower]
  have hupneg : pairFortySixCritical pairFortySixUpper < 0 := by
    norm_num [pairFortySixCritical, pairFortySixUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortySixCritical pairFortySixLower)
      (-pairFortySixCritical pairFortySixUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortySixLower, pairFortySixUpper] : pairFortySixLower ≤ pairFortySixUpper)
    hcont.neg hzero
  have hroot : pairFortySixCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortySixLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortySixUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortySix_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortySixLower pairFortySixUpper,
      pairFortySixCritical r₀ = 0 ∧
      IsMaxOn pairFortySixU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortySixU w < pairFortySixU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortySixCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortySixLower] : (0 : ℝ) < pairFortySixLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortySixUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortySixU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortySixU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortySixU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortySixU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortySixU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortySixU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortySixCapU : ℝ :=
  pairFortySixNum pairFortySixUpper / pairFortySixDen pairFortySixLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortySixWitnessValue : ℝ :=
  2 * pairFortySixU pairFortySixLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortySixCap : ℝ := 2 * pairFortySixCapU - 1

lemma monotoneOn_pairFortySixNum : MonotoneOn pairFortySixNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortySixNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortySixNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortySixNum w).deriv]
    have hw44 : w ^ 45 = w ^ 44 * w := by rw [pow_succ]
    rw [hw44]
    have h := mul_nonneg (pow_nonneg hw.1.le 44) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortySixDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortySixDen a ≤ pairFortySixDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortySixDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortySix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortySixLower pairFortySixUpper,
      pairFortySixCritical r₀ = 0 ∧
      IsMaxOn pairFortySixU (Icc 0 1) r₀ ∧
      pairFortySixWitnessValue < 2 * pairFortySixU r₀ - 1 ∧
      2 * pairFortySixU r₀ - 1 ≤ pairFortySixCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortySix_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortySixLower] : (0 : ℝ) ≤ pairFortySixLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortySixUpper] : pairFortySixUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortySixLower
      (by constructor <;> norm_num [pairFortySixLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortySixWitnessValue]
    linarith
  · have hN : pairFortySixNum r₀ ≤ pairFortySixNum pairFortySixUpper :=
      monotoneOn_pairFortySixNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortySixUpper]) hr₀.2.le
    have hD : pairFortySixDen pairFortySixLower ≤ pairFortySixDen r₀ :=
      pairFortySixDen_mono (by norm_num [pairFortySixLower]) hr₀.1.le
    have hDr : 0 < pairFortySixDen r₀ := pairFortySixDen_pos hr₀0
    have hDl : 0 < pairFortySixDen pairFortySixLower :=
      pairFortySixDen_pos (by norm_num [pairFortySixLower])
    have hU0 : (0 : ℝ) ≤ pairFortySixUpper := by norm_num [pairFortySixUpper]
    have hU1 : pairFortySixUpper ≤ 1 := by norm_num [pairFortySixUpper]
    have hNu : 0 ≤ pairFortySixNum pairFortySixUpper := by
      have hw44 : 0 ≤ pairFortySixUpper ^ 45 := pow_nonneg hU0 45
      have hlin : 0 ≤ 46 - 45 * pairFortySixUpper := by nlinarith
      have hprod : 0 ≤ pairFortySixUpper ^ 45 * (46 - 45 * pairFortySixUpper) :=
        mul_nonneg hw44 hlin
      have hid : pairFortySixNum pairFortySixUpper =
          1 + pairFortySixUpper ^ 45 * (46 - 45 * pairFortySixUpper) := by
        unfold pairFortySixNum
        ring
      linarith

    have hvalue : pairFortySixU r₀ ≤ pairFortySixCapU := by
      unfold pairFortySixU pairFortySixCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortySixCap]
    linarith

lemma pairFortySixU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortySixU w ≤ pairFortySixCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortySix_maximizer_value_bounds
  have h := hmax hw
  change pairFortySixU w ≤ pairFortySixU r₀ at h
  dsimp [pairFortySixCap] at hup
  dsimp [pairFortySixCapU] at hup ⊢
  linarith

lemma one_le_pairFortySixCap : (1 : ℝ) ≤ pairFortySixCap := by
  norm_num [pairFortySixCap, pairFortySixCapU, pairFortySixNum, pairFortySixDen,
    pairFortySixLower, pairFortySixUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortySixU w) : pairValue 45 w = 2 * pairFortySixU w - 1 := by
  have hlower := pairU_lower (s := 45) (w := w) (by norm_num) hw hw1
  rw [pairFortySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortySixU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortySixU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortySixU w ≤ 1) : pairValue 45 w = 1 := by
  have hlower := pairU_lower (s := 45) (w := w) (by norm_num) hw hw1
  rw [pairFortySixNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortySixNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortySixU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-six two-action scalar value is at most the cap. -/
lemma pairValue_fortySix_le_pairFortySixCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 45 w ≤ pairFortySixCap := by
  have huCap : pairFortySixU w ≤ pairFortySixCapU :=
    pairFortySixU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortySixU w
  · rw [pairValue_fortySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortySixCap]
    linarith
  · rw [pairValue_fortySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortySixCap

lemma one_le_pairFortySixU_lower : 1 ≤ pairFortySixU pairFortySixLower := by
  have hL0 : (0 : ℝ) ≤ pairFortySixLower := by norm_num [pairFortySixLower]
  have hLle : pairFortySixLower ≤ 19 / 20 := by norm_num [pairFortySixLower]
  have hL45 : pairFortySixLower ^ 46 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 45 - 46 * pairFortySixLower - pairFortySixLower ^ 46 := by
    nlinarith
  have hnon : 0 ≤ pairFortySixLower ^ 45 *
      (45 - 46 * pairFortySixLower - pairFortySixLower ^ 46) :=
    mul_nonneg (pow_nonneg hL0 45) hpos
  have hden : 0 < pairFortySixDen pairFortySixLower := pairFortySixDen_pos hL0
  rw [pairFortySixU, le_div_iff₀ hden]
  unfold pairFortySixNum pairFortySixDen
  have hid : (1 + 46 * pairFortySixLower ^ 45 - 45 * pairFortySixLower ^ 46) -
      (1 + pairFortySixLower ^ 45) * (1 + pairFortySixLower ^ 46) =
      pairFortySixLower ^ 45 *
        (45 - 46 * pairFortySixLower - pairFortySixLower ^ 46) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortySix_lower_eq_witness :
    pairValue 45 pairFortySixLower = pairFortySixWitnessValue := by
  rw [pairValue_fortySix_eq_two_mul_sub_one
    (by norm_num [pairFortySixLower]) (by norm_num [pairFortySixLower])
    one_le_pairFortySixU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortySixWitnessValue_le_sharpMenuConstant :
    pairFortySixWitnessValue ≤ sharpMenuConstant 2 46 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 46) (w := pairFortySixLower)
    (by norm_num) (by norm_num [pairFortySixLower]) (by norm_num [pairFortySixLower])
  have hsub : (46 : ℝ) - 1 = 45 := by norm_num
  rw [hsub, pairValue_fortySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortySix_le_pairFortySixCap :
    sharpMenuConstant 2 46 ≤ pairFortySixCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 46)]
  apply csSup_le (fixedPairValueSet_nonempty 46)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (46 : ℝ) - 1 = 45 := by norm_num
  rw [hsub]
  exact pairValue_fortySix_le_pairFortySixCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-six menus. -/
lemma universalMenuBound_two_fortySix_pairFortySixCap :
    UniversalMenuBound 2 46 pairFortySixCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortySix_le_pairFortySixCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortySix_pairFortySixCap :
    MenuMeanBound (Fin 2) 2 46 pairFortySixCap :=
  universalMenuBound_two_fortySix_pairFortySixCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-six sharp constant. -/
theorem sharpMenuConstant_two_fortySix_bracket :
    pairFortySixWitnessValue ≤ sharpMenuConstant 2 46 ∧
      sharpMenuConstant 2 46 ≤ pairFortySixCap :=
  ⟨pairFortySixWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortySix_le_pairFortySixCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortySixCompactWitness : ℝ :=
  119965742948421740405196790572507674713400360248147 / 100000000000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortySixCompactCap : ℝ :=
  119965742948421740405196790572507674713400360248148 / 100000000000000000000000000000000000000000000000000

lemma pairFortySixCompactWitness_le_witness :
    pairFortySixCompactWitness ≤ pairFortySixWitnessValue := by
  norm_num [pairFortySixCompactWitness, pairFortySixWitnessValue, pairFortySixU,
    pairFortySixNum, pairFortySixDen, pairFortySixLower]

lemma pairFortySixCap_le_compactCap :
    pairFortySixCap ≤ pairFortySixCompactCap := by
  norm_num [pairFortySixCompactCap, pairFortySixCap, pairFortySixCapU,
    pairFortySixNum, pairFortySixDen, pairFortySixLower, pairFortySixUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortySix_compact_bracket :
    pairFortySixCompactWitness ≤ sharpMenuConstant 2 46 ∧
      sharpMenuConstant 2 46 ≤ pairFortySixCompactCap := by
  constructor
  · exact pairFortySixCompactWitness_le_witness.trans
      pairFortySixWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortySix_le_pairFortySixCap.trans
      pairFortySixCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortySix_compactCap :
    UniversalMenuBound 2 46 pairFortySixCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortySix_le_pairFortySixCap.trans
      pairFortySixCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortySix_compactCap :
    MenuMeanBound (Fin 2) 2 46 pairFortySixCompactCap :=
  universalMenuBound_two_fortySix_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁵⁰`. -/
lemma pairFortySix_compact_bracket_width :
    pairFortySixCompactCap - pairFortySixCompactWitness =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortySixCompactCap, pairFortySixCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁹`. -/
lemma pairFortySix_compact_bracket_width_certificate_1e49 :
    0 < pairFortySixCompactCap - pairFortySixCompactWitness ∧
      pairFortySixCompactCap - pairFortySixCompactWitness <
        1 / 10000000000000000000000000000000000000000000000000 := by
  rw [pairFortySix_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortySixM10
