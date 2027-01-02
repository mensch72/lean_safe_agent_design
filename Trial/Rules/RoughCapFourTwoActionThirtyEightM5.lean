import Trial.Rules.RoughCapFourTwoActionThirtySevenM5
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-eight bracket

At exponent thirty-eight the fixed-pair scalar value is `pairValue 37 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 38*w^37 - 37*w^38) / ((1 + w^37) * (1 + w^38))`.
The derivative numerator is `w^36 * Q w`, where
`Q w = 1369*w^76 - 1444*w^75 - 150*w^38 - 1444*w + 1369`.
With `y = w + 1/w - 2`, the identity `Q w = w^38 * pairThirtyEightShift y`
reduces the sign classification to a strictly increasing degree-thirty-eight
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-38`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtyEightM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-eight two-action first coefficient. -/
noncomputable def pairThirtyEightNum (w : ℝ) : ℝ := 1 + 38 * w ^ 37 - 37 * w ^ 38

/-- Denominator of the fixed exponent-thirty-eight two-action first coefficient. -/
noncomputable def pairThirtyEightDen (w : ℝ) : ℝ := (1 + w ^ 37) * (1 + w ^ 38)

/-- The first coefficient at `pairU 37 w`, as a rational function. -/
noncomputable def pairThirtyEightU (w : ℝ) : ℝ := pairThirtyEightNum w / pairThirtyEightDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtyEightCritical (w : ℝ) : ℝ :=
  1369 * w ^ 76 - 1444 * w ^ 75 - 150 * w ^ 38 - 1444 * w + 1369

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtyEightY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-eight polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtyEightShift (y : ℝ) : ℝ :=
    1369 * y ^ 38
 +
    102600 * y ^ 37
 +
    3690750 * y ^ 36
 +
    84852100 * y ^ 35
 +
    1400639625 * y ^ 34
 +
    17679831360 * y ^ 33
 +
    177478923050 * y ^ 32
 +
    1454855688000 * y ^ 31
 +
    9923237695800 * y ^ 30
 +
    57099229096000 * y ^ 29
 +
    280043482833360 * y ^ 28
 +
    1179812821196100 * y ^ 27
 +
    4294648318914375 * y ^ 26
 +
    13565547206067600 * y ^ 25
 +
    37295988732528750 * y ^ 24
 +
    89423889505935600 * y ^ 23
 +
    187175292605114625 * y ^ 22
 +
    342060903707985000 * y ^ 21
 +
    545397107578842750 * y ^ 20
 +
    757555934943307500 * y ^ 19
 +
    914500098839138175 * y ^ 18
 +
    956339972642236000 * y ^ 17
 +
    862735942301073750 * y ^ 16
 +
    667874959123596000 * y ^ 15
 +
    440806827012597500 * y ^ 14
 +
    246092279055894432 * y ^ 13
 +
    115094178129882600 * y ^ 12
 +
    44565085807867000 * y ^ 11
 +
    14080670728655850 * y ^ 10
 +
    3565320590964000 * y ^ 9
 +
    707121917207860 * y ^ 8
 +
    106645953160800 * y ^ 7
 +
    11754822841125 * y ^ 6
 +
    895605549800 * y ^ 5
 +
    43366839750 * y ^ 4
 +
    1156449060 * y ^ 3
 +
    12355225 * y ^ 2
 +
    (-300)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtyEightLower : ℝ :=
  9380175193776610701254741134570358531223 / 10000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtyEightUpper : ℝ :=
  9380175193776610701254741134570358531224 / 10000000000000000000000000000000000000000

lemma pairThirtyEightDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtyEightDen w := by
  unfold pairThirtyEightDen
  positivity

lemma pairThirtyEightNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 37 w = pairThirtyEightU w := by
  unfold pairU pairThirtyEightU pairThirtyEightNum pairThirtyEightDen
  norm_num [Real.rpow_natCast]
  have h37 : (1 + w ^ 37 : ℝ) ≠ 0 := by positivity
  have h38 : (1 + w ^ 38 : ℝ) ≠ 0 := by positivity
  field_simp [h37, h38]
  ring

lemma hasDerivAt_pairThirtyEightNum (w : ℝ) :
    HasDerivAt pairThirtyEightNum (1406 * w ^ 36 - 1406 * w ^ 37) w := by
  unfold pairThirtyEightNum
  convert (((hasDerivAt_pow 37 w).const_mul 38).sub
    ((hasDerivAt_pow 38 w).const_mul 37) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtyEightDen (w : ℝ) :
    HasDerivAt pairThirtyEightDen (w ^ 36 * (37 + 38 * w + 75 * w ^ 38)) w := by
  unfold pairThirtyEightDen
  convert ((hasDerivAt_pow 37 w).add_const 1).mul
    ((hasDerivAt_pow 38 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtyEightU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtyEightU
      (w ^ 36 * pairThirtyEightCritical w / (pairThirtyEightDen w) ^ 2) w := by
  have hD := (pairThirtyEightDen_pos hw).ne'
  unfold pairThirtyEightU
  convert (hasDerivAt_pairThirtyEightNum w).div (hasDerivAt_pairThirtyEightDen w) hD using 1
  unfold pairThirtyEightCritical pairThirtyEightNum pairThirtyEightDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtyEightU : ContinuousOn pairThirtyEightU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtyEightU hw.1).continuousAt.continuousWithinAt

lemma pairThirtyEightCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtyEightCritical w = w ^ 38 * pairThirtyEightShift (pairThirtyEightY w) := by
  unfold pairThirtyEightCritical pairThirtyEightShift pairThirtyEightY
  field_simp [hw]
  ring

lemma pairThirtyEightY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtyEightY w = (1 - w) ^ 2 / w := by
  unfold pairThirtyEightY
  field_simp [hw]
  ring

lemma pairThirtyEightY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtyEightY w := by
  rw [pairThirtyEightY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtyEightShift : StrictMonoOn pairThirtyEightShift (Ici 0) := by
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
  unfold pairThirtyEightShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38]

/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtyEightY : StrictAntiOn pairThirtyEightY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtyEightY a - pairThirtyEightY b := by
    rw [show pairThirtyEightY a - pairThirtyEightY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtyEightY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtyEightShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtyEightCritical r = 0) : pairThirtyEightShift (pairThirtyEightY r) = 0 := by
  have hmul : r ^ 38 * pairThirtyEightShift (pairThirtyEightY r) = 0 := by
    rw [← pairThirtyEightCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 38 hr.ne')

lemma pairThirtyEightCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyEightCritical r₀ = 0) : 0 < pairThirtyEightCritical w := by
  have hy : pairThirtyEightY r₀ < pairThirtyEightY w :=
    strictAntiOn_pairThirtyEightY hw hr₀ h
  have hs : pairThirtyEightShift (pairThirtyEightY r₀) <
      pairThirtyEightShift (pairThirtyEightY w) :=
    strictMonoOn_pairThirtyEightShift (pairThirtyEightY_nonneg hr₀.1)
      (pairThirtyEightY_nonneg hw.1) hy
  rw [pairThirtyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 38) hs

lemma pairThirtyEightCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyEightCritical r₀ = 0) : pairThirtyEightCritical w < 0 := by
  have hy : pairThirtyEightY w < pairThirtyEightY r₀ :=
    strictAntiOn_pairThirtyEightY hr₀ hw h
  have hs : pairThirtyEightShift (pairThirtyEightY w) <
      pairThirtyEightShift (pairThirtyEightY r₀) :=
    strictMonoOn_pairThirtyEightShift (pairThirtyEightY_nonneg hw.1)
      (pairThirtyEightY_nonneg hr₀.1) hy
  rw [pairThirtyEightShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtyEightCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 38) hs

lemma deriv_pairThirtyEightU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtyEightCritical r₀ = 0) : 0 < deriv pairThirtyEightU w := by
  rw [(hasDerivAt_pairThirtyEightU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 36)
      (pairThirtyEightCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyEightDen_pos hw.1.le))

lemma deriv_pairThirtyEightU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtyEightCritical r₀ = 0) : deriv pairThirtyEightU w < 0 := by
  rw [(hasDerivAt_pairThirtyEightU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 36)
      (pairThirtyEightCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtyEightDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtyEightCritical_root :
    ∃ r ∈ Ioo pairThirtyEightLower pairThirtyEightUpper, pairThirtyEightCritical r = 0 := by
  have hcont : ContinuousOn pairThirtyEightCritical (Icc pairThirtyEightLower pairThirtyEightUpper) := by
    unfold pairThirtyEightCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairThirtyEightCritical pairThirtyEightLower := by
    norm_num [pairThirtyEightCritical, pairThirtyEightLower]
  have hupneg : pairThirtyEightCritical pairThirtyEightUpper < 0 := by
    norm_num [pairThirtyEightCritical, pairThirtyEightUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtyEightCritical pairThirtyEightLower)
      (-pairThirtyEightCritical pairThirtyEightUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtyEightLower, pairThirtyEightUpper] : pairThirtyEightLower ≤ pairThirtyEightUpper)
    hcont.neg hzero
  have hroot : pairThirtyEightCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairThirtyEightLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairThirtyEightUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtyEightLower pairThirtyEightUpper,
      pairThirtyEightCritical r₀ = 0 ∧
      IsMaxOn pairThirtyEightU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtyEightU w < pairThirtyEightU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtyEightCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtyEightLower] : (0 : ℝ) < pairThirtyEightLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtyEightUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtyEightU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtyEightU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyEightU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtyEightU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtyEightU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtyEightU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtyEightCapU : ℝ :=
  pairThirtyEightNum pairThirtyEightUpper / pairThirtyEightDen pairThirtyEightLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtyEightWitnessValue : ℝ :=
  2 * pairThirtyEightU pairThirtyEightLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtyEightCap : ℝ := 2 * pairThirtyEightCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtyEightWitnessValueFrac : ℝ :=
  1427409643483509227671383089916295566448779005998566527712989719990872186288446806023000149530910482620124850806046845726664818550966105559657813288454536294899472665140125325946410276435078088720573936195835686658461616381856912959393914125103344643426261700633499771527190863607610658829435440115817003637063657957921068248182870245605653605037482630735924226039312890271365463328665189072342385637987804420968758316035935112004029447432037564793281409930355856237766121168240023752365437535541783985215066665565117206386279608528945556014645831924195306796220094535659812965946404643420099199325362493391219062336800322488263122764325540432067290350596231450553885706731617431506633221659027969612273823352249552858230635417037076715893197221336334557770568835953836774000982932894988201892137126164760967612462366725049159693553973295703885171844519249987174367541422807872476337359282691455416650464868448411248558909288038751572239241799216174907316971461507100499925321941198052875389365405439218273961933239163906236863229826253729506336935800466916420065088143536430845583054400680516990846085918261365226008590564652201877170774047157981274834544546426999668336309249658943751728160172349094246933567749014693094301866039677241680604027165090858721897100396746727194263958015826805250958129035490413633766114031981818862227097581571168175040348577592367800305628394649652915872663650979031881983412096966482234179129604212215876113041114261763027043928202280286378247753595747600249450247530856651935825019908927565123587850088223080842482587120015842010703836370339994511813793222401427359472709051580160265527120307573308360867871134300878492935590294216226568610549640009603701966074430594668881090308549971980862827285465244148732854292262997564962606649521579399530138589043902053754607835754162150841858904696051287633197022398840998487515741822570299172948438064215933766838309674360989701153942002232583648551154870883170533073823000339651633248952175704486168155149853875040089380648917122468474441502004860392169240772059851001597950010851294381379887263530616542437719163406714469808537945886682362502214552580573042075566105675997026360051281769730002562218377065495286833882922704245968634257795398373262273536436378049311999644467780717611009050313218349120422020967809185218361809435440480943940150501197316844913822423261849849714275093309548773424927503997306025614087035240321212952612444999599800199377660736480204944307765462407007256233253954380884235808175789937292153635045389622317280151577804720754360264516606553003043088945433522921328466487937455295382833131140129300193422355900056688042855647185438162754738961834107414141981654971400381139004444541071428054223047146913276694599938930857632251805627034227904811068572784550195291125455368643411617137319585406279518207016768696709663304005672145482477644593548563598161469638002496669525353148432942118293185815347745514000966936063227034614130232038870273322395616975938354951859057430432782480221180307195193 / 1189857642126000709021479558657456803448281787060845224705697414606704134461871699160507062272593923188215729845283044866321257192872809721656392155476407785326935251286100803231284852193520957322272623214525339265047730489301150813598152431691220767155850928744404418452762833570630246834376290144276223417441755368058699613728624146956962421454725015373548278154352561791121730063359338320632306645462708999022782387361327893275585906626218111504664480161992771319849033859444320423013693805687347239901099339724543172411370287163211760638166801112841774839094555806590851630642771236978897834126967838426657925727435045437896595866296529669081725081586142809169996312334360682458188618730941224669467942711841737544953653320653622942134446315970433029785175454453443639842672622495679757418250884410662951203719467617632450119975690284147262497748504815700351379129721988680926718788977209473955454361058876595372478469943687713158979286955014785339205791214151554917006043155704992352704392673154031549628125308369490740492608399605057785835370358193790971398547562305388643440261052069168889932400762734295368659363849255984626452432916580600294602935043164755505429759953534050886885060626501819657128999472814972596978683485108518417302889924811783494355549488760477051137339688360915468487616695723639250664784390299349170910748740261387191028592365280107008920038521896706947465768552253744651462816317472998201207462370648501800742120111175603015667364012415582340391412256387153423149358543911723532245652874012434876412149911776919157517412879984157989296163629660005488186206777598572640527290948419839734472879692426691639132128865699121507064409705783773431389450359990396298033925569405331118909691450028019137172714534755851267145707737002435037393350478420600469861410956097946245392164245837849158141095303948712366802977601159001512484258177429700827051561935784066233161690325639010298846057997767416351448845129116829466926176999660348366751047824295513831844850146124959910619351082877531525558497995139607830759227940148998402049989148705618620112736469383457562280836593285530191462054113317637497785447419426957924433894324002973639948718230269997437781622934504713166117077295754031365742204601626737726463563621950688000355532219282388990949686781650879577979032190814781638190564559519056059849498802683155086177576738150150285724906690451226575072496002693974385912964759678787047387555000400199800622339263519795055692234537592992743766746045619115764191824210062707846364954610377682719848422195279245639735483393446996956911054566477078671533512062544704617166868859870699806577644099943311957144352814561837245261038165892585858018345028599618860995555458928571945776952853086723305400061069142367748194372965772095188931427215449804708874544631356588382862680414593720481792983231303290336695994327854517522355406451436401838530361997503330474646851567057881706814184652254485999033063936772965385869767961129726677604383024061645048140942569567217519778819692804807

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtyEightCapFrac : ℝ :=
  1427409643483509227671383089916295566450520325492255501575309627168482268272288756188758812263823823036828985361768289210174391665778901125411919711538955517111122547637029515937302957935705556158101012951351118686226951107351805201561900872023763679773479693839249272892699002782916750027825832707328549542036576372930979890599523618612579773473926861959442592094927223245109394432812400172801546155930037309381069524000239319321198533397167275522099673398443196554726409865413367459067017855876764877331163206756664239314611621167640625895809074109682039168527914214483067982932969689830305544154711367172955737291014651583428709678008288057286900457707758354620542837271766662677045648248214833997076305573322279896450575191659635721184066542251143130146093302140977174474954759350198453047274897927276059751739413277222077924437037311516479088466664368621997021104257354814105414615240034007911519980206829342986948099265947956492687893615940577840699082146818844000523714245667681899399504103353288183756909191376865735904527825196396741538663239689953096473097644690072106158632409745881267220640476459823734555810248083096695656075406727002301080595853305577422291560155987659311182721885229631335750646567657266504643517645558439355036161856343658655471540815252022155131344856030878582253099470339351411331963937594598555827911697735362182204944155352367467375382633559907683951908603870442359715020371680969660380737463968856914835085712228380060390292560102014812495442666874054233158464832397971989549175659747565123587850088223080842482587120015842010703836370339994511813793222401427359472709051580160265527120307573308360867871134300878492935590294216226568610549640009603701966074430594668881090308549971980862827285465244148732854292262997564962606649521579399530138589043902053754607835754162150841858904696051287633197022398840998487515741822570299172948438064215933766838309674360989701153942002232583648551154870883170533073823000339651633248952175704486168155149853875040089380648917122468474441502004860392169240772059851001597950010851294381379887263530616542437719163406714469808537945886682362502214552580573042075566105675997026360051281769730002562218377065495286833882922704245968634257795398373262273536436378049311999644467780717611009050313218349120422020967809185218361809435440480943940150501197316844913822423261849849714275093309548773424927503997306025614087035240321212952612444999599800199377660736480204944307765462407007256233253954380884235808175789937292153635045389622317280151577804720754360264516606553003043088945433522921328466487937455295382833131140129300193422355900056688042855647185438162754738961834107414141981654971400381139004444541071428054223047146913276694599938930857632251805627034227904811068572784550195291125455368643411617137319585406279518207016768696709663304005672145482477644593548563598161469638002496669525353148432942118293185815347745514000966936063227034614130232038870273322395616975938354951859057430432782480221180307195193 / 1189857642126000709021479558657456803448281787060845224705697414606704134461871699160507062272593923188215729845283044866321257192872809721656392155476407785326935251286100803231284852193520957322272623214525339265047730489301150813598152431691220767155850928744404418452762833570630246834376290144276223417441755368058699613728624146956962421454725015373548278154352561791121730063359338320632306645462708999022782387361327893275585906626218111504664480161992771319849033859444320423013693805687347239901099339724543172411370287163211760638166801112841774839094555806590851630642771236978897834126967838426657925727435045437896595866296529669081725081586142809169996312334360682458188618730941224669467942711841737544953653320653622942134446315970433029785175454453443639842672622495679757418250884410662951203719467617632450119975690284147262497748504815700351379129721988680926718788977209473955454361058876595372478469943687713158979286955014785339205791214151554917006043155704992352704392673154031549628125308369490740492608399605057785835370358193790971398547562305388643440261052069168889932400762734295368659363849255984626452432916580600294602935043164755505429759953534050886885060626501819657128999472814972596978683485108518417302889924811783494355549488760477051137339688360915468487616695723639250664784390299349170910748740261387191028592365280107008920038521896706947465768552253744651462816317472998201207462370648501800742120111175603015667364012415582340391412256387153423149358543911723532245652874012434876412149911776919157517412879984157989296163629660005488186206777598572640527290948419839734472879692426691639132128865699121507064409705783773431389450359990396298033925569405331118909691450028019137172714534755851267145707737002435037393350478420600469861410956097946245392164245837849158141095303948712366802977601159001512484258177429700827051561935784066233161690325639010298846057997767416351448845129116829466926176999660348366751047824295513831844850146124959910619351082877531525558497995139607830759227940148998402049989148705618620112736469383457562280836593285530191462054113317637497785447419426957924433894324002973639948718230269997437781622934504713166117077295754031365742204601626737726463563621950688000355532219282388990949686781650879577979032190814781638190564559519056059849498802683155086177576738150150285724906690451226575072496002693974385912964759678787047387555000400199800622339263519795055692234537592992743766746045619115764191824210062707846364954610377682719848422195279245639735483393446996956911054566477078671533512062544704617166868859870699806577644099943311957144352814561837245261038165892585858018345028599618860995555458928571945776952853086723305400061069142367748194372965772095188931427215449804708874544631356588382862680414593720481792983231303290336695994327854517522355406451436401838530361997503330474646851567057881706814184652254485999033063936772965385869767961129726677604383024061645048140942569567217519778819692804807

lemma pairThirtyEightWitnessValue_eq_frac :
    pairThirtyEightWitnessValue = pairThirtyEightWitnessValueFrac := by
  norm_num [pairThirtyEightWitnessValue, pairThirtyEightWitnessValueFrac, pairThirtyEightU,
    pairThirtyEightNum, pairThirtyEightDen, pairThirtyEightLower]

lemma pairThirtyEightCap_eq_frac :
    pairThirtyEightCap = pairThirtyEightCapFrac := by
  norm_num [pairThirtyEightCap, pairThirtyEightCapFrac, pairThirtyEightCapU,
    pairThirtyEightNum, pairThirtyEightDen, pairThirtyEightLower, pairThirtyEightUpper]

lemma pairThirtyEight_root_interval_width :
    pairThirtyEightUpper - pairThirtyEightLower = 1 / 10000000000000000000000000000000000000000 := by
  norm_num [pairThirtyEightLower, pairThirtyEightUpper]

lemma monotoneOn_pairThirtyEightNum : MonotoneOn pairThirtyEightNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtyEightNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtyEightNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtyEightNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 36) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtyEightDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtyEightDen a ≤ pairThirtyEightDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtyEightDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtyEight_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtyEightLower pairThirtyEightUpper,
      pairThirtyEightCritical r₀ = 0 ∧
      IsMaxOn pairThirtyEightU (Icc 0 1) r₀ ∧
      pairThirtyEightWitnessValue < 2 * pairThirtyEightU r₀ - 1 ∧
      2 * pairThirtyEightU r₀ - 1 ≤ pairThirtyEightCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtyEight_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtyEightLower] : (0 : ℝ) ≤ pairThirtyEightLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtyEightUpper] : pairThirtyEightUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtyEightLower
      (by constructor <;> norm_num [pairThirtyEightLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtyEightWitnessValue]
    linarith
  · have hN : pairThirtyEightNum r₀ ≤ pairThirtyEightNum pairThirtyEightUpper :=
      monotoneOn_pairThirtyEightNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtyEightUpper]) hr₀.2.le
    have hD : pairThirtyEightDen pairThirtyEightLower ≤ pairThirtyEightDen r₀ :=
      pairThirtyEightDen_mono (by norm_num [pairThirtyEightLower]) hr₀.1.le
    have hDr : 0 < pairThirtyEightDen r₀ := pairThirtyEightDen_pos hr₀0
    have hDl : 0 < pairThirtyEightDen pairThirtyEightLower :=
      pairThirtyEightDen_pos (by norm_num [pairThirtyEightLower])
    have hU0 : (0 : ℝ) ≤ pairThirtyEightUpper := by norm_num [pairThirtyEightUpper]
    have hU1 : pairThirtyEightUpper ≤ 1 := by norm_num [pairThirtyEightUpper]
    have hNu : 0 ≤ pairThirtyEightNum pairThirtyEightUpper := by
      have hw37 : 0 ≤ pairThirtyEightUpper ^ 37 := pow_nonneg hU0 37
      have hlin : 0 ≤ 38 - 37 * pairThirtyEightUpper := by nlinarith
      have hprod : 0 ≤ pairThirtyEightUpper ^ 37 * (38 - 37 * pairThirtyEightUpper) :=
        mul_nonneg hw37 hlin
      have hid : pairThirtyEightNum pairThirtyEightUpper =
          1 + pairThirtyEightUpper ^ 37 * (38 - 37 * pairThirtyEightUpper) := by
        unfold pairThirtyEightNum
        ring
      linarith
    have hvalue : pairThirtyEightU r₀ ≤ pairThirtyEightCapU := by
      unfold pairThirtyEightU pairThirtyEightCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtyEightCap]
    linarith

lemma pairThirtyEightU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtyEightU w ≤ pairThirtyEightCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtyEight_maximizer_value_bounds
  have h := hmax hw
  change pairThirtyEightU w ≤ pairThirtyEightU r₀ at h
  dsimp [pairThirtyEightCap] at hup
  dsimp [pairThirtyEightCapU] at hup ⊢
  linarith

lemma one_le_pairThirtyEightCap : (1 : ℝ) ≤ pairThirtyEightCap := by
  rw [pairThirtyEightCap_eq_frac]
  norm_num [pairThirtyEightCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtyEightU w) : pairValue 37 w = 2 * pairThirtyEightU w - 1 := by
  have hlower := pairU_lower (s := 37) (w := w) (by norm_num) hw hw1
  rw [pairThirtyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyEightU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtyEightU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtyEightU w ≤ 1) : pairValue 37 w = 1 := by
  have hlower := pairU_lower (s := 37) (w := w) (by norm_num) hw hw1
  rw [pairThirtyEightNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtyEightNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtyEightU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-eight two-action scalar value is at most the cap. -/
lemma pairValue_thirtySeven_le_pairThirtyEightCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 37 w ≤ pairThirtyEightCap := by
  have huCap : pairThirtyEightU w ≤ pairThirtyEightCapU :=
    pairThirtyEightU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtyEightU w
  · rw [pairValue_thirtySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtyEightCap]
    linarith
  · rw [pairValue_thirtySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtyEightCap

lemma one_le_pairThirtyEightU_lower : 1 ≤ pairThirtyEightU pairThirtyEightLower := by
  have hL0 : (0 : ℝ) ≤ pairThirtyEightLower := by norm_num [pairThirtyEightLower]
  have hLle : pairThirtyEightLower ≤ 47 / 50 := by norm_num [pairThirtyEightLower]
  have hL38 : pairThirtyEightLower ^ 38 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 37 - 38 * pairThirtyEightLower - pairThirtyEightLower ^ 38 := by
    nlinarith
  have hnon : 0 ≤ pairThirtyEightLower ^ 37 *
      (37 - 38 * pairThirtyEightLower - pairThirtyEightLower ^ 38) :=
    mul_nonneg (pow_nonneg hL0 37) hpos
  have hden : 0 < pairThirtyEightDen pairThirtyEightLower := pairThirtyEightDen_pos hL0
  rw [pairThirtyEightU, le_div_iff₀ hden]
  unfold pairThirtyEightNum pairThirtyEightDen
  have hid : (1 + 38 * pairThirtyEightLower ^ 37 - 37 * pairThirtyEightLower ^ 38) -
      (1 + pairThirtyEightLower ^ 37) * (1 + pairThirtyEightLower ^ 38) =
      pairThirtyEightLower ^ 37 *
        (37 - 38 * pairThirtyEightLower - pairThirtyEightLower ^ 38) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtySeven_lower_eq_witness :
    pairValue 37 pairThirtyEightLower = pairThirtyEightWitnessValue := by
  rw [pairValue_thirtySeven_eq_two_mul_sub_one
    (by norm_num [pairThirtyEightLower]) (by norm_num [pairThirtyEightLower])
    one_le_pairThirtyEightU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtyEightWitnessValue_le_sharpMenuConstant :
    pairThirtyEightWitnessValue ≤ sharpMenuConstant 2 38 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 38) (w := pairThirtyEightLower)
    (by norm_num) (by norm_num [pairThirtyEightLower]) (by norm_num [pairThirtyEightLower])
  have hsub : (38 : ℝ) - 1 = 37 := by norm_num
  rw [hsub, pairValue_thirtySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_eight_le_pairThirtyEightCap :
    sharpMenuConstant 2 38 ≤ pairThirtyEightCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 38)]
  apply csSup_le (fixedPairValueSet_nonempty 38)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (38 : ℝ) - 1 = 37 := by norm_num
  rw [hsub]
  exact pairValue_thirtySeven_le_pairThirtyEightCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-eight menus. -/
lemma universalMenuBound_two_thirty_eight_pairThirtyEightCap :
    UniversalMenuBound 2 38 pairThirtyEightCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_eight_le_pairThirtyEightCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_eight_pairThirtyEightCap :
    MenuMeanBound (Fin 2) 2 38 pairThirtyEightCap :=
  universalMenuBound_two_thirty_eight_pairThirtyEightCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_eight_pairThirtyEightCapFrac :
    UniversalMenuBound 2 38 pairThirtyEightCapFrac := by
  rw [← pairThirtyEightCap_eq_frac]
  exact universalMenuBound_two_thirty_eight_pairThirtyEightCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_eight_pairThirtyEightCapFrac :
    MenuMeanBound (Fin 2) 2 38 pairThirtyEightCapFrac :=
  universalMenuBound_two_thirty_eight_pairThirtyEightCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-eight sharp constant. -/
theorem sharpMenuConstant_two_thirty_eight_bracket :
    pairThirtyEightWitnessValue ≤ sharpMenuConstant 2 38 ∧
      sharpMenuConstant 2 38 ≤ pairThirtyEightCap :=
  ⟨pairThirtyEightWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_eight_le_pairThirtyEightCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_eight_bracket_frac :
    pairThirtyEightWitnessValueFrac ≤ sharpMenuConstant 2 38 ∧
      sharpMenuConstant 2 38 ≤ pairThirtyEightCapFrac := by
  rw [← pairThirtyEightWitnessValue_eq_frac, ← pairThirtyEightCap_eq_frac]
  exact sharpMenuConstant_two_thirty_eight_bracket

/-- The exact bracket has positive width below `10⁻³⁸`. -/
lemma pairThirtyEight_bracket_width_certificate_1e38 :
    0 < pairThirtyEightCap - pairThirtyEightWitnessValue ∧
      pairThirtyEightCap - pairThirtyEightWitnessValue < 1 / 100000000000000000000000000000000000000 := by
  rw [pairThirtyEightCap_eq_frac, pairThirtyEightWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtyEightCapFrac, pairThirtyEightWitnessValueFrac]

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairThirtyEightCompactWitness : ℝ :=
  11996474140663230727254024836789108379660 / 10000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairThirtyEightCompactCap : ℝ :=
  11996474140663230727254024836789108379675 / 10000000000000000000000000000000000000000

lemma pairThirtyEightCompactWitness_le_witness :
    pairThirtyEightCompactWitness ≤ pairThirtyEightWitnessValue := by
  rw [pairThirtyEightWitnessValue_eq_frac]
  norm_num [pairThirtyEightCompactWitness, pairThirtyEightWitnessValueFrac]

lemma pairThirtyEightCap_le_compactCap :
    pairThirtyEightCap ≤ pairThirtyEightCompactCap := by
  rw [pairThirtyEightCap_eq_frac]
  norm_num [pairThirtyEightCompactCap, pairThirtyEightCapFrac]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_thirty_eight_compact_bracket :
    pairThirtyEightCompactWitness ≤ sharpMenuConstant 2 38 ∧
      sharpMenuConstant 2 38 ≤ pairThirtyEightCompactCap := by
  constructor
  · exact pairThirtyEightCompactWitness_le_witness.trans
      pairThirtyEightWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_thirty_eight_le_pairThirtyEightCap.trans
      pairThirtyEightCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_eight_compactCap :
    UniversalMenuBound 2 38 pairThirtyEightCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_thirty_eight_le_pairThirtyEightCap.trans
      pairThirtyEightCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_eight_compactCap :
    MenuMeanBound (Fin 2) 2 38 pairThirtyEightCompactCap :=
  universalMenuBound_two_thirty_eight_compactCap (Fin 2)

/-- The compact exact rational bracket has positive width below `10⁻³⁸`. -/
lemma pairThirtyEight_compact_bracket_width_certificate_1e38 :
    0 < pairThirtyEightCompactCap - pairThirtyEightCompactWitness ∧
      pairThirtyEightCompactCap - pairThirtyEightCompactWitness <
        1 / 100000000000000000000000000000000000000 := by
  constructor <;> norm_num [pairThirtyEightCompactCap, pairThirtyEightCompactWitness]

end SafeAgents.Rough.Cap4.TwoActionThirtyEightM5
