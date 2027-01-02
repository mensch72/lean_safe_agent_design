import Trial.Rules.RoughCapFourTwoActionThirtySixM2
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-thirty-seven bracket

At exponent thirty-seven the fixed-pair scalar value is `pairValue 36 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 37*w^36 - 36*w^37) / ((1 + w^36) * (1 + w^37))`.
The derivative numerator is `w^35 * Q w`, where
`Q w = 1296*w^74 - 1369*w^73 - 146*w^37 - 1369*w + 1296`.
With `y = w + 1/w - 2`, the identity `Q w = w^37 * pairThirtySevenShift y`
reduces the sign classification to a strictly increasing degree-thirty-seven
polynomial and a strictly decreasing change of variables.
The exact rational bracket has width below `10^-37`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionThirtySevenM5

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-thirty-seven two-action first coefficient. -/
noncomputable def pairThirtySevenNum (w : ℝ) : ℝ := 1 + 37 * w ^ 36 - 36 * w ^ 37

/-- Denominator of the fixed exponent-thirty-seven two-action first coefficient. -/
noncomputable def pairThirtySevenDen (w : ℝ) : ℝ := (1 + w ^ 36) * (1 + w ^ 37)

/-- The first coefficient at `pairU 36 w`, as a rational function. -/
noncomputable def pairThirtySevenU (w : ℝ) : ℝ := pairThirtySevenNum w / pairThirtySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairThirtySevenCritical (w : ℝ) : ℝ :=
  1296 * w ^ 74 - 1369 * w ^ 73 - 146 * w ^ 37 - 1369 * w + 1296

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairThirtySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-thirty-seven polynomial after using the palindromic critical
polynomial. -/
noncomputable def pairThirtySevenShift (y : ℝ) : ℝ :=
    1296 * y ^37
 +
    94535 * y ^36
 +
    3306024 * y ^35
 +
    73802124 * y ^34
 +
    1181352576 * y ^33
 +
    14440080798 * y ^32
 +
    140159859840 * y ^31
 +
    1109123600832 * y ^30
 +
    7290207646848 * y ^29
 +
    40348370224017 * y ^28
 +
    189952821136936 * y ^27
 +
    766474416441900 * y ^26
 +
    2665823150693664 * y ^25
 +
    8024526417819870 * y ^24
 +
    20963959109866080 * y ^23
 +
    47612502743253840 * y ^22
 +
    94071486205342800 * y ^21
 +
    161650781810210385 * y ^20
 +
    241315999640122680 * y ^19
 +
    312320501591846020 * y ^18
 +
    349410727641044160 * y ^17
 +
    336571803239398650 * y ^16
 +
    277736732227496640 * y ^15
 +
    195105741707638944 * y ^14
 +
    115777033540796736 * y ^13
 +
    57486513181715046 * y ^12
 +
    23607019250339760 * y ^11
 +
    7903219488157224 * y ^10
 +
    2118676123809344 * y ^9
 +
    444573301057956 * y ^8
 +
    70895410135488 * y ^7
 +
    8258425911840 * y ^6
 +
    664702573392 * y ^5
 +
    33990472503 * y ^4
 +
    956996712 * y ^3
 +
    10793196 * y ^2
 +
    (-292)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairThirtySevenLower : ℝ :=
  936374357216033271976511499169333784604 / 1000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairThirtySevenUpper : ℝ :=
  936374357216033271976511499169333784605 / 1000000000000000000000000000000000000000

lemma pairThirtySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairThirtySevenDen w := by
  unfold pairThirtySevenDen
  positivity

lemma pairThirtySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 36 w = pairThirtySevenU w := by
  unfold pairU pairThirtySevenU pairThirtySevenNum pairThirtySevenDen
  norm_num [Real.rpow_natCast]
  have h₄₃ : (1 + w ^ 36 : ℝ) ≠ 0 := by positivity
  have h₄₄ : (1 + w ^ 37 : ℝ) ≠ 0 := by positivity
  field_simp [h₄₃, h₄₄]
  ring

lemma hasDerivAt_pairThirtySevenNum (w : ℝ) :
    HasDerivAt pairThirtySevenNum (1332 * w ^ 35 - 1332 * w ^ 36) w := by
  unfold pairThirtySevenNum
  convert (((hasDerivAt_pow 36 w).const_mul 37).sub
    ((hasDerivAt_pow 37 w).const_mul 36) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairThirtySevenDen (w : ℝ) :
    HasDerivAt pairThirtySevenDen (w ^ 35 * (36 + 37 * w + 73 * w ^ 37)) w := by
  unfold pairThirtySevenDen
  convert ((hasDerivAt_pow 36 w).add_const 1).mul
    ((hasDerivAt_pow 37 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairThirtySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairThirtySevenU (w ^ 35 * pairThirtySevenCritical w / (pairThirtySevenDen w) ^ 2) w := by
  have hD := (pairThirtySevenDen_pos hw).ne'
  unfold pairThirtySevenU
  convert (hasDerivAt_pairThirtySevenNum w).div (hasDerivAt_pairThirtySevenDen w) hD using 1
  unfold pairThirtySevenCritical pairThirtySevenNum pairThirtySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairThirtySevenU : ContinuousOn pairThirtySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairThirtySevenU hw.1).continuousAt.continuousWithinAt

lemma pairThirtySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairThirtySevenCritical w = w ^ 37 * pairThirtySevenShift (pairThirtySevenY w) := by
  unfold pairThirtySevenCritical pairThirtySevenShift pairThirtySevenY
  field_simp [hw]
  ring

lemma pairThirtySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairThirtySevenY w = (1 - w) ^ 2 / w := by
  unfold pairThirtySevenY
  field_simp [hw]
  ring

lemma pairThirtySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairThirtySevenY w := by
  rw [pairThirtySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairThirtySevenShift : StrictMonoOn pairThirtySevenShift (Ici 0) := by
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
  unfold pairThirtySevenShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37]
/-- The change of variables is strictly decreasing on `0 < w ≤ 1`. -/
lemma strictAntiOn_pairThirtySevenY : StrictAntiOn pairThirtySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairThirtySevenY a - pairThirtySevenY b := by
    rw [show pairThirtySevenY a - pairThirtySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairThirtySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairThirtySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairThirtySevenCritical r = 0) : pairThirtySevenShift (pairThirtySevenY r) = 0 := by
  have hmul : r ^ 37 * pairThirtySevenShift (pairThirtySevenY r) = 0 := by
    rw [← pairThirtySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 37 hr.ne')

lemma pairThirtySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtySevenCritical r₀ = 0) : 0 < pairThirtySevenCritical w := by
  have hy : pairThirtySevenY r₀ < pairThirtySevenY w :=
    strictAntiOn_pairThirtySevenY hw hr₀ h
  have hs : pairThirtySevenShift (pairThirtySevenY r₀) < pairThirtySevenShift (pairThirtySevenY w) :=
    strictMonoOn_pairThirtySevenShift (pairThirtySevenY_nonneg hr₀.1) (pairThirtySevenY_nonneg hw.1) hy
  rw [pairThirtySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 37) hs

lemma pairThirtySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtySevenCritical r₀ = 0) : pairThirtySevenCritical w < 0 := by
  have hy : pairThirtySevenY w < pairThirtySevenY r₀ :=
    strictAntiOn_pairThirtySevenY hr₀ hw h
  have hs : pairThirtySevenShift (pairThirtySevenY w) < pairThirtySevenShift (pairThirtySevenY r₀) :=
    strictMonoOn_pairThirtySevenShift (pairThirtySevenY_nonneg hw.1) (pairThirtySevenY_nonneg hr₀.1) hy
  rw [pairThirtySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairThirtySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 37) hs

lemma deriv_pairThirtySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairThirtySevenCritical r₀ = 0) : 0 < deriv pairThirtySevenU w := by
  rw [(hasDerivAt_pairThirtySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 35)
      (pairThirtySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtySevenDen_pos hw.1.le))

lemma deriv_pairThirtySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairThirtySevenCritical r₀ = 0) : deriv pairThirtySevenU w < 0 := by
  rw [(hasDerivAt_pairThirtySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 35)
      (pairThirtySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairThirtySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairThirtySevenCritical_root :
    ∃ r ∈ Ioo pairThirtySevenLower pairThirtySevenUpper, pairThirtySevenCritical r = 0 := by
  have hcont : ContinuousOn pairThirtySevenCritical (Icc pairThirtySevenLower pairThirtySevenUpper) := by
    unfold pairThirtySevenCritical
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (-pairThirtySevenCritical pairThirtySevenLower)
      (-pairThirtySevenCritical pairThirtySevenUpper) := by
    constructor <;> norm_num [pairThirtySevenCritical, pairThirtySevenLower, pairThirtySevenUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairThirtySevenLower, pairThirtySevenUpper] : pairThirtySevenLower ≤ pairThirtySevenUpper)
    hcont.neg hzero
  have hroot : pairThirtySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hlowne : pairThirtySevenCritical pairThirtySevenLower ≠ 0 := by
    norm_num [pairThirtySevenCritical, pairThirtySevenLower]
  have hupne : pairThirtySevenCritical pairThirtySevenUpper ≠ 0 := by
    norm_num [pairThirtySevenCritical, pairThirtySevenUpper]
  have hrlow : r ≠ pairThirtySevenLower := by
    intro h
    subst r
    exact hlowne hroot
  have hrhigh : r ≠ pairThirtySevenUpper := by
    intro h
    subst r
    exact hupne hroot
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairThirtySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairThirtySevenLower pairThirtySevenUpper,
      pairThirtySevenCritical r₀ = 0 ∧
      IsMaxOn pairThirtySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairThirtySevenU w < pairThirtySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairThirtySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairThirtySevenLower] : (0 : ℝ) < pairThirtySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairThirtySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairThirtySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairThirtySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairThirtySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairThirtySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairThirtySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairThirtySevenCapU : ℝ :=
  pairThirtySevenNum pairThirtySevenUpper / pairThirtySevenDen pairThirtySevenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairThirtySevenWitnessValue : ℝ := 2 * pairThirtySevenU pairThirtySevenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairThirtySevenCap : ℝ := 2 * pairThirtySevenCapU - 1

/-- The witness as an explicit rational fraction. -/
noncomputable def pairThirtySevenWitnessValueFrac : ℝ :=
  16001840769359611404213169310178065061293775821229268434418150788398533152571942363126111187399312337924749106040399205951341651908671864448329788422458900024388537619220908325745489111682152889844324052325055770936579644044690010881439895942241398521865923223617685053027641103988487234951776638221130734403429962646286793352026688362336825920528487701267853795830809354708278338237403013612170349956073783627927934600255572720604212104396257753789613638370277083869966193921684402589017633560648501107536407030883342621851607207995173195067141371043734064766871560163588821523869965288153993494242506328880533420972810130345347517649462211968599856028712390707426554001305240838427020844825877127663865999998246992328324890356549301687590201769191946779692135690500063529600023548930118865699397931158705061823446276448399367959278222136479793192308964305225661298208871995656289705531317948879092792511822180108979585160961321799863090829819135392913112539497608446208684312865707658640915830573518179744270202695725719854251073800385244825358668351637447135138579232015968378646555638289639391207928566763329972974645282428293573873133588333073504458656454977033941686294840943182670836247148781495277520702528279531987665223676574978407192145947752253925279200209215287443349185841998986567946156440464607019513266136547758097041698479556923198493412554779259851528565764242955878908192523285501934775505375047492295543536993756223248178101881692018585870143745874787067483833868384658154722566768288998776129770780326291367273437523563513668722233856944124127377190504432987407220494988192052975812961098943583397154687029532035142667836356196960831431023159093100201804366569782050176781821298554265116635384173110392078394228586621634979086804223159577942636981624950255057321028505918189004018164502159382835964899005850453891630293585459001884460385945309740439076271495612509027268293249168743873298614751160909222910686810523097574304620144612096754660763345579097809059439418799327157214101946137928446583549002304384210727204863476589644721639834564233948242416155688269812497420634165851363569197871677028287013832116492226287953657464009646527307299385573116188552762851974519385632485597509149980332512805030032679356200822653941822230712543504421523304538728631452169132419722069880242997051194858111511259839564665831148165336453553069200127828697460106732914281395010156419129505471654941495788412997523989650535307976148517068925036351373607470671099139909787056560729512801046271950590537273938318236770279357041406793794903267640249892674004239396353002818928298751137763528974931403469422582650018083119914804761170339549014512277178924415103657427042825777191799424761937232467799686266663676772847854227683295601312500522843343859295718179680071880496792199281676541643020901049 / 13338805817267750801695003753716625452885171068131746111711071464904598070142776341334496280612111915617177995742880792447790142420644117523815801668633903408087458813393105333014892144299211291862551770399417523284051816793134488699266269028514370861049427583899349575336170068417538452937979015940456002296000407959861229926928843160155635852823077746365711612638611868091939145547128762920479549499020074098260680438020502630881648456234941811608113414061628331242194254406226443318140897843175631258907243915377361525959601855848202796540508000729930950078075522532524468357202911359334638843348286505581715724300555031474565063263676218393778644748812564952387604519867264317634166600635353415600410890880172962489927758514268462568556616043764284834220694273697997826719045781106534364835702087139610847566587396847369136772744187733445458918904392008603854866394045440096917723510607376467495034126299128683731411541115431086904668876448497325762864477736150986256699322040824272721198858970943207538169612718647540660822807740582620188514113417174004175777563244130215270115627449337186032720955447981973911917519545221035674365677506350507750098392141807629648497800197087060682679169416822992594421772968248109936287378005989421370480132981708677050175580510601972035838689708556664862186237939647355850249620574467908193555374242277130354482193346047317428516741354603950686882803457903853504897251208179548721064739260273384806274080959795210284521701957250212932516166131615341845277433231711001223870229219673708632726562476436486331277766143055875872622809495567012592779505011807947024187038901056416602845312970467964857332163643803039168568976840906899798195633430217949823218178701445734883364615826889607921605771413378365020913195776840422057363018375049744942678971494081810995981835497840617164035100994149546108369706414540998115539614054690259560923728504387490972731706750831256126701385248839090777089313189476902425695379855387903245339236654420902190940560581200672842785898053862071553416450997695615789272795136523410355278360165435766051757583844311730187502579365834148636430802128322971712986167883507773712046342535990353472692700614426883811447237148025480614367514402490850019667487194969967320643799177346058177769287456495578476695461271368547830867580277930119757002948805141888488740160435334168851834663546446930799872171302539893267085718604989843580870494528345058504211587002476010349464692023851482931074963648626392529328900860090212943439270487198953728049409462726061681763229720642958593206205096732359750107325995760603646997181071701248862236471025068596530577417349981916880085195238829660450985487722821075584896342572957174222808200575238062767532200313733336323227152145772316704398687499477156656140704281820319928119503207800718323458356979098951

/-- The cap as an explicit rational fraction. -/
noncomputable def pairThirtySevenCapFrac : ℝ :=
  16001840769359611404213169310178065061484111390247069849717472812230377274528167400608497939795990886344828730177064289757050516445023652921491368871705560971836971167763524798471240566777936426797627510952573864023501548719072359916977123176254755159889275060158703153899307865889469756246741399055725133617369291279828262985010187391722158947187804102635533494217139392523521804621226485149364481039231419105974366194128915361851680842511499719170083945154100531477285572302988395545721537609150467559943996632328959654132328213293578252675822636647273751356996521920326779981954833839189002775656087408479710889171971762192063495381928278265969630597525207329428878222072272415913134691302643105694075280178938227561166985185233896463403387384943574308995214710845680535225765392924075506734952434655490457513190665626110956517516570886094442096404626938567740162649795366854657728770809702649469718876585075447132631880228154754946676754743998151145732272143519470920882689181200752399977946370582466726202982248479775078209614359663491176970999744308492021171800127695522147319924292073153181521777375336658445089196772192087982039327252106863557802920160995124952585705367867863669816272034309829161345905419091437549832566330002885817727399157804088165443122771543172646100325938516894861465225857672122503010119611727249745466193397755185913763084449607403582744259393070703072041873363273445512175362089545442011833156203626634982591245098925398835187234396635252284961733431310119955093371147909158661307825317717581435899841332157263668722233856944124127377190504432987407220494988192052975812961098943583397154687029532035142667836356196960831431023159093100201804366569782050176781821298554265116635384173110392078394228586621634979086804223159577942636981624950255057321028505918189004018164502159382835964899005850453891630293585459001884460385945309740439076271495612509027268293249168743873298614751160909222910686810523097574304620144612096754660763345579097809059439418799327157214101946137928446583549002304384210727204863476589644721639834564233948242416155688269812497420634165851363569197871677028287013832116492226287953657464009646527307299385573116188552762851974519385632485597509149980332512805030032679356200822653941822230712543504421523304538728631452169132419722069880242997051194858111511259839564665831148165336453553069200127828697460106732914281395010156419129505471654941495788412997523989650535307976148517068925036351373607470671099139909787056560729512801046271950590537273938318236770279357041406793794903267640249892674004239396353002818928298751137763528974931403469422582650018083119914804761170339549014512277178924415103657427042825777191799424761937232467799686266663676772847854227683295601312500522843343859295718179680071880496792199281676541643020901049 / 13338805817267750801695003753716625452885171068131746111711071464904598070142776341334496280612111915617177995742880792447790142420644117523815801668633903408087458813393105333014892144299211291862551770399417523284051816793134488699266269028514370861049427583899349575336170068417538452937979015940456002296000407959861229926928843160155635852823077746365711612638611868091939145547128762920479549499020074098260680438020502630881648456234941811608113414061628331242194254406226443318140897843175631258907243915377361525959601855848202796540508000729930950078075522532524468357202911359334638843348286505581715724300555031474565063263676218393778644748812564952387604519867264317634166600635353415600410890880172962489927758514268462568556616043764284834220694273697997826719045781106534364835702087139610847566587396847369136772744187733445458918904392008603854866394045440096917723510607376467495034126299128683731411541115431086904668876448497325762864477736150986256699322040824272721198858970943207538169612718647540660822807740582620188514113417174004175777563244130215270115627449337186032720955447981973911917519545221035674365677506350507750098392141807629648497800197087060682679169416822992594421772968248109936287378005989421370480132981708677050175580510601972035838689708556664862186237939647355850249620574467908193555374242277130354482193346047317428516741354603950686882803457903853504897251208179548721064739260273384806274080959795210284521701957250212932516166131615341845277433231711001223870229219673708632726562476436486331277766143055875872622809495567012592779505011807947024187038901056416602845312970467964857332163643803039168568976840906899798195633430217949823218178701445734883364615826889607921605771413378365020913195776840422057363018375049744942678971494081810995981835497840617164035100994149546108369706414540998115539614054690259560923728504387490972731706750831256126701385248839090777089313189476902425695379855387903245339236654420902190940560581200672842785898053862071553416450997695615789272795136523410355278360165435766051757583844311730187502579365834148636430802128322971712986167883507773712046342535990353472692700614426883811447237148025480614367514402490850019667487194969967320643799177346058177769287456495578476695461271368547830867580277930119757002948805141888488740160435334168851834663546446930799872171302539893267085718604989843580870494528345058504211587002476010349464692023851482931074963648626392529328900860090212943439270487198953728049409462726061681763229720642958593206205096732359750107325995760603646997181071701248862236471025068596530577417349981916880085195238829660450985487722821075584896342572957174222808200575238062767532200313733336323227152145772316704398687499477156656140704281820319928119503207800718323458356979098951

lemma pairThirtySevenWitnessValue_eq_frac :
    pairThirtySevenWitnessValue = pairThirtySevenWitnessValueFrac := by
  norm_num [pairThirtySevenWitnessValue, pairThirtySevenWitnessValueFrac, pairThirtySevenU,
    pairThirtySevenNum, pairThirtySevenDen, pairThirtySevenLower]

lemma pairThirtySevenCap_eq_frac :
    pairThirtySevenCap = pairThirtySevenCapFrac := by
  norm_num [pairThirtySevenCap, pairThirtySevenCapFrac, pairThirtySevenCapU,
    pairThirtySevenNum, pairThirtySevenDen, pairThirtySevenLower, pairThirtySevenUpper]

lemma pairThirtySeven_root_interval_width :
    pairThirtySevenUpper - pairThirtySevenLower = 1 / 1000000000000000000000000000000000000000 := by
  norm_num [pairThirtySevenLower, pairThirtySevenUpper]

lemma monotoneOn_pairThirtySevenNum : MonotoneOn pairThirtySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairThirtySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairThirtySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairThirtySevenNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 35) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairThirtySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairThirtySevenDen a ≤ pairThirtySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairThirtySevenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairThirtySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairThirtySevenLower pairThirtySevenUpper,
      pairThirtySevenCritical r₀ = 0 ∧
      IsMaxOn pairThirtySevenU (Icc 0 1) r₀ ∧
      pairThirtySevenWitnessValue < 2 * pairThirtySevenU r₀ - 1 ∧
      2 * pairThirtySevenU r₀ - 1 ≤ pairThirtySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairThirtySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairThirtySevenLower] : (0 : ℝ) ≤ pairThirtySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairThirtySevenUpper] : pairThirtySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairThirtySevenLower
      (by constructor <;> norm_num [pairThirtySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairThirtySevenWitnessValue]
    linarith
  · have hN : pairThirtySevenNum r₀ ≤ pairThirtySevenNum pairThirtySevenUpper :=
      monotoneOn_pairThirtySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairThirtySevenUpper]) hr₀.2.le
    have hD : pairThirtySevenDen pairThirtySevenLower ≤ pairThirtySevenDen r₀ :=
      pairThirtySevenDen_mono (by norm_num [pairThirtySevenLower]) hr₀.1.le
    have hDr : 0 < pairThirtySevenDen r₀ := pairThirtySevenDen_pos hr₀0
    have hDl : 0 < pairThirtySevenDen pairThirtySevenLower :=
      pairThirtySevenDen_pos (by norm_num [pairThirtySevenLower])
    have hNu : 0 ≤ pairThirtySevenNum pairThirtySevenUpper := by
      norm_num [pairThirtySevenNum, pairThirtySevenUpper]
    have hvalue : pairThirtySevenU r₀ ≤ pairThirtySevenCapU := by
      unfold pairThirtySevenU pairThirtySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairThirtySevenCap]
    linarith

lemma pairThirtySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairThirtySevenU w ≤ pairThirtySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairThirtySeven_maximizer_value_bounds
  have h := hmax hw
  change pairThirtySevenU w ≤ pairThirtySevenU r₀ at h
  dsimp [pairThirtySevenCap] at hup
  dsimp [pairThirtySevenCapU] at hup ⊢
  linarith

lemma one_le_pairThirtySevenCap : (1 : ℝ) ≤ pairThirtySevenCap := by
  rw [pairThirtySevenCap_eq_frac]
  norm_num [pairThirtySevenCapFrac]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_thirtySix_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairThirtySevenU w) : pairValue 36 w = 2 * pairThirtySevenU w - 1 := by
  have hlower := pairU_lower (s := 36) (w := w) (by norm_num) hw hw1
  rw [pairThirtySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairThirtySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_thirtySix_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairThirtySevenU w ≤ 1) : pairValue 36 w = 1 := by
  have hlower := pairU_lower (s := 36) (w := w) (by norm_num) hw hw1
  rw [pairThirtySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairThirtySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairThirtySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-thirty-seven two-action scalar value is at most the cap. -/
lemma pairValue_thirtySix_le_pairThirtySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 36 w ≤ pairThirtySevenCap := by
  have huCap : pairThirtySevenU w ≤ pairThirtySevenCapU :=
    pairThirtySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairThirtySevenU w
  · rw [pairValue_thirtySix_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairThirtySevenCap]
    linarith
  · rw [pairValue_thirtySix_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairThirtySevenCap

lemma one_le_pairThirtySevenU_lower : 1 ≤ pairThirtySevenU pairThirtySevenLower := by
  norm_num [pairThirtySevenU, pairThirtySevenNum, pairThirtySevenDen, pairThirtySevenLower]

/-- Exact evaluation of the rational witness. -/
lemma pairValue_thirtySix_lower_eq_witness :
    pairValue 36 pairThirtySevenLower = pairThirtySevenWitnessValue := by
  rw [pairValue_thirtySix_eq_two_mul_sub_one
    (by norm_num [pairThirtySevenLower]) (by norm_num [pairThirtySevenLower])
    one_le_pairThirtySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairThirtySevenWitnessValue_le_sharpMenuConstant :
    pairThirtySevenWitnessValue ≤ sharpMenuConstant 2 37 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 37) (w := pairThirtySevenLower)
    (by norm_num) (by norm_num [pairThirtySevenLower]) (by norm_num [pairThirtySevenLower])
  have hsub : (37 : ℝ) - 1 = 36 := by norm_num
  rw [hsub, pairValue_thirtySix_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_thirty_seven_le_pairThirtySevenCap :
    sharpMenuConstant 2 37 ≤ pairThirtySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 37)]
  apply csSup_le (fixedPairValueSet_nonempty 37)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (37 : ℝ) - 1 = 36 := by norm_num
  rw [hsub]
  exact pairValue_thirtySix_le_pairThirtySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-thirty-seven menus. -/
lemma universalMenuBound_two_thirty_seven_pairThirtySevenCap :
    UniversalMenuBound 2 37 pairThirtySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_thirty_seven_le_pairThirtySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_seven_pairThirtySevenCap :
    MenuMeanBound (Fin 2) 2 37 pairThirtySevenCap :=
  universalMenuBound_two_thirty_seven_pairThirtySevenCap (Fin 2)

/-- The explicit rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_seven_pairThirtySevenCapFrac :
    UniversalMenuBound 2 37 pairThirtySevenCapFrac := by
  rw [← pairThirtySevenCap_eq_frac]
  exact universalMenuBound_two_thirty_seven_pairThirtySevenCap

/-- The explicit rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_seven_pairThirtySevenCapFrac :
    MenuMeanBound (Fin 2) 2 37 pairThirtySevenCapFrac :=
  universalMenuBound_two_thirty_seven_pairThirtySevenCapFrac (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-thirty-seven sharp constant. -/
theorem sharpMenuConstant_two_thirty_seven_bracket :
    pairThirtySevenWitnessValue ≤ sharpMenuConstant 2 37 ∧
      sharpMenuConstant 2 37 ≤ pairThirtySevenCap :=
  ⟨pairThirtySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_thirty_seven_le_pairThirtySevenCap⟩

/-- The same bracket using the explicit rational numerator/denominator constants. -/
theorem sharpMenuConstant_two_thirty_seven_bracket_frac :
    pairThirtySevenWitnessValueFrac ≤ sharpMenuConstant 2 37 ∧
      sharpMenuConstant 2 37 ≤ pairThirtySevenCapFrac := by
  rw [← pairThirtySevenWitnessValue_eq_frac, ← pairThirtySevenCap_eq_frac]
  exact sharpMenuConstant_two_thirty_seven_bracket

/-- The exact bracket has positive width below `10⁻³⁷`. -/
lemma pairThirtySeven_bracket_width_certificate_1e37 :
    0 < pairThirtySevenCap - pairThirtySevenWitnessValue ∧
      pairThirtySevenCap - pairThirtySevenWitnessValue < 1 / 10000000000000000000000000000000000000 := by
  rw [pairThirtySevenCap_eq_frac, pairThirtySevenWitnessValue_eq_frac]
  constructor <;> norm_num [pairThirtySevenCapFrac, pairThirtySevenWitnessValueFrac]

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairThirtySevenCompactWitness : ℝ :=
  11996456795738362694359123572778523666227 / 10000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairThirtySevenCompactCap : ℝ :=
  11996456795738362694359123572778523666371 / 10000000000000000000000000000000000000000

lemma pairThirtySevenCompactWitness_le_witness :
    pairThirtySevenCompactWitness ≤ pairThirtySevenWitnessValue := by
  rw [pairThirtySevenWitnessValue_eq_frac]
  norm_num [pairThirtySevenCompactWitness, pairThirtySevenWitnessValueFrac]

lemma pairThirtySevenCap_le_compactCap :
    pairThirtySevenCap ≤ pairThirtySevenCompactCap := by
  rw [pairThirtySevenCap_eq_frac]
  norm_num [pairThirtySevenCompactCap, pairThirtySevenCapFrac]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_thirty_seven_compact_bracket :
    pairThirtySevenCompactWitness ≤ sharpMenuConstant 2 37 ∧
      sharpMenuConstant 2 37 ≤ pairThirtySevenCompactCap := by
  constructor
  · exact pairThirtySevenCompactWitness_le_witness.trans
      pairThirtySevenWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_thirty_seven_le_pairThirtySevenCap.trans
      pairThirtySevenCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_thirty_seven_compactCap :
    UniversalMenuBound 2 37 pairThirtySevenCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_thirty_seven_le_pairThirtySevenCap.trans
      pairThirtySevenCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_thirty_seven_compactCap :
    MenuMeanBound (Fin 2) 2 37 pairThirtySevenCompactCap :=
  universalMenuBound_two_thirty_seven_compactCap (Fin 2)

/-- The compact exact rational bracket has positive width below `10⁻³⁷`. -/
lemma pairThirtySeven_compact_bracket_width_certificate_1e37 :
    0 < pairThirtySevenCompactCap - pairThirtySevenCompactWitness ∧
      pairThirtySevenCompactCap - pairThirtySevenCompactWitness <
        1 / 10000000000000000000000000000000000000 := by
  constructor <;> norm_num [pairThirtySevenCompactCap, pairThirtySevenCompactWitness]

end SafeAgents.Rough.Cap4.TwoActionThirtySevenM5
