import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-four bracket

At exponent forty-four the fixed-pair scalar value is `pairValue 43 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 44*w^43 - 43*w^44) / ((1 + w^43) * (1 + w^44))`.
The derivative numerator is `w^42 * Q w`, where
`Q w = 1849*w^88 - 1936*w^87 - 174*w^44 - 1936*w + 1849`.
With `y = w + 1/w - 2`, the identity `Q w = w^44 * pairFortyFourShift y`
reduces the sign classification to a strictly increasing degree-forty-four polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-48`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyFourM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-four two-action first coefficient. -/
noncomputable def pairFortyFourNum (w : ℝ) : ℝ := 1 + 44 * w ^ 43 - 43 * w ^ 44

/-- Denominator of the fixed exponent-forty-four two-action first coefficient. -/
noncomputable def pairFortyFourDen (w : ℝ) : ℝ := (1 + w ^ 43) * (1 + w ^ 44)

/-- The first coefficient at `pairU 43 w`, as a rational function. -/
noncomputable def pairFortyFourU (w : ℝ) : ℝ := pairFortyFourNum w / pairFortyFourDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyFourCritical (w : ℝ) : ℝ :=
  1849 * w ^ 88 - 1936 * w ^ 87 - 174 * w ^ 44 - 1936 * w + 1849

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyFourY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-four polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-348`. -/
noncomputable def pairFortyFourShift (y : ℝ) : ℝ :=
    1849 * y ^ 44 +
    160776 * y ^ 43 +
    6748764 * y ^ 42 +
    182161760 * y ^ 41 +
    3553224246 * y ^ 40 +
    53367250464 * y ^ 39 +
    642158172656 * y ^ 38 +
    6359597346960 * y ^ 37 +
    52848499929225 * y ^ 36 +
    373849901330840 * y ^ 35 +
    2276086163984820 * y ^ 34 +
    12028242497450880 * y ^ 33 +
    55542915615833074 * y ^ 32 +
    225285731100904320 * y ^ 31 +
    805899817863176256 * y ^ 30 +
    2550472220517178496 * y ^ 29 +
    7157326815511958844 * y ^ 28 +
    17838740472648542304 * y ^ 27 +
    39525637334881803600 * y ^ 26 +
    77886308516735511936 * y ^ 25 +
    136470568560884517960 * y ^ 24 +
    212475916268706330240 * y ^ 23 +
    293589576611591359680 * y ^ 22 +
    359388896835617787600 * y ^ 21 +
    388838820326314245195 * y ^ 20 +
    370750223251711511208 * y ^ 19 +
    310413052969118976492 * y ^ 18 +
    227230470147328923968 * y ^ 17 +
    144684050112724946670 * y ^ 16 +
    79642175503984306752 * y ^ 15 +
    37625438803260756448 * y ^ 14 +
    15124866218680502592 * y ^ 13 +
    5120397417782461815 * y ^ 12 +
    1441923974398489400 * y ^ 11 +
    332714755024912260 * y ^ 10 +
    61749258563842080 * y ^ 9 +
    9005100207226970 * y ^ 8 +
    1001339328062304 * y ^ 7 +
    81562727223120 * y ^ 6 +
    4600974356176 * y ^ 5 +
    165194558001 * y ^ 4 +
    3270023064 * y ^ 3 +
    25952564 * y ^ 2 +
    (-348)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyFourLower : ℝ :=
  94633365817053932081591544987831811139601091400783 / 100000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyFourUpper : ℝ :=
  94633365817053932081591544987831811139601091400784 / 100000000000000000000000000000000000000000000000000

lemma pairFortyFourDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyFourDen w := by
  unfold pairFortyFourDen
  positivity

lemma pairFortyFourNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 43 w = pairFortyFourU w := by
  unfold pairU pairFortyFourU pairFortyFourNum pairFortyFourDen
  norm_num [Real.rpow_natCast]
  have h43' : (1 + w ^ 43 : ℝ) ≠ 0 := by positivity
  have h44 : (1 + w ^ 44 : ℝ) ≠ 0 := by positivity
  field_simp [h43', h44]
  ring

lemma hasDerivAt_pairFortyFourNum (w : ℝ) :
    HasDerivAt pairFortyFourNum (1892 * w ^ 42 - 1892 * w ^ 43) w := by
  unfold pairFortyFourNum
  convert (((hasDerivAt_pow 43 w).const_mul 44).sub
    ((hasDerivAt_pow 44 w).const_mul 43) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyFourDen (w : ℝ) :
    HasDerivAt pairFortyFourDen (w ^ 42 * (43 + 44 * w + 87 * w ^ 44)) w := by
  unfold pairFortyFourDen
  convert ((hasDerivAt_pow 43 w).add_const 1).mul
    ((hasDerivAt_pow 44 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyFourU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyFourU
      (w ^ 42 * pairFortyFourCritical w / (pairFortyFourDen w) ^ 2) w := by
  have hD := (pairFortyFourDen_pos hw).ne'
  unfold pairFortyFourU
  convert (hasDerivAt_pairFortyFourNum w).div (hasDerivAt_pairFortyFourDen w) hD using 1
  unfold pairFortyFourCritical pairFortyFourNum pairFortyFourDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyFourU : ContinuousOn pairFortyFourU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyFourU hw.1).continuousAt.continuousWithinAt

lemma pairFortyFourCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyFourCritical w = w ^ 44 * pairFortyFourShift (pairFortyFourY w) := by
  unfold pairFortyFourCritical pairFortyFourShift pairFortyFourY
  field_simp [hw]
  ring

lemma pairFortyFourY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyFourY w = (1 - w) ^ 2 / w := by
  unfold pairFortyFourY
  field_simp [hw]
  ring

lemma pairFortyFourY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyFourY w := by
  rw [pairFortyFourY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyFourShift : StrictMonoOn pairFortyFourShift (Ici 0) := by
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
  unfold pairFortyFourShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44]

lemma strictAntiOn_pairFortyFourY : StrictAntiOn pairFortyFourY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyFourY a - pairFortyFourY b := by
    rw [show pairFortyFourY a - pairFortyFourY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyFourY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyFourShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyFourCritical r = 0) : pairFortyFourShift (pairFortyFourY r) = 0 := by
  have hmul : r ^ 44 * pairFortyFourShift (pairFortyFourY r) = 0 := by
    rw [← pairFortyFourCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 44 hr.ne')

lemma pairFortyFourCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyFourCritical r₀ = 0) : 0 < pairFortyFourCritical w := by
  have hy : pairFortyFourY r₀ < pairFortyFourY w :=
    strictAntiOn_pairFortyFourY hw hr₀ h
  have hs : pairFortyFourShift (pairFortyFourY r₀) <
      pairFortyFourShift (pairFortyFourY w) :=
    strictMonoOn_pairFortyFourShift (pairFortyFourY_nonneg hr₀.1)
      (pairFortyFourY_nonneg hw.1) hy
  rw [pairFortyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 44) hs

lemma pairFortyFourCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyFourCritical r₀ = 0) : pairFortyFourCritical w < 0 := by
  have hy : pairFortyFourY w < pairFortyFourY r₀ :=
    strictAntiOn_pairFortyFourY hr₀ hw h
  have hs : pairFortyFourShift (pairFortyFourY w) <
      pairFortyFourShift (pairFortyFourY r₀) :=
    strictMonoOn_pairFortyFourShift (pairFortyFourY_nonneg hw.1)
      (pairFortyFourY_nonneg hr₀.1) hy
  rw [pairFortyFourShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyFourCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 44) hs

lemma deriv_pairFortyFourU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyFourCritical r₀ = 0) : 0 < deriv pairFortyFourU w := by
  rw [(hasDerivAt_pairFortyFourU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 42)
      (pairFortyFourCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyFourDen_pos hw.1.le))

lemma deriv_pairFortyFourU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyFourCritical r₀ = 0) : deriv pairFortyFourU w < 0 := by
  rw [(hasDerivAt_pairFortyFourU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 42)
      (pairFortyFourCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyFourDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortyFourCritical_root :
    ∃ r ∈ Ioo pairFortyFourLower pairFortyFourUpper, pairFortyFourCritical r = 0 := by
  have hcont : ContinuousOn pairFortyFourCritical (Icc pairFortyFourLower pairFortyFourUpper) := by
    unfold pairFortyFourCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyFourCritical pairFortyFourLower := by
    norm_num [pairFortyFourCritical, pairFortyFourLower]
  have hupneg : pairFortyFourCritical pairFortyFourUpper < 0 := by
    norm_num [pairFortyFourCritical, pairFortyFourUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyFourCritical pairFortyFourLower)
      (-pairFortyFourCritical pairFortyFourUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyFourLower, pairFortyFourUpper] : pairFortyFourLower ≤ pairFortyFourUpper)
    hcont.neg hzero
  have hroot : pairFortyFourCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyFourLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyFourUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyFourLower pairFortyFourUpper,
      pairFortyFourCritical r₀ = 0 ∧
      IsMaxOn pairFortyFourU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyFourU w < pairFortyFourU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyFourCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyFourLower] : (0 : ℝ) < pairFortyFourLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyFourUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyFourU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyFourU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyFourU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyFourU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyFourU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyFourU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyFourCapU : ℝ :=
  pairFortyFourNum pairFortyFourUpper / pairFortyFourDen pairFortyFourLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyFourWitnessValue : ℝ :=
  2 * pairFortyFourU pairFortyFourLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyFourCap : ℝ := 2 * pairFortyFourCapU - 1

lemma monotoneOn_pairFortyFourNum : MonotoneOn pairFortyFourNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyFourNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyFourNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyFourNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 42) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyFourDen a ≤ pairFortyFourDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyFourDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyFourLower pairFortyFourUpper,
      pairFortyFourCritical r₀ = 0 ∧
      IsMaxOn pairFortyFourU (Icc 0 1) r₀ ∧
      pairFortyFourWitnessValue < 2 * pairFortyFourU r₀ - 1 ∧
      2 * pairFortyFourU r₀ - 1 ≤ pairFortyFourCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyFour_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyFourLower] : (0 : ℝ) ≤ pairFortyFourLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyFourUpper] : pairFortyFourUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyFourLower
      (by constructor <;> norm_num [pairFortyFourLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyFourWitnessValue]
    linarith
  · have hN : pairFortyFourNum r₀ ≤ pairFortyFourNum pairFortyFourUpper :=
      monotoneOn_pairFortyFourNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyFourUpper]) hr₀.2.le
    have hD : pairFortyFourDen pairFortyFourLower ≤ pairFortyFourDen r₀ :=
      pairFortyFourDen_mono (by norm_num [pairFortyFourLower]) hr₀.1.le
    have hDr : 0 < pairFortyFourDen r₀ := pairFortyFourDen_pos hr₀0
    have hDl : 0 < pairFortyFourDen pairFortyFourLower :=
      pairFortyFourDen_pos (by norm_num [pairFortyFourLower])
    have hU0 : (0 : ℝ) ≤ pairFortyFourUpper := by norm_num [pairFortyFourUpper]
    have hU1 : pairFortyFourUpper ≤ 1 := by norm_num [pairFortyFourUpper]
    have hNu : 0 ≤ pairFortyFourNum pairFortyFourUpper := by
      have hw43 : 0 ≤ pairFortyFourUpper ^ 43 := pow_nonneg hU0 43
      have hlin : 0 ≤ 44 - 43 * pairFortyFourUpper := by nlinarith
      have hprod : 0 ≤ pairFortyFourUpper ^ 43 * (44 - 43 * pairFortyFourUpper) :=
        mul_nonneg hw43 hlin
      have hid : pairFortyFourNum pairFortyFourUpper =
          1 + pairFortyFourUpper ^ 43 * (44 - 43 * pairFortyFourUpper) := by
        unfold pairFortyFourNum
        ring
      linarith

    have hvalue : pairFortyFourU r₀ ≤ pairFortyFourCapU := by
      unfold pairFortyFourU pairFortyFourCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyFourCap]
    linarith

lemma pairFortyFourU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyFourU w ≤ pairFortyFourCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyFour_maximizer_value_bounds
  have h := hmax hw
  change pairFortyFourU w ≤ pairFortyFourU r₀ at h
  dsimp [pairFortyFourCap] at hup
  dsimp [pairFortyFourCapU] at hup ⊢
  linarith

lemma one_le_pairFortyFourCap : (1 : ℝ) ≤ pairFortyFourCap := by
  norm_num [pairFortyFourCap, pairFortyFourCapU, pairFortyFourNum, pairFortyFourDen,
    pairFortyFourLower, pairFortyFourUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyFour_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyFourU w) : pairValue 43 w = 2 * pairFortyFourU w - 1 := by
  have hlower := pairU_lower (s := 43) (w := w) (by norm_num) hw hw1
  rw [pairFortyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyFourU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyFourU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyFour_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyFourU w ≤ 1) : pairValue 43 w = 1 := by
  have hlower := pairU_lower (s := 43) (w := w) (by norm_num) hw hw1
  rw [pairFortyFourNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyFourNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyFourU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-four two-action scalar value is at most the cap. -/
lemma pairValue_fortyFour_le_pairFortyFourCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 43 w ≤ pairFortyFourCap := by
  have huCap : pairFortyFourU w ≤ pairFortyFourCapU :=
    pairFortyFourU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyFourU w
  · rw [pairValue_fortyFour_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyFourCap]
    linarith
  · rw [pairValue_fortyFour_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyFourCap

lemma one_le_pairFortyFourU_lower : 1 ≤ pairFortyFourU pairFortyFourLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyFourLower := by norm_num [pairFortyFourLower]
  have hLle : pairFortyFourLower ≤ 19 / 20 := by norm_num [pairFortyFourLower]
  have hL44 : pairFortyFourLower ^ 44 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 43 - 44 * pairFortyFourLower - pairFortyFourLower ^ 44 := by
    nlinarith
  have hnon : 0 ≤ pairFortyFourLower ^ 43 *
      (43 - 44 * pairFortyFourLower - pairFortyFourLower ^ 44) :=
    mul_nonneg (pow_nonneg hL0 43) hpos
  have hden : 0 < pairFortyFourDen pairFortyFourLower := pairFortyFourDen_pos hL0
  rw [pairFortyFourU, le_div_iff₀ hden]
  unfold pairFortyFourNum pairFortyFourDen
  have hid : (1 + 44 * pairFortyFourLower ^ 43 - 43 * pairFortyFourLower ^ 44) -
      (1 + pairFortyFourLower ^ 43) * (1 + pairFortyFourLower ^ 44) =
      pairFortyFourLower ^ 43 *
        (43 - 44 * pairFortyFourLower - pairFortyFourLower ^ 44) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortyFour_lower_eq_witness :
    pairValue 43 pairFortyFourLower = pairFortyFourWitnessValue := by
  rw [pairValue_fortyFour_eq_two_mul_sub_one
    (by norm_num [pairFortyFourLower]) (by norm_num [pairFortyFourLower])
    one_le_pairFortyFourU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyFourWitnessValue_le_sharpMenuConstant :
    pairFortyFourWitnessValue ≤ sharpMenuConstant 2 44 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 44) (w := pairFortyFourLower)
    (by norm_num) (by norm_num [pairFortyFourLower]) (by norm_num [pairFortyFourLower])
  have hsub : (44 : ℝ) - 1 = 43 := by norm_num
  rw [hsub, pairValue_fortyFour_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyFour_le_pairFortyFourCap :
    sharpMenuConstant 2 44 ≤ pairFortyFourCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 44)]
  apply csSup_le (fixedPairValueSet_nonempty 44)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (44 : ℝ) - 1 = 43 := by norm_num
  rw [hsub]
  exact pairValue_fortyFour_le_pairFortyFourCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-four menus. -/
lemma universalMenuBound_two_fortyFour_pairFortyFourCap :
    UniversalMenuBound 2 44 pairFortyFourCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyFour_le_pairFortyFourCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyFour_pairFortyFourCap :
    MenuMeanBound (Fin 2) 2 44 pairFortyFourCap :=
  universalMenuBound_two_fortyFour_pairFortyFourCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-four sharp constant. -/
theorem sharpMenuConstant_two_fortyFour_bracket :
    pairFortyFourWitnessValue ≤ sharpMenuConstant 2 44 ∧
      sharpMenuConstant 2 44 ≤ pairFortyFourCap :=
  ⟨pairFortyFourWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyFour_le_pairFortyFourCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyFourCompactWitness : ℝ :=
  1199655434207130419863773676679147158548834433035 / 1000000000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortyFourCompactCap : ℝ :=
  1199655434207130419863773676679147158548834433036 / 1000000000000000000000000000000000000000000000000

lemma pairFortyFourCompactWitness_le_witness :
    pairFortyFourCompactWitness ≤ pairFortyFourWitnessValue := by
  norm_num [pairFortyFourCompactWitness, pairFortyFourWitnessValue, pairFortyFourU,
    pairFortyFourNum, pairFortyFourDen, pairFortyFourLower]

lemma pairFortyFourCap_le_compactCap :
    pairFortyFourCap ≤ pairFortyFourCompactCap := by
  norm_num [pairFortyFourCompactCap, pairFortyFourCap, pairFortyFourCapU,
    pairFortyFourNum, pairFortyFourDen, pairFortyFourLower, pairFortyFourUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortyFour_compact_bracket :
    pairFortyFourCompactWitness ≤ sharpMenuConstant 2 44 ∧
      sharpMenuConstant 2 44 ≤ pairFortyFourCompactCap := by
  constructor
  · exact pairFortyFourCompactWitness_le_witness.trans
      pairFortyFourWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyFour_le_pairFortyFourCap.trans
      pairFortyFourCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyFour_compactCap :
    UniversalMenuBound 2 44 pairFortyFourCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyFour_le_pairFortyFourCap.trans
      pairFortyFourCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyFour_compactCap :
    MenuMeanBound (Fin 2) 2 44 pairFortyFourCompactCap :=
  universalMenuBound_two_fortyFour_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁴⁸`. -/
lemma pairFortyFour_compact_bracket_width :
    pairFortyFourCompactCap - pairFortyFourCompactWitness =
      1 / 1000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyFourCompactCap, pairFortyFourCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁷`. -/
lemma pairFortyFour_compact_bracket_width_certificate_1e47 :
    0 < pairFortyFourCompactCap - pairFortyFourCompactWitness ∧
      pairFortyFourCompactCap - pairFortyFourCompactWitness <
        1 / 100000000000000000000000000000000000000000000000 := by
  rw [pairFortyFour_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyFourM6
