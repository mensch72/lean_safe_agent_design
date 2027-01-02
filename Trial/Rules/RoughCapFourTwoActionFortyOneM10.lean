import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-one bracket

At exponent forty-one the fixed-pair scalar value is `pairValue 40 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 41*w^40 - 40*w^41) / ((1 + w^40) * (1 + w^41))`.
The derivative numerator is `w^39 * Q w`, where
`Q w = 1600*w^82 - 1681*w^81 - 162*w^41 - 1681*w + 1600`.
With `y = w + 1/w - 2`, the identity `Q w = w^41 * pairFortyOneShift y`
reduces the sign classification to a strictly increasing degree-forty-one
polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-46`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortyOneM10

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-one two-action first coefficient. -/
noncomputable def pairFortyOneNum (w : ℝ) : ℝ := 1 + 41 * w ^ 40 - 40 * w ^ 41

/-- Denominator of the fixed exponent-forty-one two-action first coefficient. -/
noncomputable def pairFortyOneDen (w : ℝ) : ℝ := (1 + w ^ 40) * (1 + w ^ 41)

/-- The first coefficient at `pairU 40 w`, as a rational function. -/
noncomputable def pairFortyOneU (w : ℝ) : ℝ := pairFortyOneNum w / pairFortyOneDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortyOneCritical (w : ℝ) : ℝ :=
  1600 * w ^ 82 - 1681 * w ^ 81 - 162 * w ^ 41 - 1681 * w + 1600

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortyOneY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-one polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-324`. -/
noncomputable def pairFortyOneShift (y : ℝ) : ℝ :=
    1600 * y ^ 41 +
    129519 * y ^ 40 +
    5047920 * y ^ 39 +
    126153720 * y ^ 38 +
    2271564000 * y ^ 37 +
    31395073500 * y ^ 36 +
    346458091104 * y ^ 35 +
    3135473264880 * y ^ 34 +
    23719744615680 * y ^ 33 +
    152126197744950 * y ^ 32 +
    836037477475200 * y ^ 31 +
    3969476989373376 * y ^ 30 +
    16385747092565760 * y ^ 29 +
    59091166652254560 * y ^ 28 +
    186844374378604800 * y ^ 27 +
    519375096611856000 * y ^ 26 +
    1271430236505823488 * y ^ 25 +
    2743761252569820525 * y ^ 24 +
    5221162429550852400 * y ^ 23 +
    8757675984433383000 * y ^ 22 +
    12934834475056956000 * y ^ 21 +
    16793726760115614540 * y ^ 20 +
    19121232966671253600 * y ^ 19 +
    19033637779834095600 * y ^ 18 +
    16499747920599216000 * y ^ 17 +
    12396908817128785950 * y ^ 16 +
    8026492757682264768 * y ^ 15 +
    4447365916587615840 * y ^ 14 +
    2091359298946861440 * y ^ 13 +
    826327309210326000 * y ^ 12 +
    271023573787344000 * y ^ 11 +
    72704259342437184 * y ^ 10 +
    15661915277849280 * y ^ 9 +
    2647397610886455 * y ^ 8 +
    340805699953200 * y ^ 7 +
    32104884778200 * y ^ 6 +
    2092762859616 * y ^ 5 +
    86769958860 * y ^ 4 +
    1982504160 * y ^ 3 +
    18154800 * y ^ 2 +
    (-324)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortyOneLower : ℝ :=
  94247451503122527708094570287869693645297016831943 / 100000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortyOneUpper : ℝ :=
  11780931437890315963511821285983711705662127103993 / 12500000000000000000000000000000000000000000000000

lemma pairFortyOneDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortyOneDen w := by
  unfold pairFortyOneDen
  positivity

lemma pairFortyOneNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 40 w = pairFortyOneU w := by
  unfold pairU pairFortyOneU pairFortyOneNum pairFortyOneDen
  norm_num [Real.rpow_natCast]
  have h40 : (1 + w ^ 40 : ℝ) ≠ 0 := by positivity
  have h41 : (1 + w ^ 41 : ℝ) ≠ 0 := by positivity
  field_simp [h40, h41]
  ring

lemma hasDerivAt_pairFortyOneNum (w : ℝ) :
    HasDerivAt pairFortyOneNum (1640 * w ^ 39 - 1640 * w ^ 40) w := by
  unfold pairFortyOneNum
  convert (((hasDerivAt_pow 40 w).const_mul 41).sub
    ((hasDerivAt_pow 41 w).const_mul 40) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortyOneDen (w : ℝ) :
    HasDerivAt pairFortyOneDen (w ^ 39 * (40 + 41 * w + 81 * w ^ 41)) w := by
  unfold pairFortyOneDen
  convert ((hasDerivAt_pow 40 w).add_const 1).mul
    ((hasDerivAt_pow 41 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortyOneU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortyOneU
      (w ^ 39 * pairFortyOneCritical w / (pairFortyOneDen w) ^ 2) w := by
  have hD := (pairFortyOneDen_pos hw).ne'
  unfold pairFortyOneU
  convert (hasDerivAt_pairFortyOneNum w).div (hasDerivAt_pairFortyOneDen w) hD using 1
  unfold pairFortyOneCritical pairFortyOneNum pairFortyOneDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortyOneU : ContinuousOn pairFortyOneU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortyOneU hw.1).continuousAt.continuousWithinAt

lemma pairFortyOneCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortyOneCritical w = w ^ 41 * pairFortyOneShift (pairFortyOneY w) := by
  unfold pairFortyOneCritical pairFortyOneShift pairFortyOneY
  field_simp [hw]
  ring

lemma pairFortyOneY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortyOneY w = (1 - w) ^ 2 / w := by
  unfold pairFortyOneY
  field_simp [hw]
  ring

lemma pairFortyOneY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortyOneY w := by
  rw [pairFortyOneY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortyOneShift : StrictMonoOn pairFortyOneShift (Ici 0) := by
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
  unfold pairFortyOneShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41]

lemma strictAntiOn_pairFortyOneY : StrictAntiOn pairFortyOneY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortyOneY a - pairFortyOneY b := by
    rw [show pairFortyOneY a - pairFortyOneY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortyOneY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortyOneShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortyOneCritical r = 0) : pairFortyOneShift (pairFortyOneY r) = 0 := by
  have hmul : r ^ 41 * pairFortyOneShift (pairFortyOneY r) = 0 := by
    rw [← pairFortyOneCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 41 hr.ne')

lemma pairFortyOneCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyOneCritical r₀ = 0) : 0 < pairFortyOneCritical w := by
  have hy : pairFortyOneY r₀ < pairFortyOneY w :=
    strictAntiOn_pairFortyOneY hw hr₀ h
  have hs : pairFortyOneShift (pairFortyOneY r₀) <
      pairFortyOneShift (pairFortyOneY w) :=
    strictMonoOn_pairFortyOneShift (pairFortyOneY_nonneg hr₀.1)
      (pairFortyOneY_nonneg hw.1) hy
  rw [pairFortyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 41) hs

lemma pairFortyOneCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyOneCritical r₀ = 0) : pairFortyOneCritical w < 0 := by
  have hy : pairFortyOneY w < pairFortyOneY r₀ :=
    strictAntiOn_pairFortyOneY hr₀ hw h
  have hs : pairFortyOneShift (pairFortyOneY w) <
      pairFortyOneShift (pairFortyOneY r₀) :=
    strictMonoOn_pairFortyOneShift (pairFortyOneY_nonneg hw.1)
      (pairFortyOneY_nonneg hr₀.1) hy
  rw [pairFortyOneShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortyOneCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 41) hs

lemma deriv_pairFortyOneU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortyOneCritical r₀ = 0) : 0 < deriv pairFortyOneU w := by
  rw [(hasDerivAt_pairFortyOneU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 39)
      (pairFortyOneCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyOneDen_pos hw.1.le))

lemma deriv_pairFortyOneU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortyOneCritical r₀ = 0) : deriv pairFortyOneU w < 0 := by
  rw [(hasDerivAt_pairFortyOneU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 39)
      (pairFortyOneCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortyOneDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortyOneCritical_root :
    ∃ r ∈ Ioo pairFortyOneLower pairFortyOneUpper, pairFortyOneCritical r = 0 := by
  have hcont : ContinuousOn pairFortyOneCritical (Icc pairFortyOneLower pairFortyOneUpper) := by
    unfold pairFortyOneCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortyOneCritical pairFortyOneLower := by
    norm_num [pairFortyOneCritical, pairFortyOneLower]
  have hupneg : pairFortyOneCritical pairFortyOneUpper < 0 := by
    norm_num [pairFortyOneCritical, pairFortyOneUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortyOneCritical pairFortyOneLower)
      (-pairFortyOneCritical pairFortyOneUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortyOneLower, pairFortyOneUpper] : pairFortyOneLower ≤ pairFortyOneUpper)
    hcont.neg hzero
  have hroot : pairFortyOneCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortyOneLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortyOneUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortyOneLower pairFortyOneUpper,
      pairFortyOneCritical r₀ = 0 ∧
      IsMaxOn pairFortyOneU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortyOneU w < pairFortyOneU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortyOneCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortyOneLower] : (0 : ℝ) < pairFortyOneLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortyOneUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortyOneU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortyOneU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyOneU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortyOneU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortyOneU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortyOneU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortyOneCapU : ℝ :=
  pairFortyOneNum pairFortyOneUpper / pairFortyOneDen pairFortyOneLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortyOneWitnessValue : ℝ :=
  2 * pairFortyOneU pairFortyOneLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortyOneCap : ℝ := 2 * pairFortyOneCapU - 1

lemma monotoneOn_pairFortyOneNum : MonotoneOn pairFortyOneNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortyOneNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortyOneNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortyOneNum w).deriv]
    have h := mul_nonneg (pow_nonneg hw.1.le 39) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortyOneDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortyOneDen a ≤ pairFortyOneDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortyOneDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortyOne_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortyOneLower pairFortyOneUpper,
      pairFortyOneCritical r₀ = 0 ∧
      IsMaxOn pairFortyOneU (Icc 0 1) r₀ ∧
      pairFortyOneWitnessValue < 2 * pairFortyOneU r₀ - 1 ∧
      2 * pairFortyOneU r₀ - 1 ≤ pairFortyOneCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortyOne_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortyOneLower] : (0 : ℝ) ≤ pairFortyOneLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortyOneUpper] : pairFortyOneUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortyOneLower
      (by constructor <;> norm_num [pairFortyOneLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortyOneWitnessValue]
    linarith
  · have hN : pairFortyOneNum r₀ ≤ pairFortyOneNum pairFortyOneUpper :=
      monotoneOn_pairFortyOneNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortyOneUpper]) hr₀.2.le
    have hD : pairFortyOneDen pairFortyOneLower ≤ pairFortyOneDen r₀ :=
      pairFortyOneDen_mono (by norm_num [pairFortyOneLower]) hr₀.1.le
    have hDr : 0 < pairFortyOneDen r₀ := pairFortyOneDen_pos hr₀0
    have hDl : 0 < pairFortyOneDen pairFortyOneLower :=
      pairFortyOneDen_pos (by norm_num [pairFortyOneLower])
    have hU0 : (0 : ℝ) ≤ pairFortyOneUpper := by norm_num [pairFortyOneUpper]
    have hU1 : pairFortyOneUpper ≤ 1 := by norm_num [pairFortyOneUpper]
    have hNu : 0 ≤ pairFortyOneNum pairFortyOneUpper := by
      have hw39 : 0 ≤ pairFortyOneUpper ^ 40 := pow_nonneg hU0 40
      have hlin : 0 ≤ 41 - 40 * pairFortyOneUpper := by nlinarith
      have hprod : 0 ≤ pairFortyOneUpper ^ 40 * (41 - 40 * pairFortyOneUpper) :=
        mul_nonneg hw39 hlin
      have hid : pairFortyOneNum pairFortyOneUpper =
          1 + pairFortyOneUpper ^ 40 * (41 - 40 * pairFortyOneUpper) := by
        unfold pairFortyOneNum
        ring
      linarith
    have hvalue : pairFortyOneU r₀ ≤ pairFortyOneCapU := by
      unfold pairFortyOneU pairFortyOneCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortyOneCap]
    linarith

lemma pairFortyOneU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortyOneU w ≤ pairFortyOneCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortyOne_maximizer_value_bounds
  have h := hmax hw
  change pairFortyOneU w ≤ pairFortyOneU r₀ at h
  dsimp [pairFortyOneCap] at hup
  dsimp [pairFortyOneCapU] at hup ⊢
  linarith

lemma one_le_pairFortyOneCap : (1 : ℝ) ≤ pairFortyOneCap := by
  norm_num [pairFortyOneCap, pairFortyOneCapU, pairFortyOneNum, pairFortyOneDen,
    pairFortyOneLower, pairFortyOneUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortyOne_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortyOneU w) : pairValue 40 w = 2 * pairFortyOneU w - 1 := by
  have hlower := pairU_lower (s := 40) (w := w) (by norm_num) hw hw1
  rw [pairFortyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyOneU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortyOneU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortyOne_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortyOneU w ≤ 1) : pairValue 40 w = 1 := by
  have hlower := pairU_lower (s := 40) (w := w) (by norm_num) hw hw1
  rw [pairFortyOneNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortyOneNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortyOneU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-one two-action scalar value is at most the cap. -/
lemma pairValue_fortyOne_le_pairFortyOneCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 40 w ≤ pairFortyOneCap := by
  have huCap : pairFortyOneU w ≤ pairFortyOneCapU :=
    pairFortyOneU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortyOneU w
  · rw [pairValue_fortyOne_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortyOneCap]
    linarith
  · rw [pairValue_fortyOne_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortyOneCap

lemma one_le_pairFortyOneU_lower : 1 ≤ pairFortyOneU pairFortyOneLower := by
  have hL0 : (0 : ℝ) ≤ pairFortyOneLower := by norm_num [pairFortyOneLower]
  have hLle : pairFortyOneLower ≤ 19 / 20 := by norm_num [pairFortyOneLower]
  have hL41 : pairFortyOneLower ^ 41 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 40 - 41 * pairFortyOneLower - pairFortyOneLower ^ 41 := by
    nlinarith
  have hnon : 0 ≤ pairFortyOneLower ^ 40 *
      (40 - 41 * pairFortyOneLower - pairFortyOneLower ^ 41) :=
    mul_nonneg (pow_nonneg hL0 40) hpos
  have hden : 0 < pairFortyOneDen pairFortyOneLower := pairFortyOneDen_pos hL0
  rw [pairFortyOneU, le_div_iff₀ hden]
  unfold pairFortyOneNum pairFortyOneDen
  have hid : (1 + 41 * pairFortyOneLower ^ 40 - 40 * pairFortyOneLower ^ 41) -
      (1 + pairFortyOneLower ^ 40) * (1 + pairFortyOneLower ^ 41) =
      pairFortyOneLower ^ 40 *
        (40 - 41 * pairFortyOneLower - pairFortyOneLower ^ 41) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortyOne_lower_eq_witness :
    pairValue 40 pairFortyOneLower = pairFortyOneWitnessValue := by
  rw [pairValue_fortyOne_eq_two_mul_sub_one
    (by norm_num [pairFortyOneLower]) (by norm_num [pairFortyOneLower])
    one_le_pairFortyOneU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortyOneWitnessValue_le_sharpMenuConstant :
    pairFortyOneWitnessValue ≤ sharpMenuConstant 2 41 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 41) (w := pairFortyOneLower)
    (by norm_num) (by norm_num [pairFortyOneLower]) (by norm_num [pairFortyOneLower])
  have hsub : (41 : ℝ) - 1 = 40 := by norm_num
  rw [hsub, pairValue_fortyOne_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortyOne_le_pairFortyOneCap :
    sharpMenuConstant 2 41 ≤ pairFortyOneCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 41)]
  apply csSup_le (fixedPairValueSet_nonempty 41)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (41 : ℝ) - 1 = 40 := by norm_num
  rw [hsub]
  exact pairValue_fortyOne_le_pairFortyOneCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-one menus. -/
lemma universalMenuBound_two_fortyOne_pairFortyOneCap :
    UniversalMenuBound 2 41 pairFortyOneCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortyOne_le_pairFortyOneCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyOne_pairFortyOneCap :
    MenuMeanBound (Fin 2) 2 41 pairFortyOneCap :=
  universalMenuBound_two_fortyOne_pairFortyOneCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-one sharp constant. -/
theorem sharpMenuConstant_two_fortyOne_bracket :
    pairFortyOneWitnessValue ≤ sharpMenuConstant 2 41 ∧
      sharpMenuConstant 2 41 ≤ pairFortyOneCap :=
  ⟨pairFortyOneWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortyOne_le_pairFortyOneCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortyOneCompactWitness : ℝ :=
  2999129672233503011270471037233327065397533699 / 2500000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortyOneCompactCap : ℝ :=
  11996518688934012045081884148933308261590134797 / 10000000000000000000000000000000000000000000000

lemma pairFortyOneCompactWitness_le_witness :
    pairFortyOneCompactWitness ≤ pairFortyOneWitnessValue := by
  norm_num [pairFortyOneCompactWitness, pairFortyOneWitnessValue, pairFortyOneU,
    pairFortyOneNum, pairFortyOneDen, pairFortyOneLower]

lemma pairFortyOneCap_le_compactCap :
    pairFortyOneCap ≤ pairFortyOneCompactCap := by
  norm_num [pairFortyOneCompactCap, pairFortyOneCap, pairFortyOneCapU,
    pairFortyOneNum, pairFortyOneDen, pairFortyOneLower, pairFortyOneUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortyOne_compact_bracket :
    pairFortyOneCompactWitness ≤ sharpMenuConstant 2 41 ∧
      sharpMenuConstant 2 41 ≤ pairFortyOneCompactCap := by
  constructor
  · exact pairFortyOneCompactWitness_le_witness.trans
      pairFortyOneWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortyOne_le_pairFortyOneCap.trans
      pairFortyOneCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortyOne_compactCap :
    UniversalMenuBound 2 41 pairFortyOneCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortyOne_le_pairFortyOneCap.trans
      pairFortyOneCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortyOne_compactCap :
    MenuMeanBound (Fin 2) 2 41 pairFortyOneCompactCap :=
  universalMenuBound_two_fortyOne_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁴⁶`. -/
lemma pairFortyOne_compact_bracket_width :
    pairFortyOneCompactCap - pairFortyOneCompactWitness =
      1 / 10000000000000000000000000000000000000000000000 := by
  norm_num [pairFortyOneCompactCap, pairFortyOneCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁴⁵`. -/
lemma pairFortyOne_compact_bracket_width_certificate_1e45 :
    0 < pairFortyOneCompactCap - pairFortyOneCompactWitness ∧
      pairFortyOneCompactCap - pairFortyOneCompactWitness <
        1 / 1000000000000000000000000000000000000000000000 := by
  rw [pairFortyOne_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortyOneM10
