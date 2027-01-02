import Trial.Rules.RoughCapFourTwoActionFortyM9
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 5000
set_option maxHeartbeats 0

/-!
# A tight fixed-exponent two-action exponent-forty-seven bracket

At exponent forty-seven the fixed-pair scalar value is `pairValue 46 w`. On
`0 < w ≤ 1` its first component is the rational function
`u w = (1 + 47*w^46 - 46*w^47) / ((1 + w^46) * (1 + w^47))`.
The derivative numerator is `w^45 * Q w`, where
`Q w = 2116*w^94 - 2209*w^93 - 186*w^47 - 2209*w + 2116`.
With `y = w + 1/w - 2`, the identity `Q w = w^47 * pairFortySevenShift y`
reduces the sign classification to a strictly increasing degree-forty-seven polynomial and a strictly decreasing change of variables.
The compact exact rational bracket has width `10^-54`.
-/

namespace SafeAgents.Rough.Cap4.TwoActionFortySevenM6

open scoped Real Topology
open Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentLimitM10
open SafeAgents.Rough.Cap4.TwoActionFixedM9

/-- Numerator of the fixed exponent-forty-seven two-action first coefficient. -/
noncomputable def pairFortySevenNum (w : ℝ) : ℝ := 1 + 47 * w ^ 46 - 46 * w ^ 47

/-- Denominator of the fixed exponent-forty-seven two-action first coefficient. -/
noncomputable def pairFortySevenDen (w : ℝ) : ℝ := (1 + w ^ 46) * (1 + w ^ 47)

/-- The first coefficient at `pairU 46 w`, as a rational function. -/
noncomputable def pairFortySevenU (w : ℝ) : ℝ := pairFortySevenNum w / pairFortySevenDen w

/-- The palindromic polynomial controlling the derivative sign. -/
noncomputable def pairFortySevenCritical (w : ℝ) : ℝ :=
  2116 * w ^ 94 - 2209 * w ^ 93 - 186 * w ^ 47 - 2209 * w + 2116

/-- The nonnegative change of variables `y = w + 1/w - 2`. -/
noncomputable def pairFortySevenY (w : ℝ) : ℝ := w + 1 / w - 2

/-- The shifted degree-forty-seven polynomial after using the palindromic critical
polynomial. Its coefficient of `y` is zero and its constant coefficient is `-372`. -/
noncomputable def pairFortySevenShift (y : ℝ) : ℝ :=
    2116 * y ^47 +
    196695 * y ^46 +
    8846904 * y ^45 +
    256493194 * y ^44 +
    5387764536 * y ^43 +
    87379161747 * y ^42 +
    1138599225680 * y ^41 +
    12248358231798 * y ^40 +
    110918767456584 * y ^39 +
    857998828381266 * y ^38 +
    5733030269743920 * y ^37 +
    33380883009992700 * y ^36 +
    170542754679624080 * y ^35 +
    768744617318588295 * y ^34 +
    3070765939177807680 * y ^33 +
    10907616513121171030 * y ^32 +
    34546116815750336400 * y ^31 +
    97754102170223565420 * y ^30 +
    247493910781930007776 * y ^29 +
    561161386512310413384 * y ^28 +
    1139974729373562098016 * y ^27 +
    2074816643434024422900 * y ^26 +
    3381765165718022700864 * y ^25 +
    4931740866672116438760 * y ^24 +
    6426490303892839820640 * y ^23 +
    7469506243588816764792 * y ^22 +
    7726371337198644863040 * y ^21 +
    7092912946421584248848 * y ^20 +
    5759658633184444352448 * y ^19 +
    4120790249352687647037 * y ^18 +
    2585593881946784405984 * y ^17 +
    1415047640256385976610 * y ^16 +
    671181066525979796556 * y ^15 +
    273847686234084830413 * y ^14 +
    95265979351009187112 * y ^13 +
    27961894596047442030 * y ^12 +
    6838102878352909800 * y ^11 +
    1372240915453252845 * y ^10 +
    221776309568202480 * y ^9 +
    28195919699376170 * y ^8 +
    2735992208025720 * y ^7 +
    194633592034350 * y ^6 +
    9595381568080 * y ^5 +
    301250351556 * y ^4 +
    5216456304 * y ^3 +
    36225391 * y ^2 +
    (-372)

/-- Lower rational endpoint for the unique critical point. -/
noncomputable def pairFortySevenLower : ℝ :=
  94970765809522195202434393830553811561646219870163615385 / 100000000000000000000000000000000000000000000000000000000

/-- Upper rational endpoint for the unique critical point. -/
noncomputable def pairFortySevenUpper : ℝ :=
  94970765809522195202434393830553811561646219870163615386 / 100000000000000000000000000000000000000000000000000000000

lemma pairFortySevenDen_pos {w : ℝ} (hw : 0 ≤ w) : 0 < pairFortySevenDen w := by
  unfold pairFortySevenDen
  positivity

lemma pairFortySevenNum_eq_pairU {w : ℝ} (hw : 0 < w) :
    pairU 46 w = pairFortySevenU w := by
  unfold pairU pairFortySevenU pairFortySevenNum pairFortySevenDen
  norm_num [Real.rpow_natCast]
  have h46' : (1 + w ^ 46 : ℝ) ≠ 0 := by positivity
  have h47 : (1 + w ^ 47 : ℝ) ≠ 0 := by positivity
  field_simp [h46', h47]
  ring

lemma hasDerivAt_pairFortySevenNum (w : ℝ) :
    HasDerivAt pairFortySevenNum (2162 * w ^ 45 - 2162 * w ^ 46) w := by
  unfold pairFortySevenNum
  convert (((hasDerivAt_pow 46 w).const_mul 47).sub
    ((hasDerivAt_pow 47 w).const_mul 46) |>.const_add 1) using 1
  · ext x
    simp only [Pi.sub_apply]
    ring
  · ring

lemma hasDerivAt_pairFortySevenDen (w : ℝ) :
    HasDerivAt pairFortySevenDen (w ^ 45 * (46 + 47 * w + 93 * w ^ 47)) w := by
  unfold pairFortySevenDen
  convert ((hasDerivAt_pow 46 w).add_const 1).mul
    ((hasDerivAt_pow 47 w).add_const 1) using 1
  · ext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- Exact derivative of the rational first coefficient. -/
lemma hasDerivAt_pairFortySevenU {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt pairFortySevenU
      (w ^ 45 * pairFortySevenCritical w / (pairFortySevenDen w) ^ 2) w := by
  have hD := (pairFortySevenDen_pos hw).ne'
  unfold pairFortySevenU
  convert (hasDerivAt_pairFortySevenNum w).div (hasDerivAt_pairFortySevenDen w) hD using 1
  unfold pairFortySevenCritical pairFortySevenNum pairFortySevenDen
  field_simp [hD]
  ring

lemma continuousOn_pairFortySevenU : ContinuousOn pairFortySevenU (Icc 0 1) := by
  intro w hw
  exact (hasDerivAt_pairFortySevenU hw.1).continuousAt.continuousWithinAt

lemma pairFortySevenCritical_eq_mul_shift {w : ℝ} (hw : w ≠ 0) :
    pairFortySevenCritical w = w ^ 47 * pairFortySevenShift (pairFortySevenY w) := by
  unfold pairFortySevenCritical pairFortySevenShift pairFortySevenY
  field_simp [hw]
  ring

lemma pairFortySevenY_eq_sq_div {w : ℝ} (hw : w ≠ 0) :
    pairFortySevenY w = (1 - w) ^ 2 / w := by
  unfold pairFortySevenY
  field_simp [hw]
  ring

lemma pairFortySevenY_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pairFortySevenY w := by
  rw [pairFortySevenY_eq_sq_div hw.ne']
  positivity

/-- The shifted critical polynomial is strictly increasing on `y ≥ 0`. -/
lemma strictMonoOn_pairFortySevenShift : StrictMonoOn pairFortySevenShift (Ici 0) := by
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
  unfold pairFortySevenShift
  linarith [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47]

lemma strictAntiOn_pairFortySevenY : StrictAntiOn pairFortySevenY (Ioc 0 1) := by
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
  have hdiff : 0 < pairFortySevenY a - pairFortySevenY b := by
    rw [show pairFortySevenY a - pairFortySevenY b =
      (b - a) * (1 / (a * b) - 1) by
        unfold pairFortySevenY
        field_simp [ha0.ne', hb0.ne']
        ring]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hinv)
  linarith

lemma pairFortySevenShift_eq_zero_of_root {r : ℝ} (hr : 0 < r)
    (hroot : pairFortySevenCritical r = 0) : pairFortySevenShift (pairFortySevenY r) = 0 := by
  have hmul : r ^ 47 * pairFortySevenShift (pairFortySevenY r) = 0 := by
    rw [← pairFortySevenCritical_eq_mul_shift hr.ne', hroot]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 47 hr.ne')

lemma pairFortySevenCritical_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortySevenCritical r₀ = 0) : 0 < pairFortySevenCritical w := by
  have hy : pairFortySevenY r₀ < pairFortySevenY w :=
    strictAntiOn_pairFortySevenY hw hr₀ h
  have hs : pairFortySevenShift (pairFortySevenY r₀) <
      pairFortySevenShift (pairFortySevenY w) :=
    strictMonoOn_pairFortySevenShift (pairFortySevenY_nonneg hr₀.1)
      (pairFortySevenY_nonneg hw.1) hy
  rw [pairFortySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_pos (pow_pos hw.1 47) hs

lemma pairFortySevenCritical_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortySevenCritical r₀ = 0) : pairFortySevenCritical w < 0 := by
  have hy : pairFortySevenY w < pairFortySevenY r₀ :=
    strictAntiOn_pairFortySevenY hr₀ hw h
  have hs : pairFortySevenShift (pairFortySevenY w) <
      pairFortySevenShift (pairFortySevenY r₀) :=
    strictMonoOn_pairFortySevenShift (pairFortySevenY_nonneg hw.1)
      (pairFortySevenY_nonneg hr₀.1) hy
  rw [pairFortySevenShift_eq_zero_of_root hr₀.1 hroot] at hs
  rw [pairFortySevenCritical_eq_mul_shift hw.1.ne']
  exact mul_neg_of_pos_of_neg (pow_pos hw.1 47) hs

lemma deriv_pairFortySevenU_pos_of_lt_root {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : w < r₀)
    (hroot : pairFortySevenCritical r₀ = 0) : 0 < deriv pairFortySevenU w := by
  rw [(hasDerivAt_pairFortySevenU hw.1.le).deriv]
  exact div_pos (mul_pos (pow_pos hw.1 45)
      (pairFortySevenCritical_pos_of_lt_root hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortySevenDen_pos hw.1.le))

lemma deriv_pairFortySevenU_neg_of_root_lt {w r₀ : ℝ}
    (hw : w ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (h : r₀ < w)
    (hroot : pairFortySevenCritical r₀ = 0) : deriv pairFortySevenU w < 0 := by
  rw [(hasDerivAt_pairFortySevenU hw.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos hw.1 45)
      (pairFortySevenCritical_neg_of_root_lt hw hr₀ h hroot))
    (sq_pos_of_pos (pairFortySevenDen_pos hw.1.le))

/-- The unique critical point lies between the two exact rational endpoints. -/
lemma exists_pairFortySevenCritical_root :
    ∃ r ∈ Ioo pairFortySevenLower pairFortySevenUpper, pairFortySevenCritical r = 0 := by
  have hcont : ContinuousOn pairFortySevenCritical (Icc pairFortySevenLower pairFortySevenUpper) := by
    unfold pairFortySevenCritical
    fun_prop
  have hlowpos : (0 : ℝ) < pairFortySevenCritical pairFortySevenLower := by
    norm_num [pairFortySevenCritical, pairFortySevenLower]
  have hupneg : pairFortySevenCritical pairFortySevenUpper < 0 := by
    norm_num [pairFortySevenCritical, pairFortySevenUpper]
  have hzero : (0 : ℝ) ∈ Icc (-pairFortySevenCritical pairFortySevenLower)
      (-pairFortySevenCritical pairFortySevenUpper) := by
    constructor <;> linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [pairFortySevenLower, pairFortySevenUpper] : pairFortySevenLower ≤ pairFortySevenUpper)
    hcont.neg hzero
  have hroot : pairFortySevenCritical r = 0 := by
    dsimp at hreq
    linarith
  have hrlow : r ≠ pairFortySevenLower := by
    intro h
    subst r
    linarith
  have hrhigh : r ≠ pairFortySevenUpper := by
    intro h
    subst r
    linarith
  refine ⟨r, ⟨?_, ?_⟩, hroot⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- The rational first coefficient has a unique global maximizer on `[0,1]`,
localized to the exact rational interval. -/
theorem exists_pairFortySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo pairFortySevenLower pairFortySevenUpper,
      pairFortySevenCritical r₀ = 0 ∧
      IsMaxOn pairFortySevenU (Icc 0 1) r₀ ∧
      ∀ w ∈ Icc (0 : ℝ) 1, w ≠ r₀ → pairFortySevenU w < pairFortySevenU r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_pairFortySevenCritical_root
  have hr₀0 : (0 : ℝ) < r₀ :=
    (by norm_num [pairFortySevenLower] : (0 : ℝ) < pairFortySevenLower).trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans (by norm_num [pairFortySevenUpper])
  have hr₀mem : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨hr₀0, hr₀1.le⟩
  have hleft : StrictMonoOn pairFortySevenU (Icc 0 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
    · exact continuousOn_pairFortySevenU.mono (fun _ hw => ⟨hw.1, hw.2.trans hr₀1.le⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortySevenU_pos_of_lt_root
        ⟨hw.1, hw.2.le.trans hr₀1.le⟩ hr₀mem hw.2 hroot
  have hright : StrictAntiOn pairFortySevenU (Icc r₀ 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
    · exact continuousOn_pairFortySevenU.mono (fun _ hw => ⟨hr₀0.le.trans hw.1, hw.2⟩)
    · intro w hw
      rw [interior_Icc] at hw
      exact deriv_pairFortySevenU_neg_of_root_lt ⟨by linarith [hw.1], hw.2.le⟩ hr₀mem hw.1 hroot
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
noncomputable def pairFortySevenCapU : ℝ :=
  pairFortySevenNum pairFortySevenUpper / pairFortySevenDen pairFortySevenLower

/-- Exact rational lower witness for the absolute coefficient sum. -/
noncomputable def pairFortySevenWitnessValue : ℝ :=
  2 * pairFortySevenU pairFortySevenLower - 1

/-- Exact rational upper cap for the absolute coefficient sum. -/
noncomputable def pairFortySevenCap : ℝ := 2 * pairFortySevenCapU - 1

lemma monotoneOn_pairFortySevenNum : MonotoneOn pairFortySevenNum (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro w hw
    exact (hasDerivAt_pairFortySevenNum w).continuousAt.continuousWithinAt
  · intro w hw
    exact (hasDerivAt_pairFortySevenNum w).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_pairFortySevenNum w).deriv]
    have hw45 : w ^ 46 = w ^ 45 * w := by rw [pow_succ]
    rw [hw45]
    have h := mul_nonneg (pow_nonneg hw.1.le 45) (sub_nonneg.mpr hw.2.le)
    nlinarith [h]

lemma pairFortySevenDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pairFortySevenDen a ≤ pairFortySevenDen b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold pairFortySevenDen
  gcongr

/-- Exact value bounds at the unique maximizer, using only monotonicity of
the numerator and denominator on the tiny root interval. -/
theorem exists_pairFortySeven_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo pairFortySevenLower pairFortySevenUpper,
      pairFortySevenCritical r₀ = 0 ∧
      IsMaxOn pairFortySevenU (Icc 0 1) r₀ ∧
      pairFortySevenWitnessValue < 2 * pairFortySevenU r₀ - 1 ∧
      2 * pairFortySevenU r₀ - 1 ≤ pairFortySevenCap := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_pairFortySeven_unique_maximizer
  have hr₀0 : (0 : ℝ) ≤ r₀ :=
    (by norm_num [pairFortySevenLower] : (0 : ℝ) ≤ pairFortySevenLower).trans hr₀.1.le
  have hr₀1 : r₀ ≤ 1 :=
    hr₀.2.le.trans (by norm_num [pairFortySevenUpper] : pairFortySevenUpper ≤ 1)
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique pairFortySevenLower
      (by constructor <;> norm_num [pairFortySevenLower]) (ne_of_lt hr₀.1)
    dsimp [pairFortySevenWitnessValue]
    linarith
  · have hN : pairFortySevenNum r₀ ≤ pairFortySevenNum pairFortySevenUpper :=
      monotoneOn_pairFortySevenNum ⟨hr₀0, hr₀1⟩
        (by constructor <;> norm_num [pairFortySevenUpper]) hr₀.2.le
    have hD : pairFortySevenDen pairFortySevenLower ≤ pairFortySevenDen r₀ :=
      pairFortySevenDen_mono (by norm_num [pairFortySevenLower]) hr₀.1.le
    have hDr : 0 < pairFortySevenDen r₀ := pairFortySevenDen_pos hr₀0
    have hDl : 0 < pairFortySevenDen pairFortySevenLower :=
      pairFortySevenDen_pos (by norm_num [pairFortySevenLower])
    have hU0 : (0 : ℝ) ≤ pairFortySevenUpper := by norm_num [pairFortySevenUpper]
    have hU1 : pairFortySevenUpper ≤ 1 := by norm_num [pairFortySevenUpper]
    have hNu : 0 ≤ pairFortySevenNum pairFortySevenUpper := by
      have hw46 : 0 ≤ pairFortySevenUpper ^ 46 := pow_nonneg hU0 46
      have hlin : 0 ≤ 47 - 46 * pairFortySevenUpper := by nlinarith
      have hprod : 0 ≤ pairFortySevenUpper ^ 46 * (47 - 46 * pairFortySevenUpper) :=
        mul_nonneg hw46 hlin
      have hid : pairFortySevenNum pairFortySevenUpper =
          1 + pairFortySevenUpper ^ 46 * (47 - 46 * pairFortySevenUpper) := by
        unfold pairFortySevenNum
        ring
      linarith

    have hvalue : pairFortySevenU r₀ ≤ pairFortySevenCapU := by
      unfold pairFortySevenU pairFortySevenCapU
      apply (div_le_div_iff₀ hDr hDl).2
      exact mul_le_mul hN hD hDl.le hNu
    dsimp [pairFortySevenCap]
    linarith

lemma pairFortySevenU_le_capU {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    pairFortySevenU w ≤ pairFortySevenCapU := by
  obtain ⟨r₀, _hr₀, _hroot, hmax, _hwit, hup⟩ :=
    exists_pairFortySeven_maximizer_value_bounds
  have h := hmax hw
  change pairFortySevenU w ≤ pairFortySevenU r₀ at h
  dsimp [pairFortySevenCap] at hup
  dsimp [pairFortySevenCapU] at hup ⊢
  linarith

lemma one_le_pairFortySevenCap : (1 : ℝ) ≤ pairFortySevenCap := by
  norm_num [pairFortySevenCap, pairFortySevenCapU, pairFortySevenNum, pairFortySevenDen,
    pairFortySevenLower, pairFortySevenUpper]

/-- In the regime where the first coefficient exceeds one, the absolute
coefficient sum is `2u-1`. -/
lemma pairValue_fortySeven_eq_two_mul_sub_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : 1 ≤ pairFortySevenU w) : pairValue 46 w = 2 * pairFortySevenU w - 1 := by
  have hlower := pairU_lower (s := 46) (w := w) (by norm_num) hw hw1
  rw [pairFortySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortySevenU w)]
  rw [abs_of_nonpos (by linarith : 1 - pairFortySevenU w ≤ 0)]
  ring

/-- In the complementary regime the absolute coefficient sum is one. -/
lemma pairValue_fortySeven_eq_one_of_le_one {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hu : pairFortySevenU w ≤ 1) : pairValue 46 w = 1 := by
  have hlower := pairU_lower (s := 46) (w := w) (by norm_num) hw hw1
  rw [pairFortySevenNum_eq_pairU hw] at hlower
  unfold pairValue
  rw [pairFortySevenNum_eq_pairU hw]
  rw [abs_of_nonneg (by linarith : 0 ≤ pairFortySevenU w)]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

/-- Every fixed exponent-forty-seven two-action scalar value is at most the cap. -/
lemma pairValue_fortySeven_le_pairFortySevenCap {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue 46 w ≤ pairFortySevenCap := by
  have huCap : pairFortySevenU w ≤ pairFortySevenCapU :=
    pairFortySevenU_le_capU ⟨hw.le, hw1⟩
  by_cases hu : 1 ≤ pairFortySevenU w
  · rw [pairValue_fortySeven_eq_two_mul_sub_one hw hw1 hu]
    dsimp [pairFortySevenCap]
    linarith
  · rw [pairValue_fortySeven_eq_one_of_le_one hw hw1 (le_of_not_ge hu)]
    exact one_le_pairFortySevenCap

lemma one_le_pairFortySevenU_lower : 1 ≤ pairFortySevenU pairFortySevenLower := by
  have hL0 : (0 : ℝ) ≤ pairFortySevenLower := by norm_num [pairFortySevenLower]
  have hLle : pairFortySevenLower ≤ 19 / 20 := by norm_num [pairFortySevenLower]
  have hL47 : pairFortySevenLower ^ 47 ≤ 1 := pow_le_one₀ hL0 (by linarith)
  have hpos : 0 ≤ 46 - 47 * pairFortySevenLower - pairFortySevenLower ^ 47 := by
    nlinarith
  have hnon : 0 ≤ pairFortySevenLower ^ 46 *
      (46 - 47 * pairFortySevenLower - pairFortySevenLower ^ 47) :=
    mul_nonneg (pow_nonneg hL0 46) hpos
  have hden : 0 < pairFortySevenDen pairFortySevenLower := pairFortySevenDen_pos hL0
  rw [pairFortySevenU, le_div_iff₀ hden]
  unfold pairFortySevenNum pairFortySevenDen
  have hid : (1 + 47 * pairFortySevenLower ^ 46 - 46 * pairFortySevenLower ^ 47) -
      (1 + pairFortySevenLower ^ 46) * (1 + pairFortySevenLower ^ 47) =
      pairFortySevenLower ^ 46 *
        (46 - 47 * pairFortySevenLower - pairFortySevenLower ^ 47) := by ring
  nlinarith

/-- Exact evaluation of the rational witness. -/
lemma pairValue_fortySeven_lower_eq_witness :
    pairValue 46 pairFortySevenLower = pairFortySevenWitnessValue := by
  rw [pairValue_fortySeven_eq_two_mul_sub_one
    (by norm_num [pairFortySevenLower]) (by norm_num [pairFortySevenLower])
    one_le_pairFortySevenU_lower]
  rfl

/-- The explicit rational witness lower-bounds the sharp constant. -/
theorem pairFortySevenWitnessValue_le_sharpMenuConstant :
    pairFortySevenWitnessValue ≤ sharpMenuConstant 2 47 := by
  have h := pairValue_le_sharpMenuConstant_two (s := 47) (w := pairFortySevenLower)
    (by norm_num) (by norm_num [pairFortySevenLower]) (by norm_num [pairFortySevenLower])
  have hsub : (47 : ℝ) - 1 = 46 := by norm_num
  rw [hsub, pairValue_fortySeven_lower_eq_witness] at h
  exact h

/-- The fixed-pair supremum, hence the sharp constant, is at most the cap. -/
theorem sharpMenuConstant_two_fortySeven_le_pairFortySevenCap :
    sharpMenuConstant 2 47 ≤ pairFortySevenCap := by
  rw [sharpMenuConstant_two_eq_sSup_fixedPairValueSet (by norm_num : (1 : ℝ) < 47)]
  apply csSup_le (fixedPairValueSet_nonempty 47)
  rintro v ⟨w, hw, hw1, rfl⟩
  have hsub : (47 : ℝ) - 1 = 46 := by norm_num
  rw [hsub]
  exact pairValue_fortySeven_le_pairFortySevenCap hw hw1

/-- The cap is universally admissible for two-action exponent-forty-seven menus. -/
lemma universalMenuBound_two_fortySeven_pairFortySevenCap :
    UniversalMenuBound 2 47 pairFortySevenCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    sharpMenuConstant_two_fortySeven_le_pairFortySevenCap

/-- The cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortySeven_pairFortySevenCap :
    MenuMeanBound (Fin 2) 2 47 pairFortySevenCap :=
  universalMenuBound_two_fortySeven_pairFortySevenCap (Fin 2)

/-- Tight exact rational bracket for the two-action exponent-forty-seven sharp constant. -/
theorem sharpMenuConstant_two_fortySeven_bracket :
    pairFortySevenWitnessValue ≤ sharpMenuConstant 2 47 ∧
      sharpMenuConstant 2 47 ≤ pairFortySevenCap :=
  ⟨pairFortySevenWitnessValue_le_sharpMenuConstant,
    sharpMenuConstant_two_fortySeven_le_pairFortySevenCap⟩

/-- A compact exact rational lower endpoint for the sharp constant. -/
noncomputable def pairFortySevenCompactWitness : ℝ :=
  1199658331975460472994774150900820147593770273115205196 / 1000000000000000000000000000000000000000000000000000000

/-- A compact exact rational upper cap for the sharp constant. -/
noncomputable def pairFortySevenCompactCap : ℝ :=
  1199658331975460472994774150900820147593770273115205197 / 1000000000000000000000000000000000000000000000000000000

lemma pairFortySevenCompactWitness_le_witness :
    pairFortySevenCompactWitness ≤ pairFortySevenWitnessValue := by
  norm_num [pairFortySevenCompactWitness, pairFortySevenWitnessValue, pairFortySevenU,
    pairFortySevenNum, pairFortySevenDen, pairFortySevenLower]

lemma pairFortySevenCap_le_compactCap :
    pairFortySevenCap ≤ pairFortySevenCompactCap := by
  norm_num [pairFortySevenCompactCap, pairFortySevenCap, pairFortySevenCapU,
    pairFortySevenNum, pairFortySevenDen, pairFortySevenLower, pairFortySevenUpper]

/-- The sharp constant bracketed by compact exact rational endpoints. -/
theorem sharpMenuConstant_two_fortySeven_compact_bracket :
    pairFortySevenCompactWitness ≤ sharpMenuConstant 2 47 ∧
      sharpMenuConstant 2 47 ≤ pairFortySevenCompactCap := by
  constructor
  · exact pairFortySevenCompactWitness_le_witness.trans
      pairFortySevenWitnessValue_le_sharpMenuConstant
  · exact sharpMenuConstant_two_fortySeven_le_pairFortySevenCap.trans
      pairFortySevenCap_le_compactCap

/-- The compact rational cap is universally admissible. -/
lemma universalMenuBound_two_fortySeven_compactCap :
    UniversalMenuBound 2 47 pairFortySevenCompactCap :=
  (universalMenuBound_iff_sharpMenuConstant_le (by norm_num) (by norm_num)).2
    (sharpMenuConstant_two_fortySeven_le_pairFortySevenCap.trans
      pairFortySevenCap_le_compactCap)

/-- The compact rational cap packaged as the canonical finite menu bound. -/
lemma menuMeanBound_fin_two_fortySeven_compactCap :
    MenuMeanBound (Fin 2) 2 47 pairFortySevenCompactCap :=
  universalMenuBound_two_fortySeven_compactCap (Fin 2)

/-- The compact exact rational bracket has width exactly `10⁻⁵⁴`. -/
lemma pairFortySeven_compact_bracket_width :
    pairFortySevenCompactCap - pairFortySevenCompactWitness =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [pairFortySevenCompactCap, pairFortySevenCompactWitness]

/-- The compact exact rational bracket has positive width below `10⁻⁵³`. -/
lemma pairFortySeven_compact_bracket_width_certificate_1e53 :
    0 < pairFortySevenCompactCap - pairFortySevenCompactWitness ∧
      pairFortySevenCompactCap - pairFortySevenCompactWitness <
        1 / 100000000000000000000000000000000000000000000000000000 := by
  rw [pairFortySeven_compact_bracket_width]
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.TwoActionFortySevenM6
