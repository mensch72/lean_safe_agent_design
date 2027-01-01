import Trial.Rules.RoughCapFourFourSixSymmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric four-entry exponent-six maximum

For `(1,r,r,r)` with `r ≥ 3/2`, the absolute coefficient sum is `symValue`.
Its derivative is `-6 * r^4 * critFourFourSix r / (symDen r)^2`.
The shifted critical ratio is strictly increasing, giving a unique global
maximizer on this sign regime. Exact rational endpoint evaluations bracket
both the maximizer and its value; the upper root endpoint also gives an
explicit rational lower bound for `sharpMenuConstant 4 6`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.FourFourSixSymmetric.M10

set_option maxHeartbeats 4000000

/-! ## The critical polynomial and its shifted ratio -/

/-- The derivative polynomial of `symValue`, up to a negative factor. -/
noncomputable def critFourFourSix (r : ℝ) : ℝ :=
  25 * r ^ 12 - 36 * r ^ 11 - 66 * r ^ 6 - 324 * r + 225

/-- After `r = x + 3/2`, division of `critFourFourSix` by `x` gives this
strictly increasing ratio on `x > 0`. -/
noncomputable def critFourFourSixRatio (x : ℝ) : ℝ :=
  25 * x ^ 11 + 414 * x ^ 10 + (6237 / 2) * x ^ 9 +
    (28215 / 2) * x ^ 8 + (681615 / 16) * x ^ 7 +
    (360855 / 4) * x ^ 6 + (2188131 / 16) * x ^ 5 +
    (2372139 / 16) * x ^ 4 + (28659015 / 256) * x ^ 3 +
    (7007715 / 128) * x ^ 2 + (7177005 / 512) * x -
    111213 / 512 - (3616911 / 4096) / x

/-- Reduced value at a critical point. -/
noncomputable def reducedValueFourFourSix (r : ℝ) : ℝ :=
  (11 * r ^ 6 + 198 * r - 165) / (11 * r ^ 6 + 18 * r + 15)

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def fourSixMaximizerLower : ℝ :=
  167984580433900395701 / 100000000000000000000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def fourSixMaximizerUpper : ℝ :=
  83992290216950197851 / 50000000000000000000

/-- Exact symmetric value at `fourSixMaximizerUpper`, and hence a lower bound
for the maximum. -/
noncomputable def fourSixSymWitnessValue : ℝ :=
  321010316810476721814537271102090384041069340140263019964763883172159045489496439535755078675634291613093609831904731827388410025064694639368306690040072287381030880982577481717704769553852511177472200646823751640226539 / 226304499696619322859130776394393552763074053289208953097324329447720805228648113959623491540797024283933655969720591618013410025064694639368306690040072287381030880982577481717704769553852511177472200646823751640226539

/-- Exact reduced value at `fourSixMaximizerLower`, an upper bound for the
maximum. -/
noncomputable def fourSixSymMaxUpperBound : ℝ :=
  414787119345985716037261197206276694500466174796671227976371466396035997561024119982953059407794355658303351203077836966211 / 292414874564965003775461197206276694500466174796671227976371466396035997561024119982953059407794355658303351203077836966211

lemma fourSixMaximizer_interval_width :
    fourSixMaximizerUpper - fourSixMaximizerLower =
      1 / 100000000000000000000 := by
  norm_num [fourSixMaximizerUpper, fourSixMaximizerLower]

lemma fourSixMaximizerLower_gt_three_halves :
    (3 / 2 : ℝ) < fourSixMaximizerLower := by
  norm_num [fourSixMaximizerLower]

lemma fourSixMaximizerUpper_gt_three_halves :
    (3 / 2 : ℝ) < fourSixMaximizerUpper := by
  norm_num [fourSixMaximizerUpper]

lemma hasDerivAt_symValue_fourFourSix {r : ℝ} (hr : 0 < r) :
    HasDerivAt symValue
      (-6 * r ^ 4 * critFourFourSix r / (symDen r) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 11 + 33 * x ^ 6 - 33 * x ^ 5 - 9)
      (11 * r ^ 10 + 198 * r ^ 5 - 165 * r ^ 4) r := by
    convert ((((hasDerivAt_pow 11 r).add ((hasDerivAt_pow 6 r).const_mul 33)).sub
      ((hasDerivAt_pow 5 r).const_mul 33)) |>.sub_const 9) using 1
    norm_num
    ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 6 + 3) * (x ^ 5 + 3))
      (11 * r ^ 10 + 18 * r ^ 5 + 15 * r ^ 4) r := by
    convert ((hasDerivAt_pow 6 r).add_const (3 : ℝ)).mul
      ((hasDerivAt_pow 5 r).add_const (3 : ℝ)) using 1
    ring
  have hDne : (r ^ 6 + 3) * (r ^ 5 + 3) ≠ 0 := by positivity
  unfold symValue symDen critFourFourSix
  convert hN.div hD hDne using 1
  field_simp [hDne]
  ring

lemma strictMonoOn_critFourFourSixRatio :
    StrictMonoOn critFourFourSixRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h9 : a ^ 9 < b ^ 9 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h10 : a ^ 10 < b ^ 10 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h11 : a ^ 11 < b ^ 11 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : (3616911 / 4096) / b < (3616911 / 4096) / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critFourFourSixRatio
  linarith

lemma critFourFourSix_add_three_halves_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critFourFourSix (x + 3 / 2) = x * critFourFourSixRatio x := by
  unfold critFourFourSix critFourFourSixRatio
  field_simp [hx]
  ring

lemma critFourFourSix_ratio_eq_zero_of_root {r : ℝ} (hr : 3 / 2 < r)
    (hroot : critFourFourSix r = 0) : critFourFourSixRatio (r - 3 / 2) = 0 := by
  have hne : r - 3 / 2 ≠ 0 := by linarith
  have hmul : (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) = 0 := by
    calc
      (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) =
          critFourFourSix (r - 3 / 2 + 3 / 2) :=
        (critFourFourSix_add_three_halves_eq_mul hne).symm
      _ = critFourFourSix r := by rw [show r - 3 / 2 + 3 / 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critFourFourSix_neg_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 < r)
    (hr₀ : 3 / 2 < r₀) (h : r < r₀) (hroot : critFourFourSix r₀ = 0) :
    critFourFourSix r < 0 := by
  have hratio := critFourFourSix_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFourFourSixRatio (r - 3 / 2) <
      critFourFourSixRatio (r₀ - 3 / 2) :=
    strictMonoOn_critFourFourSixRatio
      (show r - 3 / 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 3 / 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFourFourSix r =
      (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) := by
    calc
      critFourFourSix r = critFourFourSix (r - 3 / 2 + 3 / 2) := by
        rw [show r - 3 / 2 + 3 / 2 = r by ring]
      _ = (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) :=
        critFourFourSix_add_three_halves_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critFourFourSix_pos_of_root_lt {r r₀ : ℝ} (_hr : 3 / 2 < r)
    (hr₀ : 3 / 2 < r₀) (h : r₀ < r) (hroot : critFourFourSix r₀ = 0) :
    0 < critFourFourSix r := by
  have hratio := critFourFourSix_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFourFourSixRatio (r₀ - 3 / 2) <
      critFourFourSixRatio (r - 3 / 2) :=
    strictMonoOn_critFourFourSixRatio
      (show r₀ - 3 / 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 3 / 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFourFourSix r =
      (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) := by
    calc
      critFourFourSix r = critFourFourSix (r - 3 / 2 + 3 / 2) := by
        rw [show r - 3 / 2 + 3 / 2 = r by ring]
      _ = (r - 3 / 2) * critFourFourSixRatio (r - 3 / 2) :=
        critFourFourSix_add_three_halves_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma three_halves_lt_of_critFourFourSix_eq_zero {r : ℝ} (hr : 3 / 2 ≤ r)
    (hroot : critFourFourSix r = 0) : 3 / 2 < r := by
  by_contra! h
  have heq : r = 3 / 2 := le_antisymm h hr
  subst r
  norm_num [critFourFourSix] at hroot

/-- `critFourFourSix` has at most one root on the closed half-line `r ≥ 3/2`. -/
lemma critFourFourSix_root_unique_on_Ici {r r₀ : ℝ} (hr : 3 / 2 ≤ r)
    (hr₀ : 3 / 2 ≤ r₀) (hroot : critFourFourSix r = 0)
    (hroot₀ : critFourFourSix r₀ = 0) : r = r₀ := by
  have hr2 : 3 / 2 < r := three_halves_lt_of_critFourFourSix_eq_zero hr hroot
  have hr₀2 : 3 / 2 < r₀ := three_halves_lt_of_critFourFourSix_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critFourFourSix_neg_of_lt_root hr2 hr₀2 h hroot₀
    linarith
  · exact h
  · have hpos := critFourFourSix_pos_of_root_lt hr2 hr₀2 h hroot₀
    linarith

lemma critFourFourSix_maximizerLower_neg :
    critFourFourSix fourSixMaximizerLower < 0 := by
  norm_num [critFourFourSix, fourSixMaximizerLower]

lemma critFourFourSix_maximizerUpper_pos :
    0 < critFourFourSix fourSixMaximizerUpper := by
  norm_num [critFourFourSix, fourSixMaximizerUpper]

/-- The critical polynomial has a root in the exact rational interval. -/
lemma exists_critFourFourSix_root :
    ∃ r ∈ Ioo fourSixMaximizerLower fourSixMaximizerUpper,
      critFourFourSix r = 0 := by
  have hcont : ContinuousOn critFourFourSix
      (Icc fourSixMaximizerLower fourSixMaximizerUpper) := by
    unfold critFourFourSix
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFourFourSix fourSixMaximizerLower)
      (critFourFourSix fourSixMaximizerUpper) := by
    exact ⟨critFourFourSix_maximizerLower_neg.le,
      critFourFourSix_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [fourSixMaximizerLower, fourSixMaximizerUpper] :
      fourSixMaximizerLower ≤ fourSixMaximizerUpper) hcont hzero
  have hrlow : r ≠ fourSixMaximizerLower := by
    intro h
    subst r
    exact (ne_of_lt critFourFourSix_maximizerLower_neg) hreq
  have hrhigh : r ≠ fourSixMaximizerUpper := by
    intro h
    subst r
    exact (ne_of_gt critFourFourSix_maximizerUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 3/2`. -/
theorem exists_unique_critFourFourSix_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici (3 / 2) ∧ critFourFourSix r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critFourFourSix_root
  have hr2 : 3 / 2 ≤ r :=
    fourSixMaximizerLower_gt_three_halves.le.trans hr.1.le
  refine ⟨r, ⟨hr2, hroot⟩, ?_⟩
  intro y hy
  exact critFourFourSix_root_unique_on_Ici hy.1 hr2 hy.2 hroot

lemma continuousOn_symValue_fourFourSix_Ici :
    ContinuousOn symValue (Set.Ici (3 / 2)) := by
  intro r hr
  change 3 / 2 ≤ r at hr
  exact (hasDerivAt_symValue_fourFourSix (r := r)
    (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_symValue_fourFourSix_pos_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 < r)
    (hr₀ : 3 / 2 < r₀) (h : r < r₀) (hroot : critFourFourSix r₀ = 0) :
    0 < deriv symValue r := by
  rw [(hasDerivAt_symValue_fourFourSix (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFourFourSix_neg_of_lt_root hr hr₀ h hroot
  have hr4 : 0 < r ^ 4 := pow_pos (by linarith) 4
  have hcoef : -6 * r ^ 4 < 0 := by nlinarith
  have hnum : 0 < -6 * r ^ 4 * critFourFourSix r :=
    mul_pos_of_neg_of_neg hcoef hcrit
  exact div_pos hnum (sq_pos_of_pos (symDen_pos (by linarith)))

lemma deriv_symValue_fourFourSix_neg_of_root_lt {r r₀ : ℝ} (hr : 3 / 2 < r)
    (hr₀ : 3 / 2 < r₀) (h : r₀ < r) (hroot : critFourFourSix r₀ = 0) :
    deriv symValue r < 0 := by
  rw [(hasDerivAt_symValue_fourFourSix (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFourFourSix_pos_of_root_lt hr hr₀ h hroot
  have hr4 : 0 < r ^ 4 := pow_pos (by linarith) 4
  have hcoef : -6 * r ^ 4 < 0 := by nlinarith
  have hnum : -6 * r ^ 4 * critFourFourSix r < 0 :=
    mul_neg_of_neg_of_pos hcoef hcrit
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (symDen_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 3/2`; every other
admissible point has strictly smaller value. -/
theorem exists_symValue_fourFourSix_unique_maximizer :
    ∃ r₀ ∈ Ioo fourSixMaximizerLower fourSixMaximizerUpper,
      critFourFourSix r₀ = 0 ∧
      IsMaxOn symValue (Set.Ici (3 / 2)) r₀ ∧
      ∀ r ∈ Set.Ici (3 / 2), r ≠ r₀ → symValue r < symValue r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFourFourSix_root
  have hr₀2 : 3 / 2 < r₀ := fourSixMaximizerLower_gt_three_halves.trans hr₀.1
  have hleft : StrictMonoOn symValue (Icc (3 / 2) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (3 / 2) r₀)
    · exact continuousOn_symValue_fourFourSix_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_symValue_fourFourSix_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn symValue (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_symValue_fourFourSix_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 3 / 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_symValue_fourFourSix_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (3 / 2) r₀ := ⟨hr₀2.le, le_rfl⟩
  have hroot_right : r₀ ∈ Set.Ici r₀ := Set.mem_Ici.mpr le_rfl
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro r hr
    by_cases h : r ≤ r₀
    · exact hleft.monotoneOn ⟨hr, h⟩ hroot_left h
    · have hle : r₀ ≤ r := (not_le.mp h).le
      exact hright.antitoneOn hroot_right hle hle
  · intro r hr hne
    by_cases h : r < r₀
    · exact hleft ⟨hr, h.le⟩ hroot_left h
    · have hle : r₀ ≤ r := not_lt.mp h
      have hlt : r₀ < r := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right hlt.le hlt

/-- At a critical point, the symmetric value reduces to
`reducedValueFourFourSix`. -/
lemma symValue_eq_reducedValueFourFourSix_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFourFourSix r = 0) :
    symValue r = reducedValueFourFourSix r := by
  have hD : symDen r ≠ 0 := (symDen_pos hr).ne'
  have hE : 11 * r ^ 6 + 18 * r + 15 ≠ 0 := by positivity
  unfold symValue reducedValueFourFourSix
  rw [div_eq_div_iff hD hE]
  unfold symDen
  unfold critFourFourSix at hroot
  linear_combination 6 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 3/2`. -/
lemma strictAntiOn_reducedValueFourFourSix :
    StrictAntiOn reducedValueFourFourSix (Set.Ici (3 / 2)) := by
  intro a ha b hb hab
  change 3 / 2 ≤ a at ha
  change 3 / 2 ≤ b at hb
  have haD : 0 < 11 * a ^ 6 + 18 * a + 15 := by positivity
  have hbD : 0 < 11 * b ^ 6 + 18 * b + 15 := by positivity
  let K : ℝ := a ^ 5 * b - a ^ 5 + a ^ 4 * b ^ 2 - a ^ 4 * b +
    a ^ 3 * b ^ 3 - a ^ 3 * b ^ 2 + a ^ 2 * b ^ 4 - a ^ 2 * b ^ 3 +
    a * b ^ 5 - a * b ^ 4 - b ^ 5 - 3
  have ha' : 0 ≤ a - 3 / 2 := by linarith
  have hb' : 0 ≤ b - 3 / 2 := by linarith
  have hK : 0 < K := by
    have hcert : K =
        (a - 3 / 2) ^ 5 * (b - 3 / 2) + (a - 3 / 2) ^ 5 / 2 +
        (a - 3 / 2) ^ 4 * (b - 3 / 2) ^ 2 +
        (19 / 2) * (a - 3 / 2) ^ 4 * (b - 3 / 2) +
        (9 / 2) * (a - 3 / 2) ^ 4 +
        (a - 3 / 2) ^ 3 * (b - 3 / 2) ^ 3 +
        (19 / 2) * (a - 3 / 2) ^ 3 * (b - 3 / 2) ^ 2 +
        (153 / 4) * (a - 3 / 2) ^ 3 * (b - 3 / 2) +
        (135 / 8) * (a - 3 / 2) ^ 3 +
        (a - 3 / 2) ^ 2 * (b - 3 / 2) ^ 4 +
        (19 / 2) * (a - 3 / 2) ^ 2 * (b - 3 / 2) ^ 3 +
        (153 / 4) * (a - 3 / 2) ^ 2 * (b - 3 / 2) ^ 2 +
        (675 / 8) * (a - 3 / 2) ^ 2 * (b - 3 / 2) +
        (135 / 4) * (a - 3 / 2) ^ 2 +
        (a - 3 / 2) * (b - 3 / 2) ^ 5 +
        (19 / 2) * (a - 3 / 2) * (b - 3 / 2) ^ 4 +
        (153 / 4) * (a - 3 / 2) * (b - 3 / 2) ^ 3 +
        (675 / 8) * (a - 3 / 2) * (b - 3 / 2) ^ 2 +
        (1755 / 16) * (a - 3 / 2) * (b - 3 / 2) +
        (1215 / 32) * (a - 3 / 2) + (b - 3 / 2) ^ 5 / 2 +
        (9 / 2) * (b - 3 / 2) ^ 4 + (135 / 8) * (b - 3 / 2) ^ 3 +
        (135 / 4) * (b - 3 / 2) ^ 2 + (1215 / 32) * (b - 3 / 2) +
        537 / 64 := by
      dsimp [K]
      ring
    rw [hcert]
    positivity
  have hfactor : 0 < (b - a) * K := mul_pos (sub_pos.mpr hab) hK
  have hcert : (11 * a ^ 6 + 198 * a - 165) * (11 * b ^ 6 + 18 * b + 15) -
      (11 * b ^ 6 + 198 * b - 165) * (11 * a ^ 6 + 18 * a + 15) =
      1980 * ((b - a) * K) := by
    dsimp [K]
    ring
  unfold reducedValueFourFourSix
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith

lemma symValue_fourSixMaximizerUpper :
    symValue fourSixMaximizerUpper = fourSixSymWitnessValue := by
  norm_num [symValue, symDen, fourSixMaximizerUpper, fourSixSymWitnessValue]

lemma reducedValueFourFourSix_maximizerLower :
    reducedValueFourFourSix fourSixMaximizerLower = fourSixSymMaxUpperBound := by
  norm_num [reducedValueFourFourSix, fourSixMaximizerLower,
    fourSixSymMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_symValue_fourFourSix_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo fourSixMaximizerLower fourSixMaximizerUpper,
      critFourFourSix r₀ = 0 ∧
      IsMaxOn symValue (Set.Ici (3 / 2)) r₀ ∧
      fourSixSymWitnessValue < symValue r₀ ∧
      symValue r₀ < fourSixSymMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_symValue_fourFourSix_unique_maximizer
  have hr₀2 : 3 / 2 < r₀ := fourSixMaximizerLower_gt_three_halves.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have hU : (3 / 2 : ℝ) ≤ fourSixMaximizerUpper :=
      fourSixMaximizerUpper_gt_three_halves.le
    have h := hunique fourSixMaximizerUpper hU (ne_of_gt hr₀.2)
    rwa [symValue_fourSixMaximizerUpper] at h
  · calc
      symValue r₀ = reducedValueFourFourSix r₀ :=
        symValue_eq_reducedValueFourFourSix_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueFourFourSix fourSixMaximizerLower :=
        strictAntiOn_reducedValueFourFourSix
          (Set.mem_Ici.mpr fourSixMaximizerLower_gt_three_halves.le)
          (Set.mem_Ici.mpr hr₀2.le) hr₀.1
      _ = fourSixSymMaxUpperBound := reducedValueFourFourSix_maximizerLower

/-- The symmetric maximum bracket has width below `10⁻²⁰`. -/
lemma fourSixSymMax_bracket_width_lt_1e_20 :
    0 < fourSixSymMaxUpperBound - fourSixSymWitnessValue ∧
      fourSixSymMaxUpperBound - fourSixSymWitnessValue <
        1 / 100000000000000000000 := by
  constructor <;> norm_num [fourSixSymWitnessValue, fourSixSymMaxUpperBound]

/-- Exact rational absolute-coefficient-sum certificate at the upper root
endpoint. -/
lemma coeffSum_symQ_fourSixMaximizerUpper :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 6
      (symQ fourSixMaximizerUpper) a|) = fourSixSymWitnessValue := by
  rw [coeffSum_symQ_of_three_halves_le
    (by norm_num [fourSixMaximizerUpper] : (3 / 2 : ℝ) ≤ fourSixMaximizerUpper),
    symValue_fourSixMaximizerUpper]

/-- The high-precision exact value lower-bounds every sharp constant with
budget at least four. -/
theorem fourSixSymWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    fourSixSymWitnessValue ≤ sharpMenuConstant K 6 := by
  have h := symQ_le_sharpMenuConstant hK (r := fourSixMaximizerUpper)
    (by norm_num [fourSixMaximizerUpper] : (3 / 2 : ℝ) ≤ fourSixMaximizerUpper)
  rwa [symValue_fourSixMaximizerUpper] at h

/-- The new witness strictly improves the earlier rational witness. -/
lemma fourSixSymWitness_improves_old :
    witnessValue < fourSixSymWitnessValue := by
  norm_num [witnessValue, fourSixSymWitnessValue]

/-- The improved lower endpoint and the existing universal cap give a sharp
constant bracket. -/
theorem sharpMenuConstant_four_six_bracket_symmetricMax :
    fourSixSymWitnessValue ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤ (77 / 50 : ℝ) :=
  ⟨fourSixSymWitnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.FourFourSixCap.M7.sharpMenuConstant_four_six_le_77_50⟩

/-- The new sharp-constant bracket is strictly narrower than the old one. -/
lemma sharpMenuConstant_four_six_bracket_improves_old :
    (77 / 50 : ℝ) - fourSixSymWitnessValue < 77 / 50 - witnessValue := by
  have h := fourSixSymWitness_improves_old
  linarith

/-- The sharp-constant bracket remains below the previous explicit width
bound `0.1215116`. -/
lemma sharpMenuConstant_four_six_bracket_width_lt :
    0 < (77 / 50 : ℝ) - fourSixSymWitnessValue ∧
      (77 / 50 : ℝ) - fourSixSymWitnessValue < 1215116 / 10000000 := by
  constructor <;> norm_num [fourSixSymWitnessValue]

end SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7
