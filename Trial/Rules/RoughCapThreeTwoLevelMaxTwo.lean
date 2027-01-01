import Trial.Rules.RoughCapThreeTwoLevelDerivatives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the exponent-two two-level coefficient sum

On the proved sign regime `r ≥ 3`, the absolute coefficient sum on `(1, r, r)`
is `fTwo`.  After the shift `r = x + 3`, division of its critical polynomial
by `x` gives a strictly increasing function.  This yields a unique critical
point, strict increase before it and strict decrease after it.  The critical
value identity `fTwo = gTwo` supplies tight rational bounds for the maximum.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelMaxTwoM8

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.TwoLevelClass

/-- The shifted and divided exponent-two critical polynomial. -/
noncomputable def critTwoRatio (x : ℝ) : ℝ :=
  x ^ 3 + 8 * x ^ 2 + 6 * x - 88 - 179 / x

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def twoMaximizerLower : ℝ := 62943006999 / 10000000000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def twoMaximizerUpper : ℝ := 62943007 / 10000000

/-- The exact value at `twoMaximizerUpper`, strictly below the maximum. -/
noncomputable def twoLevelTwoWitnessValue : ℝ :=
  148437507228728473873781 / 115064680692701153873781

/-- A rigorous rational upper bound for the true two-level maximum. -/
noncomputable def twoLevelTwoMaxUpperBound : ℝ :=
  18838627230108488958003 / 14603186670188488958003

/-- The root-localization interval has width `10⁻¹⁰`. -/
lemma twoMaximizer_interval_width :
    twoMaximizerUpper - twoMaximizerLower = 1 / 10000000000 := by
  norm_num [twoMaximizerUpper, twoMaximizerLower]

/-- The shifted and divided critical polynomial is strictly increasing. -/
lemma strictMonoOn_critTwoRatio : StrictMonoOn critTwoRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 179 / b < 179 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critTwoRatio
  linarith

lemma critTwo_add_three_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critTwo (x + 3) = x * critTwoRatio x := by
  unfold critTwo critTwoRatio
  field_simp [hx]
  ring

lemma critTwo_ratio_eq_zero_of_root {r : ℝ} (hr : 3 < r)
    (hroot : critTwo r = 0) : critTwoRatio (r - 3) = 0 := by
  have hne : r - 3 ≠ 0 := by linarith
  have hmul : (r - 3) * critTwoRatio (r - 3) = 0 := by
    calc
      (r - 3) * critTwoRatio (r - 3) = critTwo (r - 3 + 3) :=
        (critTwo_add_three_eq_mul hne).symm
      _ = critTwo r := by rw [show r - 3 + 3 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critTwo r₀ = 0) : critTwo r < 0 := by
  have hratio := critTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critTwoRatio (r - 3) < critTwoRatio (r₀ - 3) :=
    strictMonoOn_critTwoRatio
      (show r - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critTwo r = (r - 3) * critTwoRatio (r - 3) := by
    calc
      critTwo r = critTwo (r - 3 + 3) := by rw [show r - 3 + 3 = r by ring]
      _ = (r - 3) * critTwoRatio (r - 3) :=
        critTwo_add_three_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critTwo_pos_of_root_lt {r r₀ : ℝ} (_hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r₀ < r) (hroot : critTwo r₀ = 0) : 0 < critTwo r := by
  have hratio := critTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critTwoRatio (r₀ - 3) < critTwoRatio (r - 3) :=
    strictMonoOn_critTwoRatio
      (show r₀ - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critTwo r = (r - 3) * critTwoRatio (r - 3) := by
    calc
      critTwo r = critTwo (r - 3 + 3) := by rw [show r - 3 + 3 = r by ring]
      _ = (r - 3) * critTwoRatio (r - 3) :=
        critTwo_add_three_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma three_lt_of_critTwo_eq_zero {r : ℝ} (hr : 3 ≤ r)
    (hroot : critTwo r = 0) : 3 < r := by
  by_contra! h
  have heq : r = 3 := le_antisymm h hr
  subst r
  norm_num [critTwo] at hroot

/-- `critTwo` has at most one root in the closed half-line `r ≥ 3`. -/
lemma critTwo_root_unique_on_Ici {r r₀ : ℝ} (hr : 3 ≤ r) (hr₀ : 3 ≤ r₀)
    (hroot : critTwo r = 0) (hroot₀ : critTwo r₀ = 0) : r = r₀ := by
  have hr3 : 3 < r := three_lt_of_critTwo_eq_zero hr hroot
  have hr₀3 : 3 < r₀ := three_lt_of_critTwo_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critTwo_neg_of_lt_root hr3 hr₀3 h hroot₀
    linarith
  · exact h
  · have hpos := critTwo_pos_of_root_lt hr3 hr₀3 h hroot₀
    linarith

/-- The critical polynomial has a root in an interval of width `10⁻¹⁰`. -/
lemma exists_critTwo_root :
    ∃ r ∈ Ioo twoMaximizerLower twoMaximizerUpper, critTwo r = 0 := by
  have hcont : ContinuousOn critTwo
      (Icc twoMaximizerLower twoMaximizerUpper) := by
    unfold critTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwo twoMaximizerLower)
      (critTwo twoMaximizerUpper) := by
    constructor <;>
      norm_num [critTwo, twoMaximizerLower, twoMaximizerUpper]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [twoMaximizerLower, twoMaximizerUpper] :
      twoMaximizerLower ≤ twoMaximizerUpper) hcont hzero
  have hlowne : critTwo twoMaximizerLower ≠ 0 := by
    norm_num [critTwo, twoMaximizerLower]
  have hupne : critTwo twoMaximizerUpper ≠ 0 := by
    norm_num [critTwo, twoMaximizerUpper]
  have hrlow : r ≠ twoMaximizerLower := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ twoMaximizerUpper := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 3`. -/
theorem exists_unique_critTwo_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 3 ∧ critTwo r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critTwo_root
  have hr3 : 3 ≤ r := by
    have hlow : 3 ≤ twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr.1.le
  refine ⟨r, ⟨hr3, hroot⟩, ?_⟩
  intro y hy
  exact critTwo_root_unique_on_Ici hy.1 hr3 hy.2 hroot

lemma continuousOn_fTwo_Ici : ContinuousOn fTwo (Set.Ici 3) := by
  intro r hr
  change 3 ≤ r at hr
  exact (hasDerivAt_fTwo r (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critTwo r₀ = 0) : 0 < deriv fTwo r := by
  rw [(hasDerivAt_fTwo r (by linarith : 0 < r)).deriv]
  have hcrit := critTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * critTwo r := by
    have hpos := neg_pos.mpr hcrit
    nlinarith
  exact div_pos hnum (by positivity)

lemma deriv_fTwo_pos_at_three : 0 < deriv fTwo 3 := by
  rw [(hasDerivAt_fTwo 3 (by norm_num)).deriv]
  norm_num [critTwo]

/-- The derivative is positive throughout the closed left side of the root. -/
lemma deriv_fTwo_pos_of_lt_root_on_Ici {r r₀ : ℝ} (hr : 3 ≤ r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critTwo r₀ = 0) : 0 < deriv fTwo r := by
  rcases eq_or_lt_of_le hr with heq | hr3
  · subst r
    exact deriv_fTwo_pos_at_three
  · exact deriv_fTwo_pos_of_lt_root hr3 hr₀ h hroot

lemma deriv_fTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r₀ < r) (hroot : critTwo r₀ = 0) : deriv fTwo r < 0 := by
  rw [(hasDerivAt_fTwo r (by linarith : 0 < r)).deriv]
  have hcrit := critTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * critTwo r < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- The exponent-two two-level sum has a unique global maximizer on `r ≥ 3`.
Every other admissible point has strictly smaller value. -/
theorem exists_fTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo twoMaximizerLower twoMaximizerUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → fTwo r < fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwo_root
  have hr₀3 : 3 < r₀ := by
    have hlow : 3 < twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn fTwo (Icc 3 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 3 r₀)
    · exact continuousOn_fTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwo_pos_of_lt_root hr.1 hr₀3 hr.2 hroot
  have hright : StrictAntiOn fTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 3 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwo_neg_of_root_lt (by linarith) hr₀3 hr hroot
  have hroot_left : r₀ ∈ Icc 3 r₀ := ⟨hr₀3.le, le_rfl⟩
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

/-- At a critical point, the exponent-two value reduces to `gTwo`. -/
lemma fTwo_eq_gTwo_of_critTwo_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwo r = 0) : fTwo r = gTwo r := by
  have hD : (r ^ 2 + 2) * (r + 2) ≠ 0 := by positivity
  have hE : 3 * r ^ 2 + 4 * r + 2 ≠ 0 := by positivity
  unfold fTwo gTwo
  rw [div_eq_div_iff hD hE]
  unfold critTwo at hroot
  linear_combination 4 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 3`. -/
lemma strictAntiOn_gTwo : StrictAntiOn gTwo (Set.Ici 3) := by
  intro a ha b hb hab
  change 3 ≤ a at ha
  change 3 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have haD : 0 < 3 * a ^ 2 + 4 * a + 2 := by positivity
  have hbD : 0 < 3 * b ^ 2 + 4 * b + 2 := by positivity
  have hmul : 3 * b ≤ a * b :=
    mul_le_mul_of_nonneg_right ha (by linarith)
  have hprod : 0 < a * b - a - b - 2 := by nlinarith
  have hfactor : 0 < (b - a) * (a * b - a - b - 2) :=
    mul_pos (sub_pos.mpr hab) hprod
  unfold gTwo
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma fTwo_maximizerUpper :
    fTwo twoMaximizerUpper = twoLevelTwoWitnessValue := by
  norm_num [fTwo, twoMaximizerUpper, twoLevelTwoWitnessValue]

lemma gTwo_maximizerLower :
    gTwo twoMaximizerLower = twoLevelTwoMaxUpperBound := by
  norm_num [gTwo, twoMaximizerLower, twoLevelTwoMaxUpperBound]

/-- The exact rational upper certificate is strictly above the endpoint value. -/
lemma twoLevelTwoWitnessValue_lt_maxUpperBound :
    twoLevelTwoWitnessValue < twoLevelTwoMaxUpperBound := by
  norm_num [twoLevelTwoWitnessValue, twoLevelTwoMaxUpperBound]

lemma fTwo_eq_sum_abs {r : ℝ} (hr : 3 ≤ r) :
    fTwo r =
      ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
        (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ r) a| := by
  rw [coeffSum_eq_fTwo hr]

/-- An exact rational evaluation of the actual three-action coefficient sum. -/
lemma sum_abs_menuCoeff_twoLevel_two_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ twoMaximizerUpper) a|) =
        twoLevelTwoWitnessValue := by
  rw [← fTwo_eq_sum_abs (by norm_num [twoMaximizerUpper]),
    fTwo_maximizerUpper]

/-- The new endpoint value strictly improves the `1026 / 163` witness. -/
lemma witness1026_lt_twoLevelTwoWitnessValue :
    (241085119 / 186882566 : ℝ) < twoLevelTwoWitnessValue := by
  norm_num [twoLevelTwoWitnessValue]

/-- The improved exact coefficient-sum witness gives a sharp-constant lower bound. -/
theorem twoLevelTwoWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    twoLevelTwoWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevel_two_le_sharpMenuConstant
    hK (r := twoMaximizerUpper) (by norm_num [twoMaximizerUpper])
  change fTwo twoMaximizerUpper ≤ sharpMenuConstant K 2 at h
  rwa [fTwo_maximizerUpper] at h

/-- The improvement over the `1026 / 163` lower bound is strict at every `K ≥ 3`. -/
theorem witness1026_lt_sharpMenuConstant_of_twoLevelMaxTwo {K : ℕ} (hK : 3 ≤ K) :
    (241085119 / 186882566 : ℝ) < sharpMenuConstant K 2 :=
  witness1026_lt_twoLevelTwoWitnessValue.trans_le
    (twoLevelTwoWitnessValue_le_sharpMenuConstant hK)

/-- Rational bounds for the value at the unique exponent-two maximizer. -/
theorem exists_fTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo twoMaximizerLower twoMaximizerUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      twoLevelTwoWitnessValue < fTwo r₀ ∧
      fTwo r₀ ≤ twoLevelTwoMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_fTwo_unique_maximizer
  have hr₀3 : 3 < r₀ := by
    have hlow : 3 < twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr₀.1
  have hlo3 : 3 ≤ twoMaximizerLower := by norm_num [twoMaximizerLower]
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique twoMaximizerUpper
      (by change 3 ≤ twoMaximizerUpper; norm_num [twoMaximizerUpper])
      (ne_of_gt hr₀.2)
    rwa [fTwo_maximizerUpper] at h
  · calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ ≤ gTwo twoMaximizerLower :=
        strictAntiOn_gTwo.antitoneOn hlo3 hr₀3.le hr₀.1.le
      _ = twoLevelTwoMaxUpperBound := gTwo_maximizerLower

end SafeAgents.Rough.Cap3.TwoLevelMaxTwoM8
