import Trial.Rules.RoughCapFourSymmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric four-entry exponent-two maximum

On the sign regime `r ≥ 3`, the absolute coefficient sum for `(1, r, r, r)`
is `fTwo`.  The shifted critical ratio is strictly increasing, so its unique
root separates strict increase from strict decrease.  At the root the value
reduces to `gTwo`, which is strictly decreasing on the same regime.  Exact
rational evaluations therefore give both a sharper lower witness and a tight
upper certificate for the maximum.
-/

namespace SafeAgents.Rough.Cap4.SymmetricMax.M7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.Symmetric

/-- A rational lower endpoint for the unique exponent-two maximizer. -/
noncomputable def twoMaximizerLower : ℝ := 7180631 / 1000000

/-- A rational upper endpoint for the unique exponent-two maximizer. -/
noncomputable def twoMaximizerUpper : ℝ := 897579 / 125000

/-- The exact coefficient sum at `twoMaximizerLower`. -/
noncomputable def fourSymmetricTwoWitnessValue : ℝ :=
  760671304293288179591 / 555470106944322179591

/-- A rigorous rational upper bound for the true symmetric maximum. -/
noncomputable def fourSymmetricTwoMaxUpperBound : ℝ :=
  91645247558161 / 66922723558161

lemma twoMaximizer_interval_width :
    twoMaximizerUpper - twoMaximizerLower = 1 / 1000000 := by
  norm_num [twoMaximizerUpper, twoMaximizerLower]

lemma fTwo_den_pos {r : ℝ} (hr : 0 < r) : 0 < (r + 3) * (r ^ 2 + 3) := by
  positivity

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

/-- `critTwo` has at most one root on the closed half-line `r ≥ 3`. -/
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

/-- The critical polynomial has a root in an interval of width `10⁻⁶`. -/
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
  exact (hasDerivAt_fTwo (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critTwo r₀ = 0) : 0 < deriv fTwo r := by
  rw [(hasDerivAt_fTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -6 * critTwo r := by
    have hpos := neg_pos.mpr hcrit
    nlinarith
  exact div_pos hnum (sq_pos_of_pos (fTwo_den_pos (by linarith)))

lemma deriv_fTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r₀ < r) (hroot : critTwo r₀ = 0) : deriv fTwo r < 0 := by
  rw [(hasDerivAt_fTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -6 * critTwo r < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (fTwo_den_pos (by linarith)))

/-- The exponent-two symmetric sum has a unique global maximizer on `r ≥ 3`.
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
  have hD : (r + 3) * (r ^ 2 + 3) ≠ 0 := by positivity
  have hE : r ^ 2 + 2 * r + 1 ≠ 0 := by positivity
  unfold fTwo gTwo
  rw [div_eq_div_iff hD hE]
  unfold critTwo at hroot
  linear_combination 2 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 3`. -/
lemma strictAntiOn_gTwo : StrictAntiOn gTwo (Set.Ici 3) := by
  intro a ha b hb hab
  change 3 ≤ a at ha
  change 3 ≤ b at hb
  have hb3 : 3 < b := ha.trans_lt hab
  have haD : 0 < a ^ 2 + 2 * a + 1 := by positivity
  have hbD : 0 < b ^ 2 + 2 * b + 1 := by positivity
  have hprod : 0 < a * b - a - b - 3 := by
    have hnon : 0 ≤ (a - 3) * (b - 3) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hfactor : 0 < (b - a) * (a * b - a - b - 3) :=
    mul_pos (sub_pos.mpr hab) hprod
  unfold gTwo
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma fTwo_twoMaximizerLower :
    fTwo twoMaximizerLower = fourSymmetricTwoWitnessValue := by
  norm_num [fTwo, twoMaximizerLower, fourSymmetricTwoWitnessValue]

lemma gTwo_twoMaximizerLower :
    gTwo twoMaximizerLower = fourSymmetricTwoMaxUpperBound := by
  norm_num [gTwo, twoMaximizerLower, fourSymmetricTwoMaxUpperBound]

/-- The exact rational upper certificate is strictly above the endpoint value. -/
lemma fourSymmetricTwoWitnessValue_lt_maxUpperBound :
    fourSymmetricTwoWitnessValue < fourSymmetricTwoMaxUpperBound := by
  norm_num [fourSymmetricTwoWitnessValue, fourSymmetricTwoMaxUpperBound]

/-- An exact rational evaluation of the actual four-action coefficient sum. -/
lemma sum_abs_menuCoeff_fourQ_two_maximizerLower :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2
      (fourQ twoMaximizerLower) a|) = fourSymmetricTwoWitnessValue := by
  rw [sum_abs_menuCoeff_fourQ_two_of_three_le
    (by norm_num [twoMaximizerLower] : (3 : ℝ) ≤ twoMaximizerLower),
    fTwo_twoMaximizerLower]

/-- The new endpoint value strictly improves the previous `36 / 5` witness. -/
lemma witness_36_5_lt_fourSymmetricTwoWitnessValue :
    (10639 / 7769 : ℝ) < fourSymmetricTwoWitnessValue := by
  norm_num [fourSymmetricTwoWitnessValue]

/-- The improved exact coefficient-sum witness gives a sharp-constant lower bound. -/
theorem fourSymmetricTwoWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    fourSymmetricTwoWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := fourQ_two_le_sharpMenuConstant hK
    (r := twoMaximizerLower) (by norm_num [twoMaximizerLower])
  change fTwo twoMaximizerLower ≤ sharpMenuConstant K 2 at h
  rwa [fTwo_twoMaximizerLower] at h

/-- The improvement over the previous symmetric lower bound is strict at every `K ≥ 4`. -/
theorem witness_36_5_lt_sharpMenuConstant_of_symmetricMax {K : ℕ} (hK : 4 ≤ K) :
    (10639 / 7769 : ℝ) < sharpMenuConstant K 2 :=
  witness_36_5_lt_fourSymmetricTwoWitnessValue.trans_le
    (fourSymmetricTwoWitnessValue_le_sharpMenuConstant hK)

/-- Strict rational bounds for the value at the unique exponent-two maximizer. -/
theorem exists_fTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo twoMaximizerLower twoMaximizerUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      fourSymmetricTwoWitnessValue < fTwo r₀ ∧
      fTwo r₀ < fourSymmetricTwoMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_fTwo_unique_maximizer
  have hr₀3 : 3 < r₀ := by
    have hlow : 3 < twoMaximizerLower := by norm_num [twoMaximizerLower]
    exact hlow.trans hr₀.1
  have hlo3 : 3 ≤ twoMaximizerLower := by norm_num [twoMaximizerLower]
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique twoMaximizerLower
      (by change 3 ≤ twoMaximizerLower; norm_num [twoMaximizerLower])
      (ne_of_lt hr₀.1)
    rwa [fTwo_twoMaximizerLower] at h
  · calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ < gTwo twoMaximizerLower := strictAntiOn_gTwo hlo3 hr₀3.le hr₀.1
      _ = fourSymmetricTwoMaxUpperBound := gTwo_twoMaximizerLower

end SafeAgents.Rough.Cap4.SymmetricMax.M7


namespace SafeAgents.Rough.Cap4.SymmetricMax.M7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.Symmetric

/-! ## Exponent three: critical root, unique maximum, and rational certificates -/

/-- A rational lower endpoint for the unique exponent-three maximizer. -/
noncomputable def threeMaximizerLower : ℝ := 3169267 / 1000000

/-- A rational upper endpoint for the unique exponent-three maximizer. -/
noncomputable def threeMaximizerUpper : ℝ := 792317 / 250000

/-- The exact coefficient sum at `threeMaximizerLower`. -/
noncomputable def fourSymmetricThreeWitnessValue : ℝ :=
  637567927028358212415696856691107 / 454369439802065526459696856691107

/-- A rigorous rational upper bound for the true symmetric maximum. -/
noncomputable def fourSymmetricThreeMaxUpperBound : ℝ :=
  54356323578124557163 / 38737601178124557163

lemma threeMaximizer_interval_width :
    threeMaximizerUpper - threeMaximizerLower = 1 / 1000000 := by
  norm_num [threeMaximizerUpper, threeMaximizerLower]

lemma fThree_den_pos {r : ℝ} (hr : 0 < r) : 0 < (r ^ 2 + 3) * (r ^ 3 + 3) := by
  positivity

lemma critThree_threeMaximizerLower_neg : critThree threeMaximizerLower < 0 := by
  norm_num [critThree, threeMaximizerLower]

lemma critThree_threeMaximizerUpper_pos : 0 < critThree threeMaximizerUpper := by
  norm_num [critThree, threeMaximizerUpper]

lemma critThree_ratio_eq_zero_of_root {r : ℝ} (hr : 2 < r)
    (hroot : critThree r = 0) : critThreeRatio (r - 2) = 0 := by
  have hne : r - 2 ≠ 0 := by linarith
  have hmul : (r - 2) * critThreeRatio (r - 2) = 0 := by
    calc
      (r - 2) * critThreeRatio (r - 2) = critThree (r - 2 + 2) :=
        (critThree_add_two_eq_mul hne).symm
      _ = critThree r := by rw [show r - 2 + 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critThree_neg_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critThree r₀ = 0) : critThree r < 0 := by
  have hratio := critThree_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critThreeRatio (r - 2) < critThreeRatio (r₀ - 2) :=
    strictMonoOn_critThreeRatio
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critThree r = (r - 2) * critThreeRatio (r - 2) := by
    calc
      critThree r = critThree (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critThreeRatio (r - 2) :=
        critThree_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critThree_pos_of_root_lt {r r₀ : ℝ} (_hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critThree r₀ = 0) : 0 < critThree r := by
  have hratio := critThree_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critThreeRatio (r₀ - 2) < critThreeRatio (r - 2) :=
    strictMonoOn_critThreeRatio
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critThree r = (r - 2) * critThreeRatio (r - 2) := by
    calc
      critThree r = critThree (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critThreeRatio (r - 2) :=
        critThree_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma two_lt_of_critThree_eq_zero {r : ℝ} (hr : 2 ≤ r)
    (hroot : critThree r = 0) : 2 < r := by
  by_contra! h
  have heq : r = 2 := le_antisymm h hr
  subst r
  norm_num [critThree] at hroot

/-- `critThree` has at most one root on the closed half-line `r ≥ 2`. -/
lemma critThree_root_unique_on_Ici {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (hroot : critThree r = 0) (hroot₀ : critThree r₀ = 0) : r = r₀ := by
  have hr2 : 2 < r := two_lt_of_critThree_eq_zero hr hroot
  have hr₀2 : 2 < r₀ := two_lt_of_critThree_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critThree_neg_of_lt_root hr2 hr₀2 h hroot₀
    linarith
  · exact h
  · have hpos := critThree_pos_of_root_lt hr2 hr₀2 h hroot₀
    linarith

/-- The critical polynomial has a root in an interval of width `10⁻⁶`. -/
lemma exists_critThree_root :
    ∃ r ∈ Ioo threeMaximizerLower threeMaximizerUpper, critThree r = 0 := by
  have hcont : ContinuousOn critThree
      (Icc threeMaximizerLower threeMaximizerUpper) := by
    unfold critThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThree threeMaximizerLower)
      (critThree threeMaximizerUpper) := by
    exact ⟨critThree_threeMaximizerLower_neg.le, critThree_threeMaximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [threeMaximizerLower, threeMaximizerUpper] :
      threeMaximizerLower ≤ threeMaximizerUpper) hcont hzero
  have hlowne : critThree threeMaximizerLower ≠ 0 :=
    ne_of_lt critThree_threeMaximizerLower_neg
  have hupne : critThree threeMaximizerUpper ≠ 0 :=
    ne_of_gt critThree_threeMaximizerUpper_pos
  have hrlow : r ≠ threeMaximizerLower := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ threeMaximizerUpper := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 2`. -/
theorem exists_unique_critThree_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 2 ∧ critThree r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critThree_root
  have hr2 : 2 ≤ r := by
    have hlow : 2 ≤ threeMaximizerLower := by norm_num [threeMaximizerLower]
    exact hlow.trans hr.1.le
  refine ⟨r, ⟨hr2, hroot⟩, ?_⟩
  intro y hy
  exact critThree_root_unique_on_Ici hy.1 hr2 hy.2 hroot

lemma continuousOn_fThree_Ici : ContinuousOn fThree (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_fThree (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThree_pos_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critThree r₀ = 0) : 0 < deriv fThree r := by
  rw [(hasDerivAt_fThree (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -6 * r * critThree r := by
    have hpos : 0 < (6 * r) * (-critThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum (sq_pos_of_pos (fThree_den_pos (by linarith)))

lemma deriv_fThree_neg_of_root_lt {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critThree r₀ = 0) : deriv fThree r < 0 := by
  rw [(hasDerivAt_fThree (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -6 * r * critThree r < 0 := by
    have hpos : 0 < (6 * r) * critThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (fThree_den_pos (by linarith)))

/-- The exponent-three symmetric sum has a unique global maximizer on `r ≥ 2`.
Every other admissible point has strictly smaller value. -/
theorem exists_fThree_unique_maximizer :
    ∃ r₀ ∈ Ioo threeMaximizerLower threeMaximizerUpper,
      critThree r₀ = 0 ∧
      IsMaxOn fThree (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fThree r < fThree r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThree_root
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < threeMaximizerLower := by norm_num [threeMaximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn fThree (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_fThree_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThree_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThree (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThree_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThree_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc 2 r₀ := ⟨hr₀2.le, le_rfl⟩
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

/-- At a critical point, the exponent-three value reduces to `gThree`. -/
lemma fThree_eq_gThree_of_critThree_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThree r = 0) : fThree r = gThree r := by
  have hD : (r ^ 2 + 3) * (r ^ 3 + 3) ≠ 0 := by positivity
  have hE : 5 * r ^ 3 + 9 * r + 6 ≠ 0 := by positivity
  unfold fThree gThree
  rw [div_eq_div_iff hD hE]
  unfold critThree at hroot
  linear_combination 6 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 2`. -/
lemma strictAntiOn_gThree : StrictAntiOn gThree (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha2 : 0 ≤ a - 2 := by linarith
  have hb2 : 0 ≤ b - 2 := by linarith
  have haD : 0 < 5 * a ^ 3 + 9 * a + 6 := by positivity
  have hbD : 0 < 5 * b ^ 3 + 9 * b + 6 := by positivity
  have hterm1 : 0 ≤ (a - 2) ^ 2 * (b - 2) :=
    mul_nonneg (sq_nonneg _) hb2
  have hterm2 : 0 ≤ (a - 2) * (b - 2) ^ 2 :=
    mul_nonneg ha2 (sq_nonneg _)
  have hterm3 : 0 ≤ (a - 2) * (b - 2) := mul_nonneg ha2 hb2
  have hQ : 0 < a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 3 := by
    nlinarith [sq_nonneg (a - 2), sq_nonneg (b - 2)]
  have hfactor : 0 < (b - a) *
      (a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 3) :=
    mul_pos (sub_pos.mpr hab) hQ
  unfold gThree
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma fThree_threeMaximizerLower :
    fThree threeMaximizerLower = fourSymmetricThreeWitnessValue := by
  norm_num [fThree, threeMaximizerLower, fourSymmetricThreeWitnessValue]

lemma gThree_threeMaximizerLower :
    gThree threeMaximizerLower = fourSymmetricThreeMaxUpperBound := by
  norm_num [gThree, threeMaximizerLower, fourSymmetricThreeMaxUpperBound]

/-- The exact rational upper certificate is strictly above the endpoint value. -/
lemma fourSymmetricThreeWitnessValue_lt_maxUpperBound :
    fourSymmetricThreeWitnessValue < fourSymmetricThreeMaxUpperBound := by
  norm_num [fourSymmetricThreeWitnessValue, fourSymmetricThreeMaxUpperBound]

/-- An exact rational evaluation of the actual four-action coefficient sum. -/
lemma sum_abs_menuCoeff_fourQ_three_maximizerLower :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3
      (fourQ threeMaximizerLower) a|) = fourSymmetricThreeWitnessValue := by
  rw [sum_abs_menuCoeff_fourQ_three_of_two_le
    (by norm_num [threeMaximizerLower] : (2 : ℝ) ≤ threeMaximizerLower),
    fThree_threeMaximizerLower]

/-- The new endpoint value strictly improves the previous `2640 / 833` witness. -/
lemma witness_2640_833_lt_fourSymmetricThreeWitnessValue :
    (28412495119548607 / 20248461291049793 : ℝ) <
      fourSymmetricThreeWitnessValue := by
  norm_num [fourSymmetricThreeWitnessValue]

/-- The improved exact coefficient-sum witness gives a sharp-constant lower bound. -/
theorem fourSymmetricThreeWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    fourSymmetricThreeWitnessValue ≤ sharpMenuConstant K 3 := by
  have h := fourQ_three_le_sharpMenuConstant hK
    (r := threeMaximizerLower) (by norm_num [threeMaximizerLower])
  change fThree threeMaximizerLower ≤ sharpMenuConstant K 3 at h
  rwa [fThree_threeMaximizerLower] at h

/-- The improvement over the previous symmetric lower bound is strict at every `K ≥ 4`. -/
theorem witness_2640_833_lt_sharpMenuConstant_of_symmetricMax {K : ℕ} (hK : 4 ≤ K) :
    (28412495119548607 / 20248461291049793 : ℝ) < sharpMenuConstant K 3 :=
  witness_2640_833_lt_fourSymmetricThreeWitnessValue.trans_le
    (fourSymmetricThreeWitnessValue_le_sharpMenuConstant hK)

/-- Strict rational bounds for the value at the unique exponent-three maximizer. -/
theorem exists_fThree_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo threeMaximizerLower threeMaximizerUpper,
      critThree r₀ = 0 ∧
      IsMaxOn fThree (Set.Ici 2) r₀ ∧
      fourSymmetricThreeWitnessValue < fThree r₀ ∧
      fThree r₀ < fourSymmetricThreeMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_fThree_unique_maximizer
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < threeMaximizerLower := by norm_num [threeMaximizerLower]
    exact hlow.trans hr₀.1
  have hlo2 : 2 ≤ threeMaximizerLower := by norm_num [threeMaximizerLower]
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique threeMaximizerLower
      (by change 2 ≤ threeMaximizerLower; norm_num [threeMaximizerLower])
      (ne_of_lt hr₀.1)
    rwa [fThree_threeMaximizerLower] at h
  · calc
      fThree r₀ = gThree r₀ := fThree_eq_gThree_of_critThree_eq_zero (by linarith) hroot
      _ < gThree threeMaximizerLower := strictAntiOn_gThree hlo2 hr₀2.le hr₀.1
      _ = fourSymmetricThreeMaxUpperBound := gThree_threeMaximizerLower

end SafeAgents.Rough.Cap4.SymmetricMax.M7
