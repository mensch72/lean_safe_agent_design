import Trial.Rules.RoughCapFourFiveThreeNearOptimal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric five-entry exponent-three maximum

On the sign regime `r ≥ 2`, the absolute coefficient sum for `(1, r, r, r, r)`
is `fiveValue`.  After the shift `r = x + 2`, the
critical polynomial is `x` times a strictly increasing ratio.  Its unique root
therefore separates strict increase from strict decrease.  At the root the
value reduces to `fiveReduced`, which is strictly decreasing on the same regime.
Exact rational evaluations give a bracket of width below `10⁻¹⁹` for the
symmetric maximum and an improved lower witness for the sharp menu constant.
-/

namespace SafeAgents.Rough.Cap4.FiveSymmetricThreeMax

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveThreeWitness.SymmetricFamily

/-- A rational lower endpoint for the unique exponent-three maximizer. -/
noncomputable def fiveMaximizerLower : ℝ :=
  3371571471003168441 / 1000000000000000000

/-- A rational upper endpoint for the unique exponent-three maximizer. -/
noncomputable def fiveMaximizerUpper : ℝ :=
  3371571471003168442 / 1000000000000000000

/-- The exact absolute-coefficient sum at `fiveMaximizerUpper`. -/
noncomputable def fiveSymWitnessValue : ℝ :=
  29964084606364904265029321543922525814816597996182449057568064095003180498950701807628485101 /
    20326545700503309904207993121792827720033545569257545613568064095003180498950701807628485101

/-- A rigorous rational upper bound for the true symmetric maximum. -/
noncomputable def fiveSymMaxUpperBound : ℝ :=
  70785176739884913627004343896549049950752480057785190121 /
    48018090618254496593404343896549049950752480057785190121

/-- The absolute-coefficient sum on the symmetric five-entry sign regime. -/
noncomputable def fiveValue (r : ℝ) : ℝ :=
  (r ^ 5 + 20 * r ^ 3 - 20 * r ^ 2 - 16) / ((r ^ 2 + 4) * (r ^ 3 + 4))

/-- After `r = x + 2`, division of `symCrit` by `x` gives this ratio. -/
noncomputable def symCritRatio (x : ℝ) : ℝ :=
  4 * x ^ 5 + 39 * x ^ 4 + 150 * x ^ 3 + 240 * x ^ 2 - 576 - 576 / x

/-- The reduced value at a critical point of the symmetric family. -/
noncomputable def fiveReduced (r : ℝ) : ℝ :=
  (5 * r ^ 3 + 60 * r - 40) / (5 * r ^ 3 + 12 * r + 8)

lemma fiveMaximizer_interval_width :
    fiveMaximizerUpper - fiveMaximizerLower = 1 / 1000000000000000000 := by
  norm_num [fiveMaximizerUpper, fiveMaximizerLower]

lemma two_lt_fiveMaximizerLower : (2 : ℝ) < fiveMaximizerLower := by
  norm_num [fiveMaximizerLower]

lemma two_le_fiveMaximizerLower : (2 : ℝ) ≤ fiveMaximizerLower :=
  two_lt_fiveMaximizerLower.le

lemma witnessQOf_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < witnessQOf r i := by
  intro i
  fin_cases i <;> norm_num [witnessQOf, hr]

lemma one_le_symF_of_two_le {r : ℝ} (hr : 2 ≤ r) : 1 ≤ symF r := by
  have hrpos : 0 < r := by linarith
  rw [symF, le_div_iff₀ (symDen_pos hrpos)]
  unfold symNum symDen
  have h := mul_nonneg (sub_nonneg.2 hr)
    (show 0 ≤ 2 * r ^ 2 + r + 2 by positivity)
  nlinarith

/-- On `r ≥ 2`, the original five-action coefficient sum is `fiveValue`. -/
lemma sum_abs_menuCoeff_witnessQOf_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3
      (witnessQOf r) a|) = fiveValue r := by
  rw [coeffSum_witnessQOf (by linarith) (one_le_symF_of_two_le hr)]
  unfold fiveValue symNum symDen
  ring

/-- Every point in the sign regime gives a lower bound for the sharp constant. -/
theorem witnessQOf_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K)
    {r : ℝ} (hr : 2 ≤ r) : fiveValue r ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 3 d :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQOf r) (fun a _ => witnessQOf_pos (by linarith) a) h5
  rwa [sum_abs_menuCoeff_witnessQOf_of_two_le hr] at hle

lemma fiveValue_den_pos {r : ℝ} (hr : 0 < r) :
    0 < (r ^ 2 + 4) * (r ^ 3 + 4) := by
  positivity

lemma hasDerivAt_fiveValue {r : ℝ} (hr : 0 < r) :
    HasDerivAt fiveValue
      (-8 * r * symCrit r / ((r ^ 2 + 4) * (r ^ 3 + 4)) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 5 + 20 * x ^ 3 - 20 * x ^ 2 - 16)
      (5 * r ^ 4 + 60 * r ^ 2 - 40 * r) r := by
    convert (((hasDerivAt_pow 5 r).add ((hasDerivAt_pow 3 r).const_mul 20)).sub
      ((hasDerivAt_pow 2 r).const_mul 20) |>.sub_const 16) using 1
    (norm_num; ring)
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 4) * (x ^ 3 + 4))
      (5 * r ^ 4 + 12 * r ^ 2 + 8 * r) r := by
    convert ((hasDerivAt_pow 2 r).add_const (4 : ℝ)).mul
      ((hasDerivAt_pow 3 r).add_const (4 : ℝ)) using 1
    (norm_num; ring)
  have hDne : (r ^ 2 + 4) * (r ^ 3 + 4) ≠ 0 := by positivity
  unfold fiveValue
  convert hN.div hD hDne using 1
  unfold symCrit
  field_simp [hDne]
  ring

lemma strictMonoOn_symCritRatio : StrictMonoOn symCritRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 576 / b < 576 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold symCritRatio
  linarith

lemma symCrit_add_two_eq_mul {x : ℝ} (hx : x ≠ 0) :
    symCrit (x + 2) = x * symCritRatio x := by
  unfold symCrit symCritRatio
  field_simp [hx]
  ring

lemma symCrit_ratio_eq_zero_of_root {r : ℝ} (hr : 2 < r)
    (hroot : symCrit r = 0) : symCritRatio (r - 2) = 0 := by
  have hne : r - 2 ≠ 0 := by linarith
  have hmul : (r - 2) * symCritRatio (r - 2) = 0 := by
    calc
      (r - 2) * symCritRatio (r - 2) = symCrit (r - 2 + 2) :=
        (symCrit_add_two_eq_mul hne).symm
      _ = symCrit r := by rw [show r - 2 + 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma symCrit_neg_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : symCrit r₀ = 0) : symCrit r < 0 := by
  have hratio := symCrit_ratio_eq_zero_of_root hr₀ hroot
  have hlt : symCritRatio (r - 2) < symCritRatio (r₀ - 2) :=
    strictMonoOn_symCritRatio
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : symCrit r = (r - 2) * symCritRatio (r - 2) := by
    calc
      symCrit r = symCrit (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * symCritRatio (r - 2) :=
        symCrit_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma symCrit_pos_of_root_lt {r r₀ : ℝ} (_hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : symCrit r₀ = 0) : 0 < symCrit r := by
  have hratio := symCrit_ratio_eq_zero_of_root hr₀ hroot
  have hlt : symCritRatio (r₀ - 2) < symCritRatio (r - 2) :=
    strictMonoOn_symCritRatio
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : symCrit r = (r - 2) * symCritRatio (r - 2) := by
    calc
      symCrit r = symCrit (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * symCritRatio (r - 2) :=
        symCrit_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma two_lt_of_symCrit_eq_zero {r : ℝ} (hr : 2 ≤ r)
    (hroot : symCrit r = 0) : 2 < r := by
  by_contra! h
  have heq : r = 2 := le_antisymm h hr
  subst r
  norm_num [symCrit] at hroot

/-- `symCrit` has at most one root on the closed half-line `r ≥ 2`. -/
lemma symCrit_root_unique_on_Ici {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (hroot : symCrit r = 0) (hroot₀ : symCrit r₀ = 0) : r = r₀ := by
  have hr2 : 2 < r := two_lt_of_symCrit_eq_zero hr hroot
  have hr₀2 : 2 < r₀ := two_lt_of_symCrit_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := symCrit_neg_of_lt_root hr2 hr₀2 h hroot₀
    linarith
  · exact h
  · have hpos := symCrit_pos_of_root_lt hr2 hr₀2 h hroot₀
    linarith

lemma symCrit_fiveMaximizerLower_neg : symCrit fiveMaximizerLower < 0 := by
  norm_num [symCrit, fiveMaximizerLower]

lemma symCrit_fiveMaximizerUpper_pos : 0 < symCrit fiveMaximizerUpper := by
  norm_num [symCrit, fiveMaximizerUpper]

/-- The critical polynomial has a root in an interval of width `10⁻¹⁸`. -/
lemma exists_symCrit_root :
    ∃ r ∈ Ioo fiveMaximizerLower fiveMaximizerUpper, symCrit r = 0 := by
  have hcont : ContinuousOn symCrit
      (Icc fiveMaximizerLower fiveMaximizerUpper) := by
    unfold symCrit
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (symCrit fiveMaximizerLower)
      (symCrit fiveMaximizerUpper) :=
    ⟨symCrit_fiveMaximizerLower_neg.le, symCrit_fiveMaximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [fiveMaximizerLower, fiveMaximizerUpper] :
      fiveMaximizerLower ≤ fiveMaximizerUpper) hcont hzero
  have hlowne : symCrit fiveMaximizerLower ≠ 0 :=
    ne_of_lt symCrit_fiveMaximizerLower_neg
  have hupne : symCrit fiveMaximizerUpper ≠ 0 :=
    ne_of_gt symCrit_fiveMaximizerUpper_pos
  have hrlow : r ≠ fiveMaximizerLower := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ fiveMaximizerUpper := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 2`. -/
theorem exists_unique_symCrit_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 2 ∧ symCrit r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_symCrit_root
  have hr2 : 2 ≤ r := two_le_fiveMaximizerLower.trans hr.1.le
  refine ⟨r, ⟨hr2, hroot⟩, ?_⟩
  intro y hy
  exact symCrit_root_unique_on_Ici hy.1 hr2 hy.2 hroot

lemma continuousOn_fiveValue_Ici : ContinuousOn fiveValue (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_fiveValue (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fiveValue_pos_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : symCrit r₀ = 0) : 0 < deriv fiveValue r := by
  rw [(hasDerivAt_fiveValue (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := symCrit_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -8 * r * symCrit r := by
    have hpos : 0 < (8 * r) * (-symCrit r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum (sq_pos_of_pos (fiveValue_den_pos (by linarith)))

lemma deriv_fiveValue_neg_of_root_lt {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : symCrit r₀ = 0) : deriv fiveValue r < 0 := by
  rw [(hasDerivAt_fiveValue (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := symCrit_pos_of_root_lt hr hr₀ h hroot
  have hnum : -8 * r * symCrit r < 0 := by
    have hpos : 0 < (8 * r) * symCrit r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (fiveValue_den_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 2`.  Every other
admissible point has strictly smaller value. -/
theorem exists_fiveValue_unique_maximizer :
    ∃ r₀ ∈ Ioo fiveMaximizerLower fiveMaximizerUpper,
      symCrit r₀ = 0 ∧
      IsMaxOn fiveValue (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fiveValue r < fiveValue r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_symCrit_root
  have hr₀2 : 2 < r₀ := two_lt_fiveMaximizerLower.trans hr₀.1
  have hleft : StrictMonoOn fiveValue (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_fiveValue_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fiveValue_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn fiveValue (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fiveValue_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fiveValue_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

/-- At a critical point, the symmetric value reduces to `fiveReduced`. -/
lemma fiveValue_eq_fiveReduced_of_symCrit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : symCrit r = 0) : fiveValue r = fiveReduced r := by
  have hD : (r ^ 2 + 4) * (r ^ 3 + 4) ≠ 0 := by positivity
  have hE : 5 * r ^ 3 + 12 * r + 8 ≠ 0 := by positivity
  unfold fiveValue fiveReduced
  rw [div_eq_div_iff hD hE]
  unfold symCrit at hroot
  linear_combination 8 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 2`. -/
lemma strictAntiOn_fiveReduced : StrictAntiOn fiveReduced (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha2 : 0 ≤ a - 2 := by linarith
  have hb2 : 0 ≤ b - 2 := by linarith
  have hb2pos : 0 < b - 2 := by linarith
  have haD : 0 < 5 * a ^ 3 + 12 * a + 8 := by positivity
  have hbD : 0 < 5 * b ^ 3 + 12 * b + 8 := by positivity
  have hQ : 0 < a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 4 := by
    have hQeq : a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 4 =
        (a - 2) ^ 2 * (b - 2) + (a - 2) ^ 2 + (a - 2) * (b - 2) ^ 2 +
          7 * (a - 2) * (b - 2) + 6 * (a - 2) + (b - 2) ^ 2 + 6 * (b - 2) := by
      ring
    rw [hQeq]
    positivity
  have hfactor : 0 < (b - a) *
      (a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 4) :=
    mul_pos (sub_pos.mpr hab) hQ
  unfold fiveReduced
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma fiveValue_fiveMaximizerUpper :
    fiveValue fiveMaximizerUpper = fiveSymWitnessValue := by
  norm_num [fiveValue, fiveMaximizerUpper, fiveSymWitnessValue]

lemma fiveReduced_fiveMaximizerLower :
    fiveReduced fiveMaximizerLower = fiveSymMaxUpperBound := by
  norm_num [fiveReduced, fiveMaximizerLower, fiveSymMaxUpperBound]

lemma fiveSymWitnessValue_lt_maxUpperBound :
    fiveSymWitnessValue < fiveSymMaxUpperBound := by
  norm_num [fiveSymWitnessValue, fiveSymMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_fiveValue_unique_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo fiveMaximizerLower fiveMaximizerUpper,
      symCrit r₀ = 0 ∧
      IsMaxOn fiveValue (Set.Ici 2) r₀ ∧
      (∀ r ∈ Set.Ici 2, r ≠ r₀ → fiveValue r < fiveValue r₀) ∧
      fiveSymWitnessValue < fiveValue r₀ ∧
      fiveValue r₀ < fiveSymMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_fiveValue_unique_maximizer
  have hr₀2 : 2 < r₀ := two_lt_fiveMaximizerLower.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, hunique, ?_, ?_⟩
  · have hUpperIci : fiveMaximizerUpper ∈ Set.Ici (2 : ℝ) := by
      change 2 ≤ fiveMaximizerUpper
      norm_num [fiveMaximizerUpper]
    have hne : fiveMaximizerUpper ≠ r₀ := ne_of_gt hr₀.2
    have hlt := hunique fiveMaximizerUpper hUpperIci hne
    rwa [fiveValue_fiveMaximizerUpper] at hlt
  · calc
      fiveValue r₀ = fiveReduced r₀ :=
        fiveValue_eq_fiveReduced_of_symCrit_eq_zero (by linarith) hroot
      _ < fiveReduced fiveMaximizerLower :=
        strictAntiOn_fiveReduced two_le_fiveMaximizerLower hr₀2.le hr₀.1
      _ = fiveSymMaxUpperBound := fiveReduced_fiveMaximizerLower

/-- The exact rational bracket for the symmetric maximum has width below
`10⁻¹⁹`. -/
lemma fiveSymMax_bracket_width_lt_1e_19 :
    fiveSymMaxUpperBound - fiveSymWitnessValue < 1 / 10000000000000000000 := by
  norm_num [fiveSymWitnessValue, fiveSymMaxUpperBound]

/-- Exact rational certificate for the original five-action coefficient sum at
the upper root endpoint. -/
lemma sum_abs_menuCoeff_witnessQOf_fiveMaximizerUpper :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3
      (witnessQOf fiveMaximizerUpper) a|) = fiveSymWitnessValue := by
  rw [sum_abs_menuCoeff_witnessQOf_of_two_le
    (by norm_num [fiveMaximizerUpper] : (2 : ℝ) ≤ fiveMaximizerUpper),
    fiveValue_fiveMaximizerUpper]

/-- The improved symmetric endpoint value lower-bounds every sharp constant
with budget at least five. -/
theorem fiveSymWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    fiveSymWitnessValue ≤ sharpMenuConstant K 3 := by
  have h := witnessQOf_le_sharpMenuConstant hK (r := fiveMaximizerUpper)
    (by norm_num [fiveMaximizerUpper])
  rwa [fiveValue_fiveMaximizerUpper] at h

lemma oldFiveWitness_lt_fiveSymWitnessValue :
    (621373400129631 / 421517125610081 : ℝ) < fiveSymWitnessValue := by
  norm_num [fiveSymWitnessValue]

lemma fiveSymMaxUpperBound_lt_sixWitness :
    fiveSymMaxUpperBound < (379597425899 / 247608909589 : ℝ) := by
  norm_num [fiveSymMaxUpperBound]

/-- The improved lower endpoint and the existing near-optimal universal cap
give a sharp-constant bracket. -/
theorem sharpMenuConstant_five_three_bracket_symmetricMax :
    fiveSymWitnessValue ≤ sharpMenuConstant 5 3 ∧
      sharpMenuConstant 5 3 ≤ (737067799121 / 500000000000 : ℝ) :=
  ⟨fiveSymWitnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.FiveThreeNearOptimal.sharpMenuConstant_five_three_le_nearOptimal⟩

/-- The improved sharp-constant bracket still has width below `10⁻¹¹`. -/
lemma sharpMenuConstant_five_three_bracket_width_lt_1e_11 :
    (737067799121 / 500000000000 : ℝ) - fiveSymWitnessValue <
      1 / 100000000000 := by
  have h := SafeAgents.Rough.Cap4.FiveThreeNearOptimal.five_three_bracket_width_nearOptimal_lt_1e11
  have hold := oldFiveWitness_lt_fiveSymWitnessValue
  linarith

/-- Unconditional five-versus-six separation at exponent three, packaged with
the improved symmetric bracket above. -/
theorem sharpMenuConstant_five_three_lt_six_symmetricMax :
    sharpMenuConstant 5 3 < sharpMenuConstant 6 3 := by
  calc
    sharpMenuConstant 5 3 ≤ (737067799121 / 500000000000 : ℝ) :=
      sharpMenuConstant_five_three_bracket_symmetricMax.2
    _ < (379597425899 / 247608909589 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant 6 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant
        (by norm_num)

/-- Uniform five-versus-`K` separation for every budget `K ≥ 6`. -/
theorem sharpMenuConstant_five_three_lt_of_six_le_symmetricMax {K : ℕ} (hK : 6 ≤ K) :
    sharpMenuConstant 5 3 < sharpMenuConstant K 3 := by
  calc
    sharpMenuConstant 5 3 ≤ (737067799121 / 500000000000 : ℝ) :=
      sharpMenuConstant_five_three_bracket_symmetricMax.2
    _ < (379597425899 / 247608909589 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK

end SafeAgents.Rough.Cap4.FiveSymmetricThreeMax
