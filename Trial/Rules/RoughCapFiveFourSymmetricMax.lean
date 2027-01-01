import Trial.Rules.RoughCapFiveFourCap
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric five-entry exponent-four maximum

For `(1,r,r,r,r)` on `r ≥ 2`, the absolute coefficient sum is
`symValueFiveFour`. Its derivative is
`-8 * r^2 * critFiveFour r / (symDenFiveFour r)^2`.
The shifted critical ratio is strictly increasing, giving a unique global
maximizer on this sign regime. Exact rational endpoint evaluations bracket
both the maximizer and its value, and the upper root endpoint gives an explicit
rational lower bound for `sharpMenuConstant 5 4`.
-/

namespace SafeAgents.Rough.Cap4.FiveFourSymmetricMax

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

set_option maxHeartbeats 1000000

/-- The symmetric five-entry menu `(1,r,r,r,r)`. -/
noncomputable def fiveQOfFour (r : ℝ) : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma fiveQOfFour_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < fiveQOfFour r i := by
  intro i
  fin_cases i <;> norm_num [fiveQOfFour, hr]

/-- Common denominator of the exponent-four symmetric coefficients. -/
noncomputable def symDenFiveFour (r : ℝ) : ℝ := (r ^ 4 + 4) * (r ^ 3 + 4)

/-- Distinguished exponent-four coefficient. -/
noncomputable def symZeroFiveFour (r : ℝ) : ℝ :=
  r ^ 3 * (r ^ 4 + 16 * r - 12) / symDenFiveFour r

/-- Common value of the other four exponent-four coefficients. -/
noncomputable def symOtherFiveFour (r : ℝ) : ℝ :=
  (-3 * r ^ 4 + 4 * r ^ 3 + 4) / symDenFiveFour r

/-- Absolute coefficient sum in the one-positive/four-negative sign regime. -/
noncomputable def symValueFiveFour (r : ℝ) : ℝ :=
  (r ^ 7 + 28 * r ^ 4 - 28 * r ^ 3 - 16) / symDenFiveFour r

lemma symDenFiveFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiveFour r := by
  unfold symDenFiveFour
  positivity

/-- Exact formula for the exponent-four coefficients of the symmetric menu. -/
lemma menuCoeff_fiveQOfFour_apply {r : ℝ} (hr : 0 < r) (a : Fin 5) :
    menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) a =
      if a = 0 then symZeroFiveFour r else symOtherFiveFour r := by
  fin_cases a <;>
    norm_num [fiveQOfFour, symZeroFiveFour, symOtherFiveFour, symDenFiveFour,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_five,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 2`, the distinguished coefficient is nonnegative and all four
other coefficients are nonpositive; their absolute sum is `symValueFiveFour`. -/
lemma coeffSum_fiveQOfFour_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 4
      (fiveQOfFour r) a|) = symValueFiveFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiveFour_pos hr0
  have hr3 : (8 : ℝ) ≤ r ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr 3
    norm_num at h
    exact h
  have hr4 : (16 : ℝ) ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr 4
    norm_num at h
    exact h
  have h43 : 2 * r ^ 3 ≤ r ^ 4 := by
    calc
      2 * r ^ 3 ≤ r * r ^ 3 :=
        mul_le_mul_of_nonneg_right hr (pow_nonneg hr0.le 3)
      _ = r ^ 4 := by ring
  have hzeroNum : 0 ≤ r ^ 3 * (r ^ 4 + 16 * r - 12) :=
    mul_nonneg (pow_nonneg hr0.le 3) (by linarith)
  have hotherNum : -3 * r ^ 4 + 4 * r ^ 3 + 4 ≤ 0 := by
    nlinarith
  have hzero : 0 ≤ symZeroFiveFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiveFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) 0 =
      symZeroFiveFour r := by
    simpa using menuCoeff_fiveQOfFour_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) 1 =
      symOtherFiveFour r := by
    simpa using menuCoeff_fiveQOfFour_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) 2 =
      symOtherFiveFour r := by
    simpa using menuCoeff_fiveQOfFour_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) 3 =
      symOtherFiveFour r := by
    simpa using menuCoeff_fiveQOfFour_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 5)) 4 (fiveQOfFour r) 4 =
      symOtherFiveFour r := by
    simpa using menuCoeff_fiveQOfFour_apply hr0 4
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueFiveFour symZeroFiveFour symOtherFiveFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least five. -/
theorem fiveQOfFour_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K)
    {r : ℝ} (hr : 2 ≤ r) :
    symValueFiveFour r ≤ sharpMenuConstant K 4 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 4)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 4 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fiveQOfFour r) (fun a _ => fiveQOfFour_pos (by linarith) a) h5
  rwa [coeffSum_fiveQOfFour_of_two_le hr] at hle

/-! ## Classification of the symmetric maximum -/

/-- The derivative polynomial of `symValueFiveFour`, up to a positive factor. -/
noncomputable def critFiveFour (r : ℝ) : ℝ :=
  9 * r ^ 8 - 16 * r ^ 7 - 56 * r ^ 4 - 256 * r + 144

/-- After `r = x + 2`, division of `critFiveFour` by `x` gives this strictly
increasing ratio on `x > 0`. -/
noncomputable def critFiveFourRatio (x : ℝ) : ℝ :=
  9 * x ^ 7 + 128 * x ^ 6 + 784 * x ^ 5 + 2688 * x ^ 4 +
    5544 * x ^ 3 + 6720 * x ^ 2 + 4032 * x - 1008 / x

/-- Reduced value at a critical point. -/
noncomputable def reducedValueFiveFour (r : ℝ) : ℝ :=
  7 * (r ^ 4 + 16 * r - 12) / (7 * r ^ 4 + 16 * r + 12)

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def maximizerLower : ℝ := 236873119 / 100000000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def maximizerUpper : ℝ := 236873120 / 100000000

/-- Exact value at `maximizerUpper`, and hence a lower bound for the maximum. -/
noncomputable def fiveSymFourWitnessValue : ℝ :=
  11322108143490951210324383647647257349650131 /
    7618331303391993536565006694522257349650131

/-- Exact reduced value at `maximizerLower`, an upper bound for the maximum. -/
noncomputable def fiveSymFourMaxUpperBound : ℝ :=
  40167229915358468295047608400333447 /
    27027410491358468295047608400333447

/-- A short rational lower endpoint for the sharp constant. -/
noncomputable def fiveSymFourMilestone : ℝ := 743083 / 500000

lemma maximizer_interval_width :
    maximizerUpper - maximizerLower = 1 / 100000000 := by
  norm_num [maximizerUpper, maximizerLower]

lemma hasDerivAt_symValueFiveFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt symValueFiveFour
      (-8 * r ^ 2 * critFiveFour r / (symDenFiveFour r) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 7 + 28 * x ^ 4 - 28 * x ^ 3 - 16)
      (7 * r ^ 6 + 112 * r ^ 3 - 84 * r ^ 2) r := by
    convert (((hasDerivAt_pow 7 r).add ((hasDerivAt_pow 4 r).const_mul 28)).sub
      ((hasDerivAt_pow 3 r).const_mul 28) |>.sub_const 16) using 1
    norm_num
    ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 4 + 4) * (x ^ 3 + 4))
      (7 * r ^ 6 + 16 * r ^ 3 + 12 * r ^ 2) r := by
    convert ((hasDerivAt_pow 4 r).add_const (4 : ℝ)).mul
      ((hasDerivAt_pow 3 r).add_const (4 : ℝ)) using 1
    ring
  have hDne : (r ^ 4 + 4) * (r ^ 3 + 4) ≠ 0 := by positivity
  unfold symValueFiveFour symDenFiveFour critFiveFour
  convert hN.div hD hDne using 1
  field_simp [hDne]
  ring

lemma strictMonoOn_critFiveFourRatio : StrictMonoOn critFiveFourRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h7 : a ^ 7 < b ^ 7 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 1008 / b < 1008 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critFiveFourRatio
  linarith

lemma critFiveFour_add_two_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critFiveFour (x + 2) = x * critFiveFourRatio x := by
  unfold critFiveFour critFiveFourRatio
  field_simp [hx]
  ring

lemma critFiveFour_ratio_eq_zero_of_root {r : ℝ} (hr : 2 < r)
    (hroot : critFiveFour r = 0) : critFiveFourRatio (r - 2) = 0 := by
  have hne : r - 2 ≠ 0 := by linarith
  have hmul : (r - 2) * critFiveFourRatio (r - 2) = 0 := by
    calc
      (r - 2) * critFiveFourRatio (r - 2) = critFiveFour (r - 2 + 2) :=
        (critFiveFour_add_two_eq_mul hne).symm
      _ = critFiveFour r := by rw [show r - 2 + 2 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critFiveFour_neg_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critFiveFour r₀ = 0) : critFiveFour r < 0 := by
  have hratio := critFiveFour_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFiveFourRatio (r - 2) < critFiveFourRatio (r₀ - 2) :=
    strictMonoOn_critFiveFourRatio
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFiveFour r = (r - 2) * critFiveFourRatio (r - 2) := by
    calc
      critFiveFour r = critFiveFour (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critFiveFourRatio (r - 2) :=
        critFiveFour_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critFiveFour_pos_of_root_lt {r r₀ : ℝ} (_hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critFiveFour r₀ = 0) : 0 < critFiveFour r := by
  have hratio := critFiveFour_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFiveFourRatio (r₀ - 2) < critFiveFourRatio (r - 2) :=
    strictMonoOn_critFiveFourRatio
      (show r₀ - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 2 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFiveFour r = (r - 2) * critFiveFourRatio (r - 2) := by
    calc
      critFiveFour r = critFiveFour (r - 2 + 2) := by rw [show r - 2 + 2 = r by ring]
      _ = (r - 2) * critFiveFourRatio (r - 2) :=
        critFiveFour_add_two_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma two_lt_of_critFiveFour_eq_zero {r : ℝ} (hr : 2 ≤ r)
    (hroot : critFiveFour r = 0) : 2 < r := by
  by_contra! h
  have heq : r = 2 := le_antisymm h hr
  subst r
  norm_num [critFiveFour] at hroot

/-- `critFiveFour` has at most one root on the closed half-line `r ≥ 2`. -/
lemma critFiveFour_root_unique_on_Ici {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (hroot : critFiveFour r = 0) (hroot₀ : critFiveFour r₀ = 0) : r = r₀ := by
  have hr2 : 2 < r := two_lt_of_critFiveFour_eq_zero hr hroot
  have hr₀2 : 2 < r₀ := two_lt_of_critFiveFour_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critFiveFour_neg_of_lt_root hr2 hr₀2 h hroot₀
    linarith
  · exact h
  · have hpos := critFiveFour_pos_of_root_lt hr2 hr₀2 h hroot₀
    linarith

lemma critFiveFour_maximizerLower_neg : critFiveFour maximizerLower < 0 := by
  norm_num [critFiveFour, maximizerLower]

lemma critFiveFour_maximizerUpper_pos : 0 < critFiveFour maximizerUpper := by
  norm_num [critFiveFour, maximizerUpper]

/-- The critical polynomial has a root in the exact rational interval. -/
lemma exists_critFiveFour_root :
    ∃ r ∈ Ioo maximizerLower maximizerUpper, critFiveFour r = 0 := by
  have hcont : ContinuousOn critFiveFour
      (Icc maximizerLower maximizerUpper) := by
    unfold critFiveFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiveFour maximizerLower)
      (critFiveFour maximizerUpper) := by
    exact ⟨critFiveFour_maximizerLower_neg.le, critFiveFour_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLower, maximizerUpper] :
      maximizerLower ≤ maximizerUpper) hcont hzero
  have hrlow : r ≠ maximizerLower := by
    intro h
    subst r
    exact (ne_of_lt critFiveFour_maximizerLower_neg) hreq
  have hrhigh : r ≠ maximizerUpper := by
    intro h
    subst r
    exact (ne_of_gt critFiveFour_maximizerUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 2`. -/
theorem exists_unique_critFiveFour_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 2 ∧ critFiveFour r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critFiveFour_root
  have hr2 : 2 ≤ r := by
    have hlow : 2 ≤ maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr.1.le
  refine ⟨r, ⟨hr2, hroot⟩, ?_⟩
  intro y hy
  exact critFiveFour_root_unique_on_Ici hy.1 hr2 hy.2 hroot

lemma continuousOn_symValueFiveFour_Ici : ContinuousOn symValueFiveFour (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_symValueFiveFour (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_symValueFiveFour_pos_of_lt_root {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r < r₀) (hroot : critFiveFour r₀ = 0) : 0 < deriv symValueFiveFour r := by
  rw [(hasDerivAt_symValueFiveFour (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFiveFour_neg_of_lt_root hr hr₀ h hroot
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
  have hcoef : -8 * r ^ 2 < 0 := by nlinarith
  have hnum : 0 < -8 * r ^ 2 * critFiveFour r :=
    mul_pos_of_neg_of_neg hcoef hcrit
  exact div_pos hnum (sq_pos_of_pos (symDenFiveFour_pos (by linarith)))

lemma deriv_symValueFiveFour_neg_of_root_lt {r r₀ : ℝ} (hr : 2 < r) (hr₀ : 2 < r₀)
    (h : r₀ < r) (hroot : critFiveFour r₀ = 0) : deriv symValueFiveFour r < 0 := by
  rw [(hasDerivAt_symValueFiveFour (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFiveFour_pos_of_root_lt hr hr₀ h hroot
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
  have hcoef : -8 * r ^ 2 < 0 := by nlinarith
  have hnum : -8 * r ^ 2 * critFiveFour r < 0 :=
    mul_neg_of_neg_of_pos hcoef hcrit
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (symDenFiveFour_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 2`; every other
admissible point has strictly smaller value. -/
theorem exists_symValueFiveFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critFiveFour r₀ = 0 ∧
      IsMaxOn symValueFiveFour (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → symValueFiveFour r < symValueFiveFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiveFour_root
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn symValueFiveFour (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_symValueFiveFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_symValueFiveFour_pos_of_lt_root hr.1 hr₀2 hr.2 hroot
  have hright : StrictAntiOn symValueFiveFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_symValueFiveFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_symValueFiveFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

/-- At a critical point, the symmetric value reduces to `reducedValueFiveFour`. -/
lemma symValueFiveFour_eq_reduced_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiveFour r = 0) :
    symValueFiveFour r = reducedValueFiveFour r := by
  have hD : symDenFiveFour r ≠ 0 := (symDenFiveFour_pos hr).ne'
  have hE : 7 * r ^ 4 + 16 * r + 12 ≠ 0 := by positivity
  unfold symValueFiveFour reducedValueFiveFour
  rw [div_eq_div_iff hD hE]
  unfold symDenFiveFour
  unfold critFiveFour at hroot
  linear_combination 8 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 2`. -/
lemma strictAntiOn_reducedValueFiveFour :
    StrictAntiOn reducedValueFiveFour (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have haD : 0 < 7 * a ^ 4 + 16 * a + 12 := by positivity
  have hbD : 0 < 7 * b ^ 4 + 16 * b + 12 := by positivity
  let K : ℝ := a ^ 3 * b - a ^ 3 + a ^ 2 * b ^ 2 - a ^ 2 * b +
    a * b ^ 3 - a * b ^ 2 - b ^ 3 - 4
  have ha' : 0 ≤ a - 2 := by linarith
  have hb' : 0 ≤ b - 2 := by linarith
  have hK : 0 < K := by
    have hcert : K = (a - 2) ^ 3 * (b - 2) + (a - 2) ^ 3 +
        (a - 2) ^ 2 * (b - 2) ^ 2 + 9 * (a - 2) ^ 2 * (b - 2) +
        8 * (a - 2) ^ 2 + (a - 2) * (b - 2) ^ 3 +
        9 * (a - 2) * (b - 2) ^ 2 + 32 * (a - 2) * (b - 2) +
        24 * (a - 2) + (b - 2) ^ 3 + 8 * (b - 2) ^ 2 +
        24 * (b - 2) + 12 := by
      dsimp [K]
      ring
    rw [hcert]
    positivity
  have hfactor : 0 < (b - a) * K := mul_pos (sub_pos.mpr hab) hK
  have hcert : 7 * (a ^ 4 + 16 * a - 12) * (7 * b ^ 4 + 16 * b + 12) -
      7 * (b ^ 4 + 16 * b - 12) * (7 * a ^ 4 + 16 * a + 12) =
      672 * ((b - a) * K) := by
    dsimp [K]
    ring
  unfold reducedValueFiveFour
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith

lemma symValueFiveFour_maximizerUpper :
    symValueFiveFour maximizerUpper = fiveSymFourWitnessValue := by
  norm_num [symValueFiveFour, symDenFiveFour, maximizerUpper, fiveSymFourWitnessValue]

lemma reducedValueFiveFour_maximizerLower :
    reducedValueFiveFour maximizerLower = fiveSymFourMaxUpperBound := by
  norm_num [reducedValueFiveFour, maximizerLower, fiveSymFourMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_symValueFiveFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critFiveFour r₀ = 0 ∧
      IsMaxOn symValueFiveFour (Set.Ici 2) r₀ ∧
      fiveSymFourWitnessValue < symValueFiveFour r₀ ∧
      symValueFiveFour r₀ < fiveSymFourMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_symValueFiveFour_unique_maximizer
  have hr₀2 : 2 < r₀ := by
    have hlow : 2 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique maximizerUpper
      (by change 2 ≤ maximizerUpper; norm_num [maximizerUpper])
      (ne_of_gt hr₀.2)
    rwa [symValueFiveFour_maximizerUpper] at h
  · calc
      symValueFiveFour r₀ = reducedValueFiveFour r₀ :=
        symValueFiveFour_eq_reduced_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueFiveFour maximizerLower :=
        strictAntiOn_reducedValueFiveFour
          (by change 2 ≤ maximizerLower; norm_num [maximizerLower]) hr₀2.le hr₀.1
      _ = fiveSymFourMaxUpperBound := reducedValueFiveFour_maximizerLower

/-- The symmetric maximum bracket has width below `10⁻⁸`. -/
lemma fiveSymFourMax_bracket_width_lt_1e_8 :
    0 < fiveSymFourMaxUpperBound - fiveSymFourWitnessValue ∧
      fiveSymFourMaxUpperBound - fiveSymFourWitnessValue < 1 / 100000000 := by
  constructor <;> norm_num [fiveSymFourWitnessValue, fiveSymFourMaxUpperBound]

/-- Exact rational absolute-coefficient-sum certificate at the upper root endpoint. -/
lemma coeffSum_fiveQOfFour_maximizerUpper :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 4
      (fiveQOfFour maximizerUpper) a|) = fiveSymFourWitnessValue := by
  rw [coeffSum_fiveQOfFour_of_two_le
    (by norm_num [maximizerUpper] : (2 : ℝ) ≤ maximizerUpper),
    symValueFiveFour_maximizerUpper]

/-- The high-precision exact value lower-bounds every sharp constant with
budget at least five. -/
theorem fiveSymFourWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    fiveSymFourWitnessValue ≤ sharpMenuConstant K 4 := by
  have h := fiveQOfFour_le_sharpMenuConstant hK (r := maximizerUpper)
    (by norm_num [maximizerUpper] : (2 : ℝ) ≤ maximizerUpper)
  rwa [symValueFiveFour_maximizerUpper] at h

lemma fiveSymFourMilestone_lt_witness :
    fiveSymFourMilestone < fiveSymFourWitnessValue := by
  norm_num [fiveSymFourMilestone, fiveSymFourWitnessValue]

/-- A short exact rational lower bound, also valid at every budget at least five. -/
theorem fiveSymFourMilestone_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    fiveSymFourMilestone ≤ sharpMenuConstant K 4 :=
  fiveSymFourMilestone_lt_witness.le.trans (fiveSymFourWitnessValue_le_sharpMenuConstant hK)

/-- The improved lower endpoint and the existing universal cap give a sharp
constant bracket. -/
theorem sharpMenuConstant_five_four_bracket_symmetricMax :
    fiveSymFourWitnessValue ≤ sharpMenuConstant 5 4 ∧
      sharpMenuConstant 5 4 ≤ (8 / 5 : ℝ) :=
  ⟨fiveSymFourWitnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.FiveFourMaxRatioM10.sharpMenuConstant_five_four_le_eight_fifths⟩

/-- The sharp-constant bracket has width below `1/8`. -/
lemma sharpMenuConstant_five_four_bracket_width_lt :
    (8 / 5 : ℝ) - fiveSymFourWitnessValue < 1 / 8 := by
  norm_num [fiveSymFourWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourSymmetricMax
