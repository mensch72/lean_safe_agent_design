import Trial.Rules.RoughCapFourFiveTwoNearOptimal
import Trial.Rules.RoughCapFourSixTwoNearOptimal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classification of the symmetric five-entry exponent-two maximum

For `(1,r,r,r,r)` on `r ≥ 4`, the absolute coefficient sum is
`symValueFiveTwo`. Its derivative is `-8 * critFiveTwo r / (symDenFiveTwo r)^2`.
The shifted critical ratio is strictly increasing, giving a unique global
maximizer. Exact rational endpoint evaluations give a symmetric value bracket
of width below `10⁻¹⁹` and a sharp-constant bracket of width below `2·10⁻¹⁵`.
-/

namespace SafeAgents.Rough.Cap4.FiveSymmetricTwoMax

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The symmetric five-entry menu `(1,r,r,r,r)`. -/
noncomputable def fiveQOfTwo (r : ℝ) : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma fiveQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < fiveQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [fiveQOfTwo, hr]

/-- Common denominator of the exponent-two symmetric coefficients. -/
noncomputable def symDenFiveTwo (r : ℝ) : ℝ := (r ^ 2 + 4) * (r + 4)

/-- Distinguished exponent-two coefficient. -/
noncomputable def symZeroFiveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 8 * r ^ 2 - 4 * r) / symDenFiveTwo r

/-- Common value of the other four exponent-two coefficients. -/
noncomputable def symOtherFiveTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 4) / symDenFiveTwo r

/-- Absolute coefficient sum in the one-positive/four-negative sign regime. -/
noncomputable def symValueFiveTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 12 * r ^ 2 - 12 * r - 16) / symDenFiveTwo r

lemma symDenFiveTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiveTwo r := by
  unfold symDenFiveTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_fiveQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 5) :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) a =
      if a = 0 then symZeroFiveTwo r else symOtherFiveTwo r := by
  fin_cases a <;>
    norm_num [fiveQOfTwo, symZeroFiveTwo, symOtherFiveTwo, symDenFiveTwo,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_five,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 4`, the distinguished coefficient is nonnegative and all four
other coefficients are nonpositive; their absolute sum is `symValueFiveTwo`. -/
lemma coeffSum_fiveQOfTwo_of_four_le {r : ℝ} (hr : 4 ≤ r) :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2
      (fiveQOfTwo r) a|) = symValueFiveTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiveTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 8 * r ^ 2 - 4 * r := by
    rw [show r ^ 3 + 8 * r ^ 2 - 4 * r = r * (r ^ 2 + 8 * r - 4) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 4 ≤ 0 := by
    have hnon : 0 ≤ (r - 4) * (r + 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroFiveTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiveTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) 0 =
      symZeroFiveTwo r := by
    simpa using menuCoeff_fiveQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) 1 =
      symOtherFiveTwo r := by
    simpa using menuCoeff_fiveQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) 2 =
      symOtherFiveTwo r := by
    simpa using menuCoeff_fiveQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) 3 =
      symOtherFiveTwo r := by
    simpa using menuCoeff_fiveQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 5)) 2 (fiveQOfTwo r) 4 =
      symOtherFiveTwo r := by
    simpa using menuCoeff_fiveQOfTwo_apply hr0 4
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueFiveTwo symZeroFiveTwo symOtherFiveTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least five. -/
theorem fiveQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K)
    {r : ℝ} (hr : 4 ≤ r) :
    symValueFiveTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fiveQOfTwo r) (fun a _ => fiveQOfTwo_pos (by linarith) a) h5
  rwa [coeffSum_fiveQOfTwo_of_four_le hr] at hle

/-! ## Classification of the symmetric maximum -/

/-- The derivative polynomial of `symValueFiveTwo`, up to a positive factor. -/
noncomputable def critFiveTwo (r : ℝ) : ℝ :=
  r ^ 4 - 4 * r ^ 3 - 24 * r ^ 2 - 64 * r + 16

/-- After `r = x + 4`, division of `critFiveTwo` by `x` gives this strictly
increasing ratio on `x > 0`. -/
noncomputable def critFiveTwoRatio (x : ℝ) : ℝ :=
  x ^ 3 + 12 * x ^ 2 + 24 * x - 192 - 624 / x

/-- Reduced value at a critical point. -/
noncomputable def reducedValueFiveTwo (r : ℝ) : ℝ :=
  3 * (r ^ 2 + 8 * r - 4) / (3 * r ^ 2 + 8 * r + 4)

/-- A rational lower endpoint for the unique maximizer. -/
noncomputable def maximizerLower : ℝ := 79806506755559993 / 10000000000000000

/-- A rational upper endpoint for the unique maximizer. -/
noncomputable def maximizerUpper : ℝ := 7980650675555999301 / 1000000000000000000

/-- Exact value at `maximizerUpper`, and hence a lower bound for the maximum. -/
noncomputable def fiveSymTwoWitnessValue : ℝ :=
  1160815522331346979884673369597068889008243990011126467901 / 810979651498223544548997437015368980200243990011126467901

/-- Exact reduced value at `maximizerLower`, an upper bound for the maximum. -/
noncomputable def fiveSymTwoMaxUpperBound : ℝ :=
  37060797182910126720899457066480147 / 25891756102020527840899457066480147

lemma maximizer_interval_width :
    maximizerUpper - maximizerLower = 1 / 1000000000000000000 := by
  norm_num [maximizerUpper, maximizerLower]

lemma hasDerivAt_symValueFiveTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt symValueFiveTwo
      (-8 * critFiveTwo r / (symDenFiveTwo r) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 3 + 12 * x ^ 2 - 12 * x - 16)
      (3 * r ^ 2 + 24 * r - 12) r := by
    convert (((hasDerivAt_pow 3 r).add ((hasDerivAt_pow 2 r).const_mul 12)).sub
      ((hasDerivAt_id r).const_mul 12) |>.sub_const 16) using 1 <;> norm_num
    ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 4) * (x + 4))
      (3 * r ^ 2 + 8 * r + 4) r := by
    convert ((hasDerivAt_pow 2 r).add_const (4 : ℝ)).mul
      ((hasDerivAt_id r).add_const (4 : ℝ)) using 1
    · ext x
      simp only [Pi.mul_apply]
      simp
    · simp
      ring
  have hDne : (r ^ 2 + 4) * (r + 4) ≠ 0 := by positivity
  unfold symValueFiveTwo symDenFiveTwo critFiveTwo
  convert hN.div hD hDne using 1
  field_simp [hDne]
  ring

lemma strictMonoOn_critFiveTwoRatio : StrictMonoOn critFiveTwoRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 624 / b < 624 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critFiveTwoRatio
  linarith

lemma critFiveTwo_add_four_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critFiveTwo (x + 4) = x * critFiveTwoRatio x := by
  unfold critFiveTwo critFiveTwoRatio
  field_simp [hx]
  ring

lemma critFiveTwo_ratio_eq_zero_of_root {r : ℝ} (hr : 4 < r)
    (hroot : critFiveTwo r = 0) : critFiveTwoRatio (r - 4) = 0 := by
  have hne : r - 4 ≠ 0 := by linarith
  have hmul : (r - 4) * critFiveTwoRatio (r - 4) = 0 := by
    calc
      (r - 4) * critFiveTwoRatio (r - 4) = critFiveTwo (r - 4 + 4) :=
        (critFiveTwo_add_four_eq_mul hne).symm
      _ = critFiveTwo r := by rw [show r - 4 + 4 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critFiveTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r < r₀) (hroot : critFiveTwo r₀ = 0) : critFiveTwo r < 0 := by
  have hratio := critFiveTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFiveTwoRatio (r - 4) < critFiveTwoRatio (r₀ - 4) :=
    strictMonoOn_critFiveTwoRatio
      (show r - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFiveTwo r = (r - 4) * critFiveTwoRatio (r - 4) := by
    calc
      critFiveTwo r = critFiveTwo (r - 4 + 4) := by rw [show r - 4 + 4 = r by ring]
      _ = (r - 4) * critFiveTwoRatio (r - 4) :=
        critFiveTwo_add_four_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critFiveTwo_pos_of_root_lt {r r₀ : ℝ} (_hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r₀ < r) (hroot : critFiveTwo r₀ = 0) : 0 < critFiveTwo r := by
  have hratio := critFiveTwo_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critFiveTwoRatio (r₀ - 4) < critFiveTwoRatio (r - 4) :=
    strictMonoOn_critFiveTwoRatio
      (show r₀ - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 4 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critFiveTwo r = (r - 4) * critFiveTwoRatio (r - 4) := by
    calc
      critFiveTwo r = critFiveTwo (r - 4 + 4) := by rw [show r - 4 + 4 = r by ring]
      _ = (r - 4) * critFiveTwoRatio (r - 4) :=
        critFiveTwo_add_four_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma four_lt_of_critFiveTwo_eq_zero {r : ℝ} (hr : 4 ≤ r)
    (hroot : critFiveTwo r = 0) : 4 < r := by
  by_contra! h
  have heq : r = 4 := le_antisymm h hr
  subst r
  norm_num [critFiveTwo] at hroot

/-- `critFiveTwo` has at most one root on the closed half-line `r ≥ 4`. -/
lemma critFiveTwo_root_unique_on_Ici {r r₀ : ℝ} (hr : 4 ≤ r) (hr₀ : 4 ≤ r₀)
    (hroot : critFiveTwo r = 0) (hroot₀ : critFiveTwo r₀ = 0) : r = r₀ := by
  have hr4 : 4 < r := four_lt_of_critFiveTwo_eq_zero hr hroot
  have hr₀4 : 4 < r₀ := four_lt_of_critFiveTwo_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critFiveTwo_neg_of_lt_root hr4 hr₀4 h hroot₀
    linarith
  · exact h
  · have hpos := critFiveTwo_pos_of_root_lt hr4 hr₀4 h hroot₀
    linarith

lemma critFiveTwo_maximizerLower_neg : critFiveTwo maximizerLower < 0 := by
  norm_num [critFiveTwo, maximizerLower]

lemma critFiveTwo_maximizerUpper_pos : 0 < critFiveTwo maximizerUpper := by
  norm_num [critFiveTwo, maximizerUpper]

/-- The critical polynomial has a root in the exact rational interval. -/
lemma exists_critFiveTwo_root :
    ∃ r ∈ Ioo maximizerLower maximizerUpper, critFiveTwo r = 0 := by
  have hcont : ContinuousOn critFiveTwo
      (Icc maximizerLower maximizerUpper) := by
    unfold critFiveTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiveTwo maximizerLower)
      (critFiveTwo maximizerUpper) := by
    exact ⟨critFiveTwo_maximizerLower_neg.le, critFiveTwo_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLower, maximizerUpper] :
      maximizerLower ≤ maximizerUpper) hcont hzero
  have hrlow : r ≠ maximizerLower := by
    intro h
    subst r
    exact (ne_of_lt critFiveTwo_maximizerLower_neg) hreq
  have hrhigh : r ≠ maximizerUpper := by
    intro h
    subst r
    exact (ne_of_gt critFiveTwo_maximizerUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 4`. -/
theorem exists_unique_critFiveTwo_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 4 ∧ critFiveTwo r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critFiveTwo_root
  have hr4 : 4 ≤ r := by
    have hlow : 4 ≤ maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr.1.le
  refine ⟨r, ⟨hr4, hroot⟩, ?_⟩
  intro y hy
  exact critFiveTwo_root_unique_on_Ici hy.1 hr4 hy.2 hroot

lemma continuousOn_symValueFiveTwo_Ici : ContinuousOn symValueFiveTwo (Set.Ici 4) := by
  intro r hr
  change 4 ≤ r at hr
  exact (hasDerivAt_symValueFiveTwo (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_symValueFiveTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r < r₀) (hroot : critFiveTwo r₀ = 0) : 0 < deriv symValueFiveTwo r := by
  rw [(hasDerivAt_symValueFiveTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFiveTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -8 * critFiveTwo r := by nlinarith
  exact div_pos hnum (sq_pos_of_pos (symDenFiveTwo_pos (by linarith)))

lemma deriv_symValueFiveTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 4 < r) (hr₀ : 4 < r₀)
    (h : r₀ < r) (hroot : critFiveTwo r₀ = 0) : deriv symValueFiveTwo r < 0 := by
  rw [(hasDerivAt_symValueFiveTwo (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critFiveTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -8 * critFiveTwo r < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (symDenFiveTwo_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 4`; every other
admissible point has strictly smaller value. -/
theorem exists_symValueFiveTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critFiveTwo r₀ = 0 ∧
      IsMaxOn symValueFiveTwo (Set.Ici 4) r₀ ∧
      ∀ r ∈ Set.Ici 4, r ≠ r₀ → symValueFiveTwo r < symValueFiveTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiveTwo_root
  have hr₀4 : 4 < r₀ := by
    have hlow : 4 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  have hleft : StrictMonoOn symValueFiveTwo (Icc 4 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 4 r₀)
    · exact continuousOn_symValueFiveTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_symValueFiveTwo_pos_of_lt_root hr.1 hr₀4 hr.2 hroot
  have hright : StrictAntiOn symValueFiveTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_symValueFiveTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 4 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_symValueFiveTwo_neg_of_root_lt (by linarith) hr₀4 hr hroot
  have hroot_left : r₀ ∈ Icc 4 r₀ := ⟨hr₀4.le, le_rfl⟩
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

/-- At a critical point, the symmetric value reduces to `reducedValueFiveTwo`. -/
lemma symValueFiveTwo_eq_reduced_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiveTwo r = 0) :
    symValueFiveTwo r = reducedValueFiveTwo r := by
  have hD : symDenFiveTwo r ≠ 0 := (symDenFiveTwo_pos hr).ne'
  have hE : 3 * r ^ 2 + 8 * r + 4 ≠ 0 := by positivity
  unfold symValueFiveTwo reducedValueFiveTwo
  rw [div_eq_div_iff hD hE]
  unfold symDenFiveTwo
  unfold critFiveTwo at hroot
  linear_combination 8 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 4`. -/
lemma strictAntiOn_reducedValueFiveTwo :
    StrictAntiOn reducedValueFiveTwo (Set.Ici 4) := by
  intro a ha b hb hab
  change 4 ≤ a at ha
  change 4 ≤ b at hb
  have haD : 0 < 3 * a ^ 2 + 8 * a + 4 := by positivity
  have hbD : 0 < 3 * b ^ 2 + 8 * b + 4 := by positivity
  have hprod : 0 < a * b - a - b - 4 := by
    have hnon : 0 ≤ (a - 4) * (b - 4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hfactor : 0 < (b - a) * (a * b - a - b - 4) :=
    mul_pos (sub_pos.mpr hab) hprod
  unfold reducedValueFiveTwo
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma symValueFiveTwo_maximizerUpper :
    symValueFiveTwo maximizerUpper = fiveSymTwoWitnessValue := by
  norm_num [symValueFiveTwo, symDenFiveTwo, maximizerUpper, fiveSymTwoWitnessValue]

lemma reducedValueFiveTwo_maximizerLower :
    reducedValueFiveTwo maximizerLower = fiveSymTwoMaxUpperBound := by
  norm_num [reducedValueFiveTwo, maximizerLower, fiveSymTwoMaxUpperBound]

/-- The exact rational bracket has width below `10⁻¹⁹`. -/
lemma symmetric_max_bracket_certificates :
    fiveSymTwoWitnessValue < fiveSymTwoMaxUpperBound ∧
      fiveSymTwoMaxUpperBound - fiveSymTwoWitnessValue =
        97497317633107802421929551405366794311982963020650774880000000000000000 /
          20997687340293610562995225899343459252748725150409855601986275805730584535085048978649261447 := by
  norm_num [fiveSymTwoWitnessValue, fiveSymTwoMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_symValueFiveTwo_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLower maximizerUpper,
      critFiveTwo r₀ = 0 ∧
      IsMaxOn symValueFiveTwo (Set.Ici 4) r₀ ∧
      fiveSymTwoWitnessValue < symValueFiveTwo r₀ ∧
      symValueFiveTwo r₀ < fiveSymTwoMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_symValueFiveTwo_unique_maximizer
  have hr₀4 : 4 < r₀ := by
    have hlow : 4 < maximizerLower := by norm_num [maximizerLower]
    exact hlow.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique maximizerUpper
      (by change 4 ≤ maximizerUpper; norm_num [maximizerUpper])
      (ne_of_gt hr₀.2)
    rwa [symValueFiveTwo_maximizerUpper] at h
  · calc
      symValueFiveTwo r₀ = reducedValueFiveTwo r₀ :=
        symValueFiveTwo_eq_reduced_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueFiveTwo maximizerLower :=
        strictAntiOn_reducedValueFiveTwo
          (by change 4 ≤ maximizerLower; norm_num [maximizerLower]) hr₀4.le hr₀.1
      _ = fiveSymTwoMaxUpperBound := reducedValueFiveTwo_maximizerLower

/-- Exact rational absolute-coefficient-sum certificate at the upper root endpoint. -/
lemma coeffSum_fiveQOfTwo_maximizerUpper :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2
      (fiveQOfTwo maximizerUpper) a|) = fiveSymTwoWitnessValue := by
  rw [coeffSum_fiveQOfTwo_of_four_le
    (by norm_num [maximizerUpper] : (4 : ℝ) ≤ maximizerUpper),
    symValueFiveTwo_maximizerUpper]

/-- The high-precision exact value lower-bounds every sharp constant with
budget at least five. -/
theorem fiveSymTwoWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    fiveSymTwoWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := fiveQOfTwo_le_sharpMenuConstant hK (r := maximizerUpper)
    (by norm_num [maximizerUpper] : (4 : ℝ) ≤ maximizerUpper)
  rwa [symValueFiveTwo_maximizerUpper] at h

/-- The new witness strictly improves the previous `399/50` witness. -/
lemma oldFiveWitness_lt_fiveSymTwoWitnessValue :
    (145071799 / 101351399 : ℝ) < fiveSymTwoWitnessValue ∧
      fiveSymTwoWitnessValue - 145071799 / 101351399 =
        173957423053856802832498229593916475051117546372781119600 / 82193922239877402254779714288922030644498028528969693087694943499 := by
  norm_num [fiveSymTwoWitnessValue]

/-- The symmetric maximum bracket has width below `10⁻¹⁹`. -/
lemma fiveSymTwoMax_bracket_width_lt_1e_19 :
    fiveSymTwoMaxUpperBound - fiveSymTwoWitnessValue <
      1 / 10000000000000000000 := by
  norm_num [fiveSymTwoWitnessValue, fiveSymTwoMaxUpperBound]

/-- The improved lower endpoint and the existing universal cap give a sharp
constant bracket. -/
theorem sharpMenuConstant_five_two_bracket_symmetricMax :
    fiveSymTwoWitnessValue ≤ sharpMenuConstant 5 2 ∧
      sharpMenuConstant 5 2 ≤ (11182612598799 / 7812500000000 : ℝ) :=
  ⟨fiveSymTwoWitnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9.sharpMenuConstant_five_two_le_nearOptimal⟩

/-- Exact width of the improved sharp-constant bracket. -/
lemma sharpMenuConstant_five_two_bracket_width_symmetricMax :
    (11182612598799 / 7812500000000 : ℝ) - fiveSymTwoWitnessValue =
      8645091902879555324934404034648590278417663292764650899 / 6335778527329871441789042476682570157814406171961925530476562500000000 := by
  norm_num [fiveSymTwoWitnessValue]

/-- The improved sharp-constant bracket has width below `2·10⁻¹⁵`. -/
lemma sharpMenuConstant_five_two_bracket_width_lt_2e_15 :
    (11182612598799 / 7812500000000 : ℝ) - fiveSymTwoWitnessValue <
      2 / 1000000000000000 := by
  norm_num [fiveSymTwoWitnessValue]

/-- The latest six-entry witness and the near-optimal five-entry cap give an
improved explicit five-versus-`K` separation gap. -/
theorem separation_gap_le_sharpConstant_sub_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    (SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.nearWitnessValue -
      11182612598799 / 7812500000000 : ℝ) ≤
        sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  have h5 := SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9.sharpMenuConstant_five_two_le_nearOptimal
  have h6 := SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.nearWitnessValue_le_sharpMenuConstant hK
  linarith

/-- This gap strictly improves the gap obtained with the older six-entry
`sharpWitnessValue`. -/
lemma previous_separation_gap_lt_symmetricMax :
    (3337177539937684145551249144969687979 /
      65832444868305649978696710937500000000 : ℝ) <
    SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.nearWitnessValue -
      11182612598799 / 7812500000000 := by
  have h := SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.sharpWitnessValue_lt_nearWitnessValue
  rw [← SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9.separation_gap_nearOptimal_certificate.1]
  linarith

end SafeAgents.Rough.Cap4.FiveSymmetricTwoMax
