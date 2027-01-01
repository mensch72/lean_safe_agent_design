import Trial.Rules.RoughCapThreeTwoLevelFour

/-!
# The exact exponent-four two-negative sign case on two-level menus

For `X ≥ 0`, the scalar function obtained from the two equal reciprocal
ratios is
`scalarFour X = 4 / (1 + X^4 / 8) - 3 / (1 + X^3 / 4)`.
On `(1, r, r)`, the positive coefficient is `scalarFour (2 / r)`, and in
the sign regime `r ≥ 2` the one-positive/two-negative absolute coefficient
sum is exactly `caseCapFour r = 2 * scalarFour (2 / r) - 1`.

We prove that this case cap is exactly the classified function `fFour`.
A rational root interval of width `10⁻⁸`, together with the already proved
monotonicity of the numerator and denominator of `fFour`, gives an exact
rational upper value certificate within `10⁻⁶` of `witnessFourValue`.
-/

namespace SafeAgents.Rough.Cap3.ExactCaseFour.M10

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.TwoLevelFourM2

/-- The scalar positive-coefficient function for two equal reciprocal ratios. -/
noncomputable def scalarFour (X : ℝ) : ℝ :=
  4 / (1 + X ^ 4 / 8) - 3 / (1 + X ^ 3 / 4)

/-- The exact one-positive/two-negative sign-case value on `(1, r, r)`. -/
noncomputable def caseCapFour (r : ℝ) : ℝ := 2 * scalarFour (2 / r) - 1

/-- The numerator of the derivative of `scalarFour`, up to a positive factor. -/
noncomputable def scalarCritFour (X : ℝ) : ℝ :=
  9 * X ^ 8 - 32 * X ^ 7 - 112 * X ^ 4 - 512 * X + 576

/-- The exact sign-case cap is the already classified two-level function. -/
lemma caseCapFour_eq_fFour {r : ℝ} (hr : 0 < r) :
    caseCapFour r = fFour r := by
  have hr₃ : 0 < r ^ 3 + 4 := by positivity
  have hr₄ : 0 < r ^ 4 + 8 := by positivity
  have hD : 0 < (r ^ 3 + 2) * (r ^ 4 + 2) := by positivity
  unfold caseCapFour scalarFour fFour
  field_simp [hr.ne', hr₃.ne', hr₄.ne', hD.ne']
  ring

/-- The positive coefficient on `(1, r, r)` is exactly `scalarFour (2/r)`. -/
lemma twoLevel_positive_eq_scalarFour {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 4 (twoLevelQ r) 0 =
      scalarFour (2 / r) := by
  rw [menuCoeff_four_twoLevel_apply hr]
  simp only [ite_true]
  have hr₃ : 0 < r ^ 3 + 4 := by positivity
  have hr₄ : 0 < r ^ 4 + 8 := by positivity
  unfold scalarFour
  field_simp [hr.ne', hr₃.ne', hr₄.ne']
  ring

/-- In the two-level sign regime, the sign-case expression has zero slack. -/
lemma twoLevel_signCaseFour_eq_sum_abs {r : ℝ} (hr : 2 ≤ r) :
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 4 (twoLevelQ r) 0 - 1 =
    ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (twoLevelQ r) a| := by
  calc
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 4 (twoLevelQ r) 0 - 1 =
        caseCapFour r := by
      rw [twoLevel_positive_eq_scalarFour (by linarith : 0 < r)]
      rfl
    _ = fFour r := caseCapFour_eq_fFour (by linarith)
    _ = _ := (sum_abs_menuCoeff_four_twoLevel_of_two_le hr).symm

/-- The scalar and two-level critical polynomials agree after `X = 2/r`. -/
lemma scalarCritFour_two_div {r : ℝ} (hr : 0 < r) :
    scalarCritFour (2 / r) = 64 * critFour r / r ^ 8 := by
  unfold scalarCritFour critFour
  field_simp [hr.ne']
  ring

/-! ## A sharper rational maximizer interval -/

/-- A rational lower endpoint for the exponent-four maximizer. -/
noncomputable def fourLower : ℝ := 107309269 / 50000000

/-- A rational upper endpoint for the exponent-four maximizer. -/
noncomputable def fourUpper : ℝ := 214618539 / 100000000

/-- The exact rational upper value certificate obtained from the endpoint
numerator and denominator. -/
noncomputable def caseFourMaxUpper : ℝ :=
  36436460664726256311259362573118112138280149266421760006179 /
    27593853083595634765205297942333164975702253398543530110592

lemma four_interval_width : fourUpper - fourLower = 1 / 100000000 := by
  norm_num [fourUpper, fourLower]

/-- Exact negative sign certificate at the new lower endpoint. -/
lemma critFour_fourLower_neg : critFour fourLower < 0 := by
  norm_num [critFour, fourLower]

/-- Exact positive sign certificate at the new upper endpoint. -/
lemma critFour_fourUpper_pos : 0 < critFour fourUpper := by
  norm_num [critFour, fourUpper]

/-- The old unique maximizer lies in the sharper rational interval. -/
theorem exists_fFour_unique_maximizer_sharpInterval :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      critFour r₀ = 0 ∧
      IsMaxOn fFour (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fFour r < fFour r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFour_unique_maximizer
  have hr₀2 : 2 ≤ r₀ :=
    (by norm_num [maximizerLowerFour] : 2 ≤ maximizerLowerFour).trans hr₀.1.le
  have hlow : fourLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critFour_fourLower_neg) hroot
    · have hpos := critFour_pos_of_root_lt (r := fourLower) (r₀ := r₀)
        (by norm_num [fourLower]) hr₀2 hlt hroot
      linarith [critFour_fourLower_neg]
  have hhigh : r₀ < fourUpper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critFour fourUpper = 0 := by rwa [heq]
      exact (ne_of_gt critFour_fourUpper_pos) hz
    · have hneg := critFour_neg_of_lt_root (r := fourUpper) (r₀ := r₀)
        (by norm_num [fourUpper]) hr₀2 hlt hroot
      linarith [critFour_fourUpper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-! ## Exact case-cap maximizer and value certificate -/

/-- At the certified maximizer, the exact case cap, the scalar critical
equation, and the original menu coefficient sum all agree with `fFour`. -/
theorem exists_exact_caseFour_maximizer :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      critFour r₀ = 0 ∧
      IsMaxOn caseCapFour (Set.Ici 2) r₀ ∧
      caseCapFour r₀ = fFour r₀ ∧
      scalarCritFour (2 / r₀) = 0 ∧
      2 * menuCoeff (Finset.univ : Finset (Fin 3)) 4 (twoLevelQ r₀) 0 - 1 =
        fFour r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, _hunique⟩ :=
    exists_fFour_unique_maximizer_sharpInterval
  have hr₀2 : 2 ≤ r₀ :=
    (by norm_num [fourLower] : 2 ≤ fourLower).trans hr₀.1.le
  have hr₀pos : 0 < r₀ := by linarith
  rw [isMaxOn_iff] at hmax
  have hmaxCase : IsMaxOn caseCapFour (Set.Ici 2) r₀ := by
    rw [isMaxOn_iff]
    intro r hr
    have hr2 : 2 ≤ r := hr
    have hrpos : 0 < r := by linarith
    rw [caseCapFour_eq_fFour hrpos, caseCapFour_eq_fFour hr₀pos]
    exact hmax r hr
  refine ⟨r₀, hr₀, hroot, hmaxCase, caseCapFour_eq_fFour hr₀pos, ?_, ?_⟩
  · rw [scalarCritFour_two_div hr₀pos, hroot]
    norm_num
  · rw [twoLevel_signCaseFour_eq_sum_abs hr₀2,
      sum_abs_menuCoeff_four_twoLevel_of_two_le hr₀2]

/-- Evaluation of the endpoint numerator/denominator bound is the stated
exact rational certificate. -/
lemma fFourNum_fourUpper_div_fFourDen_fourLower :
    fFourNum fourUpper / fFourDen fourLower = caseFourMaxUpper := by
  norm_num [fFourNum, fFourDen, fourUpper, fourLower, caseFourMaxUpper]

lemma witnessFourValue_lt_caseFourMaxUpper :
    witnessFourValue < caseFourMaxUpper := by
  norm_num [witnessFourValue, caseFourMaxUpper]

/-- The exact rational upper certificate is less than `10⁻⁶` above the
existing exponent-four two-level witness. -/
lemma caseFourMaxUpper_sub_witnessFourValue_lt :
    caseFourMaxUpper - witnessFourValue < 1 / 1000000 := by
  norm_num [witnessFourValue, caseFourMaxUpper]

lemma abs_caseFourMaxUpper_sub_witnessFourValue_lt :
    |caseFourMaxUpper - witnessFourValue| < 1 / 1000000 := by
  rw [abs_of_pos (sub_pos.mpr witnessFourValue_lt_caseFourMaxUpper)]
  exact caseFourMaxUpper_sub_witnessFourValue_lt

/-- Rational bounds for the unique maximum of the exact exponent-four case
cap.  The lower endpoint is the original exact menu witness. -/
theorem exists_caseCapFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      critFour r₀ = 0 ∧
      IsMaxOn caseCapFour (Set.Ici 2) r₀ ∧
      witnessFourValue < caseCapFour r₀ ∧
      caseCapFour r₀ ≤ caseFourMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fFour_unique_maximizer_sharpInterval
  have hr₀2 : 2 ≤ r₀ :=
    (by norm_num [fourLower] : 2 ≤ fourLower).trans hr₀.1.le
  have hr₀pos : 0 < r₀ := by linarith
  rw [isMaxOn_iff] at hmax
  have hmaxCase : IsMaxOn caseCapFour (Set.Ici 2) r₀ := by
    rw [isMaxOn_iff]
    intro r hr
    have hr2 : 2 ≤ r := hr
    have hrpos : 0 < r := by linarith
    rw [caseCapFour_eq_fFour hrpos, caseCapFour_eq_fFour hr₀pos]
    exact hmax r hr
  have hlower : witnessFourValue < caseCapFour r₀ := by
    rw [caseCapFour_eq_fFour hr₀pos]
    have hr₀w : r₀ < witnessFour :=
      hr₀.2.trans (by norm_num [fourUpper, witnessFour])
    have hw2 : 2 ≤ witnessFour := by norm_num [witnessFour]
    have h := hunique witnessFour hw2 (ne_of_gt hr₀w)
    rwa [fFour_witnessFour] at h
  have hN : fFourNum r₀ ≤ fFourNum fourUpper :=
    fFourNum_strictMonoOn.monotoneOn
      (show r₀ ∈ Set.Ici (2 : ℝ) from hr₀2)
      (show fourUpper ∈ Set.Ici (2 : ℝ) from
        Set.mem_Ici.mpr (by norm_num [fourUpper])) hr₀.2.le
  have hD : fFourDen fourLower ≤ fFourDen r₀ :=
    fFourDen_mono (by norm_num [fourLower]) hr₀.1.le
  have hDr : 0 < fFourDen r₀ := fFourDen_pos hr₀pos
  have hDl : 0 < fFourDen fourLower :=
    fFourDen_pos (by norm_num [fourLower])
  have hNu : 0 ≤ fFourNum fourUpper := by
    norm_num [fFourNum, fourUpper]
  have hupper : caseCapFour r₀ ≤ caseFourMaxUpper := by
    rw [caseCapFour_eq_fFour hr₀pos]
    calc
      fFour r₀ = fFourNum r₀ / fFourDen r₀ := rfl
      _ ≤ fFourNum fourUpper / fFourDen fourLower :=
        (div_le_div_iff₀ hDr hDl).2 (mul_le_mul hN hD hDl.le hNu)
      _ = caseFourMaxUpper := fFourNum_fourUpper_div_fFourDen_fourLower
  exact ⟨r₀, hr₀, hroot, hmaxCase, hlower, hupper⟩

/-- The maximum of the exact two-negative case cap is within `10⁻⁶` of the
existing rational exponent-four two-level witness. -/
theorem exists_caseCapFour_maximizer_within_witness :
    ∃ r₀ ∈ Ioo fourLower fourUpper,
      critFour r₀ = 0 ∧
      IsMaxOn caseCapFour (Set.Ici 2) r₀ ∧
      |caseCapFour r₀ - witnessFourValue| < 1 / 1000000 := by
  obtain ⟨r₀, hr₀, hroot, hmax, hlower, hupper⟩ :=
    exists_caseCapFour_maximizer_value_bounds
  refine ⟨r₀, hr₀, hroot, hmax, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hlower)]
  have hgap := caseFourMaxUpper_sub_witnessFourValue_lt
  linarith

end SafeAgents.Rough.Cap3.ExactCaseFour.M10
