import Trial.Rules.RoughCapThreeTwoLevelMaxTwo
import Trial.Rules.RoughCapThreeTwoLevelClass
import Trial.Rules.RoughCapThreeBetterLowerTwo
import Trial.Rules.RoughCapThreeThreeDistinctLower

/-!
# Sharper rational bounds for the two-level maximizers and maxima

The previous exponent-two root interval has width `10⁻¹⁰`, and the previous
exponent-three root interval has width `10⁻⁶`.  Here both are localized to
intervals of width `10⁻¹⁴` by exact sign certificates for the critical
polynomials.  The reduced critical-value functions then give correspondingly
sharper upper bounds for the maxima, while evaluation at the new upper root
endpoints gives improved lower bounds.  All evaluations are exact rational
certificates for the original `menuCoeff` sum.
-/

namespace SafeAgents.Rough.Cap3.MaxValueBoundsM10

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.TwoLevelClass
open SafeAgents.Rough.Cap3.TwoLevelMaxTwoM8
open SafeAgents.Rough.Cap3.TwoLevelClassM8

/-! ## Exponent two: root interval of width `10⁻¹⁴` -/

/-- A sharper rational lower endpoint for the exponent-two maximizer. -/
noncomputable def twoLower : ℝ := 629430069995669 / 100000000000000

/-- A sharper rational upper endpoint for the exponent-two maximizer. -/
noncomputable def twoUpper : ℝ := 629430069995670 / 100000000000000

/-- The exact exponent-two coefficient sum at `twoUpper`. -/
noncomputable def twoWitnessValue : ℝ :=
  445312521678028296030537191053318187817263 /
    345194042071780281793009691493318187817263

/-- A sharper rational upper bound for the exponent-two two-level maximum. -/
noncomputable def twoMaxUpper : ℝ :=
  1883862723039061130201036272683 / 1460318667042525930201036272683

/-- The best previous three-distinct exponent-two value. -/
noncomputable def bestThreeDistinctTwoValue : ℝ :=
  825545763871411145353738875849 / 639940413245443375092182211751

lemma two_interval_width : twoUpper - twoLower = 1 / 100000000000000 := by
  norm_num [twoUpper, twoLower]

lemma oldTwoMaximizerLower_lt_twoLower :
    twoMaximizerLower < twoLower := by
  norm_num [twoMaximizerLower, twoLower]

lemma twoUpper_lt_oldTwoMaximizerUpper :
    twoUpper < twoMaximizerUpper := by
  norm_num [twoMaximizerUpper, twoUpper]

/-- Exact negative sign certificate at the new lower endpoint. -/
lemma critTwo_twoLower_neg : critTwo twoLower < 0 := by
  norm_num [critTwo, twoLower]

/-- Exact positive sign certificate at the new upper endpoint. -/
lemma critTwo_twoUpper_pos : 0 < critTwo twoUpper := by
  norm_num [critTwo, twoUpper]

/-- The old unique maximizer in fact lies in the sharper interval. -/
theorem exists_fTwo_unique_maximizer_sharpInterval :
    ∃ r₀ ∈ Ioo twoLower twoUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → fTwo r < fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_fTwo_unique_maximizer
  have hr₀3 : 3 < r₀ :=
    (by norm_num [twoMaximizerLower] : 3 < twoMaximizerLower).trans hr₀.1
  have hlow : twoLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt critTwo_twoLower_neg) hroot
    · have hpos := critTwo_pos_of_root_lt (r := twoLower) (r₀ := r₀)
        (by norm_num [twoLower]) hr₀3 hlt hroot
      linarith [critTwo_twoLower_neg]
  have hhigh : r₀ < twoUpper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : critTwo twoUpper = 0 := by rwa [heq]
      exact (ne_of_gt critTwo_twoUpper_pos) hz
    · have hneg := critTwo_neg_of_lt_root (r := twoUpper) (r₀ := r₀)
        (by norm_num [twoUpper]) hr₀3 hlt hroot
      linarith [critTwo_twoUpper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- Exact evaluation of the reduced rational function at `twoUpper`. -/
lemma fTwo_twoUpper : fTwo twoUpper = twoWitnessValue := by
  norm_num [fTwo, twoUpper, twoWitnessValue]

/-- Exact evaluation of the critical-value function at `twoLower`. -/
lemma gTwo_twoLower : gTwo twoLower = twoMaxUpper := by
  norm_num [gTwo, twoLower, twoMaxUpper]

lemma oldTwoWitnessValue_lt_twoWitnessValue :
    twoLevelTwoWitnessValue < twoWitnessValue := by
  norm_num [twoLevelTwoWitnessValue, twoWitnessValue]

lemma twoMaxUpper_lt_oldTwoMaxUpper :
    twoMaxUpper < twoLevelTwoMaxUpperBound := by
  norm_num [twoMaxUpper, twoLevelTwoMaxUpperBound]

lemma twoWitnessValue_lt_twoMaxUpper :
    twoWitnessValue < twoMaxUpper := by
  norm_num [twoWitnessValue, twoMaxUpper]

/-- Sharper rational bounds for the unique exponent-two maximum. -/
theorem exists_fTwo_sharp_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo twoLower twoUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      twoWitnessValue < fTwo r₀ ∧
      fTwo r₀ ≤ twoMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_sharpInterval
  have hr₀3 : 3 < r₀ := (by norm_num [twoLower] : 3 < twoLower).trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique twoUpper
      (by change 3 ≤ twoUpper; norm_num [twoUpper]) (ne_of_gt hr₀.2)
    rwa [fTwo_twoUpper] at h
  · calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ ≤ gTwo twoLower :=
        strictAntiOn_gTwo.antitoneOn (by norm_num [twoLower] : 3 ≤ twoLower)
          hr₀3.le hr₀.1.le
      _ = twoMaxUpper := gTwo_twoLower

/-- Exact rational certificate for the original exponent-two `menuCoeff` sum. -/
lemma sum_abs_menuCoeff_twoLevel_two_sharpUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ twoUpper) a|) =
        twoWitnessValue := by
  rw [← fTwo_eq_sum_abs (by norm_num [twoUpper]), fTwo_twoUpper]

/-- The new exact endpoint value lower-bounds every sharp constant with `K ≥ 3`. -/
theorem twoWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    twoWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevel_two_le_sharpMenuConstant
    hK (r := twoUpper) (by norm_num [twoUpper])
  change fTwo twoUpper ≤ sharpMenuConstant K 2 at h
  rwa [fTwo_twoUpper] at h

lemma bestThreeDistinctTwoValue_lt_twoWitnessValue :
    bestThreeDistinctTwoValue < twoWitnessValue := by
  norm_num [bestThreeDistinctTwoValue, twoWitnessValue]

/-- The previous best three-distinct sum is strictly below the new endpoint sum. -/
lemma bestThreeDistinctTwo_sum_lt_twoWitnessValue :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      SafeAgents.Rough.Cap3.BetterLowerTwo.witnessQ a|) < twoWitnessValue := by
  rw [SafeAgents.Rough.Cap3.BetterLowerTwo.witness_coeffSum]
  exact bestThreeDistinctTwoValue_lt_twoWitnessValue

/-- Strictly improves the previous three-distinct lower bound at every `K ≥ 3`. -/
theorem bestThreeDistinctTwoValue_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    bestThreeDistinctTwoValue < sharpMenuConstant K 2 :=
  bestThreeDistinctTwoValue_lt_twoWitnessValue.trans_le
    (twoWitnessValue_le_sharpMenuConstant hK)

/-! ## Exponent three: root interval of width `10⁻¹⁴` -/

/-- A sharper rational lower endpoint for the exponent-three maximizer. -/
noncomputable def threeLower : ℝ := 293392467781462 / 100000000000000

/-- A sharper rational upper endpoint for the exponent-three maximizer. -/
noncomputable def threeUpper : ℝ := 293392467781463 / 100000000000000

/-- The exact exponent-three coefficient sum at `threeUpper`. -/
noncomputable def threeWitnessValue : ℝ :=
  3798631952463146129606856083491372001578656380391941983839056388507263543 /
    2891183926003665476978633554045279188473068620391941983839056388507263543

/-- A sharper rational upper bound for the exponent-three two-level maximum. -/
noncomputable def threeMaxUpper : ℝ :=
  1619104975844395441408387165995536257829297 /
    1232320040281471441408387165995536257829297

/-- The best previous three-distinct exponent-three value. -/
noncomputable def bestThreeDistinctThreeValue : ℝ :=
  8485267087235426265944671104359308759438749231901 /
    6458237628037489584182773378073747953503104242499

lemma three_interval_width : threeUpper - threeLower = 1 / 100000000000000 := by
  norm_num [threeUpper, threeLower]

lemma oldMaximizerLower_lt_threeLower : maximizerLower < threeLower := by
  norm_num [maximizerLower, threeLower]

lemma threeUpper_lt_oldMaximizerUpper : threeUpper < maximizerUpper := by
  norm_num [maximizerUpper, threeUpper]

/-- Exact negative sign certificate at the new lower endpoint. -/
lemma twoLevelThreeCritical_threeLower_neg :
    twoLevelThreeCritical threeLower < 0 := by
  norm_num [twoLevelThreeCritical, threeLower]

/-- Exact positive sign certificate at the new upper endpoint. -/
lemma twoLevelThreeCritical_threeUpper_pos :
    0 < twoLevelThreeCritical threeUpper := by
  norm_num [twoLevelThreeCritical, threeUpper]

/-- The old unique maximizer in fact lies in the sharper interval. -/
theorem exists_twoLevelThree_unique_maximizer_sharpInterval :
    ∃ r₀ ∈ Ioo threeLower threeUpper,
      twoLevelThreeCritical r₀ = 0 ∧
      IsMaxOn twoLevelThreeF (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → twoLevelThreeF r < twoLevelThreeF r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThree_unique_maximizer
  have hr₀2 : 2 < r₀ :=
    (by norm_num [maximizerLower] : 2 < maximizerLower).trans hr₀.1
  have hlow : threeLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      exact (ne_of_lt twoLevelThreeCritical_threeLower_neg) hroot
    · have hpos := twoLevelThreeCritical_pos_of_root_lt (r := threeLower) (r₀ := r₀)
        (by norm_num [threeLower]) hr₀2 hlt hroot
      linarith [twoLevelThreeCritical_threeLower_neg]
  have hhigh : r₀ < threeUpper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hz : twoLevelThreeCritical threeUpper = 0 := by rwa [heq]
      exact (ne_of_gt twoLevelThreeCritical_threeUpper_pos) hz
    · have hneg := twoLevelThreeCritical_neg_of_lt_root (r := threeUpper) (r₀ := r₀)
        (by norm_num [threeUpper]) hr₀2 hlt hroot
      linarith [twoLevelThreeCritical_threeUpper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- At an exponent-three critical point, the value reduces to `gThree`. -/
lemma twoLevelThreeF_eq_gThree_of_critical_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : twoLevelThreeCritical r = 0) :
    twoLevelThreeF r = gThree r := by
  have hD : (r ^ 2 + 2) * (r ^ 3 + 2) ≠ 0 := by positivity
  have hE : 5 * r ^ 3 + 6 * r + 4 ≠ 0 := by positivity
  unfold twoLevelThreeF twoLevelThreeNum twoLevelThreeDen gThree
  rw [div_eq_div_iff hD hE]
  unfold twoLevelThreeCritical at hroot
  linear_combination 4 * hroot

/-- The reduced exponent-three critical-value function is strictly decreasing
on `r ≥ 2`.  The factored cross-multiplied numerator is
`120 * (b - a) * (a²b - a² + ab² - ab - b² - 2)`. -/
lemma strictAntiOn_gThree : StrictAntiOn gThree (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have hb2 : 2 < b := ha.trans_lt hab
  have haD : 0 < 5 * a ^ 3 + 6 * a + 4 := by positivity
  have hbD : 0 < 5 * b ^ 3 + 6 * b + 4 := by positivity
  have hab4 : 4 < a * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb2.le)]
  have hlast : 0 < a ^ 2 - a * b + b ^ 2 - 2 := by
    nlinarith [sq_nonneg (b - a)]
  have hterm1 : 0 ≤ a ^ 2 * (b - 2) :=
    mul_nonneg (sq_nonneg a) (by linarith)
  have hterm2 : 0 ≤ b ^ 2 * (a - 2) :=
    mul_nonneg (sq_nonneg b) (by linarith)
  have hQ : 0 < a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 2 := by
    nlinarith
  have hfactor : 0 < (b - a) *
      (a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 2) :=
    mul_pos (sub_pos.mpr hab) hQ
  unfold gThree
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

/-- Exact evaluation of the exponent-three rational function at `threeUpper`. -/
lemma twoLevelThreeF_threeUpper : twoLevelThreeF threeUpper = threeWitnessValue := by
  norm_num [twoLevelThreeF, twoLevelThreeNum, twoLevelThreeDen,
    threeUpper, threeWitnessValue]

/-- Exact evaluation of the reduced critical-value function at `threeLower`. -/
lemma gThree_threeLower : gThree threeLower = threeMaxUpper := by
  norm_num [gThree, threeLower, threeMaxUpper]

lemma oldThreeWitnessValue_lt_threeWitnessValue :
    twoLevelThreeWitnessValue < threeWitnessValue := by
  norm_num [twoLevelThreeWitnessValue, threeWitnessValue]

lemma threeMaxUpper_lt_oldThreeMaxUpper :
    threeMaxUpper < twoLevelThreeMaxUpperBound := by
  norm_num [threeMaxUpper, twoLevelThreeMaxUpperBound]

lemma threeWitnessValue_lt_threeMaxUpper :
    threeWitnessValue < threeMaxUpper := by
  norm_num [threeWitnessValue, threeMaxUpper]

/-- Sharper rational bounds for the unique exponent-three maximum. -/
theorem exists_twoLevelThree_sharp_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo threeLower threeUpper,
      IsMaxOn twoLevelThreeF (Set.Ici 2) r₀ ∧
      threeWitnessValue < twoLevelThreeF r₀ ∧
      twoLevelThreeF r₀ ≤ threeMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_twoLevelThree_unique_maximizer_sharpInterval
  have hr₀2 : 2 < r₀ := (by norm_num [threeLower] : 2 < threeLower).trans hr₀.1
  refine ⟨r₀, hr₀, hmax, ?_, ?_⟩
  · have h := hunique threeUpper
      (by change 2 ≤ threeUpper; norm_num [threeUpper]) (ne_of_gt hr₀.2)
    rwa [twoLevelThreeF_threeUpper] at h
  · calc
      twoLevelThreeF r₀ = gThree r₀ :=
        twoLevelThreeF_eq_gThree_of_critical_eq_zero (by linarith) hroot
      _ ≤ gThree threeLower :=
        strictAntiOn_gThree.antitoneOn (by norm_num [threeLower] : 2 ≤ threeLower)
          hr₀2.le hr₀.1.le
      _ = threeMaxUpper := gThree_threeLower

/-- Exact rational certificate for the original exponent-three `menuCoeff` sum. -/
lemma sum_abs_menuCoeff_twoLevel_three_sharpUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ threeUpper) a|) =
        threeWitnessValue := by
  rw [← twoLevelThreeF_eq_sum_abs (by norm_num [threeUpper]),
    twoLevelThreeF_threeUpper]

/-- The new exact endpoint value lower-bounds every sharp constant with `K ≥ 3`. -/
theorem threeWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    threeWitnessValue ≤ sharpMenuConstant K 3 := by
  have h := SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevel_three_le_sharpMenuConstant
    hK (r := threeUpper) (by norm_num [threeUpper])
  change twoLevelThreeF threeUpper ≤ sharpMenuConstant K 3 at h
  rwa [twoLevelThreeF_threeUpper] at h

lemma bestThreeDistinctThreeValue_lt_threeWitnessValue :
    bestThreeDistinctThreeValue < threeWitnessValue := by
  norm_num [bestThreeDistinctThreeValue, threeWitnessValue]

/-- The previous best three-distinct sum is strictly below the new endpoint sum. -/
lemma bestThreeDistinctThree_sum_lt_threeWitnessValue :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      SafeAgents.Rough.Cap3.BetterLowerThree.witnessQ a|) < threeWitnessValue := by
  rw [SafeAgents.Rough.Cap3.BetterLowerThree.witness_coeffSum]
  exact bestThreeDistinctThreeValue_lt_threeWitnessValue

/-- Strictly improves the previous three-distinct lower bound at every `K ≥ 3`. -/
theorem bestThreeDistinctThreeValue_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    bestThreeDistinctThreeValue < sharpMenuConstant K 3 :=
  bestThreeDistinctThreeValue_lt_threeWitnessValue.trans_le
    (threeWitnessValue_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.MaxValueBoundsM10
