import Trial.Rules.RoughCapThreeExactCaseFiveSix

/-!
# Critical-value bounds for the exponent-five two-level maximum

The unique-maximizer theorem in `RoughCapThreeExactCaseFiveSix` is completed
here by an exact critical-value identity.  At a critical point the value is
`gFive r = 9 * (r^5 + 10*r - 8) / (9*r^5 + 10*r + 8)`.  This reduced function
is strictly decreasing on `[8/5, ∞)`, which gives a narrow exact rational
bracket for the maximum and a sharper rational lower witness.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7

/-- The reduced value of `fFive` at a critical point. -/
noncomputable def gFive (r : ℝ) : ℝ :=
  9 * (r ^ 5 + 10 * r - 8) / (9 * r ^ 5 + 10 * r + 8)

/-- Exact rational value at the upper endpoint of the certified root interval. -/
noncomputable def fiveWitnessValue : ℝ :=
  699729601403964809430834568033715122136755804070228208728139569 /
    528828282732853438949889050864838632136755804070228208728139569

/-- Exact rational upper bound obtained from the reduced critical value. -/
noncomputable def fiveMaxUpper : ℝ :=
  98053985464269420781914501671257771429633 /
    74105369464269420781914501671257771429633

/-- At an exponent-five critical point, the original and reduced rational
functions agree.  Cross multiplication leaves exactly `4 * critFive r`. -/
lemma fFive_eq_gFive_of_critFive_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFive r = 0) : fFive r = gFive r := by
  have hD : (r ^ 5 + 2) * (r ^ 4 + 2) ≠ 0 := by positivity
  have hE : 9 * r ^ 5 + 10 * r + 8 ≠ 0 := by positivity
  unfold fFive fFiveNum fFiveDen gFive
  rw [div_eq_div_iff hD hE]
  unfold critFive at hroot
  linear_combination 4 * hroot

/-- Derivative of the reduced critical-value function on the positive half-line. -/
lemma hasDerivAt_gFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt gFive
      (-720 * (4 * r ^ 5 - 5 * r ^ 4 - 2) /
        (9 * r ^ 5 + 10 * r + 8) ^ 2) r := by
  have hA : HasDerivAt (fun x : ℝ => x ^ 5 + 10 * x - 8) (5 * r ^ 4 + 10) r := by
    convert ((hasDerivAt_pow 5 r).add ((hasDerivAt_id r).const_mul (10 : ℝ))).sub_const
      (8 : ℝ) using 1 <;> norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 9 * x ^ 5 + 10 * x + 8)
      (45 * r ^ 4 + 10) r := by
    convert (((hasDerivAt_pow 5 r).const_mul (9 : ℝ)).add
      ((hasDerivAt_id r).const_mul (10 : ℝ))).add_const (8 : ℝ) using 1 <;>
      norm_num <;> ring
  have hBne : 9 * r ^ 5 + 10 * r + 8 ≠ 0 := by positivity
  unfold gFive
  convert (hA.const_mul (9 : ℝ)).div hB hBne using 1 <;>
    field_simp [hBne] <;> ring

/-- The polynomial controlling the derivative of `gFive` is positive on the
sign regime. -/
lemma four_mul_pow_five_sub_five_mul_pow_four_sub_two_pos {r : ℝ}
    (hr : 8 / 5 ≤ r) : 0 < 4 * r ^ 5 - 5 * r ^ 4 - 2 := by
  have hr0 : 0 ≤ r := by linarith
  have h4 : (8 / 5 : ℝ) ^ 4 ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hr 4
    norm_num at h ⊢
    exact h
  have hlin : (7 / 5 : ℝ) ≤ 4 * r - 5 := by linarith
  have hprod : (8 / 5 : ℝ) ^ 4 * (7 / 5) ≤ r ^ 4 * (4 * r - 5) :=
    mul_le_mul h4 hlin (by norm_num) (by positivity)
  have hfactor : 4 * r ^ 5 - 5 * r ^ 4 - 2 = r ^ 4 * (4 * r - 5) - 2 := by
    ring
  rw [hfactor]
  norm_num at hprod
  linarith

/-- The reduced critical-value function is strictly decreasing on `[8/5, ∞)`. -/
lemma strictAntiOn_gFive : StrictAntiOn gFive (Set.Ici (8 / 5 : ℝ)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (8 / 5 : ℝ))
  · intro r hr
    have hr' : 8 / 5 ≤ r := hr
    exact (hasDerivAt_gFive (by linarith : 0 < r)).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : 8 / 5 < r := by
      rw [interior_Ici] at hr
      exact hr
    exact (hasDerivAt_gFive (by linarith : 0 < r)).hasDerivWithinAt
  · intro r hr
    have hr' : 8 / 5 ≤ r := interior_subset hr
    have hpos := four_mul_pow_five_sub_five_mul_pow_four_sub_two_pos hr'
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity

/-- Exact evaluation of the original function at the upper root endpoint. -/
lemma fFive_maximizerUpperFive :
    fFive maximizerUpperFive = fiveWitnessValue := by
  norm_num [fFive, fFiveNum, fFiveDen, maximizerUpperFive, fiveWitnessValue]

/-- Exact evaluation of the reduced function at the lower root endpoint. -/
lemma gFive_maximizerLowerFive :
    gFive maximizerLowerFive = fiveMaxUpper := by
  norm_num [gFive, maximizerLowerFive, fiveMaxUpper]

/-- The unique global maximizer, its critical equation, and tight rational
bounds for its value. -/
theorem exists_twoLevelFive_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFive maximizerUpperFive,
      critFive r₀ = 0 ∧
      IsMaxOn fFive (Set.Ici (8 / 5 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (8 / 5 : ℝ), r ≠ r₀ → fFive r < fFive r₀) ∧
      fiveWitnessValue < fFive r₀ ∧
      fFive r₀ ≤ fiveMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFive_unique_maximizer
  have hr₀8 : 8 / 5 ≤ r₀ :=
    (by norm_num [maximizerLowerFive] : 8 / 5 ≤ maximizerLowerFive).trans hr₀.1.le
  have hr₀pos : 0 < r₀ := by linarith
  refine ⟨r₀, hr₀, hroot, hmax, hunique, ?_, ?_⟩
  · have h := hunique maximizerUpperFive
      (by
        change 8 / 5 ≤ maximizerUpperFive
        norm_num [maximizerUpperFive]) (ne_of_gt hr₀.2)
    rwa [fFive_maximizerUpperFive] at h
  · calc
      fFive r₀ = gFive r₀ := fFive_eq_gFive_of_critFive_eq_zero hr₀pos hroot
      _ ≤ gFive maximizerLowerFive :=
        strictAntiOn_gFive.antitoneOn
          (by norm_num [maximizerLowerFive] : 8 / 5 ≤ maximizerLowerFive)
          hr₀8 hr₀.1.le
      _ = fiveMaxUpper := gFive_maximizerLowerFive

/-- Exact rational certificate for the original three-action coefficient sum
at the improved witness. -/
lemma sum_abs_menuCoeff_five_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ maximizerUpperFive) a|) = fiveWitnessValue := by
  rw [sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le
    (by norm_num [maximizerUpperFive] : 8 / 5 ≤ maximizerUpperFive)]
  exact fFive_maximizerUpperFive

/-- The new exact witness strictly improves the previous `47/26` witness. -/
lemma witness_47_26_lt_fiveWitnessValue :
    (646771187982277 / 488804488366149 : ℝ) < fiveWitnessValue := by
  norm_num [fiveWitnessValue]

/-- The certified maximum bracket has width below `10⁻⁸`. -/
lemma fiveMax_bracket_width_lt :
    fiveMaxUpper - fiveWitnessValue < 1 / 100000000 := by
  norm_num [fiveMaxUpper, fiveWitnessValue]

/-- The exact upper bound for the two-level maximum is strictly below the
previous global coefficient-sum cap `331/250`. -/
lemma fiveMaxUpper_lt_331_250 : fiveMaxUpper < 331 / 250 := by
  norm_num [fiveMaxUpper]

/-- The improved exact witness lower-bounds every sharp constant with budget
at least three. -/
theorem fiveWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    fiveWitnessValue ≤ sharpMenuConstant K 5 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := K) hK (s := 5) (c := fiveWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFive)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFive]) i)
    sum_abs_menuCoeff_five_twoLevel_maximizerUpper

/-- The previous `47/26` lower bound is strictly improved at every budget
at least three. -/
theorem witness_47_26_lt_sharpMenuConstant_five {K : ℕ} (hK : 3 ≤ K) :
    (646771187982277 / 488804488366149 : ℝ) < sharpMenuConstant K 5 :=
  witness_47_26_lt_fiveWitnessValue.trans_le (fiveWitnessValue_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9
