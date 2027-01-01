import Trial.Rules.RoughCapFourSymmetricMaxTwo
import Trial.Rules.RoughCapFourTwoTight

/-!
# Sharper rational bounds for the symmetric four-entry exponent-two maximum

The previous root interval has width `10⁻⁶`.  Exact sign certificates localize
the same unique maximizer to an interval of width `10⁻¹⁴`.  Evaluation at the
upper endpoint improves the lower witness, while the decreasing reduced
critical-value function at the lower endpoint improves the upper bound.
-/

namespace SafeAgents.Rough.Cap4.SymmetricTwoMax.M9

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7

/-- A sharper rational lower endpoint for the exponent-two maximizer. -/
noncomputable def twoLower : ℝ := 718063104071007 / 100000000000000

/-- A sharper rational upper endpoint for the exponent-two maximizer. -/
noncomputable def twoUpper : ℝ := 718063104071008 / 100000000000000

/-- The exact coefficient sum at `twoUpper`. -/
noncomputable def twoWitnessValue : ℝ :=
  23213846297788827799866344746101702269459 /
    16951602634204422298474020477351702269459

/-- A sharper rational upper bound for the true symmetric maximum. -/
noncomputable def twoMaxUpper : ℝ :=
  916452483870694029656497994049 / 669227242242291229656497994049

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

/-- Exact evaluation of the original symmetric value at `twoUpper`. -/
lemma fTwo_twoUpper : fTwo twoUpper = twoWitnessValue := by
  norm_num [fTwo, twoUpper, twoWitnessValue]

/-- Exact evaluation of the reduced critical-value function at `twoLower`. -/
lemma gTwo_twoLower : gTwo twoLower = twoMaxUpper := by
  norm_num [gTwo, twoLower, twoMaxUpper]

lemma oldTwoWitnessValue_lt_twoWitnessValue :
    fourSymmetricTwoWitnessValue < twoWitnessValue := by
  norm_num [fourSymmetricTwoWitnessValue, twoWitnessValue]

lemma twoMaxUpper_lt_oldTwoMaxUpper :
    twoMaxUpper < fourSymmetricTwoMaxUpperBound := by
  norm_num [twoMaxUpper, fourSymmetricTwoMaxUpperBound]

lemma twoWitnessValue_lt_twoMaxUpper :
    twoWitnessValue < twoMaxUpper := by
  norm_num [twoWitnessValue, twoMaxUpper]

/-- The sharpened symmetric upper bound is strictly below the general cap. -/
lemma twoMaxUpper_lt_generalCap :
    twoMaxUpper < (68471 / 50000 : ℝ) := by
  norm_num [twoMaxUpper]

/-- Sharper strict rational bounds for the unique exponent-two maximum. -/
theorem exists_fTwo_sharp_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo twoLower twoUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      twoWitnessValue < fTwo r₀ ∧
      fTwo r₀ < twoMaxUpper := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_sharpInterval
  have hr₀3 : 3 < r₀ := (by norm_num [twoLower] : 3 < twoLower).trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have h := hunique twoUpper
      (by change 3 ≤ twoUpper; norm_num [twoUpper]) (ne_of_gt hr₀.2)
    rwa [fTwo_twoUpper] at h
  · calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ < gTwo twoLower :=
        strictAntiOn_gTwo (by norm_num [twoLower] : 3 ≤ twoLower) hr₀3.le hr₀.1
      _ = twoMaxUpper := gTwo_twoLower

/-- Exact rational certificate for the original four-action `menuCoeff` sum. -/
lemma sum_abs_menuCoeff_fourQ_two_sharpUpper :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2
      (fourQ twoUpper) a|) = twoWitnessValue := by
  rw [sum_abs_menuCoeff_fourQ_two_of_three_le
    (by norm_num [twoUpper] : (3 : ℝ) ≤ twoUpper), fTwo_twoUpper]

/-- The new exact endpoint value lower-bounds every sharp constant with `K ≥ 4`. -/
theorem twoWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    twoWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := fourQ_two_le_sharpMenuConstant hK
    (r := twoUpper) (by norm_num [twoUpper])
  change fTwo twoUpper ≤ sharpMenuConstant K 2 at h
  rwa [fTwo_twoUpper] at h

/-- The previous symmetric endpoint witness is strictly improved at every `K ≥ 4`. -/
theorem oldTwoWitnessValue_lt_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    fourSymmetricTwoWitnessValue < sharpMenuConstant K 2 :=
  oldTwoWitnessValue_lt_twoWitnessValue.trans_le
    (twoWitnessValue_le_sharpMenuConstant hK)

/-- An exact rational bracket for the budget-four exponent-two sharp constant. -/
theorem sharpMenuConstant_four_two_bracket_sharpSymmetric :
    twoWitnessValue ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ (68471 / 50000 : ℝ) :=
  ⟨twoWitnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.TwoTightCloser.M8.sharpMenuConstant_four_two_le_68471_50000⟩

end SafeAgents.Rough.Cap4.SymmetricTwoMax.M9
