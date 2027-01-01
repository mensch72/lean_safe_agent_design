import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeUpper
import Trial.Rules.RoughMenuNormalize

/-!
# Two-level rational witnesses for the three-action tilted mean

The two-level menu `(1, 44/15, 44/15)` improves the exponent-three coefficient
sum witness `419 / 319`, and `(1, 107/17, 107/17)` improves the exponent-two
witness `49 / 38`.  The infinitesimal–finite bridge turns both into lower
bounds for the sharp universal menu constant.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelWitness

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.MenuNormalize

/-- A general bridge from a coefficient-sum witness on `Fin 3` to a lower bound
for the sharp universal constant. -/
theorem witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) {s c : ℝ} (hs : 1 ≤ s)
    {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i)
    (hc : (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) s q a|) = c) :
    c ≤ sharpMenuConstant K s := by
  apply le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  have h3 : MenuMeanBound (Fin 3) 3 s d :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := q) (fun a _ => hq a) h3
  rwa [hc] at hle

/-- The exponent-three two-level witness `(1, 44/15, 44/15)`. -/
noncomputable def twoLevelQ3 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 44 / 15

lemma twoLevelQ3_pos (i : Fin 3) : 0 < twoLevelQ3 i := by
  fin_cases i <;> norm_num [twoLevelQ3]

lemma twoLevelQ3_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 twoLevelQ3 a|) =
      72050681 / 54838631 := by
  norm_num [twoLevelQ3, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The new exponent-three witness improves the old `419 / 319` witness. -/
lemma old_witness_lt_twoLevelQ3 :
    (419 / 319 : ℝ) < 72050681 / 54838631 := by norm_num

/-- Sharp lower bound at exponent three from the two-level witness. -/
theorem twoLevelQ3_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (72050681 / 54838631 : ℝ) ≤ sharpMenuConstant K 3 :=
  witness_le_sharpMenuConstant hK (by norm_num) twoLevelQ3_pos twoLevelQ3_coeffSum

/-- The exponent-two two-level witness `(1, 107/17, 107/17)`. -/
noncomputable def twoLevelQ2 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 107 / 17

lemma twoLevelQ2_pos (i : Fin 3) : 0 < twoLevelQ2 i := by
  fin_cases i <;> norm_num [twoLevelQ2]

lemma twoLevelQ2_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2 twoLevelQ2 a|) =
      729217 / 565269 := by
  norm_num [twoLevelQ2, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The new exponent-two witness improves the old `49 / 38` witness. -/
lemma old_witness_two_lt_twoLevelQ2 :
    (49 / 38 : ℝ) < 729217 / 565269 := by norm_num

/-- Sharp lower bound at exponent two from the two-level witness. -/
theorem twoLevelQ2_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (729217 / 565269 : ℝ) ≤ sharpMenuConstant K 2 :=
  witness_le_sharpMenuConstant hK (by norm_num) twoLevelQ2_pos twoLevelQ2_coeffSum

end SafeAgents.Rough.Cap3.TwoLevelWitness
