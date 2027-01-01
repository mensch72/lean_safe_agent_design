import Trial.Rules.RoughCapThreeExponentChain2
import Trial.Rules.RoughCapThreeBelow258007

/-!
# An asymmetric four-entry exponent-two witness

The rational menu `(1, 22/3, 7, 7)` has coefficient sum
`837149 / 611375 ≈ 1.3692888979758742` at exponent two.  This strictly
improves the symmetric witness `(1, 5, 5, 5)` of value `37 / 28` from
`RoughCapThreeExponentChain2`.  All coefficients and comparisons below are
exact rational certificates.
-/

namespace SafeAgents.Rough.Cap4.AsymmetricTwoM10

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The asymmetric four-entry witness `(1, 22/3, 7, 7)`. -/
noncomputable def asymmetricQ : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else if i = 1 then 22 / 3 else 7

lemma asymmetricQ_pos : ∀ i, 0 < asymmetricQ i := by
  intro i
  fin_cases i <;> norm_num [asymmetricQ]

/-- The distinguished coefficient is positive. -/
lemma menuCoeff_asymmetricQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 4)) 2 asymmetricQ 0 =
      (724262 / 611375 : ℝ) := by
  norm_num [asymmetricQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The coefficient at the entry `22/3` is negative. -/
lemma menuCoeff_asymmetricQ_one :
    menuCoeff (Finset.univ : Finset (Fin 4)) 2 asymmetricQ 1 =
      (-37163 / 611375 : ℝ) := by
  norm_num [asymmetricQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The coefficient at the first entry `7` is negative. -/
lemma menuCoeff_asymmetricQ_two :
    menuCoeff (Finset.univ : Finset (Fin 4)) 2 asymmetricQ 2 =
      (-37862 / 611375 : ℝ) := by
  norm_num [asymmetricQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The coefficient at the second entry `7` is negative. -/
lemma menuCoeff_asymmetricQ_three :
    menuCoeff (Finset.univ : Finset (Fin 4)) 2 asymmetricQ 3 =
      (-37862 / 611375 : ℝ) := by
  norm_num [asymmetricQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate for `(1, 22/3, 7, 7)`. -/
lemma coeffSum_asymmetricQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2 asymmetricQ a|) =
      (837149 / 611375 : ℝ) := by
  rw [Fin.sum_univ_four, menuCoeff_asymmetricQ_zero, menuCoeff_asymmetricQ_one,
    menuCoeff_asymmetricQ_two, menuCoeff_asymmetricQ_three]
  norm_num

/-- The new witness strictly improves the previous value `37/28`. -/
lemma old_witness_lt_asymmetricWitness :
    (37 / 28 : ℝ) < 837149 / 611375 := by
  norm_num

/-- A clean rational threshold strictly below the new witness value. -/
lemma clean_threshold_lt_coeffSum_asymmetricQ :
    (4279 / 3125 : ℝ) < 837149 / 611375 := by
  norm_num

/-- **Asymmetric four-entry exponent-two lower bound.**  Embedding the witness
into every budget `K ≥ 4` forces every universal menu bound to dominate its
exact coefficient sum. -/
theorem asymmetricWitness_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (837149 / 611375 : ℝ) ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := asymmetricQ) (fun a _ => asymmetricQ_pos a) h4
  rwa [coeffSum_asymmetricQ] at hle

/-- The previous witness value is now a strict lower bound at every budget
at least four. -/
theorem old_witness_lt_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (37 / 28 : ℝ) < sharpMenuConstant K 2 :=
  old_witness_lt_asymmetricWitness.trans_le (asymmetricWitness_le_sharpMenuConstant hK)

/-- The clean threshold `4279/3125 = 1.36928` is also a lower bound. -/
theorem clean_threshold_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (4279 / 3125 : ℝ) ≤ sharpMenuConstant K 2 :=
  clean_threshold_lt_coeffSum_asymmetricQ.le.trans
    (asymmetricWitness_le_sharpMenuConstant hK)

/-- The generic finite-menu factor at four actions and exponent two. -/
lemma cardFactor_four_two : cardFactor 4 2 = (5 / 2 : ℝ) := by
  norm_num [cardFactor]

/-- The new lower witness lies strictly below the generic four-action cap. -/
lemma coeffSum_asymmetricQ_lt_cardFactor :
    (837149 / 611375 : ℝ) < cardFactor 4 2 := by
  rw [cardFactor_four_two]
  norm_num

/-- An exact rational bracket for the budget-four exponent-two constant. -/
theorem sharpMenuConstant_four_two_bracket :
    (837149 / 611375 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ (5 / 2 : ℝ) := by
  constructor
  · exact asymmetricWitness_le_sharpMenuConstant (by norm_num)
  · rw [← cardFactor_four_two]
    exact sharpMenuConstant_le_cardFactor (K := 4) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 2)

/-- **Sharpened rational budget separation at exponent two.**  The best
three-action cap imported here is below `4279/3125`, while the asymmetric
four-entry witness puts every budget `K ≥ 4` strictly above it. -/
theorem rational_separation_sharpMenuConstant_at_two {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < (4279 / 3125 : ℝ) ∧
      (4279 / 3125 : ℝ) < sharpMenuConstant K 2 := by
  constructor
  · exact SafeAgents.Rough.Cap3.Below258007.sharpMenuConstant_three_two_le_12900353639_10000000000 |>.trans_lt (by norm_num)
  · exact clean_threshold_lt_coeffSum_asymmetricQ.trans_le
      (asymmetricWitness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap4.AsymmetricTwoM10
