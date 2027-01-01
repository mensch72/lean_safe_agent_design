import Trial.Rules.RoughCapThreeFourEntryBetter
import Trial.Rules.RoughCapThreeExponentChain2
import Trial.Rules.RoughCapThreeBelow258007
import Trial.Rules.RoughCapThreeBelow328467

/-!
# Budget-four sandwiches and exact rational separator chains

The universal sharp constant is monotone in the action budget and is bounded
above by the finite-menu cardinality factor.  This file specializes those
facts to the passage from budget three to budget four, evaluates the
cardinality factor exactly at exponents two and three, and combines the
resulting upper bounds with the four-entry lower witnesses.

The rational chains use the strongest budget-three caps currently available:
`12900353639 / 10000000000` at exponent two and
`3284668193 / 2500000000` at exponent three.  At exponent three the lower
end is the optimized symmetric four-entry witness, with the clean decimal
rational `1403192801227 / 1000000000000` as an intermediate certificate.
-/

namespace SafeAgents.Rough.Cap4.Chain.M7

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The cardinality factor at budget four, with the denominator evaluated. -/
lemma cardFactor_four (s : ℝ) :
    cardFactor 4 s = 2 * s - 1 - (s - 1) / 2 := by
  norm_num [cardFactor]
  ring

/-- Exact budget-four cardinality factor at exponent two. -/
lemma cardFactor_four_two : cardFactor 4 2 = (5 / 2 : ℝ) := by
  rw [cardFactor_four]
  norm_num

/-- Exact budget-four cardinality factor at exponent three. -/
lemma cardFactor_four_three : cardFactor 4 3 = (4 : ℝ) := by
  rw [cardFactor_four]
  norm_num

/-- The generic cardinality factor is a universal budget-four menu bound. -/
lemma universalMenuBound_four_cardFactor {s : ℝ} (hs : 1 ≤ s) :
    UniversalMenuBound 4 s (cardFactor 4 s) := by
  intro Ar
  exact menuMeanBound_cardFactor Ar hs

/-- The generic cardinality factor is also a bound on the canonical type
`Fin 4`. -/
lemma menuMeanBound_fin_four_cardFactor {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound (Fin 4) 4 s (cardFactor 4 s) :=
  menuMeanBound_cardFactor (Fin 4) hs

/-- Monotonicity from budget three to budget four. -/
lemma sharpMenuConstant_three_le_four {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 3 s ≤ sharpMenuConstant 4 s :=
  sharpMenuConstant_mono (K := 3) (L := 4) (by norm_num) (by norm_num) hs

/-- The budget-four sharp constant is at most its cardinality factor. -/
lemma sharpMenuConstant_four_le_cardFactor_four {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 4 s ≤ cardFactor 4 s :=
  sharpMenuConstant_le_cardFactor (by norm_num) hs

/-- The budget-three/budget-four sandwich, uniformly for every exponent at
least one. -/
lemma sharpMenuConstant_budget_four_sandwich {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 3 s ≤ sharpMenuConstant 4 s ∧
      sharpMenuConstant 4 s ≤ cardFactor 4 s :=
  ⟨sharpMenuConstant_three_le_four hs, sharpMenuConstant_four_le_cardFactor_four hs⟩

/-- The optimized four-entry exponent-two witness specialized to budget four. -/
lemma thirtySeven_twentyEighth_le_sharpMenuConstant_four_two :
    (37 / 28 : ℝ) ≤ sharpMenuConstant 4 2 :=
  SafeAgents.Rough.Cap3.ExponentChain2.budgetTwoWitness_le_sharpMenuConstant
    (by norm_num)

/-- Exact rational upper bound for the budget-four exponent-two constant. -/
lemma sharpMenuConstant_four_two_le_five_halves :
    sharpMenuConstant 4 2 ≤ (5 / 2 : ℝ) := by
  have h := sharpMenuConstant_four_le_cardFactor_four
    (by norm_num : (1 : ℝ) ≤ 2)
  rwa [cardFactor_four_two] at h

/-- Exact rational bracket for `sharpMenuConstant 4 2`. -/
lemma sharpMenuConstant_four_two_bracket :
    (37 / 28 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ (5 / 2 : ℝ) :=
  ⟨thirtySeven_twentyEighth_le_sharpMenuConstant_four_two,
    sharpMenuConstant_four_two_le_five_halves⟩

/-- The strongest current budget-three cap, the rational separator `13 / 10`,
the four-entry witness, and the cardinality cap form one exact chain at
exponent two. -/
lemma rational_budget_four_chain_at_two :
    sharpMenuConstant 3 2 ≤ (12900353639 / 10000000000 : ℝ) ∧
      (12900353639 / 10000000000 : ℝ) < 13 / 10 ∧
      (13 / 10 : ℝ) < 37 / 28 ∧
      (37 / 28 : ℝ) ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ (5 / 2 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num,
    thirtySeven_twentyEighth_le_sharpMenuConstant_four_two,
    sharpMenuConstant_four_two_le_five_halves⟩
  exact SafeAgents.Rough.Cap3.Below258007.sharpMenuConstant_three_two_le_12900353639_10000000000

/-- Strict budget separation at exponent two, certified by `13 / 10`. -/
lemma sharpMenuConstant_three_two_lt_four :
    sharpMenuConstant 3 2 < sharpMenuConstant 4 2 := by
  calc
    sharpMenuConstant 3 2 ≤ (12900353639 / 10000000000 : ℝ) :=
      SafeAgents.Rough.Cap3.Below258007.sharpMenuConstant_three_two_le_12900353639_10000000000
    _ < 13 / 10 := by norm_num
    _ < 37 / 28 := by norm_num
    _ ≤ sharpMenuConstant 4 2 :=
      thirtySeven_twentyEighth_le_sharpMenuConstant_four_two

/-- The optimized four-entry exponent-three witness specialized to budget
four. -/
lemma optimizedFourEntry_le_sharpMenuConstant_four_three :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 :=
  SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant
    (by norm_num)

/-- The clean decimal rational lower certificate at budget four. -/
lemma cleanThreshold_le_sharpMenuConstant_four_three :
    (1403192801227 / 1000000000000 : ℝ) ≤ sharpMenuConstant 4 3 :=
  SafeAgents.Rough.Cap3.FourEntryBetter.clean_threshold_le_sharpMenuConstant
    (by norm_num)

/-- Exact rational upper bound for the budget-four exponent-three constant. -/
lemma sharpMenuConstant_four_three_le_four :
    sharpMenuConstant 4 3 ≤ (4 : ℝ) := by
  have h := sharpMenuConstant_four_le_cardFactor_four
    (by norm_num : (1 : ℝ) ≤ 3)
  rwa [cardFactor_four_three] at h

/-- Exact rational bracket for `sharpMenuConstant 4 3`, using the full
optimized witness value rather than only its clean decimal approximation. -/
lemma sharpMenuConstant_four_three_bracket :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ (4 : ℝ) :=
  ⟨optimizedFourEntry_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_four⟩

/-- Exact rational chain at exponent three.  The separator
`1313869 / 1000000` lies strictly between the strongest budget-three cap and
the clean four-entry lower certificate; the optimized witness and the
cardinality factor close the chain on either side. -/
lemma rational_budget_four_chain_at_three :
    sharpMenuConstant 3 3 ≤ (3284668193 / 2500000000 : ℝ) ∧
      (3284668193 / 2500000000 : ℝ) < 1313869 / 1000000 ∧
      (1313869 / 1000000 : ℝ) < 1403192801227 / 1000000000000 ∧
      (1403192801227 / 1000000000000 : ℝ) <
        1454343605843099 / 1036453154955281 ∧
      (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ (4 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num, ?_,
    optimizedFourEntry_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_four⟩
  · exact SafeAgents.Rough.Cap3.Below328467.sharpMenuConstant_three_three_le_3284668193_2500000000
  · exact SafeAgents.Rough.Cap3.FourEntryBetter.clean_threshold_lt_coeffSum_witnessQ

/-- Strict budget separation at exponent three, with an exact rational
separator between the two sharp constants. -/
lemma sharpMenuConstant_three_three_lt_four :
    sharpMenuConstant 3 3 < sharpMenuConstant 4 3 := by
  calc
    sharpMenuConstant 3 3 ≤ (3284668193 / 2500000000 : ℝ) :=
      SafeAgents.Rough.Cap3.Below328467.sharpMenuConstant_three_three_le_3284668193_2500000000
    _ < 1313869 / 1000000 := by norm_num
    _ < 1403192801227 / 1000000000000 := by norm_num
    _ ≤ sharpMenuConstant 4 3 := cleanThreshold_le_sharpMenuConstant_four_three

/-- Both strict budget separations and both generic upper caps, packaged as a
single exact certificate. -/
lemma budget_four_separation_certificate :
    sharpMenuConstant 3 2 < sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ (5 / 2 : ℝ) ∧
      sharpMenuConstant 3 3 < sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ (4 : ℝ) :=
  ⟨sharpMenuConstant_three_two_lt_four, sharpMenuConstant_four_two_le_five_halves,
    sharpMenuConstant_three_three_lt_four, sharpMenuConstant_four_three_le_four⟩

end SafeAgents.Rough.Cap4.Chain.M7
