import Trial.Rules.RoughCapThreeSharpBudget
import Trial.Rules.RoughExactCap

/-!
# Endpoint and budget structure of the sharp menu constant

The cardinality upper bound and the singleton lower bound squeeze the sharp
constant at exponent one.  The exact two-action cap also separates budget two
from every larger budget at exponent two.
-/

namespace SafeAgents.Rough.Cap3.M9Structure

open scoped Real Topology
open Filter Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.FiniteMenuCap

/-- The exact two-action scalar cap gives an upper bound for the sharp universal
constant at budget two. -/
lemma sharpMenuConstant_two_le_exactFactor {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant 2 s ≤ SafeAgents.Rough.ExactCollapse.exactFactor s := by
  apply sharpMenuConstant_le_of_bound (by norm_num)
  intro Ar
  exact SafeAgents.Rough.ExactCollapse.exact_menuMeanBound Ar hs
    SafeAgents.Rough.ExactCap.exactCap

/-- Above exponent two, the exact two-action factor is just its scalar cap. -/
lemma exactFactor_eq_yStar_half_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    SafeAgents.Rough.ExactCollapse.exactFactor s = yStar / 2 := by
  have hy : yStar / 2 ≤ (2 : ℝ) := by
    linarith [yStar_lt_twelve_div_five]
  rw [SafeAgents.Rough.ExactCollapse.exactFactor, min_eq_right hs, min_eq_right hy]

/-- The sharp two-action constant is at most the exact scalar cap for every
exponent at least two. -/
lemma sharpMenuConstant_two_le_yStar_half {s : ℝ} (hs : 2 ≤ s) :
    sharpMenuConstant 2 s ≤ yStar / 2 := by
  rw [← exactFactor_eq_yStar_half_of_two_le hs]
  exact sharpMenuConstant_two_le_exactFactor (by linarith)

/-- An explicit rational upper witness for the two-action sharp constant at
 exponent two. -/
lemma sharpMenuConstant_two_two_lt_six_div_five :
    sharpMenuConstant 2 2 < (6 / 5 : ℝ) :=
  (sharpMenuConstant_two_le_yStar_half (s := 2) le_rfl).trans_lt
    yStar_half_lt_six_div_five

/-- At exponent two, increasing the budget from two to any `K ≥ 3` strictly
increases the sharp universal constant. -/
lemma sharpMenuConstant_two_two_lt_of_three_le {K : ℕ} (hK : 3 ≤ K) :
    sharpMenuConstant 2 2 < sharpMenuConstant K 2 :=
  (sharpMenuConstant_two_le_yStar_half (s := 2) le_rfl).trans_lt
    (yStar_half_lt_sharpMenuConstant hK)

/-- At exponent two, the rational number `5/4` separates budget two from every
budget at least three. -/
lemma rational_separation_sharpMenuConstant_at_two {K : ℕ} (hK : 3 ≤ K) :
    sharpMenuConstant 2 2 < (5 / 4 : ℝ) ∧
      (5 / 4 : ℝ) < sharpMenuConstant K 2 := by
  constructor
  · exact (sharpMenuConstant_two_two_lt_six_div_five.trans (by norm_num))
  · exact five_div_four_lt_sharpMenuConstant hK

/-- The cardinality envelope is continuous at exponent one. -/
lemma continuousAt_cardFactor_one (K : ℕ) : ContinuousAt (cardFactor K) 1 := by
  unfold cardFactor
  fun_prop

/-- The cardinality envelope tends to one from the right at exponent one. -/
lemma tendsto_cardFactor_nhdsWithin_one (K : ℕ) :
    Tendsto (cardFactor K) (𝓝[≥] 1) (𝓝 1) := by
  have h := (continuousAt_cardFactor_one K).tendsto.mono_left
    (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Ici 1))
  simpa only [cardFactor_at_one] using h

/-- **Right-continuity at exponent one.**  The singleton lower bound and the
finite-cardinality upper bound have the same limit, namely one. -/
lemma tendsto_sharpMenuConstant_nhdsWithin_one {K : ℕ} (hK : 0 < K) :
    Tendsto (sharpMenuConstant K) (𝓝[≥] 1) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℝ => (1 : ℝ)) (h := cardFactor K)
    tendsto_const_nhds (tendsto_cardFactor_nhdsWithin_one K)
  · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ici 1)] with s hs
    change 1 ≤ s at hs
    exact one_le_sharpMenuConstant hK hs
  · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ici 1)] with s hs
    change 1 ≤ s at hs
    exact sharpMenuConstant_le_cardFactor hK hs

/-- The sharp constant is continuous within the admissible exponent ray at its
left endpoint. -/
lemma continuousWithinAt_sharpMenuConstant_one {K : ℕ} (hK : 0 < K) :
    ContinuousWithinAt (sharpMenuConstant K) (Set.Ici 1) 1 := by
  change Tendsto (sharpMenuConstant K) (𝓝[≥] 1) (𝓝 (sharpMenuConstant K 1))
  rw [sharpMenuConstant_at_one hK]
  exact tendsto_sharpMenuConstant_nhdsWithin_one hK

end SafeAgents.Rough.Cap3.M9Structure
