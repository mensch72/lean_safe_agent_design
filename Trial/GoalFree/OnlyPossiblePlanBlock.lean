import Trial.GoalFree.OnlyPossibleIff

/-!
# Metrics for which only counts what is possible: the binary case is rigid

For a situation with at most two outcomes, the weights of `PlanWeights` and those of `BlockWeights`
coincide (`planWeights_iff_blockWeights_of_card_le_two`). Hence the least and the greatest metric
of `OnlyPossibleMetric β s` have the same value on such a situation, and every metric in between
is forced to that value (`onlyPossible_binary_unique`). The first gap appears with three outcomes
(`leastPossible_lt_mostPossible_threeWays`).

Definitions: `PlanWeights`, `BlockWeights`, `leastPossible`, `mostPossible`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {S : Situation} {b : S.Out → ℝ}

/-- **drawn plans give block weights.** The general inequality between the two rules. -/
theorem planWeights_block {S : Situation} {b : S.Out → ℝ} (hS : S.Ok)
    (h : PlanWeights S b) : BlockWeights S b := by
  classical
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨fun y => ?_, fun C hC => ?_⟩
  · refine le_trans (Finset.sum_nonneg fun i _ => ?_) (hb y)
    split_ifs
    · exact le_rfl
    · exact hp.1 i
  · calc (1 : ℝ) = ∑ i, p i := hp.2.symm
      _ ≤ ∑ i, ∑ y ∈ C, (if S.menu.law i y = 0 then 0 else p i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨y, hyC, hy⟩ := hC i
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun y => if S.menu.law i y = 0 then 0 else p i) (fun z _ => ?_) hyC)
        · rw [if_neg hy]
        · split_ifs
          · exact le_rfl
          · exact hp.1 i
      _ = ∑ y ∈ C, ∑ i, (if S.menu.law i y = 0 then 0 else p i) := Finset.sum_comm
      _ ≤ ∑ y ∈ C, b y := Finset.sum_le_sum fun y _ => hb y

end GoalFree

end SafeAgents
