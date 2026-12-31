import Trial.GoalFree.OnlyPossibleValues

/-!
# Two weight axioms that select the endpoint metrics

`PlanRealizable A` says that every weight admissible under `A` comes from drawing a plan.
`BlockComplete A` says that every weight admissible under `BlockWeights` is admissible under `A`.
For a `WeightRule`, the first condition forces its metric to be `leastPossible`, and the second
forces it to be `mostPossible`.  The proofs use the corresponding inclusion of admissible weights
and the two bounds in `OnlyPossibleMetric.between`.
-/

namespace SafeAgents

namespace GoalFree

variable {A : ∀ S : Situation, (S.Out → ℝ) → Prop} {ρ s β : ℝ} {S : Situation}

/-- Every admissible weight is realized by a probability law on the plans. -/
def PlanRealizable (A : ∀ S : Situation, (S.Out → ℝ) → Prop) : Prop :=
  ∀ {S : Situation} {b : S.Out → ℝ}, A S b → PlanWeights S b

/-- Every block-admissible weight is admissible. -/
def BlockComplete (A : ∀ S : Situation, (S.Out → ℝ) → Prop) : Prop :=
  ∀ {S : Situation} {b : S.Out → ℝ}, BlockWeights S b → A S b

/-- Plan-realizability gives the upper bound supplied by the least endpoint. -/
theorem WeightRule.power_le_of_planRealizable (hA : WeightRule A) (h : PlanRealizable A)
    (h0 : 0 < ρ) (s : ℝ) (hS : S.Ok) :
    weightPower A ρ s S ≤ weightPower PlanWeights ρ s S := by
  have l := hA.power_ge planWeights_rule h0 s hS (c := 1) one_pos fun b hb => by
    simp only [one_mul]
    exact h hb
  rwa [Real.logb_one, mul_zero, sub_zero] at l

/-- Plan-realizability singles out `leastPossible` among metrics coming from weight rules. -/
theorem WeightRule.eq_leastPossible_of_planRealizable (hA : WeightRule A)
    (h : PlanRealizable A) (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    weightPower A (-β) s S = leastPossible β s S := by
  refine le_antisymm (hA.power_le_of_planRealizable h (neg_pos.2 hβ) s hS) ?_
  exact (hA.onlyPossibleMetric hβ hs).between hβ hS |>.1

/-- Block-completeness gives the lower bound supplied by the greatest endpoint. -/
theorem WeightRule.le_power_of_blockComplete (hA : WeightRule A) (h : BlockComplete A)
    (h0 : 0 < ρ) (s : ℝ) (hS : S.Ok) :
    weightPower BlockWeights ρ s S ≤ weightPower A ρ s S := by
  have l := blockWeights_rule.power_ge hA h0 s hS (c := 1) one_pos fun b hb => by
    simp only [one_mul]
    exact h hb
  rwa [Real.logb_one, mul_zero, sub_zero] at l

/-- Block-completeness singles out `mostPossible` among metrics coming from weight rules. -/
theorem WeightRule.eq_mostPossible_of_blockComplete (hA : WeightRule A)
    (h : BlockComplete A) (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    weightPower A (-β) s S = mostPossible β s S := by
  refine le_antisymm ((hA.onlyPossibleMetric hβ hs).between hβ hS).2 ?_
  exact hA.le_power_of_blockComplete h (neg_pos.2 hβ) s hS

/-- The exponent-one cost weights satisfy the plan-realizability axiom. -/
theorem costWeights_one_planRealizable : PlanRealizable (CostWeights 1) :=
  fun {_ _} hb => hb.plan

/-- The general selection theorem recovers the exponent-one member of `betweenPossible`. -/
theorem betweenPossible_one_of_planRealizable (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    betweenPossible 1 β s S = leastPossible β s S :=
  (costWeights_rule le_rfl).eq_leastPossible_of_planRealizable
    costWeights_one_planRealizable hβ hs hS

/-- The block-completeness axiom is non-vacuous: the greatest endpoint satisfies it. -/
theorem blockComplete_blockWeights : BlockComplete BlockWeights :=
  fun {_ _} hb => hb

/-- Plan-realizability is additional: it fails for the greatest endpoint. -/
theorem not_planRealizable_blockWeights (hβ : β < 0) (hs : 0 ≤ s) :
    ¬ PlanRealizable BlockWeights := by
  intro h
  have e := blockWeights_rule.eq_leastPossible_of_planRealizable h hβ hs ok_threeWays
  have lt := plan_lt_block (ρ := -β) (neg_pos.2 hβ) s
  apply (not_le_of_gt lt)
  rw [e]
  exact le_rfl

/-- Block-completeness is additional: it fails for the least endpoint. -/
theorem not_blockComplete_planWeights (hβ : β < 0) (hs : 0 ≤ s) :
    ¬ BlockComplete PlanWeights := by
  intro h
  have e := planWeights_rule.eq_mostPossible_of_blockComplete h hβ hs ok_threeWays
  have lt := plan_lt_block (ρ := -β) (neg_pos.2 hβ) s
  rw [e] at lt
  exact (lt.ne rfl).elim

end GoalFree

end SafeAgents
