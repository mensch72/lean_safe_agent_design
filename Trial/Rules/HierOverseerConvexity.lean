import Trial.Rules.HierRealRule
import Trial.Rules.OverseerPlansExample

/-!
# The overseer account does not have convex sublevel sets

The two-action, two-order example `matchData` gives an explicit counterexample.  Under the
constant `true` default plan, the overseer can prevent `second` with probability one.  At the
start, one step under a lottery `p` has value `max (p true) (p false)`, so the overseer cost is
`max 0 (1 - max (p true) (p false))`.  The lotteries `(4/5, 1/5)` and `(1/5, 4/5)` both cost
`1/5`, while their midpoint costs `1/2`.
-/

namespace SafeAgents.HierExample

open Hierarchy Constrained Finset Responsibility
open HierProposal (meanAct)
open OpenHier (keepTo)

/-- The deterministic default plan that always takes the first action. -/
def truePlan : Sit Bool Place → Bool := fun _ => true

/-- The start of the finer model, above an arbitrary chain. -/
def matchStart (up : Sit Bool Place) : Sit Bool Place :=
  (⟨true, (0 : Fin 3)⟩ : Σ _ : Bool, Place _) :: up

/-- The menu at `matchStart` consists of both Boolean actions. -/
theorem matchStart_menu (up : Sit Bool Place) :
    matchData.hier.base.menuAt (matchStart up) = (Finset.univ : Finset Bool) := by
  rfl

/-- The inherited cell list of `matchData` is the singleton `second`. -/
theorem matchData_cells : matchData.cells = [second] := by
  rfl

/-- Under the deterministic `true` plan, the first end is outside `second` with probability one. -/
theorem canPrevent_truePlan_first (up : Sit Bool Place) :
    matchData.canPrevent second (keepTo truePlan)
      ((⟨true, (1 : Fin 3)⟩ : Σ _ : Bool, Place _) :: up) = 1 := by
  exact back_end _ _ _ (by decide) (fun i up => by simp [second]) up true

/-- Under the deterministic `true` plan, the second end is in `second`, so its value is zero. -/
theorem canPrevent_truePlan_second (up : Sit Bool Place) :
    matchData.canPrevent second (keepTo truePlan)
      ((⟨true, (2 : Fin 3)⟩ : Σ _ : Bool, Place _) :: up) = 0 := by
  exact back_end _ _ _ (by decide) (fun i up => by simp [second]) up true

/-- One overseer step at `matchStart` is the larger of the two action probabilities. -/
theorem orderStep_matchStart (up : Sit Bool Place) (p : Bool → ℝ) :
    matchData.orderStep p (matchStart up)
      (matchData.canPrevent second (keepTo truePlan)) = max (p true) (p false) := by
  have hmean (a x : Bool) :
      OpenHier.mean (fun i y => matchData.ordered i y a x)
        (fun _ => matchData.canPrevent second (keepTo truePlan)) (matchStart up) =
        if a = x then 1 else 0 := by
    exact after_match (canPrevent_truePlan_first up) (canPrevent_truePlan_second up) a x
  have hterm (x : Bool) :
      meanAct (matchData.hier.base.menuAt (matchStart up)) p
        (fun a => OpenHier.mean (fun i y => matchData.ordered i y a x)
          (fun _ => matchData.canPrevent second (keepTo truePlan)) (matchStart up)) = p x := by
    rw [matchStart_menu]
    simp only [hmean]
    change ∑ a : Bool, p a * (if a = x then 1 else 0) = p x
    rw [Fintype.sum_bool]
    cases x <;> simp
  unfold HierProposal.orderStep
  rw [Responsibility.lmax_congr _ (fun x _ => hterm x)]
  change Responsibility.lmax (fun x => p x) [true, false] = max (p true) (p false)
  simp [Responsibility.lmax, max_comm]

/-- The deterministic `true` plan lets the overseer prevent `second` with probability one. -/
theorem canPrevent_truePlan_start (up : Sit Bool Place) :
    matchData.canPrevent second (keepTo truePlan) (matchStart up) = 1 := by
  change matchData.canPrevent second (keepTo truePlan)
    ((⟨true, (0 : Fin 3)⟩ : Σ _ : Bool, Place _) :: up) = 1
  rw [HierProposal.canPrevent_step match_orders second (keepTo truePlan) (moves_start up)]
  change matchData.orderStep (keepTo truePlan (matchStart up)) (matchStart up)
    (matchData.canPrevent second (keepTo truePlan)) = 1
  rw [orderStep_matchStart]
  norm_num [keepTo, truePlan, matchStart]

/-- The overseer's one-cell loss at `matchStart`, under the deterministic `true` plan. -/
theorem orderLoss_matchStart (up : Sit Bool Place) (p : Bool → ℝ) :
    matchData.orderLoss truePlan second (matchStart up) p =
      max 0 (1 - max (p true) (p false)) := by
  unfold HierProposal.orderLoss
  rw [canPrevent_truePlan_start, orderStep_matchStart]

/-- The complete overseer account at `matchStart`, under the deterministic `true` plan. -/
theorem lotCost_matchStart (up : Sit Bool Place) (p : Bool → ℝ) :
    matchData.lotCost truePlan (.inr .steer) (matchStart up) p =
      max 0 (1 - max (p true) (p false)) := by
  rw [HierProposal.lotCost, matchData_cells]
  change max 0 (matchData.orderLoss truePlan second (matchStart up) p) = _
  rw [orderLoss_matchStart]
  exact max_eq_right (le_max_left _ _)

/-- The two explicit lotteries in the counterexample both belong to the `1/5`-sublevel set,
but their midpoint does not; hence that set is not convex. -/
theorem overseer_lotCost_not_convex (up : Sit Bool Place) :
    ¬ Convex ℝ {p | p ∈ lawsOn (matchData.hier.base.menuAt (matchStart up)).toList ∧
      matchData.lotCost truePlan (.inr .steer) (matchStart up) p ≤ (1 / 5 : ℝ)} := by
  intro hconvex
  let p : Bool → ℝ := fun a => if a then 4 / 5 else 1 / 5
  let q : Bool → ℝ := fun a => if a then 1 / 5 else 4 / 5
  have hp_law : p ∈ lawsOn (matchData.hier.base.menuAt (matchStart up)).toList := by
    rw [matchStart_menu]
    refine ⟨fun a => by cases a <;> norm_num [p], ?_, ?_⟩
    · intro a ha
      exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
    · rw [Finset.sum_map_toList, Fintype.sum_bool]
      norm_num [p]
  have hq_law : q ∈ lawsOn (matchData.hier.base.menuAt (matchStart up)).toList := by
    rw [matchStart_menu]
    refine ⟨fun a => by cases a <;> norm_num [q], ?_, ?_⟩
    · intro a ha
      exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
    · rw [Finset.sum_map_toList, Fintype.sum_bool]
      norm_num [q]
  have hp_cost : matchData.lotCost truePlan (.inr .steer) (matchStart up) p ≤ (1 / 5 : ℝ) := by
    rw [lotCost_matchStart]
    norm_num [p, max_eq_left, max_eq_right]
  have hq_cost : matchData.lotCost truePlan (.inr .steer) (matchStart up) q ≤ (1 / 5 : ℝ) := by
    rw [lotCost_matchStart]
    norm_num [q, max_eq_left, max_eq_right]
  have hmid := hconvex ⟨hp_law, hp_cost⟩ ⟨hq_law, hq_cost⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_cost := hmid.2
  rw [lotCost_matchStart] at hmid_cost
  have htrue : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) true = 1 / 2 := by
    simp [p, q]
    norm_num
  have hfalse : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) false = 1 / 2 := by
    simp [p, q]
    norm_num
  rw [htrue, hfalse] at hmid_cost
  norm_num at hmid_cost

end SafeAgents.HierExample
