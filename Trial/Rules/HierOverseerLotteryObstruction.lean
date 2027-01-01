import Trial.Rules.HierOneBest
import Trial.Rules.HierRealRule
import Trial.Rules.OverseerPlansExample

/-!
# A convexity obstruction for overseer lottery costs

The overseer's one-step value is a maximum of functions linear in the robot's lottery.
Consequently, a loss of the form `max 0 (1 - orderStep p)` need not have convex sublevel sets.
This file isolates the obstruction on the two-action simplex, independently of any hierarchy.
-/

namespace SafeAgents

open Constrained

namespace OverseerConvexObstruction

/-- The concrete two-order loss left after an overseer can prevent an outcome with probability
one under the default plan and can match either Boolean action under the lottery. -/
def boolOverseerCost (p : Bool → ℝ) : ℝ :=
  max 0 (1 - max (p true) (p false))

/-- The affordable lotteries for the concrete two-order loss. -/
def boolOverseerSet (C : ℝ) : Set (Bool → ℝ) :=
  {p | p ∈ lawsOn [true, false] ∧ boolOverseerCost p ≤ C}

/-- For every nonnegative allowance below `1/2`, the concrete two-order loss has a non-convex
sublevel set. The endpoints put mass `1 - C` on opposite actions; their midpoint puts mass `1/2`
on each action and therefore has loss `1/2`, strictly above `C`. -/
theorem boolOverseerSet_not_convex {C : ℝ} (hC0 : 0 ≤ C) (hC : C < 1 / 2) :
    ¬ Convex ℝ (boolOverseerSet C) := by
  let p : Bool → ℝ := fun a => if a then 1 - C else C
  let q : Bool → ℝ := fun a => if a then C else 1 - C
  have hC1 : C ≤ 1 := by linarith
  have hCp : C ≤ 1 - C := by linarith
  have hpLaw : p ∈ lawsOn [true, false] := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      cases a <;> simp [p] <;> linarith
    · intro a ha
      cases a <;> simp at ha
    · simp [p]
  have hqLaw : q ∈ lawsOn [true, false] := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      cases a <;> simp [q] <;> linarith
    · intro a ha
      cases a <;> simp at ha
    · simp [q]
  have hpCost : boolOverseerCost p ≤ C := by
    simp [boolOverseerCost, p, max_eq_left hCp, max_eq_right hC0]
  have hqCost : boolOverseerCost q ≤ C := by
    simp [boolOverseerCost, q, max_eq_right hCp, max_eq_right hC0]
  have hp : p ∈ boolOverseerSet C := ⟨hpLaw, hpCost⟩
  have hq : q ∈ boolOverseerSet C := ⟨hqLaw, hqCost⟩
  intro hconv
  have hm := hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = fun _ => 1 / 2 := by
    funext a
    cases a <;> simp [p, q] <;> ring
  have hmCost : boolOverseerCost ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ≤ C := hm.2
  rw [hmid] at hmCost
  norm_num [boolOverseerCost] at hmCost
  exact (not_le_of_gt hC) hmCost

/-- The requested numerical instance, with allowance `1/5` and endpoints `(4/5, 1/5)` and
`(1/5, 4/5)`. -/
theorem boolOverseerSet_one_fifth_not_convex :
    ¬ Convex ℝ (boolOverseerSet (1 / 5)) :=
  boolOverseerSet_not_convex (by norm_num) (by norm_num)

/-- Non-convexity transfers to any cost on the Boolean simplex which agrees with the concrete
two-order loss there. This is the interface used by an explicit `HierProposal` counterexample. -/
theorem not_convex_of_cost_eq_on_laws (cost : (Bool → ℝ) → ℝ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : C < 1 / 2)
    (hcost : ∀ p ∈ lawsOn [true, false], cost p = boolOverseerCost p) :
    ¬ Convex ℝ {p | p ∈ lawsOn [true, false] ∧ cost p ≤ C} := by
  have hset : {p | p ∈ lawsOn [true, false] ∧ cost p ≤ C} = boolOverseerSet C := by
    ext p
    constructor
    · rintro ⟨hp, hle⟩
      refine ⟨hp, ?_⟩
      rwa [← hcost p hp]
    · rintro ⟨hp, hle⟩
      refine ⟨hp, ?_⟩
      rwa [hcost p hp]
  rw [hset]
  exact boolOverseerSet_not_convex hC0 hC

/-- The laws on `Finset.univ` for Boolean actions are exactly the laws on the explicit list
`[true, false]`; the arbitrary enumeration order of `Finset.toList` is irrelevant. -/
theorem lawsOn_univ_bool :
    lawsOn (Finset.univ : Finset Bool).toList = lawsOn [true, false] := by
  ext p
  constructor
  · intro hp
    refine ⟨hp.1, ?_, ?_⟩
    · intro a ha
      cases a <;> simp at ha
    · have h := hp.2.2
      rw [Finset.sum_map_toList, Fintype.sum_bool] at h
      simpa [add_comm] using h
  · intro hp
    refine ⟨hp.1, ?_, ?_⟩
    · intro a ha
      exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
    · have h := hp.2.2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      rw [Finset.sum_map_toList, Fintype.sum_bool]
      simpa [add_comm] using h

variable {H A B Γ Θ ι : Type} {St : ι → Type}

/-- The literal overseer account inherits the obstruction whenever its menu has the Boolean laws
and its cost agrees with `boolOverseerCost` on those laws. The remaining step for a concrete
proposal is precisely the computation packaged as `hcost`. -/
theorem lotCost_not_convex_of_eq_on_laws [Fintype H]
    (D : HierProposal H A Bool B Γ Θ ι St) (d : Sit ι St → Bool) (s : Sit ι St) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : C < 1 / 2)
    (hlaws : lawsOn (D.hier.base.menuAt s).toList = lawsOn [true, false])
    (hcost : ∀ p ∈ lawsOn [true, false], D.lotCost d (.inr .steer) s p = boolOverseerCost p) :
    ¬ Convex ℝ {p | p ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      D.lotCost d (.inr .steer) s p ≤ C} := by
  rw [hlaws]
  exact not_convex_of_cost_eq_on_laws (fun p => D.lotCost d (.inr .steer) s p) hC0 hC hcost

end OverseerConvexObstruction

end SafeAgents

/-!
# Application to `matchData`

The computational lemmas in the following namespace evaluate `matchData` directly. They are
included so that this file is self-contained and uses only the permitted imports; the final
non-convexity proof applies the abstract obstruction and transfer theorem above instead of
repeating the endpoint arithmetic.
-/

namespace SafeAgents.OverseerConvexObstruction.MatchData

open Hierarchy Constrained Finset Responsibility
open HierProposal (meanAct)
open OpenHier (keepTo)
open SafeAgents.HierExample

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

/-- **The overseer account does not have convex sublevel sets.** At every `matchStart up`, the
lotteries `(4/5, 1/5)` and `(1/5, 4/5)` belong to the `1/5`-sublevel set, but their midpoint does
not. This proof obtains that conclusion from `lotCost_not_convex_of_eq_on_laws`. -/
theorem overseer_lotCost_not_convex (up : Sit Bool Place) :
    ¬ Convex ℝ {p | p ∈ lawsOn (matchData.hier.base.menuAt (matchStart up)).toList ∧
      matchData.lotCost truePlan (.inr .steer) (matchStart up) p ≤ (1 / 5 : ℝ)} := by
  refine lotCost_not_convex_of_eq_on_laws matchData truePlan (matchStart up)
    (by norm_num) (by norm_num) ?_ ?_
  · rw [matchStart_menu]
    exact lawsOn_univ_bool
  · intro p _
    rw [lotCost_matchStart]
    rfl

end SafeAgents.OverseerConvexObstruction.MatchData
