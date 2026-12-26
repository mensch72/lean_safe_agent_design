import Trial.Rules.HierPlayExample
import Trial.Rules.OverseerPlans

/-!
# The overseer's capability on the example with two levels

The models are those of `Trial/Rules/HierExample.lean`: at the start the robot goes one of two ways,
and the play ends at one of two ends.

* `assist_orders`: the data for the proposed rule in that file meet the laws for moves under an
  order (`HierProposal.OrdersOk`).
* `matchData`: here the overseer picks a way, too, and the play ends at the first end if both pick
  the same way, and at the second if not. A robot that takes each way with chance 1/2 leaves an
  overseer that does not see its present action the capability 1/2 to prevent the second end
  (`capability_unseen`), and an overseer that sees the action the capability 1
  (`capability_seen`).
-/

namespace SafeAgents

namespace HierExample

open Hierarchy Constrained

open Responsibility (lmax lmax_le le_lmax)

/-- **The data of the example meet the laws for moves under an order.** -/
theorem assist_orders : assistData.OrdersOk where
  ne_nil s hs := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    exact List.cons_ne_nil () []
  prob ix up _ a _ _ _ := Meas.isProb_pure _
  leads s hs a ha _ _ := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    exact ok.act true (0 : Fin 3) up (hand_start up) rfl a ha

/-- **Data in which the robot and the overseer each pick a way.** The move ends at place 1 if both
pick the same way, and at place 2 if not. The rest is as in `assistData`. -/
noncomputable def matchData : HierProposal Unit Unit Bool Bool Unit Unit Bool Place :=
  { assistData with
    orders := fun _ _ => [true, false]
    ordered := fun _ _ a x => Meas.pure (0, if a = x then (1 : Fin 3) else (2 : Fin 3)) }

/-- **These data meet the laws of the data**, too. -/
theorem match_ok : matchData.Ok := ⟨assistOk.hier, assistOk.given, assistOk.aim⟩

/-- **These data meet the laws for moves under an order.** -/
theorem match_orders : matchData.OrdersOk where
  ne_nil s hs := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    exact List.cons_ne_nil true [false]
  prob ix up _ a _ _ _ := Meas.isProb_pure _
  leads s hs a _ x _ := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    intro m hm
    have e : m = ((0 : ℝ), if a = x then (1 : Fin 3) else (2 : Fin 3)) := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hm) (Finsupp.single_eq_of_ne hne)
    rw [e]
    exact rank_move (by split_ifs <;> decide) up

/-- The cell of the second end.

* `s`: the situation -/
def second (s : Sit Bool Place) : Bool := s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2)

/-- What an order brings, on average, for a function that is 1 at the first end and 0 at the second.

* `f`: the function
* `up`: the chain above
* `h1`, `h2`: its values at the two ends
* `a`, `x`: the way that the robot picks, and the way that the overseer picks

The result is an equation: 1 if both pick the same way, and 0 if not. -/
theorem after_match {f : Sit Bool Place → ℝ} {up : Sit Bool Place}
    (h1 : f ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1)
    (h2 : f ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up) = 0) (a x : Bool) :
    matchData.orderMoves.after f ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) a x =
      if a = x then 1 else 0 := by
  refine (Meas.expect_pure ((0 : ℝ), if a = x then (1 : Fin 3) else (2 : Fin 3)) _).trans ?_
  by_cases h : a = x
  · rw [ite_eq_left h]
    simp only [h, ite_true]
    exact h1
  · rw [ite_eq_right h]
    simp only [h, ite_false]
    exact h2

/-- **The robot that takes each way with chance 1/2.**

* the arguments: the situation and the way

The result is a chance. -/
noncomputable def evenly (_ : Sit Bool Place) (_ : Bool) : ℝ := 1 / 2

/-- **An overseer that does not see the robot's present action** can prevent the second end with
chance 1/2, if the robot takes each way with chance 1/2.

* `up`: the chain above

The result is an equation. -/
theorem capability_unseen (up : Sit Bool Place) :
    matchData.canPrevent second evenly ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 / 2 := by
  have h1 : matchData.canPrevent second evenly ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 :=
    back_end _ _ evenly (by decide) (fun i up => by simp [second]) up true
  have h2 : matchData.canPrevent second evenly ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 :=
    back_end _ _ evenly (by decide) (fun i up => by simp [second]) up true
  rw [HierProposal.canPrevent_move match_orders second evenly (moves_start up)]
  have h3 : ∀ x : Bool, (HierProposal.meanAct
      (matchData.hier.base.menuAt ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up))
      (evenly ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)) fun a =>
        matchData.orderMoves.after (matchData.canPrevent second evenly)
          ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) a x) = 1 / 2 := fun x => by
    simp only [after_match h1 h2]
    show ∑ a : Bool, (1 / 2 : ℝ) * (if a = x then 1 else 0) = 1 / 2
    rw [Fintype.sum_bool]
    cases x <;> norm_num
  exact le_antisymm (lmax_le _ (List.cons_ne_nil true [false]) fun x _ => (h3 x).le)
    ((h3 true).ge.trans (le_lmax _ (List.mem_cons_self (a := true) (l := [false])) rfl))

/-- **An overseer that sees the robot's present action** can prevent the second end for sure,
whatever law the robot follows.

* `p`, `hp`: the robot's policy, with a law on each menu
* `up`: the chain above

The result is an equation. -/
theorem capability_seen {p : Sit Bool Place → Bool → ℝ} (hp : data.Laws p) (up : Sit Bool Place) :
    matchData.canPreventSeen second p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 := by
  have h1 : matchData.canPreventSeen second p ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 :=
    back_end _ _ p (by decide) (fun i up => by simp [second, HierProposal.outside]) up true
  have h2 : matchData.canPreventSeen second p ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 :=
    back_end _ _ p (by decide) (fun i up => by simp [second, HierProposal.outside]) up true
  rw [HierProposal.canPreventSeen_move match_orders second p (moves_start up)]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (p _ a * ·) ?_)
    (OpenHier.meanAct_const (hp _ (moves_start up)) 1)
  refine le_antisymm (lmax_le _ (List.cons_ne_nil true [false]) fun x _ => ?_) ?_
  · rw [after_match h1 h2]
    split_ifs <;> norm_num
  · refine le_trans (le_of_eq ?_) (le_lmax _
      (show a ∈ matchData.ordersAt ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) from ?_) rfl)
    · rw [after_match h1 h2, ite_eq_left rfl]
    · cases a
      · exact List.mem_cons_of_mem true (List.mem_cons_self (a := false) (l := []))
      · exact List.mem_cons_self (a := true) (l := [false])

end HierExample

end SafeAgents
