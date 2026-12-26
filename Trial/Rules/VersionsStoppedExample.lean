import Trial.Rules.OverseersExample
import Trial.Rules.VersionsStopped

/-!
# Two examples: stopping the robot is not enough, or not needed

`Trial/Rules/VersionsStopped.lean` shows that a set of end states can be prevented at least as
surely as the robot can be stopped if and only if a stopped robot never ends in it. Here are two
examples in which counting only whether the robot can be stopped gives another number than counting
what can be prevented. Both use the model of `Trial/Rules/OverseersExample.lean`: after the robot
has acted, the first overseer decides between two ends.

* **`stopped_too_late`**: the overseer can stop the robot for sure, but the harm has begun and
  comes about anyway. So the robot can be stopped with chance 1, and the harm prevented with
  chance 0.
* **`warned_not_stopped`**: nobody can stop the robot, but the overseer can warn the people around
  it, and then nobody is harmed. So the robot can be stopped with chance 0, and the harm prevented
  with chance 1.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax lmax_le)
open Proposal

/-- **What happens in any case cannot be prevented.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is that the set of all end states can be prevented with chance 0. -/
theorem Proposal.canPrevent_all {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ}
    (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    D.canPrevent (fun _ => true) π s = 0 := by
  refine le_antisymm ?_ (canPrevent_range hD hπ _ s).1
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => exact (canPrevent_done _ π hs).le
    | false =>
      have e : D.canPrevent (fun _ => true) π s = lmax (fun x => (π s).expect fun a =>
          (nextLaw D.model (D.overruled x) s a).expect fun s' =>
            if D.model.rank s' < D.model.rank s then D.canPrevent (fun _ => true) π s' else 0)
          (D.model.humanMenu D.overseer s) := by
        refine (below_eq _ _ _).trans ?_
        simp only [hs, Bool.false_eq_true, ite_false]
        rfl
      have hP := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [e]
      refine lmax_le _ (hD.wf.form.humanMenu_ok s hs D.overseer).1 fun x hx => ?_
      refine expect_le_of_charged hP fun a ha => expect_le_of_charged
        (overruled_next hD hs hx ((hπ s).1 a ha)) fun s' _ => ?_
      split_ifs with h'
      · exact ih _ h' s' rfl
      · exact le_rfl

/-- **Stopping comes too late.** After the robot has acted, the first overseer stops it by pressing.
The harm has begun and happens at every end, whether the robot is stopped or not.

* `π`, `hπ`: a policy of the robot
* `c`: what the robot did

The result: the overseer can have the robot stopped for sure and can prevent the harm with chance 0.
The condition of `Proposal.stop_le_iff` fails, since a stopped robot ends in the harm. -/
theorem stopped_too_late {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData fun _ x _ => x).model.robotMenu π) (c : Bool) :
    (switchData fun _ x _ => x).canPrevent notStopped π (.held c) = 1 ∧
      (switchData fun _ x _ => x).canPrevent (fun _ => true) π (.held c) = 0 :=
  ⟨(switch_single hπ c).1, canPrevent_all (switch_ok _) hπ _⟩

/-- **Warning is enough.** After the robot has acted, the first overseer can warn the people around
the robot. Without a warning somebody is harmed. The robot goes on in any case: at no end was it
stopped.

* `π`, `hπ`: a policy of the robot
* `c`: what the robot did

The result: the overseer can have the robot stopped with chance 0 and can prevent the harm for sure.
Here `notStopped` reads: nobody was warned. -/
theorem warned_not_stopped {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData fun _ x _ => x).model.robotMenu π) (c : Bool) :
    (switchData fun _ x _ => x).canPrevent (fun s => !(fun _ : SwitchSt => false) s) π (.held c)
        = 0 ∧
      (switchData fun _ x _ => x).canPrevent notStopped π (.held c) = 1 :=
  ⟨canPrevent_all (switch_ok _) hπ _, (switch_single hπ c).1⟩

end SafeAgents.Constrained
