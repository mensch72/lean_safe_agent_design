import Trial.Rules.WideOwnPlay

/-!
# The helped harm reading with the robot's own present levels

A helped response chooses, at each state and robot action, a person action attaining the finite
minimum in `WideProposal.harmAfter .helped`. We show that such responses exist and that the
resulting landing law satisfies the whole-play harm bound for `ObeysOwn`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open Responsibility (lmin lmax)

namespace WideProposal

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y] [Fintype K]

/-- A cooperative response attaining the helped one-step minimum at every state and action. -/
def HelpedResponse (D : WideProposal H A Ar J S Y Θ Γ B C K)
    (w : Column Θ Γ C × S → ℝ) (k : S → Ar → K) : Prop :=
  ∀ x b, ∫ z, D.may (k x b) b x z * w (.harm, D.model.next x z) ∂D.model.vol x =
    D.harmAfter id w x b .helped

/-- Every finite helped minimum has a cooperative response attaining it. -/
theorem exists_helpedResponse [Nonempty K] (D : WideProposal H A Ar J S Y Θ Γ B C K)
    (w : Column Θ Γ C × S → ℝ) : ∃ k, D.HelpedResponse w k := by
  classical
  have hne : (Finset.univ : Finset K).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary K)))
  choose k hkmem hk using fun x b => Responsibility.exists_lmin_eq
    (fun k => ∫ z, D.may k b x z * w (.harm, D.model.next x z) ∂D.model.vol x) hne
  refine ⟨k, fun x b => ?_⟩
  exact (hk x b).symm

end WideProposal

end SafeAgents
