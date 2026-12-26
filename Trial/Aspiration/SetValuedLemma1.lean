import Trial.Aspiration.SetValuedJoint

/-!
# Trial: Lemma 1 of the aspiration paper: feasible values are mixtures of those of pure policies

The statement `SetSpec.feas_eq_convexHull_pure` of `Trial/Aspiration/SetValued.lean`, proved here
unchanged: the feasibility set is the convex hull of the values of the pure Markov policies.  It
goes through the randomised state policies:

* `SetSpec.feas_eq_values_markov`: with non-negative factors and `SourceDetermined` the feasibility
  set is the set of the values of the state policies, so no history and no memory is needed to
  reach a feasible value (`SetSpec.exists_freeValue_eq`, `Trial/Aspiration/SetValuedJoint.lean`).
* `SetSpec.feas_eq_convexHull_pure`: a randomised law is replaced by pure ones, one pending move at
  a time (`SetSpec.freeValue_mem_hull_pure`, `Trial/Aspiration/SetValuedMarkov.lean`).

Neither `SourceDetermined` nor the sign of the factors can be dropped
(`Trial/Aspiration/SetValuedCounter.lean`).
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

section Lemma1

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **completeness of state policies**: the feasibility set is the set of the values of the
(randomised) state policies of the free movers, for singleton continuation sets, non-negative
factors, and pre-event states that determine the source.  So under these hypotheses every value
that a policy with memory reaches at `x` (`feas_eq_values_hist`) is reached without memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `hκ`: the hypothesis that every factor `P.κ m` is `≥ 0`
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`: the state

The result is the equality of `P.feas x` with the set of the linear values at `x` under
`P.σ.updateGroup P.free τ` over the state policies `τ` of `G`. -/
theorem SetSpec.feas_eq_values_markov [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (P : SetSpec G V) (hG : G.WF) (hσ : P.σ.IsPolicyAtDraws G)
    (hκ : ∀ m, 0 ≤ P.κ m) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    (hsrc : SourceDetermined G) (x : X) :
    P.feas x = {u | ∃ τ : StatePolicy S X K, τ.IsPolicy G ∧
      u = (P.lin (P.σ.updateGroup P.free τ) contV).value 0 x} := by
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨τ, hτ, he⟩ := P.exists_freeValue_eq hG hσ hκ contV hcont hsrc (G.rank x + 1)
      (FinDist.pure x) (fun _ => u) (FinDist.isProb_pure x).1
      (fun z hz => by rw [FinDist.Charges.of_pure hz]; exact Nat.lt_succ_self _)
      (fun z hz => by rw [FinDist.Charges.of_pure hz]; exact hu)
    rw [FinDist.expect_pure, FinDist.expect_pure] at he
    exact ⟨τ, hτ, he⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact P.linear_mem_feas hG.rank_lt hσ.onMenu τ hτ.atDraws
      (fun x p hp _ => (hG.menu_ok x p hp).1) contV (fun x => by rw [hcont]; rfl) x

/-- **Lemma 1** of the paper (Section 3) [proved]: the feasibility set is the convex hull of the
values of the pure Markov policies, for singleton continuation sets, non-negative factors, and
pre-event states that determine the source (task 9.2).  Without `SourceDetermined` two sources
that draw the same pending move must share the law of a state policy there.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `hκ`: the hypothesis that every factor `P.κ m` is `≥ 0`
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`: the state

The result is the equality of `P.feas x` with the convex hull of the linear values at `x` under
`P.σ.updateGroup P.free τ` over the pure state policies `τ` on the menu. -/
theorem SetSpec.feas_eq_convexHull_pure [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (P : SetSpec G V) (hG : G.WF) (hσ : P.σ.IsPolicyAtDraws G)
    (hκ : ∀ m, 0 ≤ P.κ m) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    (hsrc : SourceDetermined G) (x : X) :
    P.feas x = convexHull K {u | ∃ τ, PureOn G τ ∧
      u = (P.lin (P.σ.updateGroup P.free τ) contV).value 0 x} := by
  apply Set.Subset.antisymm
  · intro u hu
    rw [P.feas_eq_values_markov hG hσ hκ contV hcont hsrc x] at hu
    obtain ⟨τ, hτ, rfl⟩ := hu
    exact P.freeValue_mem_hull_pure contV hG hσ.onMenu hsrc x τ hτ
  · refine convexHull_min ?_ (P.feas_convex hG.rank_lt hσ.onMenu
      (fun x => by rw [hcont]; exact convex_singleton _) x)
    rintro _ ⟨τ, hτ, rfl⟩
    rw [P.feas_eq_values_markov hG hσ hκ contV hcont hsrc x]
    exact ⟨τ, hτ.1, rfl⟩

end Lemma1

end Aspiration

end SafeAgents
