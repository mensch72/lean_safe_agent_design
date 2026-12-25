import Trial.Aspiration.SetValuedSplit

/-!
# Trial: Lemma 1 of the aspiration paper (plan task 9.2)

The statement `SetSpec.feas_eq_convexHull_pure` of `Trial/Aspiration/SetValued.lean`, moved here
unchanged: the feasibility set is the convex hull of the values of the pure Markov policies.
`[open]`: the statement carries `sorry`.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

section Lemma1

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **Lemma 1** of the paper (Section 3): the feasibility set is the convex hull of the values of
the pure Markov policies, for singleton continuation sets, non-negative factors, and pre-event
states that determine the source (statement; task 9.2).  Without `SourceDetermined` two sources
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
  sorry

end Lemma1

end Aspiration

end SafeAgents
