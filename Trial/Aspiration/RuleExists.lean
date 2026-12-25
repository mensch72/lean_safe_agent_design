import Trial.Aspiration.Rule
import Trial.Aspiration.SetValuedSplit

/-!
# Trial: a rule that propagates inside a self-supporting family (plan task 9.2)

The statement `exists_rule` of `Trial/Aspiration/Rule.lean`, moved here unchanged.  `[open]`: it
carries `sorry`.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

section Guarantee

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [IsStrictOrderedRing K]

/-- **a rule that propagates inside a self-supporting family**: for every non-empty aspiration
inside the family's set at `x₀` there is a rule, with aspiration sets as labels, whose value lies
in the aspiration (statement; from the three existence statements of the splits and
`AspRule.value_mem`; task 9.2).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `F`: the family of sets, at the states, the pending moves and the actions
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hst`, `hpend`, `hact`: the hypotheses that the sets of `F` are convex
* `x₀`: the start state
* `ℰ`: the aspiration at `x₀`
* `hℰ`: the hypothesis `ℰ ⊆ F.st x₀`
* `hne`: the hypothesis that `ℰ` is not empty

The result is a rule `r` with labels `Set V`, `r.mean = id`, on the menus of `G`, with
`r.value P contV (x₀, ℰ) ∈ ℰ`. -/
theorem exists_rule [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    {F : Family G V} (hF : P.SelfSupporting F) (hst : ∀ x, Convex K (F.st x))
    (hpend : ∀ x e y, Convex K (F.pend x e y)) (hact : ∀ x e y a, Convex K (F.act x e y a))
    (x₀ : X) (ℰ : Set V) (hℰ : ℰ ⊆ F.st x₀) (hne : ℰ.Nonempty) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.value P contV (x₀, ℰ) ∈ ℰ := by
  sorry
end Guarantee

end Aspiration

end SafeAgents
