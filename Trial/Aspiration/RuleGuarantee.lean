import Trial.Aspiration.Rule
import Trial.Aspiration.SetValuedSplit

/-!
# Trial: the guarantee of the aspiration rule (plan task 9.2)

The statements `feas_eq_values_hist` and `guarantee` of `Trial/Aspiration/Rule.lean`, moved here
unchanged.  `feas_eq_values_hist` is `[open]` (it carries `sorry`); `guarantee` is proved from it.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

section Guarantee

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [IsStrictOrderedRing K]

/-- **completeness with history-dependent policies**: the feasibility set at `x₀` is the set of the
values at `(x₀, [])` of the free movers' history-dependent policies on the menu, for singleton
continuation sets (statement; task 9.2).  No hypothesis like `SourceDetermined` is needed: the
history records the source.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state

The result is the equality of `P.feas x₀` with the set of the values `(AspRule.ofHistory x₀ (fun
_ => Set.univ) pol).value P contV (x₀, [])` over the history-dependent policies `pol` that are
policies at the draws. -/
theorem feas_eq_values_hist [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) :
    P.feas x₀ = {u | ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      u = (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, [])} := by
  sorry
/-- **the guarantee** (plan Section 5.11, test case 2): if the aspiration meets the feasibility set
at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the
aspiration.  As an existence statement it needs neither memory nor propagation; it follows from
`feas_eq_values_hist`, and the convexity of the aspiration is not used.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state
* `ℰ₀`: the aspiration at `x₀`
* `hmeet`: the hypothesis that `ℰ₀` meets the feasibility set `P.feas x₀`

The result is a history-dependent policy `pol`, a policy at the draws after every history, whose
value at `(x₀, [])` lies in `ℰ₀`. -/
theorem guarantee [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X)
    (ℰ₀ : Set V) (hmeet : (ℰ₀ ∩ P.feas x₀).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, []) ∈ ℰ₀ := by
  obtain ⟨u, hu, hf⟩ := hmeet
  rw [feas_eq_values_hist hG P hσ contV hcont x₀] at hf
  obtain ⟨pol, hpol, rfl⟩ := hf
  exact ⟨pol, hpol, hu⟩
end Guarantee

end Aspiration

end SafeAgents
