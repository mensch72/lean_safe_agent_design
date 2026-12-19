import Trial.Mind.Inference

/-!
# Trial: the open statements of active inference (plan task 2.7)

The statements marked S in `notes/active-inference.md`, Section 1.2: the sophisticated value of a
fixed procedure is its linear value on the form with a mind (value consistency in the path law,
ruling 94 (a)).  Nothing imports this file.

* `sophFixed_eq_linear`: for every rule whose memories are beliefs given the memory and that
  believes only successors.  Without the second hypothesis the statement is false: `noUpdate` in
  the two-doors example, with the occupation measure as the start memory (the Result section of
  the note).
* `sophFixed_eq_linear_bayes`: for `bayes` with the own action as an input, from the point mass
  at the start; it rests on `Filter.exact` and `fwd_factor` (task 5.2, `sorry` on `main`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-- statement (expected): **the sophisticated value of a fixed procedure is its linear value**, for
every rule whose memories are beliefs given the memory (`IsBeliefAt`) and that believes only
successors at `(G, σ, see)`, at a horizon at least the rank of the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hU`: at `(G, σ, see)` the rule believes only successors
* `x₀`: the start state
* `b₀`: the start memory
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. -/
theorem sophFixed_eq_linear [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀ := by
  sorry

/-- statement (expected): **with `bayes` and the own action as an input, the sophisticated value
of a fixed procedure is its linear value**, from the point mass at the start, if the sensor shows
`r` its own play (via `Filter.exact` and `fwd_factor`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `x₀`: the start state
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is the equation of the two values with the rule `UpdateRule.ownInput r dec bayes`. -/
theorem sophFixed_eq_linear_bayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see (UpdateRule.ownInput r dec bayes) r cost pol (x₀, FinDist.pure x₀)
      = sophFixed G σ see (UpdateRule.ownInput r dec bayes) r cost pol n (FinDist.pure x₀) := by
  sorry

end Mind
end SafeAgents
