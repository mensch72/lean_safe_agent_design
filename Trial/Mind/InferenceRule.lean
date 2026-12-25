import Trial.Mind.InferenceBayes

/-!
# Trial: the value that a decision rule reads is the linear value of its own play (plan task 2.7)

Value consistency in the path law (ruling 94 (a)) for a decision rule that reads its action values,
as a soft rule does, and not only for a fixed procedure: the value `sophV` that the recursion
computes at the start is the linear value, on the form with a mind, of the procedure `sophPol`
that the rule itself induces.  The recursion is a mean in `r`'s own predictive law; the linear
value is the mean total cost of the play of the model.

* `sophV_eq_sophFixed`: the value of a rule is the value of its own procedure, for a rule that
  reads the action values on the menu only (`ReadsMenu`) and an updating rule that believes only
  successors at the readings of moves.  No hypothesis on the beliefs.
* `sophV_eq_linear_general`: if moreover every memory is the belief given the memory under the
  rule's own play, that value is the linear value.
* `sophV_eq_linear_bayes`: with `bayes` and the own action as an input, from the point mass at the
  start, for every such rule, if the sensor shows `r` its own play.
* `TwoDoors.sophV_soft_eq_linear`: the soft rule in the two-doors example, 676/289 on both sides.

`N` is the horizon of the action values that the procedure reads; every `N` with `n ≤ N + 1` will
do (`sophPol_consistent`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-- **the value of a decision rule is the value of its own procedure**, at a horizon at least the
rank of every state that the memory holds possible.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `N`: the horizon of the action values that the procedure reads
* `n`: the horizon (bound in the result)
* `b`: the memory (bound in the result)

The result is: if `n ≤ N + 1` and every state that `b` holds possible has a rank at most `n`, then
`sophV … rule n b = sophFixed … (sophPol … rule N) n b`. -/
theorem sophV_eq_sophFixed [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule)
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x') (N : ℕ) :
    ∀ (n : ℕ) (b : FinDist K X), n ≤ N + 1 → (∀ x, Poss b x → G.rank x ≤ n) →
      sophV G σ see U r cost rule n b
        = sophFixed G σ see U r cost (sophPol G σ see U r cost rule N) n b := by
  intro n
  induction n with
  | zero => intro b _ _; rfl
  | succ n ih =>
    intro b hN hb
    have hrank : ∀ m, G.IsMove m → ∀ x', Poss (U G σ see b (see.ofMove m)) x' →
        G.rank x' ≤ n := by
      intro m hm x' hx'
      obtain ⟨x, hx, m', hm', hs, hd⟩ := hU b m x' hm hx'
      have h1 := hG.rank_lt m' hm'
      have h2 := hb x hx
      rw [hs, hd] at h1
      omega
    exact sophV_congr_moves G σ see U r cost rule _ n n hσ.onMenu b
      (fun e β a ha => (hrule b (sophQ G σ see U r cost rule n b)).onMenu e β a ha)
      (fun e β => hmenu b e β _ _ fun a ha => sophQ_congr_moves G σ see U r cost rule rule n N b
        (fun m hm => sophV_fuel_le_of_moves G σ see U r cost rule hG hσ hrule hmenu Poss hPoss hU
          n N (by omega) _ (hrank m hm)) e β a ha)
      fun m hm => ih _ (by omega) (hrank m hm)

/-- **the value of a decision rule is the linear value of its own procedure**, if every memory is
the belief given the memory under the rule's own play: value consistency in the path law (ruling
94 (a)) for a rule that reads its action values.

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
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `x₀`: the start state
* `b₀`: the start memory
* `N`: the horizon of the action values that the procedure reads
* `hbel`: every memory is the belief given the memory, on the form with a mind from `(x₀, b₀)`
  under the rule's policy
* `n`: the horizon
* `hN`: `n ≤ N + 1`
* `hn`: every state that `b₀` holds possible has a rank at most `n`

The result is `fixedValue … (sophPol … rule N) (x₀, b₀) = sophV … rule n b₀`. -/
theorem sophV_eq_linear_general [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule)
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X) (N : ℕ)
    (hbel : IsBeliefAt (withMind G see (U G σ see)) (sophPolicy G σ see U r cost rule N) (x₀, b₀)
      Prod.snd Prod.fst id)
    (n : ℕ) (hN : n ≤ N + 1) (hn : ∀ x, Poss b₀ x → G.rank x ≤ n) :
    fixedValue G σ see U r cost (sophPol G σ see U r cost rule N) (x₀, b₀)
      = sophV G σ see U r cost rule n b₀ := by
  rw [sophV_eq_sophFixed G σ see U r cost rule hG hσ hrule hmenu Poss hPoss hU N n b₀ hN hn]
  exact sophFixed_eq_linear_general G σ see U r cost _ hG hσ
    (fun b => hrule b (sophQ G σ see U r cost rule N b)) Poss hPoss hU x₀ b₀ hbel n hn

/-- **with `bayes` and the own action as an input, the value of a decision rule is the linear value
of its own procedure**, from the point mass at the start, if the sensor shows `r` its own play.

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
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `x₀`: the start state
* `n`: the horizon
* `N`: the horizon of the action values that the procedure reads
* `hn`: the rank of `x₀` is at most `n`
* `hN`: `n ≤ N + 1`

The result is the equation of the linear value of `sophPol … rule N` and of `sophV … rule n`, with
the rule `UpdateRule.ownInput r dec bayes`. -/
theorem sophV_eq_linear_bayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule) (hsee : SeesOwnPlay G r see dec) (x₀ : X) (n N : ℕ)
    (hn : G.rank x₀ ≤ n) (hN : n ≤ N + 1) :
    fixedValue G σ see (UpdateRule.ownInput r dec bayes) r cost
        (sophPol G σ see (UpdateRule.ownInput r dec bayes) r cost rule N) (x₀, FinDist.pure x₀)
      = sophV G σ see (UpdateRule.ownInput r dec bayes) r cost rule n (FinDist.pure x₀) := by
  classical
  exact sophV_eq_linear_general G σ see _ r cost rule hG hσ hrule hmenu FinDist.Charges
    (fun _ _ h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h))
    (fun b m x' hm h => ownInput_bayes_succ G σ see r dec hσ.onMenu hsee b m x' hm h) x₀ _ N
    (ownInput_bayes_isBeliefAt G σ see r dec _ hG hσ (fun b => hrule b _) hsee x₀) n hN
    fun x hx => by rw [FinDist.Charges.of_pure hx]; exact hn

namespace TwoDoors

/-- the value that the soft rule computes at the start, with `bayes` and the own action as an input,
is 676/289, by the kernel.  It has no parameters; the result is the equation. -/
theorem sophV_ownInput_soft_start :
    sophV game unif see (UpdateRule.ownInput .r Prod.fst bayes) .r cost soft 3
      (FinDist.pure start) = 676 / 289 := by
  rw [cost_eq]
  decide +kernel

/-- **the two doors, the soft rule**: the value 676/289 that the soft rule computes at the start is
the mean total cost of its own play in the model (`sophV_eq_linear_bayes`).  It has no parameters;
the result is the equation of the linear value of the rule's procedure and 676/289. -/
theorem sophV_soft_eq_linear :
    fixedValue game unif see (UpdateRule.ownInput .r Prod.fst bayes) .r cost
      (sophPol game unif see (UpdateRule.ownInput .r Prod.fst bayes) .r cost soft 2)
      (start, FinDist.pure start) = 676 / 289 :=
  (sophV_eq_linear_bayes game unif see .r Prod.fst cost soft game_wf unif_isPolicy soft_isPolicy
    (softWith_readsMenu ex2) seesOwnPlay start 3 2 (by decide +kernel) le_rfl).trans
    sophV_ownInput_soft_start

end TwoDoors

end Mind
end SafeAgents
