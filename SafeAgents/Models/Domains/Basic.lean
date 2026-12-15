import SafeAgents.Models.Round

/-!
# Domains as classes of models

A domain is a class of models (plan decision 16; ruling 78): `RoundDomain` over the Round domain as
a type, `GenDomain` on the general layer (triples of a world model, a record and a profile). Here
are the Round domain as a type (`roundDomain`), parts of domains (`SubDomain`), admissible pairs
(`Adm`), and two named domains of the axioms: the models with absorbing goals (`absorbingDomain`)
and the coverage domain of the general layer (`coverageDomain`). The SemiMarkov domain on the
general layer reads the capability and is in `SafeAgents/Power/Axioms/Domains.lean`.

Moved from `Trial/Power/Axioms/Common.lean`, `Trial/Power/Axioms/Findings.lean` and
`Trial/Power/Axioms/Parallel.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

/-! ### Domains and admissible pairs -/

/-- **A domain**: a class of models of the type `RoundModel`, for all numbers of humans and all
types of states, actions and labels.  The binders are strict-implicit, so that `𝒟 M` can be
written and `𝒟` can be passed on as it is.  Mathematically a predicate on all Round models with
scalars `K`.

* `K`: the scalars of the models

The result is the type of such predicates (in `Type 1`, as it quantifies over types). -/
abbrev RoundDomain (K : Type) : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ K → Prop

/-- **The Round domain as a type**: the models that satisfy the laws `RoundModel.WF`, among them
coverage (G1).

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws

The result is a domain. -/
def roundDomain (K : Type) [Semiring K] [PartialOrder K] : RoundDomain K :=
  fun _ _ _ _ _ M => M.WF

variable {K : Type}

/-- The domain `𝒟` is a part of the domain `𝒟'`: `𝒟 ⊆ 𝒟'`, every model of `𝒟` is one of `𝒟'`.

* `K`: the scalars
* `𝒟`: the smaller domain
* `𝒟'`: the larger domain

The result is a proposition. -/
def SubDomain (𝒟 𝒟' : RoundDomain K) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄ (M : RoundModel n St Ar Ah Γ K), 𝒟 M → 𝒟' M

/-- **A domain on the general layer**: a class of triples of a world model, a record whose goal
sets are over the labels (aims are labels, as for listed goals) and a profile, for all
signatures, labels and states.  The binders are strict-implicit, as in `RoundDomain`.

* `K`: the scalars of the models

The result is the type of such predicates on triples `(W, H, π)`. -/
abbrev GenDomain (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃Γ X : Type⦄, WorldModel S X K → HumanModel S (GoalSet Γ Γ X K) Γ X K →
    Profile S K → Prop

/-- **An admissible pair**: a model of the domain and a policy of its robot.  The axioms of the
EMPO paper quantify over all goals and all policies; here the believed behaviour of the humans
is part of the model (`cond` and `joint`, rulings 4, 22 and 26), and the robot's policy is the
parameter (plan decision 13).

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a policy
* `𝒟`: the domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model
* `M`: the model
* `πr`: the robot's policy, per state

The result is a proposition: `M ∈ 𝒟` and `πr` is a policy on the robot's menu. -/
def Adm [Semiring K] [PartialOrder K] (𝒟 : RoundDomain K) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) : Prop :=
  𝒟 M ∧ IsPolicy M.robotMenu πr

end SafeAgents

namespace SafeAgents

section Conflict

/-- **The goals of the model are absorbing**: a play that is in a goal stays in it.  For every goal
`g` of every human, every non-terminal state in `g`, every action of the menus and every charged
next state `s'`, `s'` is in `g`.

* `K`: the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel`
* `M`: the model

The result is a proposition. -/
def RoundModel.GoalsAbsorbing {K : Type} [Zero K] {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) : Prop :=
  ∀ h, ∀ g ∈ M.goals h, ∀ s, M.target g s = true → M.terminal s = false →
    ∀ ar ∈ M.robotMenu s, ∀ as, M.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      M.target g s' = true

/-- The part of the Round domain whose models have absorbing goals.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field

The result is a domain: the models with `M.WF` and `M.GoalsAbsorbing`. -/
def absorbingDomain (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    RoundDomain K :=
  fun _ _ _ _ _ M => M.WF ∧ M.GoalsAbsorbing

end Conflict

end SafeAgents

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The coverage domain of the general layer**: well-formed world models, profiles that are
policies, and records whose goal sets of each human are finite lists of reach goals with themselves
as aims, such that every state lies in a goal of every relevant human (coverage (G1)).  It has no
parameters: it is a domain over ℝ, the predicate on a triple `(W, H, π)` given by these clauses. -/
def coverageDomain : GenDomain ℝ := fun _ Γ _ W H π =>
  W.WF ∧ π.IsPolicy ∧
  (∀ h, ∃ gl : List Γ, gl.Nodup ∧ ∀ g, (H.goals h).carrier g ↔ g ∈ gl) ∧
  (∀ h g, (H.goals h).carrier g →
    (∃ tg, (H.goals h).meaning g = Meaning.reach tg) ∧ (H.goals h).aims g = [g]) ∧
  (∀ x, ∀ h ∈ H.relevant x, ∃ g tg, (H.goals h).carrier g ∧
    (H.goals h).meaning g = Meaning.reach tg ∧ tg x = true)

end SafeAgents
