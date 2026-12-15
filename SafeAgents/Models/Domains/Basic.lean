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
written and `𝒟` can be passed on as it is. -/
abbrev RoundDomain (K : Type) : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ K → Prop

/-- **The Round domain as a type**: the models that satisfy the laws `RoundModel.WF`, among them
coverage (G1). -/
def roundDomain (K : Type) [Semiring K] [PartialOrder K] : RoundDomain K :=
  fun _ _ _ _ _ M => M.WF

variable {K : Type}

/-- the domain `𝒟` is a part of the domain `𝒟'` -/
def SubDomain (𝒟 𝒟' : RoundDomain K) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄ (M : RoundModel n St Ar Ah Γ K), 𝒟 M → 𝒟' M

/-- **A domain on the general layer**: a class of triples of a world model, a record whose goal
sets are over the labels (aims are labels, as for listed goals) and a profile, for all
signatures, labels and states.  The binders are strict-implicit, as in `RoundDomain`. -/
abbrev GenDomain (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃Γ X : Type⦄, WorldModel S X K → HumanModel S (GoalSet Γ Γ X K) Γ X K →
    Profile S K → Prop

/-- **An admissible pair**: a model of the domain and a policy of its robot.  The axioms of the
EMPO paper quantify over all goals and all policies; here the believed behaviour of the humans
is part of the model (`cond` and `joint`, rulings 4, 22 and 26), and the robot's policy is the
parameter (plan decision 13). -/
def Adm [Semiring K] [PartialOrder K] (𝒟 : RoundDomain K) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) : Prop :=
  𝒟 M ∧ IsPolicy M.robotMenu πr

end SafeAgents

namespace SafeAgents

section Conflict

/-- **the goals of the model are absorbing**: a play that is in a goal stays in it -/
def RoundModel.GoalsAbsorbing {K : Type} [Zero K] {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ K) : Prop :=
  ∀ h, ∀ g ∈ M.goals h, ∀ s, M.target g s = true → M.terminal s = false →
    ∀ ar ∈ M.robotMenu s, ∀ as, M.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      M.target g s' = true

/-- the part of the Round domain whose models have absorbing goals -/
def absorbingDomain (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    RoundDomain K :=
  fun _ _ _ _ _ M => M.WF ∧ M.GoalsAbsorbing

end Conflict

end SafeAgents

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the coverage domain of the general layer**: well-formed world models, profiles that are
policies, and records whose goal sets of each human are finite lists of reach goals with themselves
as aims, such that every state lies in a goal of every relevant human (coverage (G1)) -/
def coverageDomain : GenDomain ℝ := fun _ Γ _ W H π =>
  W.WF ∧ π.IsPolicy ∧
  (∀ h, ∃ gl : List Γ, gl.Nodup ∧ ∀ g, (H.goals h).carrier g ↔ g ∈ gl) ∧
  (∀ h g, (H.goals h).carrier g →
    (∃ tg, (H.goals h).meaning g = Meaning.reach tg) ∧ (H.goals h).aims g = [g]) ∧
  (∀ x, ∀ h ∈ H.relevant x, ∃ g tg, (H.goals h).carrier g ∧
    (H.goals h).meaning g = Meaning.reach tg ∧ tg x = true)

end SafeAgents
