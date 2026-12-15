import SafeAgents.Models.Domains.Basic
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Objects

/-!
# The axioms (C1) to (C6) of the goal-attainment capability

Each axiom of the EMPO paper at this level is a predicate on an abstract object `C : RoundGACObject
K` and a domain `𝒟 : RoundDomain K`; every reading is a predicate of its own (ruling 46). An axiom
with one reading has the bare name (`AxiomC3`); an axiom with several readings has one lettered
predicate per reading and no bare name. Neighbouring statements that are not readings keep their
codes: (C3w) and (CM).

Moved from `Trial/Power/Axioms/C.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e), level C.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The recursion step of the capability, as far as the models of the domain realise it.**
`GACStep C 𝒟 ℓ c`: in some model of the domain, under some policy of the robot, for some human
and some goal of that human, there is a state outside the goal that is not terminal, at which
the law of the capability at the next state is `ℓ` and the capability is `c`.

The existential runs over all models: the pairs of all models are pooled.  In a formula:
`∃ M πr h g s` with `Adm 𝒟 M πr`, `g ∈ 𝒢_h`, `s ∉ g`, `s` not terminal,
`ℓ = (C_h^g)_* T(s, πr, π_H(g_h))` (the law of `C_h^g(s')` for the next state `s'`, `valueLaw`) and
`C_h^g(s) = c`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain
* `ℓ`: the law of the capability at the next state, a finite measure on the scalars
* `c`: the capability at the state

The result is that proposition (the relation of the recursion (C4) between `ℓ` and `c`). -/
def GACStep (C : RoundGACObject K) (𝒟 : RoundDomain K) (ℓ : Meas K K) (c : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St),
    Adm 𝒟 M πr ∧ g ∈ M.goals h ∧ M.target g s = false ∧ M.terminal s = false ∧
    valueLaw (M.stepLaw πr (M.cond h g) s) (C.val M πr h g) = ℓ ∧ C.val M πr h g s = c

/-! ### (C1) consequentialism: four readings -/

/-- **Axiom (C1), reading (C1a)**: across two models on the same states, two policies, two
humans and a goal of each with the same set of states: if the laws of the trajectories from `s`
under `π_r` and `π_H(g_h)` agree, the capabilities at `s` agree.  The clause that the others'
policy is averaged over all goals is left out (rulings 22 and 26).  In a formula: if `g₁`, `g₂` have
the same set of states and the laws of the trajectories from `s` under `(π₁, π_H(g₁))` in `M₁` and
`(π₂, π_H(g₂))` in `M₂` are equal, then `C^{M₁}_{h₁}(g₁, s) = C^{M₂}_{h₂}(g₂, s)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC1a (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n₁ n₂ : ℕ} {St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n₁ St Ar₁ Ah₁ Γ₁ K) (π₁ : St → FinDist K Ar₁) (h₁ : Fin n₁) (g₁ : Γ₁)
    (M₂ : RoundModel n₂ St Ar₂ Ah₂ Γ₂ K) (π₂ : St → FinDist K Ar₂) (h₂ : Fin n₂) (g₂ : Γ₂)
    (s : St),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → g₁ ∈ M₁.goals h₁ → g₂ ∈ M₂.goals h₂ →
    M₁.target g₁ = M₂.target g₂ →
    (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp = (M₂.restLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp →
    C.val M₁ π₁ h₁ g₁ s = C.val M₂ π₂ h₂ g₂ s

/-- **Axiom (C1), reading (C1b)**: as (C1a), for two models with the same game form; the
policies of the robot, the goals and the believed behaviours may differ.  In a formula: as (C1a)
with the extra hypothesis `M₁.toRoundForm = M₂.toRoundForm`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC1b (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ₁ Γ₂ : Type}
    (M₁ : RoundModel n St Ar Ah Γ₁ K) (π₁ : St → FinDist K Ar) (h₁ : Fin n) (g₁ : Γ₁)
    (M₂ : RoundModel n St Ar Ah Γ₂ K) (π₂ : St → FinDist K Ar) (h₂ : Fin n) (g₂ : Γ₂)
    (s : St),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → M₁.toRoundForm = M₂.toRoundForm →
    g₁ ∈ M₁.goals h₁ → g₂ ∈ M₂.goals h₂ → M₁.target g₁ = M₂.target g₂ →
    (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp = (M₂.restLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp →
    C.val M₁ π₁ h₁ g₁ s = C.val M₂ π₂ h₂ g₂ s

/-- **Axiom (C1), reading (C1c)**: the capability depends only on the law of the time at which
the goal is first reached (`RoundForm.hitLaw`), in any two situations.  In a formula: equal laws of
the first hitting time (`hitLaw`) of `g₁` from `s₁` and of `g₂` from `s₂` give
`C^{M₁}_{h₁}(g₁, s₁) = C^{M₂}_{h₂}(g₂, s₂)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC1c (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n₁ n₂ : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n₁ St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁) (h₁ : Fin n₁) (g₁ : Γ₁)
    (s₁ : St₁)
    (M₂ : RoundModel n₂ St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (h₂ : Fin n₂) (g₂ : Γ₂)
    (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → g₁ ∈ M₁.goals h₁ → g₂ ∈ M₂.goals h₂ →
    (M₁.hitLaw π₁ (M₁.cond h₁ g₁) (M₁.target g₁) s₁).toFinsupp
      = (M₂.hitLaw π₂ (M₂.cond h₂ g₂) (M₂.target g₂) s₂).toFinsupp →
    C.val M₁ π₁ h₁ g₁ s₁ = C.val M₂ π₂ h₂ g₂ s₂

/-- **Axiom (C1), reading (C1d)**: as (C1a), with the two goals asked to agree only at the
states of the trajectories that the law charges.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC1d (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n₁ n₂ : ℕ} {St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n₁ St Ar₁ Ah₁ Γ₁ K) (π₁ : St → FinDist K Ar₁) (h₁ : Fin n₁) (g₁ : Γ₁)
    (M₂ : RoundModel n₂ St Ar₂ Ah₂ Γ₂ K) (π₂ : St → FinDist K Ar₂) (h₂ : Fin n₂) (g₂ : Γ₂)
    (s : St),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → g₁ ∈ M₁.goals h₁ → g₂ ∈ M₂.goals h₂ →
    (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp = (M₂.restLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp →
    (∀ rest : List St, (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp rest ≠ 0 →
      ∀ x ∈ s :: rest, M₁.target g₁ x = M₂.target g₂ x) →
    C.val M₁ π₁ h₁ g₁ s = C.val M₂ π₂ h₂ g₂ s

/-! ### (C2) zero grounding: two readings -/

/-- **Axiom (C2), reading (C2a)**: the capability is 0 if and only if the goal is not reached
from `s` with positive probability under `π_r` and `π_H(g_h)`; `s` itself counts as reached.  In a
formula: `C_h^g(s) = 0 ↔ ¬ (0 < P(reach g from s))` under `(πr, π_H(g_h))` (`reachProb`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC2a (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
    (C.val M πr h g s = 0 ↔ ¬ 0 < M.reachProb πr (M.cond h g) (M.target g) s)

/-- **Axiom (C2), reading (C2b)**: as (C2a), with the probability under `π_r` and the believed
behaviour that is not conditioned on a goal, `M.joint`.  In a formula:
`C_h^g(s) = 0 ↔ ¬ (0 < P(reach g from s))` under `(πr, M.joint)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC2b (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
    (C.val M πr h g s = 0 ↔ ¬ 0 < M.reachProb πr M.joint (M.target g) s)

/-! ### (C3) upper bound: one reading, and the neighbouring (C3w) -/

/-- **Axiom (C3), upper bound**: in the goal the capability is 1, otherwise it is less than 1.
The second part is the strict part.  In a formula: `s ∈ g → C_h^g(s) = 1` and
`s ∉ g → C_h^g(s) < 1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC3 (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
    (M.target g s = true → C.val M πr h g s = 1) ∧
    (M.target g s = false → C.val M πr h g s < 1)

/-- **Axiom (C3) without its strict part** (code (C3w), one of the ways out of
`notes/power-axiomatics.md`; a neighbouring statement, not a reading): in the goal the
capability is 1, otherwise it is at most 1.  In a formula: `s ∈ g → C_h^g(s) = 1` and
`s ∉ g → C_h^g(s) ≤ 1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC3w (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
    (M.target g s = true → C.val M πr h g s = 1) ∧
    (M.target g s = false → C.val M πr h g s ≤ 1)

/-! ### (C4) recursion: three readings -/

/-- **Axiom (C4), reading (C4a)**: outside the goal and the terminal states, the capability
depends only on the law of the capability at the next state, with one dependence for all models,
humans, goals and states: equal realised laws give equal capabilities.  In a formula:
`GACStep ℓ c ∧ GACStep ℓ c' → c = c'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC4a (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (ℓ : Meas K K) (c c' : K), GACStep C 𝒟 ℓ c → GACStep C 𝒟 ℓ c' → c = c'

/-- **Axiom (C4), reading (C4b)**: one dependence for each model, policy, human and goal: two
states of one model under one policy, for one human and one goal, with equal laws of the next
capability have equal capabilities.  In a formula: for `s₁`, `s₂` outside `g` and not terminal,
equal laws of `C_h^g` at the next state give `C_h^g(s₁) = C_h^g(s₂)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC4b (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s₁ s₂ : St), Adm 𝒟 M πr → g ∈ M.goals h →
    M.target g s₁ = false → M.terminal s₁ = false →
    M.target g s₂ = false → M.terminal s₂ = false →
    valueLaw (M.stepLaw πr (M.cond h g) s₁) (C.val M πr h g)
      = valueLaw (M.stepLaw πr (M.cond h g) s₂) (C.val M πr h g) →
    C.val M πr h g s₁ = C.val M πr h g s₂

/-- **Axiom (C4), reading (C4c)**: one dependence for each model and policy, common to all its
humans, goals and states.  In a formula: as (C4b), across humans and goals of one model: equal laws
give `C_{h₁}^{g₁}(s₁) = C_{h₂}^{g₂}(s₂)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC4c (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h₁ h₂ : Fin n) (g₁ g₂ : Γ) (s₁ s₂ : St), Adm 𝒟 M πr →
    g₁ ∈ M.goals h₁ → g₂ ∈ M.goals h₂ →
    M.target g₁ s₁ = false → M.terminal s₁ = false →
    M.target g₂ s₂ = false → M.terminal s₂ = false →
    valueLaw (M.stepLaw πr (M.cond h₁ g₁) s₁) (C.val M πr h₁ g₁)
      = valueLaw (M.stepLaw πr (M.cond h₂ g₂) s₂) (C.val M πr h₂ g₂) →
    C.val M πr h₁ g₁ s₁ = C.val M πr h₂ g₂ s₂

/-! ### (C5) continuity and monotonicity: four readings

Each reading changes one of the two parts; the other part is that of (C5a). -/

/-- the continuity part of (C5a): at every realised law, for every `ε` there is a `δ` such that
every realised law within `δ` (`NearLaw`, the Lévy distance) gives a capability within `ε`.  In a
formula: if `GACStep ℓ c`, then for every `ε > 0` there is `δ > 0` such that `GACStep ℓ' c'` with
`NearLaw δ ℓ ℓ'` gives `|c' − c| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def GACContLaw (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (ℓ : Meas K K) (c : K), GACStep C 𝒟 ℓ c → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (ℓ' : Meas K K) (c' : K), GACStep C 𝒟 ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε

/-- the monotonicity part of (C5a): moving a mass of the law from a value to a larger value
raises the capability (`RaisesLaw`).  In a formula: `GACStep ℓ c`, `GACStep ℓ' c'` and
`RaisesLaw ℓ ℓ'` give `c < c'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def GACRaises (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (ℓ ℓ' : Meas K K) (c c' : K), GACStep C 𝒟 ℓ c → GACStep C 𝒟 ℓ' c' →
    RaisesLaw ℓ ℓ' → c < c'

/-- **Axiom (C5), reading (C5a)**: the dependence in (C4) is strictly increasing (one shift of
mass upwards, `RaisesLaw`) and continuous for the weak convergence of laws (`NearLaw`).  In a
formula: `GACRaises C 𝒟 ∧ GACContLaw C 𝒟`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC5a (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  GACRaises C 𝒟 ∧ GACContLaw C 𝒟

/-- **Axiom (C5), reading (C5b)**: strictly increasing for first-order stochastic dominance
(`DominatesLaw`); continuous as in (C5a).  In a formula: `GACStep ℓ c`, `GACStep ℓ' c'` and
`DominatesLaw ℓ ℓ'` give `c < c'`; and `GACContLaw C 𝒟`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC5b (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  (∀ (ℓ ℓ' : Meas K K) (c c' : K), GACStep C 𝒟 ℓ c → GACStep C 𝒟 ℓ' c' →
    DominatesLaw ℓ ℓ' → c < c') ∧ GACContLaw C 𝒟

/-- **Axiom (C5), reading (C5c)**: strictly increasing only between sure next values,
`c(δ_x) < c(δ_y)` for `x < y`; continuous as in (C5a).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC5c (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  (∀ (x y c c' : K), GACStep C 𝒟 (Finsupp.single x 1) c → GACStep C 𝒟 (Finsupp.single y 1) c' →
    x < y → c < c') ∧ GACContLaw C 𝒟

/-- **Axiom (C5), reading (C5d)**: strictly increasing as in (C5a); continuous in the
probabilities only: along the mixtures `α ℓ₁ + (1 − α) ℓ₂` of two laws, the capability is
continuous in `α` at every realised mixture.  In a formula: `GACRaises C 𝒟`, and for `α ∈ [0, 1]`
with `GACStep (α ℓ₁ + (1 − α) ℓ₂) c` and every `ε > 0` there is `δ > 0` such that
`GACStep (β ℓ₁ + (1 − β) ℓ₂) c'` with `β ∈ [0, 1]`, `|β − α| < δ` gives `|c' − c| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC5d (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  GACRaises C 𝒟 ∧
  ∀ (ℓ₁ ℓ₂ : Meas K K) (α c : K), 0 ≤ α → α ≤ 1 → GACStep C 𝒟 (α • ℓ₁ + (1 - α) • ℓ₂) c →
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧ ∀ (β c' : K), 0 ≤ β → β ≤ 1 → |β - α| < δ →
      GACStep C 𝒟 (β • ℓ₁ + (1 - β) • ℓ₂) c' → |c' - c| < ε

/-! ### (C6) independence: three readings -/

/-- **Axiom (C6), reading (C6a)**: two laws that carry the same mass `p` on a value `x`; when `x`
is replaced by `x'` in both, the ordering of the two capabilities stays.  The common next state
enters only through its probability `p` and its capability `x`; the four laws may be realised
in four models.  In a formula: for `p > 0`, the capabilities `c₁, c₂` at `μ₁ + p δ_x`, `μ₂ + p δ_x`
and `c₁', c₂'` at `μ₁ + p δ_{x'}`, `μ₂ + p δ_{x'}` satisfy `c₁ < c₂ ↔ c₁' < c₂'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC6a (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (μ₁ μ₂ : Meas K K) (p x x' c₁ c₂ c₁' c₂' : K), 0 < p →
    GACStep C 𝒟 (μ₁ + Finsupp.single x p) c₁ → GACStep C 𝒟 (μ₂ + Finsupp.single x p) c₂ →
    GACStep C 𝒟 (μ₁ + Finsupp.single x' p) c₁' → GACStep C 𝒟 (μ₂ + Finsupp.single x' p) c₂' →
    (c₁ < c₂ ↔ c₁' < c₂')

/-- **Axiom (C6), reading (C6b)**: as (C6a), where the two laws have no further mass on `x`, so
that all the mass on `x` is moved to `x'`.  In a formula: as (C6a) with `μ₁(x) = μ₂(x) = 0`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC6b (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (μ₁ μ₂ : Meas K K) (p x x' c₁ c₂ c₁' c₂' : K), 0 < p → μ₁ x = 0 → μ₂ x = 0 →
    GACStep C 𝒟 (μ₁ + Finsupp.single x p) c₁ → GACStep C 𝒟 (μ₂ + Finsupp.single x p) c₂ →
    GACStep C 𝒟 (μ₁ + Finsupp.single x' p) c₁' → GACStep C 𝒟 (μ₂ + Finsupp.single x' p) c₂' →
    (c₁ < c₂ ↔ c₁' < c₂')

/-- **Axiom (C6), reading (C6c)** (mixture independence): as (C6a), with any common part `ρ` in
place of `p δ_x`, replaced by any `ρ'` of the same mass; both parts are non-negative.  In a formula:
for `ρ, ρ' ≥ 0` of equal mass, the capabilities `c₁, c₂` at `μ₁ + ρ`, `μ₂ + ρ` and `c₁', c₂'` at
`μ₁ + ρ'`, `μ₂ + ρ'` satisfy `c₁ < c₂ ↔ c₁' < c₂'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomC6c (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (μ₁ μ₂ ρ ρ' : Meas K K) (c₁ c₂ c₁' c₂' : K), (∀ x, 0 ≤ ρ x) → (∀ x, 0 ≤ ρ' x) →
    Meas.mass ρ = Meas.mass ρ' →
    GACStep C 𝒟 (μ₁ + ρ) c₁ → GACStep C 𝒟 (μ₂ + ρ) c₂ →
    GACStep C 𝒟 (μ₁ + ρ') c₁' → GACStep C 𝒟 (μ₂ + ρ') c₂' →
    (c₁ < c₂ ↔ c₁' < c₂')

/-! ### (CM) within-step multiplicativity: a neighbouring statement -/

/-- the law of the next capability of a one-step lottery that reaches the goal with probability
`p` and otherwise fails: the value 1 with weight `p`, the value 0 with weight `1 − p`.  In a
formula: `p δ_1 + (1 − p) δ_0`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `p`: the probability of success

The result is that finite measure on the scalars. -/
noncomputable def successLaw (p : K) : Meas K K := Finsupp.single 1 p + Finsupp.single 0 (1 - p)

/-- **Within-step multiplicativity** (code (CM), an axiom not in the EMPO paper, listed in
`notes/power-axiomatics.md`; not a reading): with `G p` the capability one step before a lottery
that reaches the goal with probability `p`, `G (p q) · G 1 = G p · G q`.  In a formula: for
`p, q ∈ [0, 1]`, the realised capabilities `a, b, c, d` at `successLaw p`, `successLaw q`,
`successLaw (p q)`, `successLaw 1` satisfy `c · d = a · b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomCM (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (p q a b c d : K), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    GACStep C 𝒟 (successLaw p) a → GACStep C 𝒟 (successLaw q) b →
    GACStep C 𝒟 (successLaw (p * q)) c → GACStep C 𝒟 (successLaw 1) d → c * d = a * b

end SafeAgents
