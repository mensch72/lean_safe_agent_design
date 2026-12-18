import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import SafeAgents.Power.Axioms.Realise

/-!
# The count on trees with singleton goals: the domain 𝒟₀, the axioms (CN0) to (CN6), N2

Steps J1 and J4 of `notes/phase-a-g-semimarkov.md`, Section 6: step (g) of plan task 3.8, the bridge
G0 of `notes/power-axiomatics.md`, Section 3, on the Round domain as a type (the layout of point 1
(a) of the note's Section 7: `RoundCountObject` on Round models for G0 to G2). Specification: the
note's Sections 4.1 to 4.3.

* **The graph of a model** (J1): `RoundModel.IsChild` (a successor at actions of the menus),
  `RoundModel.children` (the finite set of the successors), `RoundModel.UniqueParent`, and in a
  forest `RoundModel.child_reach_unique` (at most one successor lies above a state).
* **The domain 𝒟₀** (J1): singleton goals of all states (`RoundModel.IsSingletonOf`,
  `RoundModel.SingletonGoals`), the aim probability `RoundModel.aimProb` (`q_h(s, c)`), Assumption
  T (`RoundModel.AssumptionT`), `RoundModel.SingletonTree` and the domain `singletonTreeDomain`.
* **Recursion over the successors**: `RoundModel.treeFold`, `RoundModel.treeVal` with
  `RoundModel.treeVal_eq`; the multiset of (depth, probability) of the goals,
  `RoundModel.depthProbs`.
* **The axioms of the count** (J4): `childPairs`, `CountRecAt`, `CountGoalsAt`, and `AxiomCN0` to
  `AxiomCN6`, with `AxiomCN4` the conjunction of `AxiomCN4Mono` and `AxiomCN4Cont`.
* **N2** (J4): `n2Count` (`V(s) = 1 + ∑_c (a q_c)^ζ V(c)`), `n2CountTheta` (`V_θ = 1 + θ (Ñ − 1)`);
  every count with a local rule (`CountLocalRule`) meets (CN0) to (CN4) where its rule does
  (`axiomCN0_of_localRule` to `axiomCN4_of_localRule`, `axiomCN6_of_localRule`); `n2Count` meets
  (CN0) to (CN6) (`n2Count_axioms`), and `n2CountTheta` (CN0) to (CN5) (`n2CountTheta_axioms`).

**Readings chosen here** (ruling 109: other readings may be added beside them). The note's
"tree-shaped from a root" is read on the states: every state has at most one predecessor
(`UniqueParent`), so a model of 𝒟₀ may hold several trees; the core's `TreeShaped`, on the
histories of the game form, also tells actions apart. Assumption T is part of the domain, for
every policy of the robot. The axioms are read on the situations that the domain realises, as
(I1a) to (I4b) are (`IPAt`): (CN1) is "one function of the multiset of pairs for all models";
(CN2), (CN3) and (CN6) compare realised multisets; (CN4) is strict increase in a pair and
continuity in one pair while the others stay, as (I2b); (CN5) reads the goals reached with a
probability other than 0, since the others have the capability 0, which (I4) makes irrelevant.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundModel

/- `n`: the number of humans; `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans'
actions and the goal labels. -/
variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ### The graph of a model -/

/-- **A successor of a state**: `s` is not terminal and the transition at some action of the
robot's menu and some joint action of the humans' menus charges `c`.  This is the step of a
possible trajectory (`RoundForm.IsPlay`).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `M`: the model
* `s`: the state
* `c`: the successor

The result is a proposition. -/
def IsChild (M : RoundModel n St Ar Ah Γ ℝ) (s c : St) : Prop :=
  M.terminal s = false ∧
    ∃ ar ∈ M.robotMenu s, ∃ as, M.JointAction s as ∧ (M.trans s ar as).Charges c

/-- the joint actions of the humans at `s`, listed: one action from each human's menu, in the
order of the humans (`List.sections`).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `s`: the state

The result is a list of lists of actions. -/
def jointActions (M : RoundModel n St Ar Ah Γ ℝ) (s : St) : List (List Ah) :=
  ((List.finRange n).map fun h => M.humanMenu h s).sections

/-- every joint action at `s` is listed by `jointActions`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `s`: the state (implicit)
* `as`: the joint action (implicit)
* `h`: `as` is a joint action at `s`

The result is `as ∈ M.jointActions s`. -/
theorem mem_jointActions {M : RoundModel n St Ar Ah Γ ℝ} {s : St} {as : List Ah}
    (h : M.JointAction s as) : as ∈ M.jointActions s := by
  rw [jointActions, List.mem_sections, List.forall₂_iff_get]
  obtain ⟨hl, -, hmem⟩ := h
  refine ⟨by simp [hl], fun i h₁ h₂ => ?_⟩
  have hi : i < n := hl ▸ h₁
  have := hmem ⟨i, hi⟩ as[i] (List.getElem?_eq_getElem h₁)
  simpa using this

/-- the successors of a state form a finite set.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `s`: the state

The result is that `{c | M.IsChild s c}` is finite. -/
theorem isChild_finite (M : RoundModel n St Ar Ah Γ ℝ) (s : St) : {c | M.IsChild s c}.Finite := by
  refine (List.finite_toSet ((M.robotMenu s).flatMap fun ar => (M.jointActions s).flatMap
    fun as => (M.trans s ar as).points)).subset ?_
  rintro c ⟨-, ar, har, as, has, w, hw, -⟩
  exact List.mem_flatMap.2 ⟨ar, har, List.mem_flatMap.2
    ⟨as, mem_jointActions has, List.mem_map.2 ⟨(c, w), hw, rfl⟩⟩⟩

/-- **The successors of a state**, as a finite set (`isChild_finite`).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `s`: the state

The result is the finite set of the `c` with `M.IsChild s c`. -/
noncomputable def children (M : RoundModel n St Ar Ah Γ ℝ) (s : St) : Finset St :=
  (M.isChild_finite s).toFinset

/-- the members of `children` are the successors.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `s`: the state (implicit)
* `c`: the candidate successor (implicit)

The result is `c ∈ M.children s ↔ M.IsChild s c`. -/
theorem mem_children {M : RoundModel n St Ar Ah Γ ℝ} {s c : St} :
    c ∈ M.children s ↔ M.IsChild s c :=
  Set.Finite.mem_toFinset _

/-- **Every state has at most one predecessor**: the reading on the states of "tree-shaped"
(the core's `TreeShaped`, on histories, also tells actions apart).  The graph is a forest.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model

The result is the proposition `M.IsChild s c → M.IsChild s' c → s = s'`. -/
def UniqueParent (M : RoundModel n St Ar Ah Γ ℝ) : Prop :=
  ∀ s s' c, M.IsChild s c → M.IsChild s' c → s = s'

/-- a successor has a lower rank, in a model with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `s`, `c`: the state and its successor (implicit)
* `h`: `M.IsChild s c`

The result is `M.rank c < M.rank s`. -/
theorem rank_lt_of_isChild {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) {s c : St}
    (h : M.IsChild s c) : M.rank c < M.rank s := by
  obtain ⟨hs, ar, har, as, has, hc⟩ := h
  exact hM.rank_lt s hs ar har as has c hc

/-- along the successors the rank does not grow, in a model with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `s`, `t`: the two states (implicit)
* `h`: `t` is reached from `s` along successors (`Relation.ReflTransGen M.IsChild s t`)

The result is `M.rank t ≤ M.rank s`. -/
theorem rank_le_of_reach {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) {s t : St}
    (h : Relation.ReflTransGen M.IsChild s t) : M.rank t ≤ M.rank s := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (rank_lt_of_isChild hM hbc).le.trans ih

/-- **two states from which `t` is reached are comparable**, in a forest: the states above `t`
form a chain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hU`: `M.UniqueParent`
* `u`, `u'`, `t`: the states (implicit)
* `h`: `t` is reached from `u`
* `h'`: `t` is reached from `u'`

The result is that `u'` is reached from `u` or `u` from `u'`. -/
theorem reach_total {M : RoundModel n St Ar Ah Γ ℝ} (hU : M.UniqueParent) {u u' t : St}
    (h : Relation.ReflTransGen M.IsChild u t) (h' : Relation.ReflTransGen M.IsChild u' t) :
    Relation.ReflTransGen M.IsChild u u' ∨ Relation.ReflTransGen M.IsChild u' u := by
  induction h generalizing u' with
  | refl => exact Or.inr h'
  | @tail b c hub hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with rfl | ⟨d, hu'd, hdc⟩
    · exact Or.inl (hub.tail hbc)
    · obtain rfl := hU _ _ _ hdc hbc
      exact ih hu'd

/-- **at most one successor of `s` lies above `t`**, in a forest with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `hU`: `M.UniqueParent`
* `s`, `c`, `c'`, `t`: the states (implicit)
* `hc`, `hc'`: `c` and `c'` are successors of `s`
* `h`, `h'`: `t` is reached from `c` and from `c'`

The result is `c = c'`. -/
theorem child_reach_unique {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (hU : M.UniqueParent) {s c c' t : St} (hc : M.IsChild s c) (hc' : M.IsChild s c')
    (h : Relation.ReflTransGen M.IsChild c t) (h' : Relation.ReflTransGen M.IsChild c' t) :
    c = c' := by
  have key : ∀ {a b : St}, M.IsChild s a → M.IsChild s b → Relation.ReflTransGen M.IsChild a b →
      a = b := by
    intro a b ha hb hab
    rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨d, had, hdb⟩
    · rfl
    · obtain rfl := hU _ _ _ hdb hb
      have := rank_le_of_reach hM had
      have := rank_lt_of_isChild hM ha
      omega
  rcases reach_total hU h h' with hb | hb
  · exact key hc hc' hb
  · exact (key hc' hc hb).symm

/-- a state of rank 0 has no successor, in a model with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `s`: the state (implicit)
* `hs`: `M.rank s = 0`

The result is `M.children s = ∅`. -/
theorem children_eq_empty_of_rank {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    {s : St} (hs : M.rank s = 0) : M.children s = ∅ :=
  Finset.eq_empty_of_forall_notMem fun c hc => by
    have := rank_lt_of_isChild hM (mem_children.1 hc)
    omega

/-- the states charged by a step law are successors, for a policy on the menus and a joint law.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `ν`: the joint law of the humans (implicit)
* `hν`: `ν` is a joint law
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `c`: the charged state (implicit)
* `hc`: the step law at `s` charges `c`

The result is `M.IsChild s c`. -/
theorem isChild_of_stepLaw {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {ν : St → FinDist ℝ (List Ah)} (hν : M.toRoundForm.IsJoint ν)
    {s : St} (hs : M.terminal s = false) {c : St} (hc : (M.stepLaw πr ν s).Charges c) :
    M.IsChild s c := by
  obtain ⟨ar, har, h₁⟩ := FinDist.Charges.of_bind hc
  obtain ⟨as, has, h₂⟩ := FinDist.Charges.of_bind h₁
  exact ⟨hs, ar, (hπ s).1 ar har, as, (hν s hs).2 as has, h₂⟩

/-! ### Singleton goals, the aim probability and Assumption T -/

/-- **The goal label `g` is the singleton `{t}`**: its target holds exactly at `t`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `g`: the goal label
* `t`: the state

The result is the proposition `∀ s, M.target g s = true ↔ s = t`. -/
def IsSingletonOf (M : RoundModel n St Ar Ah Γ ℝ) (g : Γ) (t : St) : Prop :=
  ∀ s, M.target g s = true ↔ s = t

/-- **The goals of every human are the singletons of all states**, each listed once (`Γ = St`
up to the labels): every listed goal is a singleton, and for every state `t` exactly one listed
goal is `{t}`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model

The result is a proposition. -/
def SingletonGoals (M : RoundModel n St Ar Ah Γ ℝ) : Prop :=
  ∀ h, (∀ g ∈ M.goals h, ∃ t, M.IsSingletonOf g t) ∧
    ∀ t, ∃! g, g ∈ M.goals h ∧ M.IsSingletonOf g t

open Classical in
/-- **The aim probability** `q_h(s, c)`: the probability of the step from `s` to `c` under the
believed behaviour while `h` aims at the singleton goal `{c}` (a listed goal label of `{c}`, chosen;
under `SingletonGoals` there is one, `aimProb_eq`), and 0 if `{c}` is no listed goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `c`: the next state

The result is the weight of `c` in `M.stepLaw πr (M.cond h g) s`, `g` the label of `{c}`. -/
noncomputable def aimProb (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s c : St) : ℝ :=
  if hg : ∃ g, g ∈ M.goals h ∧ M.IsSingletonOf g c then
    (M.stepLaw πr (M.cond h hg.choose) s).toFinsupp c
  else 0

/-- under `SingletonGoals` the aim probability is read at the listed label of `{c}`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `s`, `c`: the state and the next state (implicit)
* `g`: a goal label (implicit)
* `hg`: `g` is a goal of `h`
* `hgc`: `g` is the singleton `{c}`

The result is `M.aimProb πr h s c = (M.stepLaw πr (M.cond h g) s).toFinsupp c`. -/
theorem aimProb_eq {M : RoundModel n St Ar Ah Γ ℝ} (hS : M.SingletonGoals)
    {πr : St → FinDist ℝ Ar} {h : Fin n} {s c : St} {g : Γ} (hg : g ∈ M.goals h)
    (hgc : M.IsSingletonOf g c) :
    M.aimProb πr h s c = (M.stepLaw πr (M.cond h g) s).toFinsupp c := by
  unfold aimProb
  split
  · next hex => rw [((hS h).2 c).unique hex.choose_spec ⟨hg, hgc⟩]
  · next hn => exact absurd ⟨g, hg, hgc⟩ hn

/-- **Assumption T** (the note's Section 4.1) for the human `h` under the robot's policy `πr`:
while `h` aims at a singleton goal `{t}`, the probability of the step from `s` to a successor `c`
from which `t` is reached is the aim probability `q_h(s, c)`: it depends on `c`, not on `t`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human

The result is a proposition. -/
def AssumptionT (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ t, M.IsSingletonOf g t → ∀ s c, M.IsChild s c →
    Relation.ReflTransGen M.IsChild c t →
      (M.stepLaw πr (M.cond h g) s).toFinsupp c = M.aimProb πr h s c

/-- **A model of the domain 𝒟₀** (the note's Section 4.1): a model of the Round domain (`WF`)
whose goals are the singletons of all states (`SingletonGoals`), whose graph is a forest
(`UniqueParent`), and which meets Assumption T for every human under every policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model

The result is the conjunction of the four. -/
def SingletonTree (M : RoundModel n St Ar Ah Γ ℝ) : Prop :=
  M.WF ∧ M.SingletonGoals ∧ M.UniqueParent ∧
    ∀ πr : St → FinDist ℝ Ar, IsPolicy M.robotMenu πr → ∀ h, M.AssumptionT πr h

end RoundModel

/-- **The domain 𝒟₀ of the bridge G0**: the models of the Round domain over ℝ that are trees with
singleton goals and Assumption T (`RoundModel.SingletonTree`).

It has no parameters; the result is a domain. -/
def singletonTreeDomain : RoundDomain ℝ := fun _ _ _ _ _ M => M.SingletonTree

/-- 𝒟₀ is a part of the Round domain.

It has no parameters; the result is `SubDomain singletonTreeDomain (roundDomain ℝ)`. -/
theorem singletonTreeDomain_sub : SubDomain singletonTreeDomain (roundDomain ℝ) :=
  fun _ _ _ _ _ _ hM => hM.1

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- the aim probability at a successor is at least 0, for a policy on the menus in a model of
the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human (implicit)
* `s`, `c`: the state and its successor (implicit)
* `hc`: `M.IsChild s c`

The result is `0 ≤ M.aimProb πr h s c`. -/
theorem aimProb_nonneg {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {s c : St} (hc : M.IsChild s c) :
    0 ≤ M.aimProb πr h s c := by
  unfold aimProb
  split_ifs with hg
  · exact (stepLaw_isProb hM hπ (hM.cond_joint h _ hg.choose_spec.1) hc.1).1.toFinsupp c
  · exact le_rfl

/-! ### Recursion over the successors -/

/-- **A fold over the successors**, with `k` steps of fuel: at fuel 0 the rule `f` of the empty
multiset; otherwise `f` of the multiset of the pairs `(q_h(s, c), value at c)` over the successors
`c` of `s`.  `treeVal` takes the rank as fuel.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `β`: the type of the values (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule, from the multiset of the pairs of the successors to the value
* `k`: the fuel
* `s`: the state

The result is a value. -/
noncomputable def treeFold {β : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (f : Multiset (ℝ × β) → β) : ℕ → St → β
  | 0, _ => f 0
  | k + 1, s => f ((M.children s).val.map fun c => (M.aimProb πr h s c, treeFold M πr h f k c))

/-- **The value of a rule over the successors**: `treeFold` with the rank of the state as fuel.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `β`: the type of the values (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `s`: the state

The result is `M.treeFold πr h f (M.rank s) s`. -/
noncomputable def treeVal {β : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (f : Multiset (ℝ × β) → β) (s : St) : β :=
  M.treeFold πr h f (M.rank s) s

/-- the fold does not depend on the fuel once the fuel is at least the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `β`: the type of the values (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `k`, `j`: two fuels
* `s`: the state
* `hk`, `hj`: the rank of `s` is at most `k` and at most `j`

The result is `M.treeFold πr h f k s = M.treeFold πr h f j s`. -/
theorem treeFold_eq_of_le {β : Type} {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (f : Multiset (ℝ × β) → β) :
    ∀ (k j : ℕ) (s : St), M.rank s ≤ k → M.rank s ≤ j →
      M.treeFold πr h f k s = M.treeFold πr h f j s := by
  intro k
  induction k with
  | zero =>
    intro j s hk _
    cases j with
    | zero => rfl
    | succ j => simp [treeFold, children_eq_empty_of_rank hM (Nat.le_zero.1 hk)]
  | succ k ih =>
    intro j s hk hj
    cases j with
    | zero => simp [treeFold, children_eq_empty_of_rank hM (Nat.le_zero.1 hj)]
    | succ j =>
      simp only [treeFold]
      congr 1
      refine Multiset.map_congr rfl fun c hc => ?_
      have := rank_lt_of_isChild hM (mem_children.1 hc)
      rw [ih j c (by omega) (by omega)]

/-- **The recursion of a rule over the successors**: the value at `s` is the rule of the multiset
of the pairs `(q_h(s, c), value at c)` over the successors `c` of `s`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `β`: the type of the values (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `s`: the state

The result is `M.treeVal πr h f s = f (multiset of (M.aimProb πr h s c, M.treeVal πr h f c))`. -/
theorem treeVal_eq {β : Type} {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (f : Multiset (ℝ × β) → β) (s : St) :
    M.treeVal πr h f s =
      f ((M.children s).val.map fun c => (M.aimProb πr h s c, M.treeVal πr h f c)) := by
  unfold treeVal
  rcases hr : M.rank s with _ | k
  · simp [treeFold, children_eq_empty_of_rank hM hr]
  · simp only [treeFold]
    congr 1
    refine Multiset.map_congr rfl fun c hc => ?_
    have := rank_lt_of_isChild hM (mem_children.1 hc)
    rw [treeFold_eq_of_le hM πr h f k (M.rank c) c (by omega) le_rfl]

/-- **The multiset of (depth, probability) of the goals below `s`** (the note's Section 4.3,
(CN5)): `(0, 1)` for the goal `{s}`, and for each successor `c` the entries of `c` with the depth
raised by 1 and the probability multiplied by `q_h(s, c)`.  On a tree it lists each state `t` of
the subtree of `s` with its depth `k_t` and the product `p_t` of the aim probabilities on the path.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of pairs of a depth and a probability. -/
noncomputable def depthProbs (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St) : Multiset (ℕ × ℝ) :=
  M.treeVal πr h (fun m => (0, 1) ::ₘ m.bind fun p => p.2.map fun kp => (kp.1 + 1, p.1 * kp.2)) s

/-- **The recursion of `depthProbs`**, in a model with the laws of the form: `(0, 1)`, and the
entries of each successor `c` with the depth raised by 1 and the probability multiplied by
`q_h(s, c)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the equation of `M.depthProbs πr h s` with that multiset. -/
theorem depthProbs_eq {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    M.depthProbs πr h s = (0, 1) ::ₘ (M.children s).val.bind fun c =>
      (M.depthProbs πr h c).map fun kp => (kp.1 + 1, M.aimProb πr h s c * kp.2) := by
  rw [depthProbs, treeVal_eq hM, Multiset.bind_map]
  rfl

end RoundModel

/-! ### The axioms of the count -/

/-- **The pairs of the successors**: the multiset of the pairs `(q_h(s, c), V_h(c))` over the
successors `c` of `s`, of which REC (CN1) speaks.

* `V`: the count, an abstract object on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of pairs of reals. -/
noncomputable def childPairs (V : RoundCountObject ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    Multiset (ℝ × ℝ) :=
  (M.children s).val.map fun c => (M.aimProb πr h s c, V.val M πr h c)

/-- **The count against the pairs of the successors, as far as the domain realises it**:
`CountRecAt V 𝒟 m v` says that in some model of `𝒟`, under some policy, some human has at some
state the multiset `m` of the pairs of the successors and the count `v`.

* `V`: the count
* `𝒟`: the domain
* `m`: the multiset of pairs `(q, V(c))`
* `v`: the count at the state

The result is that proposition (the relation `R(m) = v` of REC). -/
def CountRecAt (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ) :
    Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr ∧ childPairs V M πr h s = m ∧ V.val M πr h s = v

/-- **The count against the (depth, probability) of the goals, as far as the domain realises
it**: in some model of `𝒟`, under some policy, some human has at some state the multiset `m` of
the pairs (depth, probability) of the goals reached with a probability other than 0, and the count
`v`.

* `V`: the count
* `𝒟`: the domain
* `m`: the multiset of pairs (depth, probability), without the probabilities 0
* `v`: the count at the state

The result is that proposition. -/
def CountGoalsAt (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) (m : Multiset (ℕ × ℝ)) (v : ℝ) :
    Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr ∧
      (M.depthProbs πr h s).filter (fun kp => kp.2 ≠ 0) = m ∧ V.val M πr h s = v

/-- **Axiom (CN0)**: the count is 1 at a state with no successor (only `{s}` counts; from (C2a)
and (I4a)).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN0 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr → (∀ c, ¬ M.IsChild s c) → V.val M πr h s = 1

/-- **Axiom (CN1), REC**: the count at `s` is a function of the multiset of the pairs
`(q_h(s, c), V_h(c))` of its successors, one function for all models, humans and states.  In a
formula: `CountRecAt m v ∧ CountRecAt m v' → v = v'`.

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN1 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (v v' : ℝ), CountRecAt V 𝒟 m v → CountRecAt V 𝒟 m v' → v = v'

/-- **Axiom (CN2)**: `V(s) − 1` is additive over disjoint sets of successors (from (I3a), read
cardinally).  In a formula: the realised counts `v₁`, `v₂`, `v` of `m₁`, `m₂`, `m₁ + m₂` satisfy
`v − 1 = (v₁ − 1) + (v₂ − 1)`.

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN2 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m₁ m₂ : Multiset (ℝ × ℝ)) (v₁ v₂ v : ℝ), CountRecAt V 𝒟 m₁ v₁ → CountRecAt V 𝒟 m₂ v₂ →
    CountRecAt V 𝒟 (m₁ + m₂) v → v - 1 = (v₁ - 1) + (v₂ - 1)

/-- **Axiom (CN3)**: a successor with the aim probability 0 changes nothing (from (C2a) and
(I4a)).  In a formula: `CountRecAt ((0, x) ::ₘ m) v ∧ CountRecAt m v' → v = v'`.

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN3 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (x v v' : ℝ), CountRecAt V 𝒟 ((0, x) ::ₘ m) v → CountRecAt V 𝒟 m v' →
    v = v'

/-- **the monotone part of Axiom (CN4)**: the count is strictly increasing in the aim probability
of a successor and, where that is positive, in the successor's count (from (C5a) and (I2a)).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN4Mono (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (q x q' x' v v' : ℝ), CountRecAt V 𝒟 ((q, x) ::ₘ m) v →
    CountRecAt V 𝒟 ((q', x') ::ₘ m) v' → (q < q' ∧ x = x') ∨ (0 < q ∧ q = q' ∧ x < x') →
      v < v'

/-- **the continuous part of Axiom (CN4)**: the count is continuous in one pair while the others
stay (in the form of (I2b)).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN4Cont (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (q x v : ℝ), CountRecAt V 𝒟 ((q, x) ::ₘ m) v →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q' x' v' : ℝ, CountRecAt V 𝒟 ((q', x') ::ₘ m) v' →
      |q' - q| < δ → |x' - x| < δ → |v' - v| < ε

/-- **Axiom (CN4)**: the count is strictly increasing in the aim probability of a successor and,
where that is positive, in the successor's count; and continuous in one pair while the others
stay (from (C5a) and (I2a), in the form of (I2b)).

* `V`: the count
* `𝒟`: the domain

The result is the conjunction `AxiomCN4Mono V 𝒟 ∧ AxiomCN4Cont V 𝒟`. -/
def AxiomCN4 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  AxiomCN4Mono V 𝒟 ∧ AxiomCN4Cont V 𝒟

/-- **Axiom (CN5)**: the count at `s` depends only on the multiset of the pairs (depth,
probability) of the goals reached with a probability other than 0 (from (C1c) and (I1a), with
(I4) for the goals of probability 0).  In a formula:
`CountGoalsAt m v ∧ CountGoalsAt m v' → v = v'`.

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN5 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℕ × ℝ)) (v v' : ℝ), CountGoalsAt V 𝒟 m v → CountGoalsAt V 𝒟 m v' → v = v'

/-- **Axiom (CN6), homogeneity** (new): the term that a successor adds is proportional to its
count.  In a formula: if `m`, `(q, x) ::ₘ m` and `(q, x') ::ₘ m` are realised with the counts
`w`, `v`, `v'`, then `(v − w) x' = (v' − w) x`.

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN6 (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (q x x' w v v' : ℝ), CountRecAt V 𝒟 m w →
    CountRecAt V 𝒟 ((q, x) ::ₘ m) v → CountRecAt V 𝒟 ((q, x') ::ₘ m) v' →
      (v - w) * x' = (v' - w) * x

/-! ### Counts with a local rule -/

/-- **A local rule of a count** on a domain: at every realised state the pairs of the successors
have aim probabilities at least 0 and counts at least 1, and the count is
`1 + ∑ G(q_c, V(c))` over them.

* `V`: the count
* `𝒟`: the domain
* `G`: the term of a successor, a function of its aim probability and its count

The result is a proposition. -/
def CountLocalRule (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (v : ℝ), CountRecAt V 𝒟 m v →
    (∀ p ∈ m, 0 ≤ p.1 ∧ 1 ≤ p.2) ∧ v = 1 + (m.map fun p => G p.1 p.2).sum

/-- a count with a local rule meets (CN0).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule

The result is `AxiomCN0 V 𝒟`. -/
theorem axiomCN0_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) : AxiomCN0 V 𝒟 := by
  intro n St Ar Ah Γ M πr h s hA hs
  have hc : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
    hs c (RoundModel.mem_children.1 hc)
  have hm : childPairs V M πr h s = 0 := by simp [childPairs, hc]
  have := (hV 0 _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩).2
  simpa using this

/-- a count with a local rule meets (CN1).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule

The result is `AxiomCN1 V 𝒟`. -/
theorem axiomCN1_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) : AxiomCN1 V 𝒟 := fun m _ _ h₁ h₂ =>
  (hV m _ h₁).2.trans (hV m _ h₂).2.symm

/-- a count with a local rule meets (CN2).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule

The result is `AxiomCN2 V 𝒟`. -/
theorem axiomCN2_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) : AxiomCN2 V 𝒟 := by
  intro m₁ m₂ v₁ v₂ v h₁ h₂ h
  rw [(hV _ _ h₁).2, (hV _ _ h₂).2, (hV _ _ h).2, Multiset.map_add, Multiset.sum_add]
  ring

/-- a count with a local rule whose term vanishes at the aim probability 0 meets (CN3).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule
* `hG`: `G 0 x = 0` for every `x`

The result is `AxiomCN3 V 𝒟`. -/
theorem axiomCN3_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) (hG : ∀ x, G 0 x = 0) : AxiomCN3 V 𝒟 := by
  intro m x v v' h₁ h₂
  rw [(hV _ _ h₁).2, (hV _ _ h₂).2, Multiset.map_cons, Multiset.sum_cons, hG, zero_add]

/-- a count with a local rule whose term is continuous and strictly increasing on the realised
pairs meets (CN4).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule
* `hc`: `G` is continuous, as a function of the pair
* `hq`: `G` is strictly increasing in `q ≥ 0` at every count `x ≥ 1`
* `hx`: `G` is strictly increasing in `x ≥ 1` at every `q > 0`

The result is `AxiomCN4 V 𝒟`. -/
theorem axiomCN4_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) (hc : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hq : ∀ q q' x, 0 ≤ q → q < q' → 1 ≤ x → G q x < G q' x)
    (hx : ∀ q x x', 0 < q → 1 ≤ x → x < x' → G q x < G q x') : AxiomCN4 V 𝒟 := by
  refine ⟨fun m q x q' x' v v' h₁ h₂ hlt => ?_, fun m q x v h₁ ε hε => ?_⟩
  · obtain ⟨hp₁, rfl⟩ := hV _ _ h₁
    obtain ⟨-, rfl⟩ := hV _ _ h₂
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hm := hp₁ (q, x) (Multiset.mem_cons_self _ _)
    rcases hlt with ⟨hlt, rfl⟩ | ⟨hq0, rfl, hlt⟩
    · linarith [hq q q' x hm.1 hlt hm.2]
    · linarith [hx q x x' hq0 hm.2 hlt]
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (q, x))) ε hε
    refine ⟨δ, hδ, fun q' x' v' h₂ hq' hx' => ?_⟩
    rw [(hV _ _ h₁).2, (hV _ _ h₂).2]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hd : dist (q', x') (q, x) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hq' hx'
    have := hball hd
    rw [Real.dist_eq] at this
    convert this using 2
    ring

/-- a count with a local rule whose term is proportional to the successor's count meets (CN6).

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `G`: the term of a successor (implicit)
* `hV`: the local rule
* `hG`: `G q x * x' = G q x' * x` for all `q`, `x`, `x'`

The result is `AxiomCN6 V 𝒟`. -/
theorem axiomCN6_of_localRule {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟 G) (hG : ∀ q x x', G q x * x' = G q x' * x) : AxiomCN6 V 𝒟 := by
  intro m q x x' w v v' h₀ h₁ h₂
  rw [(hV _ _ h₀).2, (hV _ _ h₁).2, (hV _ _ h₂).2]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have := hG q x x'
  linarith

/-! ### N2 -/

/-- **The rule of N2**: `1 + ∑ (a q)^ζ x` over the pairs `(q, x)`.

* `a`: the discount factor `a`
* `ζ`: the exponent `ζ`
* `m`: the multiset of the pairs `(q, x)`

The result is a real. -/
noncomputable def n2Rule (a ζ : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  1 + (m.map fun p => (a * p.1) ^ ζ * p.2).sum

/-- **Candidate N2 as a count** (`notes/power-axiomatics.md`, Section 5):
`V(s) = 1 + ∑_c (a q_h(s, c))^ζ V(c)` over the successors `c` of `s`, by recursion on the rank.
On a tree with singleton goals it is `Ñ(s) = ∑_t (a^(k_t) p_t)^ζ` over the states `t` below `s`
(`n2Count_eq_depthProbs`).

* `a`: the discount factor `a`
* `ζ`: the exponent `ζ`

The result is a count object on the Round domain. -/
noncomputable def n2Count (a ζ : ℝ) : RoundCountObject ℝ where
  val M πr h s := M.treeVal πr h (n2Rule a ζ) s

/-- **The count `V_θ`** of the note's Section 4.3: `1 + θ (Ñ − 1)` with `Ñ` the count N2.

* `a`: the discount factor `a`
* `ζ`: the exponent `ζ`
* `θ`: the factor `θ` of the goals other than `{s}`

The result is a count object on the Round domain. -/
noncomputable def n2CountTheta (a ζ θ : ℝ) : RoundCountObject ℝ where
  val M πr h s := 1 + θ * ((n2Count a ζ).val M πr h s - 1)

section N2

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The recursion of N2**, in a model with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.IsChild` (implicit)
* `a`: the discount factor
* `ζ`: the exponent
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(n2Count a ζ).val M πr h s = n2Rule a ζ (childPairs (n2Count a ζ) M πr h s)`. -/
theorem n2Count_val (a ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (n2Count a ζ).val M πr h s = n2Rule a ζ (childPairs (n2Count a ζ) M πr h s) :=
  RoundModel.treeVal_eq hM πr h _ s

/-- N2 is at least 1, for `a ≥ 0` and a policy on the menus in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.IsChild` (implicit)
* `a`: the discount factor (implicit)
* `ζ`: the exponent
* `ha`: `0 ≤ a`
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state

The result is `1 ≤ (n2Count a ζ).val M πr h s`. -/
theorem one_le_n2Count {a : ℝ} (ζ : ℝ) (ha : 0 ≤ a) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (s : St) :
    1 ≤ (n2Count a ζ).val M πr h s := by
  suffices ∀ k s, M.rank s ≤ k → 1 ≤ (n2Count a ζ).val M πr h s from this _ s le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [n2Count_val a ζ hM.form, childPairs,
      RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [n2Rule]
  | succ k ih =>
    intro s hs
    rw [n2Count_val a ζ hM.form, n2Rule, childPairs, Multiset.map_map]
    refine le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy => ?_)
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
    have hcc := RoundModel.mem_children.1 hc
    have := RoundModel.rank_lt_of_isChild hM.form hcc
    dsimp only [Function.comp_apply]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg ha
      (RoundModel.aimProb_nonneg (h := h) hM hπ hcc)) _) (zero_le_one.trans (ih c (by omega)))

/-- **N2 has a local rule** on every part of the Round domain, for `a ≥ 0`: the term
`(a q)^ζ x`.

* `a`: the discount factor (implicit)
* `ζ`: the exponent
* `ha`: `0 ≤ a`
* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain

The result is `CountLocalRule (n2Count a ζ) 𝒟 fun q x => (a * q) ^ ζ * x`. -/
theorem n2Count_localRule {a : ℝ} (ζ : ℝ) (ha : 0 ≤ a) {𝒟 : RoundDomain ℝ}
    (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) :
    CountLocalRule (n2Count a ζ) 𝒟 fun q x => (a * q) ^ ζ * x := by
  rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hM, hπ⟩, rfl, rfl⟩
  have hW : M.WF := h𝒟 M hM
  refine ⟨fun p hp => ?_, n2Count_val a ζ hW.form πr h s⟩
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
  have hcc := RoundModel.mem_children.1 hc
  exact ⟨RoundModel.aimProb_nonneg hW hπ hcc, one_le_n2Count ζ ha hW hπ h c⟩

/-- the entries of `depthProbs` have probabilities at least 0, for a policy on the menus in a
model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state
* `kp`: an entry
* `hkp`: `kp ∈ M.depthProbs πr h s`

The result is `0 ≤ kp.2`. -/
theorem depthProbs_nonneg {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (s : St) (kp : ℕ × ℝ)
    (hkp : kp ∈ M.depthProbs πr h s) : 0 ≤ kp.2 := by
  suffices ∀ k s, M.rank s ≤ k → ∀ kp ∈ M.depthProbs πr h s, 0 ≤ kp.2 from
    this _ s le_rfl kp hkp
  intro k
  induction k with
  | zero =>
    intro s hs kp hkp
    rw [RoundModel.depthProbs_eq hM.form,
      RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)] at hkp
    simp only [Finset.empty_val, Multiset.zero_bind, Multiset.mem_singleton,
      Multiset.cons_zero] at hkp
    rw [hkp]
    exact zero_le_one
  | succ k ih =>
    intro s hs kp hkp
    rw [RoundModel.depthProbs_eq hM.form] at hkp
    rcases Multiset.mem_cons.1 hkp with rfl | hkp
    · exact zero_le_one
    obtain ⟨c, hc, hkp⟩ := Multiset.mem_bind.1 hkp
    obtain ⟨kp', hkp', rfl⟩ := Multiset.mem_map.1 hkp
    have hcc := RoundModel.mem_children.1 hc
    have := RoundModel.rank_lt_of_isChild hM.form hcc
    exact mul_nonneg (RoundModel.aimProb_nonneg hM hπ hcc) (ih c (by omega) kp' hkp')

/-- **N2 is the sum over the goals below `s`** of `(a^k p)^ζ`, `(k, p)` their depth and
probability, for `a ≥ 0` and a policy on the menus in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.IsChild` (implicit)
* `a`: the discount factor (implicit)
* `ζ`: the exponent
* `ha`: `0 ≤ a`
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state

The result is `(n2Count a ζ).val M πr h s = ∑_{(k, p) ∈ M.depthProbs πr h s} (a^k p)^ζ`. -/
theorem n2Count_eq_depthProbs {a : ℝ} (ζ : ℝ) (ha : 0 ≤ a) {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (s : St) :
    (n2Count a ζ).val M πr h s =
      ((M.depthProbs πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum := by
  suffices ∀ k s, M.rank s ≤ k → (n2Count a ζ).val M πr h s =
      ((M.depthProbs πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum from this _ s le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [n2Count_val a ζ hM.form, RoundModel.depthProbs_eq hM.form, childPairs,
      RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [n2Rule]
  | succ k ih =>
    intro s hs
    rw [n2Count_val a ζ hM.form, RoundModel.depthProbs_eq hM.form, n2Rule, childPairs]
    simp only [Multiset.map_cons, Multiset.sum_cons, pow_zero, one_mul, Real.one_rpow,
      Multiset.map_map, Function.comp_def, Multiset.map_bind, Multiset.sum_bind]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => ?_)
    have hcc := RoundModel.mem_children.1 hc
    have hq := RoundModel.aimProb_nonneg (h := h) hM hπ hcc
    have := RoundModel.rank_lt_of_isChild hM.form hcc
    rw [ih c (by omega), ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun kp hkp => ?_)
    have hp := depthProbs_nonneg hM hπ h c kp hkp
    rw [← Real.mul_rpow (mul_nonneg ha hq) (mul_nonneg (pow_nonneg ha _) hp), pow_succ]
    ring_nf

/-- the sum of `(a^k p)^ζ` over the entries of probability other than 0 is the full sum, for
`ζ ≠ 0`.

* `a`: the discount factor (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `ζ ≠ 0`
* `m`: a multiset of pairs (depth, probability)

The result is the equality of the two sums. -/
theorem sum_filter_depthProbs {a ζ : ℝ} (hζ : ζ ≠ 0) (m : Multiset (ℕ × ℝ)) :
    ((m.filter fun kp => kp.2 ≠ 0).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum =
      (m.map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum := by
  have h0 : ((m.filter fun kp => ¬ kp.2 ≠ 0).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum = 0 := by
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨kp, hkp, rfl⟩ := Multiset.mem_map.1 hy
    have : kp.2 = 0 := by simpa using (Multiset.mem_filter.1 hkp).2
    rw [this, mul_zero, Real.zero_rpow hζ]
  conv_rhs => rw [← Multiset.filter_add_not (fun kp : ℕ × ℝ => kp.2 ≠ 0) m]
  rw [Multiset.map_add, Multiset.sum_add, h0, add_zero]

/-- **N2 meets (CN0) to (CN6)** on every part of the Round domain, for `a > 0` and `ζ > 0`.

* `a`: the discount factor (implicit)
* `ζ`: the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain

The result is the conjunction of `AxiomCN0` to `AxiomCN6` for `n2Count a ζ` on `𝒟`. -/
theorem n2Count_axioms {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) {𝒟 : RoundDomain ℝ}
    (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) :
    AxiomCN0 (n2Count a ζ) 𝒟 ∧ AxiomCN1 (n2Count a ζ) 𝒟 ∧ AxiomCN2 (n2Count a ζ) 𝒟 ∧
      AxiomCN3 (n2Count a ζ) 𝒟 ∧ AxiomCN4 (n2Count a ζ) 𝒟 ∧ AxiomCN5 (n2Count a ζ) 𝒟 ∧
      AxiomCN6 (n2Count a ζ) 𝒟 := by
  have hV := n2Count_localRule ζ ha.le h𝒟
  refine ⟨axiomCN0_of_localRule hV, axiomCN1_of_localRule hV, axiomCN2_of_localRule hV,
    axiomCN3_of_localRule hV fun x => by simp [Real.zero_rpow hζ.ne'], ?_, ?_,
    axiomCN6_of_localRule hV fun q x x' => by ring⟩
  · refine axiomCN4_of_localRule hV ?_ (fun q q' x hq hlt hx => ?_) fun q x x' hq hx hlt => ?_
    · exact ((continuous_const.mul continuous_fst).rpow_const fun _ => Or.inr hζ.le).mul
        continuous_snd
    · exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (mul_nonneg ha.le hq)
        (mul_lt_mul_of_pos_left hlt ha) hζ) (by linarith)
    · exact mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos (mul_pos ha hq) _)
  · rintro m v v' ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hM, hπ⟩, hm, rfl⟩
      ⟨n', St', Ar', Ah', Γ', M', πr', h', s', ⟨hM', hπ'⟩, hm', rfl⟩
    rw [n2Count_eq_depthProbs ζ ha.le (h𝒟 M hM) hπ, n2Count_eq_depthProbs ζ ha.le (h𝒟 M' hM') hπ',
      ← sum_filter_depthProbs hζ.ne', ← sum_filter_depthProbs hζ.ne' (M'.depthProbs πr' h' s'),
      hm, hm']

/-- **The local rule of `V_θ`** on every part of the Round domain, for `a ≥ 0` and `θ ≥ 0`: the
term `(a q)^ζ (θ + x − 1)`.

* `a`: the discount factor (implicit)
* `ζ`: the exponent
* `θ`: the factor (implicit)
* `ha`: `0 ≤ a`
* `hθ`: `0 ≤ θ`
* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain

The result is `CountLocalRule (n2CountTheta a ζ θ) 𝒟 fun q x => (a * q) ^ ζ * (θ + x - 1)`. -/
theorem n2CountTheta_localRule {a : ℝ} (ζ : ℝ) {θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ)
    {𝒟 : RoundDomain ℝ} (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) :
    CountLocalRule (n2CountTheta a ζ θ) 𝒟 fun q x => (a * q) ^ ζ * (θ + x - 1) := by
  rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hM, hπ⟩, rfl, rfl⟩
  have hW : M.WF := h𝒟 M hM
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
    have hcc := RoundModel.mem_children.1 hc
    refine ⟨RoundModel.aimProb_nonneg hW hπ hcc, ?_⟩
    have := one_le_n2Count ζ ha hW hπ h c
    change 1 ≤ 1 + θ * ((n2Count a ζ).val M πr h c - 1)
    nlinarith
  · change 1 + θ * ((n2Count a ζ).val M πr h s - 1) = _
    rw [n2Count_val a ζ hW.form, n2Rule, childPairs, childPairs, Multiset.map_map,
      Multiset.map_map, add_sub_cancel_left, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, n2CountTheta]
    ring

/-- **`V_θ` meets (CN0) to (CN5)** on every part of the Round domain, for `a > 0`, `ζ > 0` and
`θ > 0` (the note's Section 4.5; it fails (CN6) for `θ ≠ 1` on 𝒟₀).

* `a`: the discount factor (implicit)
* `ζ`: the exponent (implicit)
* `θ`: the factor (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `hθ`: `0 < θ`
* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain

The result is the conjunction of `AxiomCN0` to `AxiomCN5` for `n2CountTheta a ζ θ` on `𝒟`. -/
theorem n2CountTheta_axioms {a ζ θ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    {𝒟 : RoundDomain ℝ} (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) :
    AxiomCN0 (n2CountTheta a ζ θ) 𝒟 ∧ AxiomCN1 (n2CountTheta a ζ θ) 𝒟 ∧
      AxiomCN2 (n2CountTheta a ζ θ) 𝒟 ∧ AxiomCN3 (n2CountTheta a ζ θ) 𝒟 ∧
      AxiomCN4 (n2CountTheta a ζ θ) 𝒟 ∧ AxiomCN5 (n2CountTheta a ζ θ) 𝒟 := by
  have hV := n2CountTheta_localRule ζ ha.le hθ.le h𝒟
  refine ⟨axiomCN0_of_localRule hV, axiomCN1_of_localRule hV, axiomCN2_of_localRule hV,
    axiomCN3_of_localRule hV fun x => by simp [Real.zero_rpow hζ.ne'], ?_, ?_⟩
  · refine axiomCN4_of_localRule hV ?_ (fun q q' x hq hlt hx => ?_) fun q x x' hq hx hlt => ?_
    · exact ((continuous_const.mul continuous_fst).rpow_const fun _ => Or.inr hζ.le).mul
        (continuous_const.add continuous_snd |>.sub continuous_const)
    · exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (mul_nonneg ha.le hq)
        (mul_lt_mul_of_pos_left hlt ha) hζ) (by linarith)
    · exact mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos (mul_pos ha hq) _)
  · rintro m v v' ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hM, hπ⟩, hm, rfl⟩
      ⟨n', St', Ar', Ah', Γ', M', πr', h', s', ⟨hM', hπ'⟩, hm', rfl⟩
    simp only [n2CountTheta]
    rw [n2Count_eq_depthProbs ζ ha.le (h𝒟 M hM) hπ, n2Count_eq_depthProbs ζ ha.le (h𝒟 M' hM') hπ',
      ← sum_filter_depthProbs hζ.ne', ← sum_filter_depthProbs hζ.ne' (M'.depthProbs πr' h' s'),
      hm, hm']

end N2

end SafeAgents
