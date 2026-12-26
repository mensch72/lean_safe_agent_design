import SafeAgents.Core.Fin

/-!
# Groups of agents: own information and pooled information (trial; plan task 4.7)

A group's strategy is the tuple of its members' policies, and each policy reads only the information
state of its owner (decision 9 of the plan, as amended).  Beside it stands the **pooled strategy**,
which reads the tuple of the information states of all members (`StatePolicy.ReadsInfo`).  This file
says what pooling adds.

* `ReadsOwn`: each member reads its own information state.  This is the same as being the lift of a
  profile on the group (`readsOwn_iff`), and every such tuple is a pooled strategy
  (`ReadsOwn.readsInfo`).
* `OwnSettles G grp P`: at the draws from the states in `P`, the information state of the member who
  moves settles the information states of all members.
* `exists_tuple_of_settled`: **where own information settles the information of the group, some
  tuple has the path law of the pooled strategy**, from every state of a set that the pooled
  strategy does not leave.  Messages are moves of the model, so the theorem covers every way of
  sharing information by moves: it asks only what the members know when they move.
* `pooling_adds_nothing_iff`: **characterisation.**  Every pooled strategy is a tuple at the draws
  exactly if own information settles the information of the group at all draws with a real choice.
* `pooledForm G grp`: the model in which every member observes what any member observes.  Its tuples
  are the pooled strategies of `G` (`readsOwn_pooledForm_iff`), with the same moves
  (`pooledForm_step`).  So a claim about pooled strategies is a claim about tuples in another model.

**Status**: definitions and theorems for review (plan rule 37).  Examples:
`Trial/Groups/PoolingEx.lean`; note: `notes/groups.md`.  No `sorry`.
-/

namespace SafeAgents.Groups

variable {S : GameSig} {X K D : Type}

/-! ### Tuples and pooled strategies -/

/-- **Each member of the group reads its own information state**: a state policy that gives the same
law of actions at two pre-event states between which the member who moves cannot tell.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `G`: the game form (its information maps)
* `grp`: the group, as a Boolean function on movers
* `σ`: the state policy

The result is a proposition; it asks nothing at the event types of movers outside the group. -/
def ReadsOwn (G : EventGameForm S X K D) (grp : S.M → Bool) (σ : StatePolicy S X K) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y', G.infoAt e y = G.infoAt e y' → σ e y = σ e y'

/-- **The tuples are the profiles**: each member reads its own information state exactly if the
state policy is the lift of some profile at the group's event types.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `G`: the game form
* `grp`: the group
* `σ`: the state policy

The result is the equivalence. -/
theorem readsOwn_iff (G : EventGameForm S X K D) (grp : S.M → Bool) (σ : StatePolicy S X K) :
    ReadsOwn G grp σ ↔
      ∃ π : Profile S K, ∀ e, grp (S.owner e) = true → σ e = G.lift π e := by
  classical
  constructor
  · intro hσ
    refine ⟨fun e b => if h : ∃ y, G.infoAt e y = b then σ e h.choose else FinDist.zero,
      fun e he => funext fun y => ?_⟩
    have hex : ∃ y', G.infoAt e y' = G.infoAt e y := ⟨y, rfl⟩
    have hd : G.lift (fun e b => if h : ∃ y, G.infoAt e y = b then σ e h.choose
        else FinDist.zero) e y = σ e hex.choose := dite_eq_left hex
    rw [hd]
    exact hσ e he _ _ hex.choose_spec.symm
  · rintro ⟨π, hπ⟩ e he y y' h
    rw [hπ e he]
    simp only [EventGameForm.lift, h]

/-- **Every tuple is a pooled strategy**: what is a function of one member's information state is a
function of the tuple of all members' information states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `G`: the game form
* `grp`: the group
* `σ`: the state policy
* `h`: the hypothesis that each member reads its own information state

The result is that `σ` reads the information states of the group. -/
theorem ReadsOwn.readsInfo {G : EventGameForm S X K D} {grp : S.M → Bool} {σ : StatePolicy S X K}
    (h : ReadsOwn G grp σ) : σ.ReadsInfo G grp :=
  fun e he y y' hi => h e he y y' (hi _ he)

/-! ### Where a tuple does what the pooled strategy does -/

/-- **Own information settles the information of the group** at the draws from the states in `P`: if
one member moves at two such draws of one event type and has the same information state at both,
then every member has the same information state at both.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Zero K]`: the weight 0, for "charged with a non-zero weight"
* `G`: the game form
* `grp`: the group
* `P`: the set of states from which the draws are taken

The result is a proposition. -/
def OwnSettles [Zero K] (G : EventGameForm S X K D) (grp : S.M → Bool) (P : X → Prop) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ x x' y y', P x → P x' → (G.pre x).Charges (e, y) →
    (G.pre x').Charges (e, y') → G.infoAt e y = G.infoAt e y' →
      ∀ i, grp i = true → G.info i y = G.info i y'

/-- **A set of states that a state policy does not leave**: from a state in the set, every draw,
every action that the policy gives a non-zero weight and every landing lead to a state in the set.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Zero K]`: the weight 0, for "charged with a non-zero weight"
* `G`: the game form
* `σ`: the state policy
* `P`: the set of states

The result is a proposition. -/
def Stays [Zero K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (P : X → Prop) : Prop :=
  ∀ x, P x → ∀ e y a x', (G.pre x).Charges (e, y) → (σ e y).Charges a →
    (G.land e y a).Charges x' → P x'

/-- **The path law reads a state policy only at the draws that it meets**: two state policies that
agree at the draws from the states in a set that the first does not leave give the same mean to
every function of the history.

* `n`: the fuel
* `x`: a state
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the values of the function of the history
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `σ`, `σ'`: the two state policies
* `P`: the set of states
* `hs`: the hypothesis that `σ` does not leave `P`
* `h`: the hypothesis that `σ'` agrees with `σ` at the draws from the states in `P`

For a fuel `n`, a state `x` in `P` and a function `F` of histories (the unnamed arguments), the
result is `E_{pathLaw σ' n x} F = E_{pathLaw σ n x} F`. -/
theorem pathLaw_expect_eq_of_stays [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    {G : EventGameForm S X K D} {σ σ' : StatePolicy S X K} {P : X → Prop} (hs : Stays G σ P)
    (h : ∀ x, P x → ∀ e y, (G.pre x).Charges (e, y) → σ' e y = σ e y) :
    ∀ (n : ℕ) (x : X), P x → ∀ F : List (Move S X) → V,
      (G.pathLaw σ' n x).expect F = (G.pathLaw σ n x).expect F
  | 0, _, _, _ => rfl
  | n + 1, x, hx, F => by
      by_cases ht : G.isTerminal x = true
      · simp only [EventGameForm.pathLaw, ht, ↓reduceIte]
      · simp only [EventGameForm.pathLaw, (Bool.not_eq_true _).mp ht, Bool.false_eq_true,
          ↓reduceIte, EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
        refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
        have hp' : (G.pre x).Charges (p.1.1, p.1.2) := ⟨p.2, hp, hp0⟩
        rw [h x hx _ _ hp']
        exact FinDist.expect_congr _ _ _ fun a ha ha0 =>
          FinDist.expect_congr _ _ _ fun x' hx' hx0 =>
            pathLaw_expect_eq_of_stays hs h n x'.1
              (hs x hx _ _ _ _ hp' ⟨a.2, ha, ha0⟩ ⟨x'.2, hx', hx0⟩) _

/-- **The first action of a menu**, taken for sure; nothing on an empty menu.  It fills in a policy
at labels at which nothing is asked of it.

* `K`: the scalars
* `A`: the actions
* `[One K]`: the weight 1 of a sure choice

Applied to a menu (the unnamed argument), the result is a law of actions. -/
def firstOf {K A : Type} [One K] : List A → FinDist K A
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-- the first action of a menu is on the menu.

* `K`: the scalars
* `A`: the actions
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `l`: the menu
* `a`: the action
* `h`: the hypothesis that `firstOf l` gives `a` a non-zero weight

The result is `a ∈ l`. -/
theorem mem_of_firstOf_charges {K A : Type} [Zero K] [One K] {l : List A} {a : A}
    (h : (firstOf l : FinDist K A).Charges a) : a ∈ l := by
  cases l with
  | nil =>
    obtain ⟨w, hw, -⟩ := h
    simp [firstOf, FinDist.zero] at hw
  | cons b l =>
    have hb := FinDist.Charges.of_pure h
    rw [hb]
    exact List.mem_cons_self

/-- the first action of a menu that is not empty is a probability.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `l`: the menu
* `h`: the hypothesis that the menu is not empty

The result is that `firstOf l` is a probability. -/
theorem firstOf_isProb {K A : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K] {l : List A}
    (h : l ≠ []) : (firstOf l : FinDist K A).IsProb := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => exact FinDist.isProb_pure b

open Classical in
/-- **The tuple that copies a pooled strategy**: at an information state that a member has at some
draw from `P`, the member does what the pooled strategy does at one such draw; at any other
information state it takes the first action of its menu.  The movers outside the group keep their
policies.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`: the weights
* `G`: the game form
* `grp`: the group
* `P`: the set of states from which the draws are taken
* `σ`: the pooled strategy

The result is a state policy. -/
noncomputable def tupleOf [Semiring K] (G : EventGameForm S X K D) (grp : S.M → Bool)
    (P : X → Prop) (σ : StatePolicy S X K) : StatePolicy S X K := fun e y =>
  if grp (S.owner e) = true then
    if h : ∃ y', (∃ x, P x ∧ (G.pre x).Charges (e, y')) ∧ G.infoAt e y' = G.infoAt e y then
      σ e h.choose
    else firstOf (G.menuAt e y)
  else σ e y

/-- the two cases of `tupleOf` at a member's event type.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`: the weights
* `G`: the game form
* `grp`: the group
* `P`: the set of states
* `σ`: the pooled strategy
* `e`: the event type
* `he`: the hypothesis that its owner is a member of the group
* `y`: the pre-event state

The result: either `tupleOf` gives at `y` the law of `σ` at a draw `y'` from `P` with the same
information state of the owner, or there is no such draw and it gives the first action. -/
theorem tupleOf_cases [Semiring K] (G : EventGameForm S X K D) (grp : S.M → Bool) (P : X → Prop)
    (σ : StatePolicy S X K) {e : S.E} (he : grp (S.owner e) = true) (y : X) :
    (∃ y', (∃ x, P x ∧ (G.pre x).Charges (e, y')) ∧ G.infoAt e y' = G.infoAt e y ∧
        tupleOf G grp P σ e y = σ e y') ∨
      ((¬ ∃ y', (∃ x, P x ∧ (G.pre x).Charges (e, y')) ∧ G.infoAt e y' = G.infoAt e y) ∧
        tupleOf G grp P σ e y = firstOf (G.menuAt e y)) := by
  classical
  by_cases h : ∃ y', (∃ x, P x ∧ (G.pre x).Charges (e, y')) ∧ G.infoAt e y' = G.infoAt e y
  · refine Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    unfold tupleOf
    rw [ite_eq_left he, dite_eq_left h]
  · refine Or.inr ⟨h, ?_⟩
    unfold tupleOf
    rw [ite_eq_left he, dite_eq_right h]

/-- the copy of a pooled strategy is a tuple.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`: the weights
* `G`: the game form
* `grp`: the group
* `P`: the set of states
* `σ`: the pooled strategy

The result is that each member reads its own information state in `tupleOf G grp P σ`. -/
theorem tupleOf_readsOwn [Semiring K] (G : EventGameForm S X K D) (grp : S.M → Bool) (P : X → Prop)
    (σ : StatePolicy S X K) : ReadsOwn G grp (tupleOf G grp P σ) := by
  classical
  intro e he y y' h
  have hz : ∀ z, tupleOf G grp P σ e z = (fun b : S.B =>
      if h : ∃ y', (∃ x, P x ∧ (G.pre x).Charges (e, y')) ∧ G.infoAt e y' = b then σ e h.choose
      else firstOf (S.menu e b)) (G.infoAt e z) := fun z => by
    unfold tupleOf
    rw [ite_eq_left he]
    rfl
  rw [hz, hz, h]

/-- the copy of a policy is a policy.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `G`: the game form
* `grp`: the group
* `P`: the set of states
* `σ`: the pooled strategy
* `hσ`: the hypothesis that `σ` is a policy at the draws

The result is that `tupleOf G grp P σ` is a policy at the draws. -/
theorem tupleOf_isPolicyAtDraws [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {G : EventGameForm S X K D} (grp : S.M → Bool) (P : X → Prop) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) : (tupleOf G grp P σ).IsPolicyAtDraws G where
  onMenu := fun e y a ha => by
    by_cases he : grp (S.owner e) = true
    · rcases tupleOf_cases G grp P σ he y with ⟨y', -, hi, h⟩ | ⟨-, h⟩
      · rw [h] at ha
        have hm := hσ.onMenu e y' a ha
        simp only [EventGameForm.menuAt, hi] at hm
        exact hm
      · rw [h] at ha
        exact mem_of_firstOf_charges ha
    · have h : tupleOf G grp P σ e y = σ e y := ite_eq_right he
      rw [h] at ha
      exact hσ.onMenu e y a ha
  prob := fun x p hp hne => by
    by_cases he : grp (S.owner p.1) = true
    · rcases tupleOf_cases G grp P σ he p.2 with ⟨y', ⟨x', -, hx'⟩, hi, h⟩ | ⟨-, h⟩
      · rw [h]
        refine hσ.prob x' (p.1, y') hx' ?_
        simp only [EventGameForm.menuAt, hi]
        exact hne
      · rw [h]
        exact firstOf_isProb hne
    · have h : tupleOf G grp P σ p.1 p.2 = σ p.1 p.2 := ite_eq_right he
      rw [h]
      exact hσ.prob x p hp hne

/-- **Where own information settles the information of the group, a tuple does what the pooled
strategy does.**  Let the pooled strategy `σ` stay in the set `P` of states, and let own information
settle the information of the group at the draws from `P`.  Then there is a tuple of the members'
policies with the same path law from every state in `P`; the movers outside the group keep their
policies.  Every metric that is a function of the path law therefore has the same value.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `G`: the game form
* `grp`: the group
* `P`: the set of states
* `σ`: the pooled strategy, with the policies of the other movers
* `hP`: the hypothesis that own information settles the information of the group from `P`
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hr`: the hypothesis that `σ` reads the information states of the group
* `hs`: the hypothesis that `σ` does not leave `P`

The result: there is a state policy `σ'`, a policy at the draws, in which each member reads its own
information state, which agrees with `σ` at the event types of the other movers, and which has the
path law of `σ` from every state in `P`. -/
theorem exists_tuple_of_settled [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {G : EventGameForm S X K D} {grp : S.M → Bool} {P : X → Prop} {σ : StatePolicy S X K}
    (hP : OwnSettles G grp P) (hσ : σ.IsPolicyAtDraws G) (hr : σ.ReadsInfo G grp)
    (hs : Stays G σ P) :
    ∃ σ' : StatePolicy S X K, σ'.IsPolicyAtDraws G ∧ ReadsOwn G grp σ' ∧
      (∀ e, grp (S.owner e) = false → σ' e = σ e) ∧
        ∀ x, P x → (G.pathLawFrom σ' x).toFinsupp = (G.pathLawFrom σ x).toFinsupp := by
  refine ⟨tupleOf G grp P σ, tupleOf_isPolicyAtDraws grp P hσ, tupleOf_readsOwn G grp P σ,
    fun e he => funext fun y => ?_, fun x hx => ?_⟩
  · unfold tupleOf
    rw [he]
    rfl
  · refine pathLaw_expect_eq_of_stays hs (fun x hx e y hy => ?_) _ x hx _
    by_cases he : grp (S.owner e) = true
    · rcases tupleOf_cases G grp P σ he y with ⟨y', ⟨x', hx', hy'⟩, hi, h⟩ | ⟨h, -⟩
      · rw [h]
        exact hr e he _ _ fun i hg => hP e he x' x y' y hx' hx hy' hy hi i hg
      · exact absurd ⟨y, ⟨x, hx, hy⟩, rfl⟩ h
    · unfold tupleOf
      rw [ite_eq_right he]

/-! ### When pooling adds nothing -/

/-- **Own information settles the information of the group at all draws with a real choice**: as
`OwnSettles` for the set of all states, asked only where the menu has at least two actions.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Zero K]`: the weight 0, for "charged with a non-zero weight"
* `G`: the game form
* `grp`: the group

The result is a proposition. -/
def OwnSettlesChoices [Zero K] (G : EventGameForm S X K D) (grp : S.M → Bool) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ x x' y y', (G.pre x).Charges (e, y) →
    (G.pre x').Charges (e, y') → 2 ≤ (G.menuAt e y).length → G.infoAt e y = G.infoAt e y' →
      ∀ i, grp i = true → G.info i y = G.info i y'

/-- a probability on a menu with a single action is the sure choice of this action.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[PartialOrder K]`: the scalars, a semiring with an order
* `d`: the law of actions
* `a`: the action
* `hd`: the hypothesis that `d` is a probability
* `h`: the hypothesis that `d` gives a non-zero weight to `a` only

The result is that `d` denotes the point mass at `a`. -/
theorem toFinsupp_eq_pure_of_single {K A : Type} [Semiring K] [PartialOrder K] {d : FinDist K A}
    {a : A} (hd : d.IsProb) (h : ∀ b, d.Charges b → b = a) : d.toFinsupp = Meas.pure a := by
  have h1 : d.toFinsupp = d.expect fun _ => (Meas.pure a : Meas K A) :=
    FinDist.expect_congr _ _ _ fun p hp hp0 => by
      rw [h p.1 ⟨p.2, hp, hp0⟩]
      rfl
  have h2 : (d.expect fun _ => (Meas.pure a : Meas K A)) = d.mass • (Meas.pure a : Meas K A) := by
    simp only [FinDist.expect, FinDist.mass, List.sum_smul, List.map_map]
    rfl
  rw [h1, h2, hd.2, one_smul]

/-- **When pooling adds nothing: a characterisation.**  In a well-formed model, every joint policy
of a group is, at the draws, a tuple of policies that each read their owner's information state,
exactly if own information settles the information of the group at all draws with a real choice.  In
words: pooling the information of a group gives it a new way to act exactly if, at some move, the
member who has a real choice does not know what the others know.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: the scalars, an ordered
  semiring with `0 ≠ 1`
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `grp`: the group
* `hG`: the hypothesis that `G` is well formed

The result is the equivalence. -/
theorem pooling_adds_nothing_iff [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (grp : S.M → Bool) :
    (∀ τ : InfoPolicy S K, τ.IsPolicyOn G grp → τ.UncorrelatedAtDraws G grp) ↔
      OwnSettlesChoices G grp := by
  classical
  constructor
  · intro hall e he x x' y y' hy hy' h2 hb i hi
    by_contra hne
    -- two different actions of the menu
    obtain ⟨a₀, a₁, h0, h1, h01⟩ : ∃ a₀ a₁, a₀ ∈ G.menuAt e y ∧ a₁ ∈ G.menuAt e y ∧ a₀ ≠ a₁ := by
      have hnd := (hG.menu_ok x (e, y) hy).2
      generalize hl : G.menuAt e y = l at h2 hnd
      have hnd' : l.Nodup := hl ▸ hnd
      match l, h2, hnd' with
      | a :: b :: l, _, hnd' =>
        exact ⟨a, b, by simp, by simp, fun hab => by simp [hab] at hnd'⟩
    -- the tuples differ in the entry of `i`
    have ht : G.infoTuple grp y ≠ G.infoTuple grp y' := fun h => hne (by
      have := congrFun h i
      simpa [EventGameForm.infoTuple, hi] using this)
    obtain ⟨τ, hτ⟩ : ∃ τ : InfoPolicy S K, τ = fun e' s =>
        if e' = e ∧ s = G.infoTuple grp y then FinDist.pure a₀
        else if e' = e ∧ s = G.infoTuple grp y' then FinDist.pure a₁
        else match s (S.owner e') with
          | some b => firstOf (S.menu e' b)
          | none => FinDist.zero := ⟨_, rfl⟩
    have hown : ∀ e', grp (S.owner e') = true → ∀ z,
        G.infoTuple grp z (S.owner e') = some (G.infoAt e' z) := fun e' he' z => by
      simp [EventGameForm.infoTuple, EventGameForm.infoAt, he']
    have hmenu : ∀ z, G.infoTuple grp z = G.infoTuple grp y → G.menuAt e z = G.menuAt e y := by
      intro z hz
      have h3 := congrFun hz (S.owner e)
      rw [hown e he, hown e he, Option.some.injEq] at h3
      simp only [EventGameForm.menuAt, h3]
    have hmenu' : ∀ z, G.infoTuple grp z = G.infoTuple grp y' → G.menuAt e z = G.menuAt e y := by
      intro z hz
      have h3 := congrFun hz (S.owner e)
      rw [hown e he, hown e he, Option.some.injEq] at h3
      simp only [EventGameForm.menuAt, h3, hb]
    have hpol : τ.IsPolicyOn G grp := by
      constructor
      · intro e' he' z a ha
        simp only [EventGameForm.liftInfo, hτ, hown e' he'] at ha
        split_ifs at ha with hc hc'
        · obtain ⟨rfl, hz⟩ := hc
          rw [FinDist.Charges.of_pure ha, hmenu z hz]
          exact h0
        · obtain ⟨rfl, hz⟩ := hc'
          rw [FinDist.Charges.of_pure ha, hmenu' z hz]
          exact h1
        · exact mem_of_firstOf_charges ha
      · intro z p _ hp hm
        simp only [EventGameForm.liftInfo, hτ, hown p.1 hp]
        split_ifs
        · exact FinDist.isProb_pure _
        · exact FinDist.isProb_pure _
        · exact firstOf_isProb hm
    obtain ⟨π, hπ⟩ := hall τ hpol
    have e0 := hπ x (e, y) hy he
    have e1 := hπ x' (e, y') hy' he
    have l0 : G.liftInfo grp τ e y = FinDist.pure a₀ := by
      simp only [EventGameForm.liftInfo, hτ, true_and, ite_true]
    have l1 : G.liftInfo grp τ e y' = FinDist.pure a₁ := by
      simp only [EventGameForm.liftInfo, hτ, true_and, ite_true, ite_eq_right ht.symm]
    simp only [l0, l1, FinDist.toFinsupp_pure] at e0 e1
    rw [← hb, ← e0] at e1
    exact h01 (Finsupp.single_left_injective one_ne_zero e1.symm)
  · intro hs τ hτ
    refine ⟨fun e b => if h : ∃ y, (∃ x, (G.pre x).Charges (e, y)) ∧ G.infoAt e y = b then
      G.liftInfo grp τ e h.choose else FinDist.zero, fun x p hp hg => ?_⟩
    have hex : ∃ y, (∃ x, (G.pre x).Charges (p.1, y)) ∧ G.infoAt p.1 y = G.infoAt p.1 p.2 :=
      ⟨p.2, ⟨x, hp⟩, rfl⟩
    simp only [dite_eq_left hex]
    obtain ⟨⟨x', hx'⟩, hi⟩ := hex.choose_spec
    generalize hex.choose = y' at hx' hi
    have hm : G.menuAt p.1 y' = G.menuAt p.1 p.2 := by simp only [EventGameForm.menuAt, hi]
    have hmo := hG.menu_ok x p hp
    by_cases h2 : 2 ≤ (G.menuAt p.1 p.2).length
    · have := hs p.1 hg x x' p.2 y' hp hx' h2 hi.symm
      rw [EventGameForm.liftInfo_readsInfo G grp τ p.1 hg _ _ this]
    · -- one action only: both laws are its sure choice
      obtain ⟨a, ha⟩ : ∃ a, G.menuAt p.1 p.2 = [a] := by
        have hne : G.menuAt p.1 p.2 ≠ [] := hmo.1
        match hl : G.menuAt p.1 p.2, hne, h2 with
        | [a], _, _ => exact ⟨a, rfl⟩
        | a :: b :: l, _, h2 => simp at h2
      have key : ∀ z z', (G.pre z').Charges (p.1, z) → G.menuAt p.1 z = [a] →
          (G.liftInfo grp τ p.1 z).toFinsupp = Meas.pure a := fun z z' hz hz1 =>
        toFinsupp_eq_pure_of_single (hτ.prob z' (p.1, z) hz hg (by rw [hz1]; simp)) fun b hb => by
          have := hτ.onMenu p.1 hg z b hb
          rw [hz1] at this
          simpa using this
      rw [key p.2 x hp ha, key y' x' hx' (hm.trans ha)]

/-! ### Pooling as a property of the model -/

/-- **The signature with tuples as information states**: an information state gives the information
state of each mover that is known, and `none` for the others.  Movers, event types, actions and
owners stay; the menu of an event type reads the entry of its owner.

* `S`: the signature
* `[Fintype S.M]`: there are finitely many movers, so equality of tuples is decidable

The result is a signature. -/
@[reducible] def pooledSig (S : GameSig) [Fintype S.M] : GameSig where
  M := S.M
  E := S.E
  B := S.M → Option S.B
  A := S.A
  kind := S.kind
  owner := S.owner
  menu := fun e t => match t (S.owner e) with
    | some b => S.menu e b
    | none => []

/-- **What a mover observes if the group pools its information**: a member observes the information
states of all members, any other mover its own.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `G`: the game form
* `grp`: the group
* `i`: the mover
* `y`: the state

The result is the tuple with the entry `some (G.info j y)` for every mover `j` whose information
state `i` observes and `none` for the others. -/
def pooledInfo (G : EventGameForm S X K D) (grp : S.M → Bool) (i : S.M) (y : X) :
    S.M → Option S.B := fun j =>
  if j = i ∨ (grp i = true ∧ grp j = true) then some (G.info j y) else none

/-- **The model in which a group pools its information**: every member observes what any member
observes.  Draws, landings, waiting times, waypoints and the rank are those of `G`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Fintype S.M]`: there are finitely many movers
* `G`: the game form
* `grp`: the group

The result is a game form over `pooledSig S`. -/
def pooledForm [Fintype S.M] (G : EventGameForm S X K D) (grp : S.M → Bool) :
    EventGameForm (pooledSig S) X K D where
  info := pooledInfo G grp
  pre := G.pre
  land := G.land
  hold := fun m => G.hold ⟨m.src, m.e, m.y, m.a, m.dst⟩
  wp := G.wp
  rank := G.rank

/-- pooling information does not change the menus.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Fintype S.M]`: there are finitely many movers
* `G`: the game form
* `grp`: the group
* `e`: the event type
* `y`: the pre-event state

The result is the equation of the menus. -/
theorem pooledForm_menuAt [Fintype S.M] (G : EventGameForm S X K D) (grp : S.M → Bool) (e : S.E)
    (y : X) : (pooledForm G grp).menuAt e y = G.menuAt e y := by
  simp [EventGameForm.menuAt, EventGameForm.infoAt, pooledForm, pooledInfo]

/-- **Pooling is a property of the model**: the state policies in which each member reads its own
information state in the pooled model are the pooled strategies of the original model.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Fintype S.M]`: there are finitely many movers
* `G`: the game form
* `grp`: the group
* `σ`: the state policy

The result is the equivalence. -/
theorem readsOwn_pooledForm_iff [Fintype S.M] (G : EventGameForm S X K D) (grp : S.M → Bool)
    (σ : StatePolicy S X K) :
    ReadsOwn (S := pooledSig S) (pooledForm G grp) grp σ ↔ σ.ReadsInfo G grp := by
  have key : ∀ e, grp (S.owner e) = true → ∀ y y',
      (pooledInfo G grp (S.owner e) y = pooledInfo G grp (S.owner e) y' ↔
        ∀ i, grp i = true → G.info i y = G.info i y') := by
    intro e he y y'
    constructor
    · intro h i hi
      have := congrFun h i
      simpa [pooledInfo, he, hi] using this
    · intro h
      funext j
      unfold pooledInfo
      split_ifs with hj
      · have hg : grp j = true := by
          rcases hj with rfl | hj
          · exact he
          · exact hj.2
        rw [h j hg]
      · rfl
  constructor
  · intro h e he y y' hi
    exact h e he y y' ((key e he y y').2 hi)
  · intro h e he y y' hi
    exact h e he y y' ((key e he y y').1 hi)

/-- **The pooled model makes the same moves**: under one state policy both models have the same
one-step kernel, the law of the next state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Fintype S.M]`: there are finitely many movers
* `[Semiring K]`: weights are multiplied
* `G`: the game form
* `grp`: the group
* `σ`: the state policy

The result is the equation of the two kernels. -/
theorem pooledForm_step [Fintype S.M] [Semiring K] (G : EventGameForm S X K D) (grp : S.M → Bool)
    (σ : StatePolicy S X K) :
    (pooledForm G grp).step (S := pooledSig S) σ = G.step σ := by
  funext x
  simp only [EventGameForm.step, EventGameForm.moveLaw, pooledForm, FinDist.map, FinDist.bind,
    List.map_flatMap, List.map_map]
  rfl

end SafeAgents.Groups
