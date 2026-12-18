import SafeAgents.Power.Axioms.CountTree

/-!
# The tree models of the domain 𝒟₀

Step J2 of `notes/phase-a-g-semimarkov.md`, Section 6: a model of the domain 𝒟₀ of the bridge G0
(`singletonTreeDomain`, `SafeAgents/Power/Axioms/CountTree.lean`) from a labelled finite tree,
which realises every family of aim probabilities (the note's Section 4.1).

* **The trees**: `FinTree St`, a finite type of states listed once, a parent map and a rank that
  every parent exceeds; the children `FinTree.kids`, the relation `FinTree.Below` (reached along
  children), the child towards a state `FinTree.toward`, and `FinTree.spill`.
* **The model** `FinTree.treeModel T q`: one human, one action of the robot; at a state `x` with
  children the human may aim at a child `v` (`v` with the probability `q v`, else the first other
  child, `spill`) or visit it (`v` surely); the goals are the singletons of all states; while the
  human aims at `{t}` it aims, at each state above `t`, at the child towards `t`, and elsewhere
  visits the first child.  `treeModel_wf`, `treeModel_isChild` (the successors are the children),
  `treeModel_singletonTree` (the model lies in 𝒟₀), `treeModel_children_val`.
* **Realisation of any family `q`** (`treeModel_aimProb`): the aim probability of a child `c` is
  `q c` if `c` has a sibling, and 1 if it is the only child (`treeModel_aimProb_of_sibling`,
  `treeModel_aimProb_of_only`).  In every model of 𝒟₀ an only child has the aim probability 1
  (the step law is a probability on the successors), so these are all the families that 𝒟₀
  allows.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A labelled finite tree's shape** (a forest): the states listed once, the parent of each
state if any, and a rank that every parent exceeds (which makes the parent relation acyclic).

* `St`: the states

The result is the type of such shapes. -/
structure FinTree (St : Type) where
  /-- the states, listed -/
  all : List St
  /-- each state is listed once -/
  all_nodup : all.Nodup
  /-- every state is listed -/
  mem_all : ∀ s, s ∈ all
  /-- the parent of each state, `none` at a root -/
  par : St → Option St
  /-- a rank of the states -/
  rank : St → ℕ
  /-- the parent has a higher rank than its child -/
  rank_lt : ∀ u v, par v = some u → rank v < rank u

/-- the actions of the human in a tree model: aim at a child, or visit it.

* `St`: the states

The result is the type of these actions; its constructors are below. -/
inductive TreeAct (St : Type) : Type
  /-- aim at the child `v`: it follows with the probability `q v`

  * `v`: the child -/
  | aim (v : St)
  /-- visit the child `v`: it follows surely

  * `v`: the child -/
  | visit (v : St)
  deriving DecidableEq

namespace FinTree

variable {St : Type}

/-- **`w` lies below `u`**: `w` is reached from `u` along children (`w = u` included).

* `St`: the states (implicit)
* `T`: the tree
* `u`, `w`: the two states

The result is a proposition. -/
def Below (T : FinTree St) (u w : St) : Prop :=
  Relation.ReflTransGen (fun a b => T.par b = some a) u w

/-- the rank does not grow below a state.

* `St`: the states (implicit)
* `T`: the tree (implicit)
* `u`, `w`: the two states (implicit)
* `h`: `T.Below u w`

The result is `T.rank w ≤ T.rank u`. -/
theorem rank_le_of_below {T : FinTree St} {u w : St} (h : T.Below u w) : T.rank w ≤ T.rank u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (T.rank_lt _ _ hbc).le.trans ih

/-- two states above a common state are comparable: the states above `w` form a chain.

* `St`: the states (implicit)
* `T`: the tree (implicit)
* `u`, `u'`, `w`: the states (implicit)
* `h`: `T.Below u w`
* `h'`: `T.Below u' w`

The result is `T.Below u u' ∨ T.Below u' u`. -/
theorem below_total {T : FinTree St} {u u' w : St} (h : T.Below u w) (h' : T.Below u' w) :
    T.Below u u' ∨ T.Below u' u := by
  induction h generalizing u' with
  | refl => exact Or.inr h'
  | @tail b c hub hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with rfl | ⟨d, hu'd, hdc⟩
    · exact Or.inl (hub.tail hbc)
    · rw [hbc, Option.some_inj] at hdc
      subst hdc
      exact ih hu'd

/-- **at most one child of `x` lies above `w`**.

* `St`: the states (implicit)
* `T`: the tree (implicit)
* `x`, `v`, `v'`, `w`: the states (implicit)
* `hv`, `hv'`: `v` and `v'` are children of `x`
* `h`, `h'`: `w` lies below `v` and below `v'`

The result is `v = v'`. -/
theorem kid_below_unique {T : FinTree St} {x v v' w : St} (hv : T.par v = some x)
    (hv' : T.par v' = some x) (h : T.Below v w) (h' : T.Below v' w) : v = v' := by
  have key : ∀ {a b : St}, T.par a = some x → T.par b = some x → T.Below a b → a = b := by
    intro a b ha hb hab
    rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨d, had, hdb⟩
    · rfl
    · rw [hb, Option.some_inj] at hdb
      subst hdb
      have := rank_le_of_below had
      have := T.rank_lt _ _ ha
      omega
  rcases below_total h h' with hb | hb
  · exact key hv hv' hb
  · exact (key hv' hv hb).symm

variable [DecidableEq St]


/-- the children of `u`: the listed states whose parent is `u`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `u`: the state

The result is the list of the children of `u`. -/
def kids (T : FinTree St) (u : St) : List St := T.all.filter fun v => T.par v = some u

/-- the children of `u` are the states whose parent is `u`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `u`, `v`: the two states (implicit)

The result is `v ∈ T.kids u ↔ T.par v = some u`. -/
theorem mem_kids {T : FinTree St} {u v : St} : v ∈ T.kids u ↔ T.par v = some u := by
  simp [kids, T.mem_all]

/-- the children of a state are listed once.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `u`: the state

The result is `(T.kids u).Nodup`. -/
theorem kids_nodup (T : FinTree St) (u : St) : (T.kids u).Nodup := T.all_nodup.filter _

open Classical in
/-- **The child of `u` towards `w`**: the first child of `u` above `w` (there is at most one,
`kid_below_unique`), or `none` if `w` lies below no child of `u`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `u`, `w`: the two states

The result is an optional child of `u`. -/
noncomputable def toward (T : FinTree St) (u w : St) : Option St :=
  (T.kids u).find? fun v => decide (T.Below v w)

/-- the child of `x` towards a state below its child `c` is `c`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `x`, `c`, `w`: the states (implicit)
* `hc`: `c` is a child of `x`
* `hw`: `w` lies below `c`

The result is `T.toward x w = some c`. -/
theorem toward_eq {T : FinTree St} {x c w : St} (hc : T.par c = some x) (hw : T.Below c w) :
    T.toward x w = some c := by
  classical
  unfold toward
  cases hf : (T.kids x).find? (fun v => decide (T.Below v w)) with
  | none =>
    exact absurd (by simpa using hw) (List.find?_eq_none.1 hf c (mem_kids.2 hc))
  | some v =>
    have hv := mem_kids.1 (List.mem_of_find?_eq_some hf)
    have hvw : T.Below v w := by simpa using List.find?_some hf
    rw [kid_below_unique hv hc hvw hw]

/-- **The spill of the child `v` of `u`**: the first other child of `u`, or `v` itself if it is
the only child.  An aim at `v` that fails lands there.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `u`: the parent
* `v`: the child aimed at

The result is a state. -/
def spill (T : FinTree St) (u v : St) : St := ((T.kids u).filter fun w => w ≠ v).headD v

/-- the spill of a child is a child.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `u`, `v`: the parent and the child (implicit)
* `hv`: `v ∈ T.kids u`

The result is `T.spill u v ∈ T.kids u`. -/
theorem spill_mem {T : FinTree St} {u v : St} (hv : v ∈ T.kids u) : T.spill u v ∈ T.kids u := by
  unfold spill
  cases hl : (T.kids u).filter fun w => w ≠ v with
  | nil => exact hv
  | cons a l =>
    have : a ∈ (T.kids u).filter fun w => w ≠ v := by rw [hl]; exact List.mem_cons_self
    exact (List.mem_filter.1 this).1

/-- the spill of a child is the child itself exactly when it is the only child.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `u`, `v`: the parent and the child (implicit)

The result is `T.spill u v = v ↔ ∀ w ∈ T.kids u, w = v`. -/
theorem spill_eq_self_iff {T : FinTree St} {u v : St} :
    T.spill u v = v ↔ ∀ w ∈ T.kids u, w = v := by
  unfold spill
  cases hl : (T.kids u).filter fun w => w ≠ v with
  | nil =>
    simp only [List.headD_nil, true_iff]
    intro w hw
    by_contra hne
    have : w ∈ (T.kids u).filter fun w => w ≠ v := List.mem_filter.2 ⟨hw, by simpa using hne⟩
    rw [hl] at this
    exact List.not_mem_nil this
  | cons a l =>
    have ha : a ∈ (T.kids u).filter fun w => w ≠ v := by rw [hl]; exact List.mem_cons_self
    obtain ⟨ha₁, ha₂⟩ := List.mem_filter.1 ha
    simp only [List.headD_cons]
    exact ⟨fun h => absurd h (by simpa using ha₂), fun h => absurd (h a ha₁) (by simpa using ha₂)⟩

/-- the first child of a state with children is a child.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `x`: the state (implicit)
* `hx`: `T.kids x ≠ []`

The result is `(T.kids x).headD x ∈ T.kids x`. -/
theorem headD_mem_kids {T : FinTree St} {x : St} (hx : T.kids x ≠ []) :
    (T.kids x).headD x ∈ T.kids x := by
  cases hl : T.kids x with
  | nil => exact absurd hl hx
  | cons a l => simp

/-- **The believed action of the human** while it aims at `{g}`, at the state `x`: aim at the
child towards `g` if `g` lies below a child of `x`, else visit the first child.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `g`: the goal state
* `x`: the state

The result is an action. -/
noncomputable def treeAct (T : FinTree St) (g x : St) : TreeAct St :=
  match T.toward x g with
  | some v => .aim v
  | none => .visit ((T.kids x).headD x)

/-- **The tree model** of the tree `T` with the aim probabilities `q`: one human, one action of
the robot; a state without children is terminal; at a state `x` with children the human may
`aim v` at a child `v` (then `v` follows with the probability `q v`, else `T.spill x v`) or
`visit v` (then `v` follows surely); the goals are the singletons of all states; while the
human aims at `{g}` it plays `T.treeAct g x`, and the law that is not conditioned visits the
first child; the weight is the counting measure.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probability of each child

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def treeModel (T : FinTree St) (q : St → ℝ) :
    RoundModel 1 St Unit (TreeAct St) St ℝ where
  terminal x := (T.kids x).isEmpty
  robotMenu _ := [()]
  humanMenu _ x := (T.kids x).flatMap fun v => [.aim v, .visit v]
  trans x _ as :=
    match as with
    | .aim v :: _ => ⟨[(v, q v), (T.spill x v, 1 - q v)]⟩
    | .visit v :: _ => FinDist.pure v
    | [] => FinDist.zero
  rank := T.rank
  goals _ := T.all
  target g x := decide (x = g)
  cond _ g x := FinDist.pure [T.treeAct g x]
  joint x := FinDist.pure [.visit ((T.kids x).headD x)]
  weight := countingWeight T.all

section Model

variable {T : FinTree St} {q : St → ℝ}

/-- the actions of the human in a tree model at `x`: aim at or visit a child of `x`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `h`: the human
* `x`: the state
* `a`: the action

The result is `a ∈ (T.treeModel q).humanMenu h x ↔ ∃ v ∈ T.kids x, a = .aim v ∨ a = .visit v`. -/
theorem treeModel_mem_menu (h : Fin 1) (x : St) (a : TreeAct St) :
    a ∈ (T.treeModel q).humanMenu h x ↔ ∃ v ∈ T.kids x, a = .aim v ∨ a = .visit v := by
  simp [treeModel, List.mem_flatMap]

/-- the menu of the human in a tree model has no repetitions.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `h`: the human
* `x`: the state

The result is `((T.treeModel q).humanMenu h x).Nodup`. -/
theorem treeModel_menu_nodup (h : Fin 1) (x : St) : ((T.treeModel q).humanMenu h x).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => by simp, ?_⟩
  refine (T.kids_nodup x).pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun]
  intro z hz₁ hz₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;> cases h <;> exact hab rfl

/-- the believed action under a goal is on the menu at a state with children.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `h`: the human
* `g`: the goal state
* `x`: the state
* `hx`: `T.kids x ≠ []`

The result is `T.treeAct g x ∈ (T.treeModel q).humanMenu h x`. -/
theorem treeAct_mem_menu (h : Fin 1) (g x : St) (hx : T.kids x ≠ []) :
    T.treeAct g x ∈ (T.treeModel q).humanMenu h x := by
  rw [treeModel_mem_menu]
  unfold treeAct
  cases ht : T.toward x g with
  | none => exact ⟨_, headD_mem_kids hx, Or.inr rfl⟩
  | some v =>
    refine ⟨v, ?_, Or.inl rfl⟩
    exact List.mem_of_find?_eq_some ht

/-- a point mass on a one-entry list of an action of the menus is a joint law of a tree model.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `f`: the action at each state
* `hf`: at each state with children, the action is on the menu

The result is `(T.treeModel q).toRoundForm.IsJoint fun x => FinDist.pure [f x]`. -/
theorem treeModel_isJoint_pure (f : St → TreeAct St)
    (hf : ∀ x, T.kids x ≠ [] → f x ∈ (T.treeModel q).humanMenu 0 x) :
    (T.treeModel q).toRoundForm.IsJoint fun x => FinDist.pure [f x] := by
  intro x hx
  have hx' : T.kids x ≠ [] := by simpa [treeModel] using hx
  refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
  obtain rfl := FinDist.Charges.of_pure has
  refine ⟨rfl, by simp, fun h a ha => ?_⟩
  have h0 : h = 0 := Subsingleton.elim _ _
  subst h0
  simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  exact hf x hx'

/-- a joint action of a tree model at `x` is one action of the menu.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `x`: the state (implicit)
* `as`: the joint action (implicit)
* `has`: `as` is a joint action at `x`

The result is `∃ v ∈ T.kids x, as = [.aim v] ∨ as = [.visit v]`. -/
theorem treeModel_jointAction {x : St} {as : List (TreeAct St)}
    (has : (T.treeModel q).JointAction x as) :
    ∃ v ∈ T.kids x, as = [.aim v] ∨ as = [.visit v] := by
  obtain ⟨hl, -, hmem⟩ := has
  match as, hl with
  | [a], _ =>
    obtain ⟨v, hv, ha⟩ := (treeModel_mem_menu 0 x a).1 (hmem 0 a rfl)
    exact ⟨v, hv, by rcases ha with rfl | rfl <;> simp⟩

/-- the states charged by a transition of a tree model at an action of the menus are children.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `x`: the state (implicit)
* `ar`: the robot's action
* `as`: the joint action (implicit)
* `has`: `as` is a joint action at `x`
* `c`: the charged state (implicit)
* `hc`: the transition charges `c`

The result is `c ∈ T.kids x`. -/
theorem treeModel_trans_charges {x : St} (ar : Unit) {as : List (TreeAct St)}
    (has : (T.treeModel q).JointAction x as) {c : St}
    (hc : ((T.treeModel q).trans x ar as).Charges c) : c ∈ T.kids x := by
  obtain ⟨v, hv, rfl | rfl⟩ := treeModel_jointAction has
  · obtain ⟨w, hw, -⟩ := hc
    simp only [treeModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hv
    · exact spill_mem hv
  · obtain rfl := FinDist.Charges.of_pure hc
    exact hv

/-- **The tree model lies in the Round domain**, for aim probabilities in `[0, 1]`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `hq`: `0 ≤ q v ≤ 1` for every `v`

The result is `(T.treeModel q).WF`. -/
theorem treeModel_wf (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) : (T.treeModel q).WF := by
  have hne : ∀ x, (T.treeModel q).terminal x = false → T.kids x ≠ [] := by
    intro x hx
    simpa [treeModel] using hx
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun x hx h => ⟨?_, treeModel_menu_nodup h x⟩, ?_, ?_⟩, fun _ => T.all_nodup,
    fun h g _ => treeModel_isJoint_pure _ fun x hx => treeAct_mem_menu 0 g x hx,
    treeModel_isJoint_pure _ fun x hx => (treeModel_mem_menu 0 x _).2 ⟨_, headD_mem_kids hx,
      Or.inr rfl⟩,
    fun _ s => ⟨s, T.mem_all s, by simp [treeModel]⟩⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne x hx)
    exact List.ne_nil_of_mem ((treeModel_mem_menu h x (.visit v)).2 ⟨v, hv, Or.inr rfl⟩)
  · intro x _ ar _ as has
    obtain ⟨v, -, rfl | rfl⟩ := treeModel_jointAction has
    · exact FinDist.isProb_pair _ _ (hq v).1 (hq v).2
    · exact FinDist.isProb_pure _
  · intro x _ ar _ as has c hc
    exact T.rank_lt _ _ (mem_kids.1 (treeModel_trans_charges ar has hc))

/-- **The successors in a tree model are the children.**

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `x`, `c`: the two states (implicit)

The result is `(T.treeModel q).IsChild x c ↔ T.par c = some x`. -/
theorem treeModel_isChild {x c : St} : (T.treeModel q).IsChild x c ↔ T.par c = some x := by
  constructor
  · rintro ⟨-, ar, -, as, has, hc⟩
    exact mem_kids.1 (treeModel_trans_charges ar has hc)
  · intro hc
    have hk : c ∈ T.kids x := mem_kids.2 hc
    refine ⟨?_, (), List.mem_singleton.2 rfl, [.visit c], ⟨rfl, by simp, fun h a ha => ?_⟩, ?_⟩
    · simpa [treeModel] using List.ne_nil_of_mem hk
    · have h0 : h = 0 := Subsingleton.elim _ _
      subst h0
      simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact (treeModel_mem_menu 0 x _).2 ⟨c, hk, Or.inr rfl⟩
    · exact FinDist.charges_pure c

/-- the relation of reaching along successors in a tree model is `Below`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `u`, `w`: the two states (implicit)

The result is `Relation.ReflTransGen (T.treeModel q).IsChild u w ↔ T.Below u w`. -/
theorem treeModel_reach {u w : St} :
    Relation.ReflTransGen (T.treeModel q).IsChild u w ↔ T.Below u w := by
  have : (T.treeModel q).IsChild = fun a b => T.par b = some a := by
    funext a b
    exact propext treeModel_isChild
  rw [this]
  rfl

/-- the successors of a state in a tree model, as a multiset, are its children.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `x`: the state

The result is `((T.treeModel q).children x).val = (T.kids x : Multiset St)`. -/
theorem treeModel_children_val (x : St) :
    ((T.treeModel q).children x).val = (T.kids x : Multiset St) := by
  have : (T.treeModel q).children x = (T.kids x).toFinset := by
    ext c
    rw [RoundModel.mem_children, treeModel_isChild, List.mem_toFinset, mem_kids]
  rw [this, List.toFinset_val, (T.kids_nodup x).dedup]

/-- the goal labels of a tree model are the singletons of the states with the same name.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `g`, `t`: the label and the state (implicit)

The result is `(T.treeModel q).IsSingletonOf g t ↔ g = t`. -/
theorem treeModel_isSingletonOf {g t : St} : (T.treeModel q).IsSingletonOf g t ↔ g = t := by
  constructor
  · intro h
    exact (h g).1 (by simp [treeModel])
  · rintro rfl s
    simp [treeModel]

/-- the step law of a tree model at a state, under a policy on the menus and a
point mass on one action, is (as a measure) the transition at that action.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `f`: the action at each state
* `x`: the state (implicit)

The result is the equality of the measures. -/
theorem treeModel_stepLaw {πr : St → FinDist ℝ Unit} (hπ : IsPolicy (T.treeModel q).robotMenu πr)
    (f : St → TreeAct St) {x : St} :
    ((T.treeModel q).stepLaw πr (fun y => FinDist.pure [f y]) x).toFinsupp =
      ((T.treeModel q).trans x () [f x]).toFinsupp := by
  have hp : (πr x).IsProb := (hπ x).2 (List.cons_ne_nil _ _)
  have hexp : ∀ (d : FinDist ℝ Unit) (k : Unit → FinDist ℝ St),
      (d.bind k).toFinsupp = d.mass • (k ()).toFinsupp := by
    intro d k
    obtain ⟨l⟩ := d
    rw [FinDist.toFinsupp, FinDist.expect_bind]
    simp only [FinDist.expect, FinDist.mass, List.sum_smul, List.map_map]
    rfl
  unfold RoundForm.stepLaw
  rw [hexp, hp.2, one_smul, FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.pure_bind]

/-- **The aim probability in a tree model** at the child `c` of `x`: `q c`, plus `1 − q c` if `c`
is the only child.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `x`, `c`: the parent and the child (implicit)
* `hc`: `T.par c = some x`

The result is `(T.treeModel q).aimProb πr h x c = q c + if T.spill x c = c then 1 - q c else 0`.
-/
theorem treeModel_aimProb {πr : St → FinDist ℝ Unit}
    (hπ : IsPolicy (T.treeModel q).robotMenu πr) (h : Fin 1) {x c : St} (hc : T.par c = some x) :
    (T.treeModel q).aimProb πr h x c = q c + if T.spill x c = c then 1 - q c else 0 := by
  have hS : (T.treeModel q).SingletonGoals := fun _ =>
    ⟨fun g _ => ⟨g, treeModel_isSingletonOf.2 rfl⟩, fun t => ⟨t, ⟨T.mem_all t,
      treeModel_isSingletonOf.2 rfl⟩, fun g hg => treeModel_isSingletonOf.1 hg.2⟩⟩
  rw [RoundModel.aimProb_eq hS (T.mem_all c) (treeModel_isSingletonOf.2 rfl)]
  change ((T.treeModel q).stepLaw πr (fun y => FinDist.pure [T.treeAct c y]) x).toFinsupp c = _
  rw [treeModel_stepLaw hπ _]
  have ht : T.treeAct c x = .aim c := by
    unfold treeAct
    rw [toward_eq hc Relation.ReflTransGen.refl]
  rw [ht]
  simp only [treeModel, FinDist.toFinsupp_pair, Finsupp.add_apply, Finsupp.single_apply,
    ↓reduceIte]

/-- **Realisation**: the aim probability of a child with a sibling is `q c`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `x`, `c`: the parent and the child (implicit)
* `hc`: `T.par c = some x`
* `hsib`: some other child of `x` exists

The result is `(T.treeModel q).aimProb πr h x c = q c`. -/
theorem treeModel_aimProb_of_sibling {πr : St → FinDist ℝ Unit}
    (hπ : IsPolicy (T.treeModel q).robotMenu πr) (h : Fin 1) {x c : St} (hc : T.par c = some x)
    (hsib : ∃ v, T.par v = some x ∧ v ≠ c) : (T.treeModel q).aimProb πr h x c = q c := by
  have hsp : T.spill x c ≠ c := by
    intro he
    obtain ⟨v, hv, hne⟩ := hsib
    exact hne (spill_eq_self_iff.1 he v (mem_kids.2 hv))
  rw [treeModel_aimProb hπ h hc]
  simp only [hsp, ↓reduceIte, add_zero]

/-- **Realisation**: the aim probability of an only child is 1.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `x`, `c`: the parent and the child (implicit)
* `hc`: `T.par c = some x`
* `honly`: every child of `x` is `c`

The result is `(T.treeModel q).aimProb πr h x c = 1`. -/
theorem treeModel_aimProb_of_only {πr : St → FinDist ℝ Unit}
    (hπ : IsPolicy (T.treeModel q).robotMenu πr) (h : Fin 1) {x c : St} (hc : T.par c = some x)
    (honly : ∀ v, T.par v = some x → v = c) : (T.treeModel q).aimProb πr h x c = 1 := by
  have hsp : T.spill x c = c := spill_eq_self_iff.2 fun w hw => honly w (mem_kids.1 hw)
  rw [treeModel_aimProb hπ h hc]
  simp only [hsp, ↓reduceIte]
  ring

/-- **The tree model lies in the domain 𝒟₀**, for aim probabilities in `[0, 1]`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `hq`: `0 ≤ q v ≤ 1` for every `v`

The result is `(T.treeModel q).SingletonTree`, that is `singletonTreeDomain (T.treeModel q)`. -/
theorem treeModel_singletonTree (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) :
    (T.treeModel q).SingletonTree := by
  have hS : (T.treeModel q).SingletonGoals := fun _ =>
    ⟨fun g _ => ⟨g, treeModel_isSingletonOf.2 rfl⟩, fun t => ⟨t, ⟨T.mem_all t,
      treeModel_isSingletonOf.2 rfl⟩, fun g hg => treeModel_isSingletonOf.1 hg.2⟩⟩
  refine ⟨treeModel_wf hq, hS, fun s s' c hs hs' => ?_, fun πr hπ h => ?_⟩
  · rw [treeModel_isChild] at hs hs'
    rw [hs] at hs'
    exact Option.some_inj.1 hs'
  · intro g _ t hgt s c hc hct
    obtain rfl := treeModel_isSingletonOf.1 hgt
    rw [treeModel_isChild] at hc
    rw [treeModel_reach] at hct
    change ((T.treeModel q).stepLaw πr (fun y => FinDist.pure [T.treeAct g y]) s).toFinsupp c = _
    rw [treeModel_stepLaw hπ _, RoundModel.aimProb_eq hS (T.mem_all c)
      (treeModel_isSingletonOf.2 rfl)]
    change _ = ((T.treeModel q).stepLaw πr (fun y => FinDist.pure [T.treeAct c y]) s).toFinsupp c
    rw [treeModel_stepLaw hπ _]
    have h₁ : T.treeAct g s = .aim c := by
      unfold treeAct
      rw [toward_eq hc hct]
    have h₂ : T.treeAct c s = .aim c := by
      unfold treeAct
      rw [toward_eq hc Relation.ReflTransGen.refl]
    rw [h₁, h₂]

end Model

end FinTree

end SafeAgents
