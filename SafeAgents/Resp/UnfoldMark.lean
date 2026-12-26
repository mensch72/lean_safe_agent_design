import SafeAgents.Resp.Unfold

/-!
# The probability of reaching a node of a tree, and events that mark a node (task 4.1)

For a tree of the responsibility library, a full pure profile `κ` and a resolution `r` of its
ambiguity, `nodeProb κ r q` is the probability that the play from the root passes through the
node at the position `q`.  An event *marks* the node (`Marks`) if every outcome below the node
lies in it and no other outcome does.

* `like_eq_nodeProb`: in a tree whose chance nodes have total weight one, the likelihood of an
  event that marks a node is the probability of reaching that node;
* `NodeSplit`: a tree is made of its root and of disjoint parts; `mkChance_split`,
  `mkAmbiguity_split`, `decision_split`: this holds for the contracted nodes of the unfolding.

The unfolding is treated in `SafeAgents/Resp/UnfoldReach.lean`.
-/

namespace SafeAgents.Resp

variable {K : Type} {Sg : Responsibility.Sig} {O α : Type}

/-! ### The probability of reaching a node -/

/-- **The probability of reaching the node at a position** of a tree: the product of the chance
probabilities on the way to it if the way follows the profile `κ` at the decision nodes and the
resolution at the ambiguity nodes, and 0 otherwise.
Mathematically `P^{κ,r}[the play passes through q]`.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `[Field K]`: the arithmetic of the probabilities
* `κ`: a pure profile, an action for every label
* `t`: the tree

Its unnamed arguments are a resolution `r` of the ambiguity of a tree `t` and a position `q` in
`t`; the result is an element of `K`. -/
def nodeProb [Field K] (κ : Responsibility.Profile Sg) :
    {t : Responsibility.GTree Sg O K} → Responsibility.Res t → Responsibility.Path t → K
  | _, _, .here => 1
  | .decision y _, r, .cons (.dec a) q => if κ y = a then nodeProb κ (r a) q else 0
  | .ambiguity _ _, (i, r), .cons (.amb j) q => if i = j then nodeProb κ (r j) q else 0
  | .chance _ p _, r, .cons (.chn j) q => p j * nodeProb κ (r j) q

/-- no outcome of the tree that lies off the position satisfies `P`.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `P`: the set of outcomes
* `t`: the tree

Applied to a position `q` of a tree `t` (the unnamed argument), the result is the proposition
that every outcome of `t` at a leaf that is not below `q` lies outside `P`. -/
def OffPath (P : O → Prop) :
    {t : Responsibility.GTree Sg O K} → Responsibility.Path t → Prop
  | _, .here => True
  | .decision _ child, .cons (.dec a) q =>
      (∀ b, b ≠ a → AllLeaves (fun o => ¬ P o) (child b)) ∧ OffPath P q
  | .ambiguity _ child, .cons (.amb j) q =>
      (∀ i, i ≠ j → AllLeaves (fun o => ¬ P o) (child i)) ∧ OffPath P q
  | .chance _ _ child, .cons (.chn j) q =>
      (∀ i, i ≠ j → AllLeaves (fun o => ¬ P o) (child i)) ∧ OffPath P q

/-- **The event `P` marks the node at the position `q`**: every outcome below the node satisfies
`P`, and no outcome elsewhere in the tree does.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `P`: the event, a set of outcomes
* `t`: the tree
* `q`: the position of the node in `t`

The result is a proposition. -/
def Marks (P : O → Prop) {t : Responsibility.GTree Sg O K} (q : Responsibility.Path t) : Prop :=
  AllLeaves P q.subtree ∧ OffPath P q

/-- every chance node of the tree has total weight one.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `[Field K]`: the arithmetic of the weights

Applied to a tree (the unnamed argument), the result is a proposition; it is the part of the
library's well-formedness that concerns the total weights. -/
def ChanceOne [Field K] : Responsibility.GTree Sg O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, ChanceOne (child a)
  | .ambiguity _ child => ∀ i, ChanceOne (child i)
  | .chance ι p child => (ι.elems.map p).sum = 1 ∧ ∀ i, ChanceOne (child i)

/-- the enumeration of an index type has no repetitions.

The unnamed argument is the shape `ι` of the index type; the result is `ι.elems.Nodup`.

* `ι`: the finite index type
-/
theorem nodup_elems : (ι : Responsibility.Ix) → ι.elems.Nodup
  | .fin _ => List.nodup_finRange _
  | .sum a b => by
      refine List.Nodup.append ((nodup_elems a).map Sum.inl_injective)
        ((nodup_elems b).map Sum.inr_injective) ?_
      intro x hx hy
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, -, hv⟩ := List.mem_map.1 hy
      cases hv
  | .opt a => by
      refine List.nodup_cons.2 ⟨fun h => ?_, (nodup_elems a).map (Option.some_injective _)⟩
      obtain ⟨u, -, hu⟩ := List.mem_map.1 h
      cases hu

/-- a sum over a list without repetitions with one term that is not zero.

* `K`, `[Field K]`: the scalars and their arithmetic
* `α`: the entries
* `F`: the terms
* `j`: the entry whose term remains
* `l`: the list

For a list without repetitions that contains `j` and whose other entries have the term 0 (the
unnamed arguments), the result is `∑_{i ∈ l} F i = F j`. -/
theorem sum_map_single [Field K] (F : α → K) (j : α) :
    ∀ l : List α, l.Nodup → j ∈ l → (∀ i ∈ l, i ≠ j → F i = 0) → (l.map F).sum = F j
  | [], _, hj, _ => absurd hj List.not_mem_nil
  | a :: l, hnd, hj, h0 => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hnd
      rw [List.map_cons, List.sum_cons]
      by_cases haj : a = j
      · subst haj
        have : (l.map F).sum = 0 := List.sum_eq_zero fun w hw => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
          exact h0 i (List.mem_cons_of_mem _ hi) fun h => ha (h ▸ hi)
        rw [this, add_zero]
      · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left fun h => haj h.symm
        rw [h0 a List.mem_cons_self haj, zero_add]
        exact sum_map_single F j l hl hjl fun i hi => h0 i (List.mem_cons_of_mem _ hi)

section Like

variable [Field K] {I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap Sg I)
  (Gr : Responsibility.Group I) (ε : Responsibility.Event O) [DecidablePred ε]
  (σ τ : Responsibility.Profile Sg)

/-- an event that contains every outcome of a tree with chance nodes of total weight one has the
likelihood 1.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`: the scalars, the signature, the outcomes
  and the agents
* `ag`, `Gr`, `ε`, `[DecidablePred ε]`, `σ`, `τ`: as in the library's `like`
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree

For a tree `t`, a resolution `r`, the hypotheses `ChanceOne t` and `AllLeaves ε t` (the unnamed
arguments), the result is `like ag Gr ε σ τ t r = 1`. -/
theorem like_eq_one : ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t),
    ChanceOne t → AllLeaves ε t → Responsibility.like ag Gr ε σ τ t r = 1
  | .outcome o, _, _, h => ite_eq_left (h .here o rfl)
  | .decision y child, r, h1, h =>
      like_eq_one (child _) (r _) (h1 _) fun q o hq =>
        h (.cons (.dec (if ag y ∈ Gr then σ y else τ y)) q) o hq
  | .ambiguity ι child, (i, r), h1, h =>
      like_eq_one (child i) (r i) (h1 i) fun q o hq => h (.cons (.amb i) q) o hq
  | .chance ι p child, r, h1, h => by
      have hi : ∀ i, Responsibility.like ag Gr ε σ τ (child i) (r i) = 1 := fun i =>
        like_eq_one (child i) (r i) (h1.2 i) fun q o hq => h (.cons (.chn i) q) o hq
      simp only [Responsibility.like, hi, mul_one]
      exact h1.1

/-- an event that contains no outcome of the tree has the likelihood 0.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`, `ag`, `Gr`, `ε`, `[DecidablePred ε]`, `σ`,
  `τ`: as in `like_eq_one`
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree

For a tree `t`, a resolution `r` and the hypothesis that no outcome of `t` lies in `ε` (the
unnamed arguments), the result is `like ag Gr ε σ τ t r = 0`. -/
theorem like_eq_zero : ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t),
    AllLeaves (fun o => ¬ ε o) t → Responsibility.like ag Gr ε σ τ t r = 0
  | .outcome o, _, h => ite_eq_right (h .here o rfl)
  | .decision y child, r, h =>
      like_eq_zero (child _) (r _) fun q o hq =>
        h (.cons (.dec (if ag y ∈ Gr then σ y else τ y)) q) o hq
  | .ambiguity ι child, (i, r), h =>
      like_eq_zero (child i) (r i) fun q o hq => h (.cons (.amb i) q) o hq
  | .chance ι p child, r, h => by
      have hi : ∀ i, Responsibility.like ag Gr ε σ τ (child i) (r i) = 0 := fun i =>
        like_eq_zero (child i) (r i) fun q o hq => h (.cons (.chn i) q) o hq
      simp only [Responsibility.like, hi, mul_zero, List.map_const', List.sum_replicate,
        smul_zero]

/-- **the likelihood of an event that marks a node is the probability of reaching the node**, in
a tree whose chance nodes have total weight one.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`, `ag`, `Gr`, `ε`, `[DecidablePred ε]`, `σ`,
  `τ`: as in `like_eq_one`
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree
* `q`: a position in the tree

For a tree `t`, a resolution `r`, a position `q` of `t`, and the hypotheses `ChanceOne t` and
`Marks ε q` (the unnamed arguments), the result is `like ag Gr ε σ τ t r = nodeProb κ r q` for
the profile `κ` in force: `σ` on the labels owned by the group, `τ` on the others. -/
theorem like_eq_nodeProb : ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t)
    (q : Responsibility.Path t), ChanceOne t → Marks ε q →
      Responsibility.like ag Gr ε σ τ t r =
        nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) r q
  | t, r, .here, h1, h => by
      rw [like_eq_one ag Gr ε σ τ t r h1 h.1]
      cases t <;> rfl
  | .decision y child, r, .cons (.dec a) q, h1, h => by
      show Responsibility.like ag Gr ε σ τ (child (if ag y ∈ Gr then σ y else τ y)) (r _) =
        if (if ag y ∈ Gr then σ y else τ y) = a then
          nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r a) q else 0
      by_cases ha : (if ag y ∈ Gr then σ y else τ y) = a
      · rw [ite_eq_left ha]
        subst ha
        exact like_eq_nodeProb (child _) (r _) q (h1 _) ⟨h.1, h.2.2⟩
      · rw [ite_eq_right ha]
        exact like_eq_zero ag Gr ε σ τ _ _ (h.2.1 _ ha)
  | .ambiguity ι child, (i, r), .cons (.amb j) q, h1, h => by
      show Responsibility.like ag Gr ε σ τ (child i) (r i) = if i = j then
        nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r j) q else 0
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        subst hij
        exact like_eq_nodeProb (child i) (r i) q (h1 i) ⟨h.1, h.2.2⟩
      · rw [ite_eq_right hij]
        exact like_eq_zero ag Gr ε σ τ _ _ (h.2.1 i hij)
  | .chance ι p child, r, .cons (.chn j) q, h1, h => by
      show (ι.elems.map fun i => p i * Responsibility.like ag Gr ε σ τ (child i) (r i)).sum =
        p j * nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r j) q
      rw [sum_map_single _ j ι.elems (nodup_elems ι) (Responsibility.Ix.mem_elems ι j)
        fun i _ hi => by rw [like_eq_zero ag Gr ε σ τ _ _ (h.2.1 i hi), mul_zero]]
      exact congrArg (p j * ·) (like_eq_nodeProb (child j) (r j) q (h1.2 j) ⟨h.1, h.2.2⟩)

end Like

/-! ### Trees made of a root and of disjoint parts -/

/-- **a tree made of its root and of disjoint parts**: every position of `t` is the root, whose
label is `L`, or a position of one of the parts `f a`, `a ∈ xs`, with the same subtree; an event
that marks it in the part and contains no outcome of the other parts marks it in `t`.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `t`: the tree
* `xs`: the entries
* `f`: the part of an entry
* `L`: the label of the root, `none` if it is not a decision node

The result is a proposition. -/
def NodeSplit (t : Responsibility.GTree Sg O K) (xs : List α)
    (f : α → Responsibility.GTree Sg O K) (L : Option Sg.Y) : Prop :=
  ∀ q : Responsibility.Path t,
    (q.subtree.label? = L ∧ ∀ P : O → Prop, AllLeaves P t → Marks P q) ∨
      ∃ a ∈ xs, ∃ q' : Responsibility.Path (f a), q.subtree = q'.subtree ∧ ∀ P : O → Prop,
        (∀ b ∈ xs, b ≠ a → AllLeaves (fun o => ¬ P o) (f b)) → Marks P q' → Marks P q

/-- a position is carried along an equality of trees, with the events that mark it.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `t`, `t'`, `h`: two trees and the proof that they are equal
* `q`: a position of `t`

The result is a position `q'` of `t'` with the same subtree such that every event that marks `q'`
marks `q`. -/
theorem exists_path_of_eq {t t' : Responsibility.GTree Sg O K} (h : t = t')
    (q : Responsibility.Path t) :
    ∃ q' : Responsibility.Path t', q.subtree = q'.subtree ∧
      ∀ P : O → Prop, Marks P q' → Marks P q := by
  subst h
  exact ⟨q, rfl, fun _ h => h⟩

/-- the entry at a position of a mapped list.

* `α`, `β`: the entries and the values
* `f`: the map
* `e`: the default value
* `xs`, `i`, `hi`: the list, a position and the proof that it is one

The result is `(xs.map f).getD i e = f xs[i]`. -/
theorem getD_map_eq {β : Type} (f : α → β) (e : β) (xs : List α) (i : ℕ) (hi : i < xs.length) :
    (xs.map f).getD i e = f xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- a contracted chance node is made of its root and of its subtrees.

* `K`, `[Zero K]`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`: the default tree
* `f`: the pair (weight, subtree) of an entry
* `xs`: the list

For a list `xs` that is not empty and has no repetitions (the unnamed arguments), the result is
`NodeSplit (mkChance d (xs.map f)) xs (fun a => (f a).2) none`. -/
theorem mkChance_split [Zero K] {d : Responsibility.GTree Sg O K}
    {f : α → K × Responsibility.GTree Sg O K} :
    ∀ xs : List α, xs ≠ [] → xs.Nodup →
      NodeSplit (mkChance d (xs.map f)) xs (fun a => (f a).2) none
  | [], h, _ => absurd rfl h
  | [a], _, _ => fun q => Or.inr ⟨a, List.mem_cons_self, q, rfl, fun _ _ h => h⟩
  | a :: b :: l, _, hnd => by
      intro q
      cases q with
      | here => exact Or.inl ⟨rfl, fun P h => ⟨h, trivial⟩⟩
      | cons s q =>
          cases s with
          | chn i =>
              have hlt : ∀ j : Fin ((l.map f).length + 1 + 1), j.val < (a :: b :: l).length :=
                fun j => by simpa using j.isLt
              have heq : ∀ j : Fin ((l.map f).length + 1 + 1),
                  (((a :: b :: l).map f).getD j.val (0, d)).2 =
                    (f ((a :: b :: l)[j.val]'(hlt j))).2 := fun j => by
                rw [getD_map_eq f (0, d) _ _ (hlt j)]
              obtain ⟨q', hsub, hq'⟩ := exists_path_of_eq (heq i) q
              refine Or.inr ⟨_, List.getElem_mem (hlt i), q', hsub, fun P hoff hm => ?_⟩
              refine ⟨(hq' P hm).1, fun j hj => ?_, (hq' P hm).2⟩
              show AllLeaves (fun o => ¬ P o) (((a :: b :: l).map f).getD j.val (0, d)).2
              rw [heq j]
              exact hoff _ (List.getElem_mem (hlt j)) fun h =>
                hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))

/-- a contracted ambiguity node is made of its root and of its subtrees.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`: the default tree
* `f`: the subtree of an entry
* `xs`: the list

For a list `xs` that is not empty and has no repetitions (the unnamed arguments), the result is
`NodeSplit (mkAmbiguity d (xs.map f)) xs f none`. -/
theorem mkAmbiguity_split {d : Responsibility.GTree Sg O K}
    {f : α → Responsibility.GTree Sg O K} :
    ∀ xs : List α, xs ≠ [] → xs.Nodup → NodeSplit (mkAmbiguity d (xs.map f)) xs f none
  | [], h, _ => absurd rfl h
  | [a], _, _ => fun q => Or.inr ⟨a, List.mem_cons_self, q, rfl, fun _ _ h => h⟩
  | a :: b :: l, _, hnd => by
      intro q
      cases q with
      | here => exact Or.inl ⟨rfl, fun P h => ⟨h, trivial⟩⟩
      | cons s q =>
          cases s with
          | amb i =>
              have hlt : ∀ j : Fin ((l.map f).length + 1 + 1), j.val < (a :: b :: l).length :=
                fun j => by simpa using j.isLt
              have heq : ∀ j : Fin ((l.map f).length + 1 + 1),
                  ((a :: b :: l).map f).getD j.val d =
                    f ((a :: b :: l)[j.val]'(hlt j)) := fun j => getD_map_eq f d _ _ (hlt j)
              obtain ⟨q', hsub, hq'⟩ := exists_path_of_eq (heq i) q
              refine Or.inr ⟨_, List.getElem_mem (hlt i), q', hsub, fun P hoff hm => ?_⟩
              refine ⟨(hq' P hm).1, fun j hj => ?_, (hq' P hm).2⟩
              show AllLeaves (fun o => ¬ P o) (((a :: b :: l).map f).getD j.val d)
              rw [heq j]
              exact hoff _ (List.getElem_mem (hlt j)) fun h =>
                hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))

/-- a decision node whose actions have distinct entries is made of its root and of its subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `S`: the signature of the model, whose actions are the entries
* `d`: the default tree
* `f`: the tree of an action of the model
* `y`: the label of the node
* `o`: the action of the model for every action of the node
* `xs`: a list that contains these actions
* `ho`: the hypothesis that `o` gives an action in `xs` at every position
* `hinj`: the hypothesis that `o` gives distinct actions to distinct positions

The result is `NodeSplit` of the decision node for `xs`, `f` and the label `y`. -/
theorem decision_split {S : GameSig} {d : Responsibility.GTree Sg O K}
    {f : S.A → Responsibility.GTree Sg O K} (y : Sg.Y) (o : Sg.Act y → Option S.A)
    (xs : List S.A) (ho : ∀ i, ∃ a ∈ xs, o i = some a)
    (hinj : ∀ i j a, o i = some a → o j = some a → i = j) :
    NodeSplit (.decision y fun i => match o i with
      | some a => f a
      | none => d) xs f (some y) := by
  intro q
  cases q with
  | here => exact Or.inl ⟨rfl, fun P h => ⟨h, trivial⟩⟩
  | cons s q =>
      cases s with
      | dec i =>
          have heq : ∀ (j : Sg.Act y) (a : S.A), o j = some a →
              (match o j with
                | some a => f a
                | none => d) = f a := fun j a h => by rw [h]
          obtain ⟨a, ha, hia⟩ := ho i
          obtain ⟨q', hsub, hq'⟩ := exists_path_of_eq (heq i a hia) q
          refine Or.inr ⟨a, ha, q', hsub, fun P hoff hm => ?_⟩
          refine ⟨(hq' P hm).1, fun j hj => ?_, (hq' P hm).2⟩
          obtain ⟨b, hb, hjb⟩ := ho j
          show AllLeaves (fun o => ¬ P o) (match o j with
            | some a => f a
            | none => d)
          rw [heq j b hjb]
          exact hoff b hb fun h => hj (hinj j i a (h ▸ hjb) hia)

end SafeAgents.Resp
