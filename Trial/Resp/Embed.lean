import Trial.Resp.Unfold

/-!
# Trial: the embedding of a tree of the responsibility library into an event game form (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.2 and 3.  A tree
`T : Responsibility.GTree S O K` with an owner map `ag` becomes an event game form whose states
are the positions `Responsibility.Path T` (a node is named by its path from the root).

* `EMover`, `EEv`, `EInfo`, `embSig`, `embed`: the signature and the game form; `wpOutcomeChild`:
  the waypoint flag of reading (a) of question C33, used by the examples only.
* statements on the image, all proved: `embed_wf`, `embed_noAbsentMindedness`, `embed_treeShaped`,
  `embed_ambiguityObservesState`, `embed_instantSubmoves`, `embed_waypointBeforeEnd_iff`,
  `embed_isDecision_iff`, `unfold_embed_wp`.
* the round trip: `roundTrip`, `rtSigHom`, `rtOwner`, `histOutcome`, `liftEv`, the relation
  `Renaming` with `Renaming.toChain`, `Renaming.noUnary_iff`, `Renaming.posProb_iff`;
  `roundTrip_wf` and `roundTrip_needs` (proved); `roundTrip_renaming` (stated here with the one
  `sorry` of the file; proved, statement verbatim, as `RoundTripProof.roundTrip_renaming` in
  `Trial/Resp/EmbedRoundTrip.lean`).

The library's namespace is not opened at file level (plan Section 8.6, rule 25).
-/

namespace SafeAgents.Resp

open Responsibility (GTree Path Step OwnerMap SigHom)

/-! ### The signature of the image -/

/-- the movers of an embedded tree: its agents, chance, and the ambiguity agent.
Mathematically the set `I ⊔ {chance, amb}`.

* `I`: the agents of the tree

The result is the type of the movers of the image. -/
inductive EMover (I : Type)
  /-- the agent `i` of the tree, a player of the image

  * `i`: the agent -/
  | player (i : I)
  /-- chance, the mover of the chance nodes -/
  | chance
  /-- the ambiguity agent, the mover of the ambiguity nodes -/
  | amb
  deriving DecidableEq

/-- the event types of an embedded tree: a decision with label `y`, an ambiguity move, a chance
move.

* `Y`: the labels of the tree (its information sets)

The result is the type of the event types of the image. -/
inductive EEv (Y : Type)
  /-- the decision with label `y`

  * `y`: the label of the information set of the decision -/
  | dec (y : Y)
  /-- the move of the ambiguity agent -/
  | amb
  /-- the move of chance -/
  | chn
  deriving DecidableEq

/-- the information states of an embedded tree: the dummy value, the label of an information
set, a node (the ambiguity agent observes the node).

* `Y`: the labels of the tree
* `P`: the nodes (in the image, the positions `Path T`)

The result is the type of the information states of the image. -/
inductive EInfo (Y P : Type)
  /-- the dummy value, observed where nothing is to be told apart -/
  | none
  /-- the label `y` of an information set: what the owner observes at a decision node

  * `y`: the label -/
  | label (y : Y)
  /-- the node itself: what the ambiguity agent observes

  * `p`: the node -/
  | node (p : P)
  deriving DecidableEq

/-- `true` at the event types of decisions.

* `Y`: the labels of the tree

The event type (the unnamed argument) is read by cases; the result is `true` iff it is `dec y`
for some `y`. -/
def EEv.isDec {Y : Type} : EEv Y → Bool
  | .dec _ => true
  | _ => false

/-- the label of a decision event type.

* `Y`: the labels of the tree
* `e`: the event type

With the unnamed proof that `e.isDec = true`, the result is the label `y` with `e = dec y`. -/
def EEv.getY {Y : Type} : (e : EEv Y) → e.isDec = true → Y
  | .dec y, _ => y

variable {S : Responsibility.Sig} {O K I : Type}

/-- the weight of a step: 1 for decision and ambiguity steps, the probability for a chance
step.

* `S`: the tree signature of the library (labels and their actions)
* `O`: the outcomes of the tree
* `K`: the scalars, the type of the chance probabilities
* `[One K]`: the weight 1 of decision and ambiguity steps
* `t`: the node whose step is weighed

The step (the unnamed argument, a `Step t`) is read by cases; the result is an element of `K`. -/
def stepWeight [One K] : {t : GTree S O K} → Step t → K
  | _, .dec _ => 1
  | _, .amb _ => 1
  | _, .chn (p := p) i => p i

/-- the event type of the one move at a node; `none` at an outcome node.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of the tree

The tree (the unnamed argument) is read at its root; the result is `some e` for the event type
`e` of its move, or `none`. -/
def nodeEv : GTree S O K → Option (EEv S.Y)
  | .outcome _ => none
  | .decision y _ => some (.dec y)
  | .ambiguity _ _ => some .amb
  | .chance _ _ _ => some .chn

/-- the landing law at a node, over its steps: the point mass at step `k` of `Step.all` for a
decision or an ambiguity move, all steps with their probabilities for a chance move.
Mathematically, for a decision or ambiguity move `δ_{s_k}` (the step at position `k` of
`Step.all t`), and for chance `∑_s p(s) δ_s`.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `t`
* `[One K]`: the weight 1 of the point mass
* `t`: the node
* `e`: the event type of the move
* `k`: the action, the position of the chosen step (not read for chance)

The result is a weighted list of the steps of `t` (empty if `k` is out of range). -/
def landAt [One K] (t : GTree S O K) (e : EEv S.Y) (k : ℕ) : FinDist K (Step t) :=
  match e with
  | .chn => ⟨(Step.all t).map fun s => (s, stepWeight s)⟩
  | _ =>
    match (Step.all t)[k]? with
    | some s => FinDist.pure s
    | none => ⟨[]⟩

section Embed

variable [DecidableEq I] [DecidableEq O] [DecidableEq K]

/-- the signature of the image (specification, Section 3.2).  Actions are numbers; the menu of a
decision label lists the positions of its actions in `Ix.elems`, that of the ambiguity agent at a
node the positions of the node's successors, and chance has the single action 0.

* `S`: the tree signature of the library (labels and their actions)
* `O`: the outcomes of the tree
* `K`: the scalars, the type of the chance probabilities
* `I`: the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests on the agents, the
  outcomes and the scalars, which the image needs (the same instances throughout the section)
* `T`: the tree whose positions are the information states of the ambiguity agent
* `ag`: the owner map, from the labels of `T` to the agents `I`

The result is a signature (`GameSig`) of the core: movers `EMover I`, event types `EEv S.Y`,
information states `EInfo S.Y (Path T)`, actions `ℕ`. -/
@[reducible] def embSig (T : GTree S O K) (ag : OwnerMap S I) : GameSig where
  M := EMover I
  E := EEv S.Y
  B := EInfo S.Y (Path T)
  A := ℕ
  kind := fun
    | .player _ => .player
    | .chance => .chance
    | .amb => .ambiguity
  owner := fun
    | .dec y => .player (ag y)
    | .amb => .amb
    | .chn => .chance
  menu := fun
    | .dec y, _ => List.range (S.act y).elems.length
    | .amb, .node p => List.range (Step.all p.subtree).length
    | .amb, _ => []
    | .chn, _ => [0]

/-- **The embedding** of a tree into an event game form, for a waypoint flag per node (question
C33: the flag is an argument).  One move per node, with the node as its own pre-event state; no
wait; the rank is the height of the subtree.
Mathematically: states the positions `x` of `T`; at `x` the draw `δ_{(e, x)}` for the event type `e`
of the node's move; landing at `x.snoc s` with the law `landAt`; information: the owner sees the
label, the ambiguity agent the node.

* `S`: the tree signature of the library (labels and their actions)
* `O`: the outcomes of the tree
* `K`: the scalars, the type of the chance probabilities
* `I`: the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is an event game form over `embSig T ag` with states `Path T` and scalars `K`. -/
def embed [Field K] (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    EventGameForm (embSig T ag) (Path T) K where
  info := fun i p =>
    match i with
    | .player j =>
      match p.subtree with
      | .decision y _ => if ag y = j then EInfo.label y else EInfo.none
      | _ => EInfo.none
    | .amb => EInfo.node p
    | .chance => EInfo.none
  pre := fun p =>
    match nodeEv p.subtree with
    | some e => FinDist.pure (e, p)
    | none => ⟨[]⟩
  land := fun e p k => (landAt p.subtree e k).map p.snoc
  hold := fun _ => WaitLaw.none
  wp := fun _ p => wp p
  rank := fun p => height p.subtree

/-- the waypoint flag of reading (a) of question C33: true at the nodes with an outcome node
among their successors.  Only the examples use it.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `T`
* `T`: the tree

The result is the flag on the positions of `T` (its unnamed argument is the position): true iff
some successor of the node is an outcome node. -/
def wpOutcomeChild (T : GTree S O K) : Path T → Bool := fun p =>
  (Step.all p.subtree).any fun s =>
    match s.target with
    | .outcome _ => true
    | _ => false

end Embed

/-! ### Lemmas on trees -/

section TreeLemmas

/-- the enumeration of an index shape has no repetitions.  Copy of `Ix.elems_nodup` of
`Responsibility/Results/Prop2.lean` (20 modules; plan rule 28).

* `a`: the index shape of the library (`Fin n`, a sum or an option)

The result is `a.elems.Nodup`. -/
theorem ix_elems_nodup : (a : Responsibility.Ix) → a.elems.Nodup
  | .fin n => List.nodup_finRange _
  | .sum a b => by
      simp only [Responsibility.Ix.elems]
      refine List.Nodup.append ((ix_elems_nodup a).map Sum.inl_injective)
        ((ix_elems_nodup b).map Sum.inr_injective) ?_
      intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hy
      cases h
  | .opt a => by
      simp only [Responsibility.Ix.elems]
      refine List.nodup_cons.2 ⟨?_, (ix_elems_nodup a).map (Option.some_injective _)⟩
      simp

/-- two index shapes with a bijection between them have enumerations of the same length.

* `ι`, `ι'`: the two index shapes
* `e`: the bijection from the indices of `ι'` to those of `ι`

The result is `ι'.elems.length = ι.elems.length`. -/
theorem ix_length_eq {ι ι' : Responsibility.Ix} (e : ι'.T ≃ ι.T) :
    ι'.elems.length = ι.elems.length := by
  have h1 : ι'.elems.length ≤ ι.elems.length := by
    have := (List.subperm_of_subset ((ix_elems_nodup ι').map e.injective)
      (fun x _ => ι.mem_elems x)).length_le
    simpa using this
  have h2 : ι.elems.length ≤ ι'.elems.length := by
    have := (List.subperm_of_subset ((ix_elems_nodup ι).map e.symm.injective)
      (fun x _ => ι'.mem_elems x)).length_le
    simpa using this
  omega

/-- the positions of an index shape: a bijection between `Fin n` and the index type, by position
in `Ix.elems`.

* `ι`: the index shape
* `n`: the number of its indices
* `h`: the proof that `n` is the length of `ι.elems`

The result is the bijection `Fin n ≃ ι.T` that sends `i` to entry `i` of `ι.elems`. -/
def ixEquiv (ι : Responsibility.Ix) (n : ℕ) (h : n = ι.elems.length) : Fin n ≃ ι.T where
  toFun i := ι.elems[i.val]'(h ▸ i.isLt)
  invFun x := ⟨ι.elems.idxOf x, h ▸ List.idxOf_lt_length_of_mem (ι.mem_elems x)⟩
  left_inv i := Fin.ext (by simpa using (ix_elems_nodup ι).idxOf_getElem _ _)
  right_inv x := by simp

/-- every member of a list of natural numbers is at most the fold of `max` over it from 0.

* `l`: the list
* `x`: the member
* `h`: the hypothesis `x ∈ l`

The result is `x ≤ l.foldr max 0`. -/
theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

/-- a successor is lower than its parent.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node
* `s`: the step from `t` to a successor

The result is `height s.target < height t`. -/
theorem height_target_lt {t : GTree S O K} (s : Step t) : height s.target < height t := by
  cases s with
  | @dec y child a =>
      simp only [Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ a))
      omega
  | @amb ι child i =>
      simp only [Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ i))
      omega
  | @chn ι p child i =>
      simp only [Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ i))
      omega

/-- the steps of a position, as a list in a type that does not depend on the position.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree

The position (the unnamed argument) is read step by step; the result is the list of its steps,
each with the node it leaves, as dependent pairs `⟨t', s⟩`. -/
def pathCode : {t : GTree S O K} → Path t → List (Σ t' : GTree S O K, Step t')
  | _, .here => []
  | t, .cons s p => ⟨t, s⟩ :: pathCode p

/-- * `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `p`: the position
* `s`: the step appended at the end of `p`

The result is `pathCode (p.snoc s) = pathCode p ++ [⟨p.subtree, s⟩]`. -/
theorem pathCode_snoc : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree),
    pathCode (p.snoc s) = pathCode p ++ [⟨p.subtree, s⟩]
  | _, .here, _ => rfl
  | _, .cons s' p, s => by
      show _ :: pathCode (p.snoc s) = _ :: (pathCode p ++ _)
      rw [pathCode_snoc p s]
      rfl

/-- `pathCode` is injective.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `p`, `q`: the two positions

With the unnamed hypothesis `pathCode p = pathCode q`, the result is `p = q`. -/
theorem pathCode_inj : ∀ {t : GTree S O K} (p q : Path t), pathCode p = pathCode q → p = q
  | _, .here, .here, _ => rfl
  | _, .here, .cons _ _, h => by simp [pathCode] at h
  | _, .cons _ _, .here, h => by simp [pathCode] at h
  | _, .cons s p, .cons s' p', h => by
      simp only [pathCode, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      rw [pathCode_inj p p' h]

/-- the successors of a node are listed without repetitions.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node

The result is `(Step.all t).Nodup`. -/
theorem stepAll_nodup (t : GTree S O K) : (Step.all t).Nodup := by
  cases t with
  | outcome o => exact List.nodup_nil
  | decision y child => exact (ix_elems_nodup _).map fun a b h => Step.dec.inj h
  | ambiguity ι child => exact (ix_elems_nodup _).map fun a b h => Step.amb.inj h
  | chance ι p child => exact (ix_elems_nodup _).map fun a b h => Step.chn.inj h

/-- a node with a move has a successor.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node
* `e`: the event type of its move
* `h`: the hypothesis `nodeEv t = some e`

The result is `Step.all t ≠ []`. -/
theorem stepAll_ne_nil {t : GTree S O K} {e : EEv S.Y} (h : nodeEv t = some e) :
    Step.all t ≠ [] := by
  cases t <;> simp_all [nodeEv, Step.all, Responsibility.Ix.elems_ne_nil]

/-- a decision node with label `y` has as many successors as `y` has actions.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node
* `y`: its label
* `h`: the hypothesis `nodeEv t = some (.dec y)`

The result is `(Step.all t).length = (S.act y).elems.length`. -/
theorem stepAll_length_dec {t : GTree S O K} {y : S.Y} (h : nodeEv t = some (.dec y)) :
    (Step.all t).length = (S.act y).elems.length := by
  cases t <;> simp_all [nodeEv, Step.all]
  obtain rfl := h
  rfl

variable [Field K] [LinearOrder K]

/-- well-formedness passes to the successors.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order that `WF` reads
* `t`: the node
* `h`: the hypothesis that `t` is well formed
* `s`: the step to a successor

The result is `s.target.WF`. -/
theorem wf_target {t : GTree S O K} (h : t.WF) (s : Step t) : s.target.WF := by
  cases s with
  | dec a =>
      simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 a (Responsibility.Ix.mem_elems _ a)
  | amb i =>
      simp only [GTree.WF, GTree.wfB, List.all_eq_true] at h
      exact h i (Responsibility.Ix.mem_elems _ i)
  | chn i =>
      simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 i (Responsibility.Ix.mem_elems _ i)

/-- well-formedness passes to the subtree at every position.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order that `WF` reads
* `t`: the tree
* `h`: the hypothesis that `t` is well formed
* `p`: the position

The result is `p.subtree.WF`. -/
theorem wf_subtree {t : GTree S O K} (h : t.WF) (p : Path t) : p.subtree.WF := by
  induction p with
  | here => exact h
  | cons s p ih => exact ih (wf_target h s)

/-- at a well-formed decision node the node's label does not occur below a successor.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order that `WF` reads
* `t`: the node
* `ht`: the hypothesis that `t` is well formed
* `y`: the label
* `hn`: the hypothesis that `t` is a decision node with label `y`
* `s`: the step to a successor

The result is `s.target.countLabel y = 0`. -/
theorem countLabel_target_eq_zero {t : GTree S O K} (ht : t.WF) {y : S.Y}
    (hn : nodeEv t = some (.dec y)) (s : Step t) : s.target.countLabel y = 0 := by
  cases s with
  | @dec y' child a =>
      simp only [nodeEv, Option.some.injEq, EEv.dec.injEq] at hn
      subst hn
      simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at ht
      exact ht.1 a (Responsibility.Ix.mem_elems _ a)
  | amb i => simp [nodeEv] at hn
  | chn i => simp [nodeEv] at hn

omit [Field K] [LinearOrder K] in
/-- the label of a decision node occurs in its tree.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node
* `y`: the label
* `hn`: the hypothesis that `t` is a decision node with label `y`

The result is `t.countLabel y ≠ 0`. -/
theorem countLabel_ne_zero_of_nodeEv {t : GTree S O K} {y : S.Y}
    (hn : nodeEv t = some (.dec y)) : t.countLabel y ≠ 0 := by
  cases t <;> simp_all [nodeEv, GTree.countLabel, Responsibility.positionsWithLabel]

omit [Field K] [LinearOrder K] in
/-- a label that occurs below a successor occurs in the tree.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the node
* `s`: the step to a successor
* `y`: the label
* `h`: the hypothesis that `y` occurs below the successor, `s.target.countLabel y ≠ 0`

The result is `t.countLabel y ≠ 0`. -/
theorem countLabel_ne_zero_of_target {t : GTree S O K} (s : Step t) {y : S.Y}
    (h : s.target.countLabel y ≠ 0) : t.countLabel y ≠ 0 := by
  have hne : Responsibility.positionsWithLabel y s.target ≠ [] := by
    simpa [GTree.countLabel] using h
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
  simp only [GTree.countLabel, ne_eq, List.length_eq_zero_iff]
  apply List.ne_nil_of_mem (a := Path.cons s q)
  cases s with
  | dec a =>
      simp only [Responsibility.positionsWithLabel, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨a, Responsibility.Ix.mem_elems _ a, List.mem_map.2 ⟨q, hq, rfl⟩⟩
  | amb i =>
      simp only [Responsibility.positionsWithLabel, List.mem_flatMap]
      exact ⟨i, Responsibility.Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩
  | chn i =>
      simp only [Responsibility.positionsWithLabel, List.mem_flatMap]
      exact ⟨i, Responsibility.Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩

end TreeLemmas

/-! ### The landing law at a node -/

section LandAt

variable [Field K]

/-- every step of a node whose move is not chance has weight 1, so not zero.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`: the arithmetic (`1 ≠ 0`)
* `t`: the node
* `e`: the event type of its move
* `h`: the hypothesis `nodeEv t = some e`
* `he`: the hypothesis `e ≠ .chn`
* `s`: the step

The result is `stepWeight s ≠ 0`. -/
theorem stepWeight_ne_zero_of_nodeEv {t : GTree S O K} {e : EEv S.Y} (h : nodeEv t = some e)
    (he : e ≠ .chn) (s : Step t) : stepWeight s ≠ (0 : K) := by
  cases s <;> simp_all [nodeEv, stepWeight]

/-- a charged step of the landing law has a weight that is not zero.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`: the arithmetic of the weights
* `t`: the node
* `e`: the event type of its move
* `k`: the action
* `s`: the step
* `h`: the hypothesis that `landAt t e k` charges `s`
* `hn`: the hypothesis `nodeEv t = some e`

The result is `stepWeight s ≠ 0`. -/
theorem landAt_charges {t : GTree S O K} {e : EEv S.Y} {k : ℕ} {s : Step t}
    (h : (landAt t e k).Charges s) (hn : nodeEv t = some e) : stepWeight s ≠ (0 : K) := by
  by_cases he : e = .chn
  · subst he
    obtain ⟨w, hw, hne⟩ := h
    simp only [landAt, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨s', -, rfl, rfl⟩ := hw
    exact hne
  · exact stepWeight_ne_zero_of_nodeEv hn he s

/-- every step with a weight that is not zero is charged by the landing law of the node's move,
at an action of the menu.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[DecidableEq O]`, `[DecidableEq K]`: the arithmetic and the equality tests of the
  section
* `t`: the node
* `s`: the step
* `hs`: the hypothesis `stepWeight s ≠ 0`

The result is an event type `e` and an action `k` with `nodeEv t = some e`, `k = 0` for chance
and `k < |Step.all t|` otherwise, such that `landAt t e k` charges `s`. -/
theorem landAt_exists [DecidableEq O] [DecidableEq K] {t : GTree S O K} (s : Step t)
    (hs : stepWeight s ≠ (0 : K)) :
    ∃ e k, nodeEv t = some e ∧ (e = .chn ∧ k = 0 ∨ e ≠ .chn ∧ k < (Step.all t).length) ∧
      (landAt t e k).Charges s := by
  have hidx : (Step.all t).idxOf s < (Step.all t).length :=
    List.idxOf_lt_length_of_mem (Step.mem_all s)
  have hget : (Step.all t)[(Step.all t).idxOf s]? = some s := by
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf]
  cases s with
  | dec a =>
      refine ⟨_, _, rfl, Or.inr ⟨by simp, hidx⟩, ?_⟩
      simp only [landAt, hget]
      exact FinDist.charges_pure _
  | amb i =>
      refine ⟨_, _, rfl, Or.inr ⟨by simp, hidx⟩, ?_⟩
      simp only [landAt, hget]
      exact FinDist.charges_pure _
  | chn i =>
      refine ⟨_, 0, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      exact ⟨_, List.mem_map.2 ⟨_, Step.mem_all _, rfl⟩, hs⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- the landing law at a node of a well-formed tree is a probability, for the action 0 of a
chance move and for an action below the number of successors otherwise.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `t`: the node
* `ht`: the hypothesis that `t` is well formed
* `e`: the event type of its move
* `hn`: the hypothesis `nodeEv t = some e`
* `k`: the action
* `hk`: the hypothesis that `e` is chance or `k < |Step.all t|`

The result is `(landAt t e k).IsProb`. -/
theorem landAt_isProb {t : GTree S O K} (ht : t.WF) {e : EEv S.Y} (hn : nodeEv t = some e)
    {k : ℕ} (hk : e = .chn ∨ k < (Step.all t).length) : (landAt t e k).IsProb := by
  by_cases he : e = .chn
  · subst he
    cases t with
    | outcome o => simp [nodeEv] at hn
    | decision y child => simp [nodeEv] at hn
    | ambiguity ι child => simp [nodeEv] at hn
    | chance ι p child =>
        simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at ht
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [landAt, Step.all, List.map_map, List.mem_map, Function.comp_apply] at hq
          obtain ⟨i, hi, rfl⟩ := hq
          exact ht.1.1 i hi
        · simpa [landAt, FinDist.mass, Step.all, List.map_map, Function.comp_def, stepWeight]
            using ht.1.2
  · have hk' : k < (Step.all t).length := hk.resolve_left he
    have : landAt t e k = FinDist.pure ((Step.all t)[k]) := by
      cases e <;> simp_all [landAt]
    rw [this]
    exact FinDist.isProb_pure _

end LandAt

/-! ### Statements on the image -/

section Image

variable [DecidableEq I] [DecidableEq O] [DecidableEq K] [Field K]
variable (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)

/-- a charged draw at a node is the node's own move, with the node as its pre-event state.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position, the state of the image
* `p`: the draw, a pair of an event type and a pre-event state
* `h`: the hypothesis that the draw law `(embed T ag wp).pre x` charges `p`

The result is `nodeEv x.subtree = some p.1 ∧ p.2 = x`. -/
theorem embed_pre_charges {x : Path T} {p : EEv S.Y × Path T}
    (h : ((embed T ag wp).pre x).Charges p) : nodeEv x.subtree = some p.1 ∧ p.2 = x := by
  simp only [embed] at h
  cases hn : nodeEv x.subtree with
  | none =>
      rw [hn] at h
      obtain ⟨w, hw, -⟩ := h
      cases hw
  | some e =>
      rw [hn] at h
      have := h.of_pure
      subst this
      exact ⟨rfl, rfl⟩

/-- the menu at a node's own move: the single action 0 for chance, otherwise the positions of
the successors.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `e`: the event type of its move
* `h`: the hypothesis `nodeEv x.subtree = some e`

The result is `menuAt e x = [0]` for chance and `List.range |Step.all x.subtree|` otherwise. -/
theorem embed_menuAt {x : Path T} {e : EEv S.Y} (h : nodeEv x.subtree = some e) :
    (embed T ag wp).menuAt e x =
      if e = .chn then [0] else List.range (Step.all x.subtree).length := by
  cases e with
  | dec y =>
      simp only [EventGameForm.menuAt, reduceCtorEq, ite_false]
      rw [stepAll_length_dec h]
  | amb => rfl
  | chn => rfl

/-- the shape of a move of the image: the pre-event state is the source, the event type is the
node's, and the landing state is a successor with a weight that is not zero.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `m`: the move of the image
* `h`: the hypothesis that `m` is a move of `embed T ag wp`

The result is `m.y = m.src`, `nodeEv m.src.subtree = some m.e`, and a step `s` with
`m.dst = m.src.snoc s` and `stepWeight s ≠ 0`. -/
theorem embed_isMove {m : Move (embSig T ag) (Path T)} (h : (embed T ag wp).IsMove m) :
    m.y = m.src ∧ nodeEv m.src.subtree = some m.e ∧
      ∃ s : Step m.src.subtree, m.dst = m.src.snoc s ∧ stepWeight s ≠ (0 : K) := by
  obtain ⟨hp, -, hl⟩ := h
  obtain ⟨hn, hy⟩ := embed_pre_charges T ag wp hp
  simp only at hn hy
  refine ⟨hy, hn, ?_⟩
  simp only [embed] at hl
  rw [hy] at hl
  obtain ⟨s, hs, hd⟩ := FinDist.charges_map_iff.1 hl
  exact ⟨s, hd.symm, landAt_charges hs hn⟩

/-- every successor with a weight that is not zero is the landing state of a move.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `s`: the step from `x` to a successor
* `hs`: the hypothesis `stepWeight s ≠ 0`

The result is a move `m` of the image with `m.src = x`, `m.y = x` and `m.dst = x.snoc s`. -/
theorem embed_exists_move (x : Path T) (s : Step x.subtree) (hs : stepWeight s ≠ (0 : K)) :
    ∃ m, (embed T ag wp).IsMove m ∧ m.src = x ∧ m.y = x ∧ m.dst = x.snoc s := by
  obtain ⟨e, k, hn, hk, hc⟩ := landAt_exists s hs
  refine ⟨⟨x, e, x, k, x.snoc s⟩, ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · simp only [embed, hn]
    exact FinDist.charges_pure _
  · show k ∈ (embed T ag wp).menuAt e x
    rw [embed_menuAt T ag wp hn]
    rcases hk with ⟨rfl, rfl⟩ | ⟨he, hk⟩
    · simp
    · simpa [he] using hk
  · exact FinDist.charges_map_iff.2 ⟨s, hc, rfl⟩

/-- a node is terminal in the image iff it has no move.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position

The result is `isTerminal x = true ↔ nodeEv x.subtree = none`. -/
theorem embed_isTerminal (x : Path T) :
    (embed T ag wp).isTerminal x = true ↔ nodeEv x.subtree = none := by
  simp only [EventGameForm.isTerminal, embed]
  cases nodeEv x.subtree <;> simp [FinDist.pure]

/-- **The image is well formed**: statement.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`: the order of the probabilities, which `WF` reads

The result is the proposition `T.WF → (embed T ag wp).WF`. -/
def EmbedWF [LinearOrder K] : Prop := T.WF → (embed T ag wp).WF

/-- **the image of a well-formed tree is a well-formed event game form**.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the order of the probabilities, an ordered field

The result is `EmbedWF T ag wp`. -/
theorem embed_wf [LinearOrder K] [IsStrictOrderedRing K] : EmbedWF T ag wp := by
  intro hT
  have hmenu : ∀ x (p : EEv S.Y × Path T), ((embed T ag wp).pre x).Charges p →
      nodeEv x.subtree = some p.1 ∧ p.2 = x ∧ (embed T ag wp).menuAt p.1 p.2 =
        if p.1 = .chn then [0] else List.range (Step.all x.subtree).length := by
    intro x p hp
    obtain ⟨hn, hy⟩ := embed_pre_charges T ag wp hp
    refine ⟨hn, hy, ?_⟩
    rw [hy]
    exact embed_menuAt T ag wp hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [embed]
    cases nodeEv x.subtree with
    | none => intro q hq; cases hq
    | some e => exact (FinDist.isProb_pure _).1
  · intro x
    cases hn : nodeEv x.subtree with
    | none => exact Or.inl ((embed_isTerminal T ag wp x).2 hn)
    | some e =>
        right
        simp only [embed, hn]
        exact FinDist.mass_pure _
  · intro x p hp
    obtain ⟨hn, -, hm⟩ := hmenu x p hp
    rw [hm]
    split
    · simp
    · refine ⟨?_, List.nodup_range⟩
      have := List.length_pos_iff.2 (stepAll_ne_nil hn)
      simp only [ne_eq, List.range_eq_nil]
      omega
  · intro x p hp hk
    obtain ⟨-, -, hm⟩ := hmenu x p hp
    rw [hm]
    have : p.1 = .chn := by
      rcases p with ⟨e, y⟩
      cases e <;> simp_all
    simp [this]
  · intro x p hp a ha
    obtain ⟨hn, hy, hm⟩ := hmenu x p hp
    rw [hm] at ha
    simp only [embed]
    rw [hy]
    refine FinDist.IsProb.map (landAt_isProb (wf_subtree hT x) hn ?_) _
    by_cases he : p.1 = .chn
    · exact Or.inl he
    · right
      simpa [he] using ha
  · intro m hm
    obtain ⟨-, -, s, hd, -⟩ := embed_isMove T ag wp hm
    simp only [embed]
    rw [hd, Path.subtree_snoc]
    exact height_target_lt s
  · intro m _
    refine ⟨FinDist.isProb_pure _, ?_⟩
    intro ps hps p hp
    have := FinDist.Charges.of_pure hps
    subst this
    cases hp

/-- along a history of the image from a node, the decision labels are distinct, and each is the
label `dec y` of a label `y` that occurs in the node's subtree.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`: the order that `WF` reads
* `hT`: the hypothesis that `T` is well formed
* `h`: the history of the image
* `x`: its start node

With the unnamed hypothesis that `h` is a history from `x`, the result is that the decision
labels of `h` (all agents opened) have no repetition and each is `dec y` with `y` occurring in
`x.subtree`. -/
theorem embed_decisionLabels [LinearOrder K] (hT : T.WF) :
    ∀ (h : List (Move (embSig T ag) (Path T))) (x : Path T), (embed T ag wp).IsHistory x h →
      ((embed T ag wp).decisionLabels (fun _ => true) h).Nodup ∧
        ∀ l ∈ (embed T ag wp).decisionLabels (fun _ => true) h,
          ∃ y, l.1 = .dec y ∧ x.subtree.countLabel y ≠ 0
  | [], _, _ => ⟨List.nodup_nil, by simp [EventGameForm.decisionLabels]⟩
  | m :: h, x, hh => by
      obtain ⟨hs, hm, hh'⟩ := hh
      obtain ⟨-, hn, s, hd, -⟩ := embed_isMove T ag wp hm
      have ih := embed_decisionLabels hT h m.dst hh'
      have hsub : m.dst.subtree = s.target := by rw [hd, Path.subtree_snoc]
      simp only [hsub] at ih
      subst hs
      have hup : ∀ l ∈ (embed T ag wp).decisionLabels (fun _ => true) h,
          ∃ y, l.1 = .dec y ∧ m.src.subtree.countLabel y ≠ 0 := by
        intro l hl
        obtain ⟨y', hy', hc⟩ := ih.2 l hl
        exact ⟨y', hy', countLabel_ne_zero_of_target s hc⟩
      by_cases hdec : (embed T ag wp).isDecision (fun _ => true) m.e m.y = true
      · rw [decisionLabels_cons_of _ _ _ _ hdec]
        obtain ⟨y, he⟩ : ∃ y, m.e = .dec y := by
          cases he : m.e <;> simp_all [EventGameForm.isDecision]
        rw [he] at hn
        refine ⟨List.nodup_cons.2 ⟨?_, ih.1⟩, ?_⟩
        · intro hmem
          obtain ⟨y', hy', hc⟩ := ih.2 _ hmem
          have hyy : y' = y := by
            have : (EEv.dec y : EEv S.Y) = .dec y' := he.symm.trans hy'
            exact (EEv.dec.inj this).symm
          subst hyy
          exact hc (countLabel_target_eq_zero (wf_subtree hT m.src) hn s)
        · intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨y, he, countLabel_ne_zero_of_nodeEv hn⟩
          · exact hup l hl
      · have : (embed T ag wp).decisionLabels (fun _ => true) (m :: h) =
            (embed T ag wp).decisionLabels (fun _ => true) h := by
          simp [EventGameForm.decisionLabels, hdec]
        rw [this]
        exact ⟨ih.1, hup⟩

/-- **the label condition holds on the image** of a well-formed tree, for all agents opened
(question D8).

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`: the order that `WF` reads
* `hT`: the hypothesis that `T` is well formed

The result is `(embed T ag wp).NoAbsentMindedness (fun _ => true) .here`. -/
theorem embed_noAbsentMindedness [LinearOrder K] (hT : T.WF) :
    (embed T ag wp).NoAbsentMindedness (fun _ => true) .here :=
  fun h hh => (embed_decisionLabels T ag wp hT h .here hh).1

/-- the action of a move of the image: 0 for a chance move, otherwise the position of the
landing step among the successors.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `m`: the move of the image
* `h`: the hypothesis that `m` is a move of `embed T ag wp`

The result is the disjunction: `m.e = .chn ∧ m.a = 0`, or `m.e ≠ .chn` and entry `m.a` of
`Step.all m.src.subtree` is a step `s` with `m.dst = m.src.snoc s`. -/
theorem embed_isMove_action {m : Move (embSig T ag) (Path T)} (h : (embed T ag wp).IsMove m) :
    (m.e = .chn ∧ m.a = 0) ∨
      m.e ≠ .chn ∧ ∃ s : Step m.src.subtree, (Step.all m.src.subtree)[m.a]? = some s ∧
        m.dst = m.src.snoc s := by
  obtain ⟨hy, hn, -⟩ := embed_isMove T ag wp h
  obtain ⟨-, ha, hl⟩ := h
  rw [hy] at ha hl
  rw [embed_menuAt T ag wp hn] at ha
  by_cases he : m.e = .chn
  · left
    exact ⟨he, by simpa [he] using ha⟩
  · right
    refine ⟨he, ?_⟩
    simp only [embed] at hl
    obtain ⟨s, hs, hd⟩ := FinDist.charges_map_iff.1 hl
    refine ⟨s, ?_, hd.symm⟩
    cases hg : (Step.all m.src.subtree)[m.a]? with
    | none =>
        exfalso
        obtain ⟨w, hw, -⟩ := hs
        cases hme : m.e <;> simp_all [landAt]
    | some s₀ =>
        have hpure : landAt m.src.subtree m.e m.a = FinDist.pure s₀ := by
          cases hme : m.e <;> simp_all [landAt]
        rw [hpure] at hs
        rw [hs.of_pure]

/-- a move of the image is determined by its source and its landing state.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `m`, `m'`: the two moves
* `h`, `h'`: the hypotheses that `m` and `m'` are moves of `embed T ag wp`
* `hs`: the hypothesis `m.src = m'.src`
* `hd`: the hypothesis `m.dst = m'.dst`

The result is `m = m'`. -/
theorem embed_move_ext {m m' : Move (embSig T ag) (Path T)} (h : (embed T ag wp).IsMove m)
    (h' : (embed T ag wp).IsMove m') (hs : m.src = m'.src) (hd : m.dst = m'.dst) : m = m' := by
  obtain ⟨hy, hn, -⟩ := embed_isMove T ag wp h
  obtain ⟨hy', hn', -⟩ := embed_isMove T ag wp h'
  have ha := embed_isMove_action T ag wp h
  have ha' := embed_isMove_action T ag wp h'
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨src', e', y', a', dst'⟩ := m'
  simp only at hs hd hy hy' hn hn' ha ha'
  subst hs hd hy hy'
  have hee : e = e' := Option.some.inj (hn.symm.trans hn')
  subst hee
  have haa : a = a' := by
    rcases ha with ⟨he, rfl⟩ | ⟨hne, s, hg, hds⟩
    · rcases ha' with ⟨-, rfl⟩ | ⟨hne', -⟩
      · rfl
      · exact absurd he hne'
    · rcases ha' with ⟨he', rfl⟩ | ⟨-, s', hg', hds'⟩
      · exact absurd he' hne
      · have hss : s = s' := by
          have := congrArg pathCode (hds.symm.trans hds')
          simpa [pathCode_snoc] using this
        subst hss
        have hlt := (List.getElem?_eq_some_iff.1 hg).1
        exact (List.Nodup.getElem?_inj hlt (stepAll_nodup _)).1 (hg.trans hg'.symm)
  subst haa
  rfl

/-- the end of a history of the image that is not empty extends its start by the landing step of
its first move.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `h`: the history of the image
* `x`: its start node

With the unnamed hypothesis that `h` is a history from `x`, the result is a list `L` with
`pathCode (endState x h) = pathCode x ++ L` whose first entry, if `h = m :: t`, is the landing
step `s` of `m`, with `m.dst = x.snoc s`. -/
theorem embed_pathCode_endState :
    ∀ (h : List (Move (embSig T ag) (Path T))) (x : Path T), (embed T ag wp).IsHistory x h →
      ∃ L, pathCode (EventGameForm.endState x h) = pathCode x ++ L ∧
        ∀ m t, h = m :: t → ∃ (s : Step x.subtree) (L' : _), m.dst = x.snoc s ∧
          L = ⟨x.subtree, s⟩ :: L'
  | [], x, _ => ⟨[], by simp [EventGameForm.endState], fun _ _ h => by cases h⟩
  | m :: t, x, hh => by
      obtain ⟨hs, hm, ht⟩ := hh
      subst hs
      obtain ⟨-, -, s, hd, -⟩ := embed_isMove T ag wp hm
      obtain ⟨L₀, hL₀, -⟩ := embed_pathCode_endState t m.dst ht
      refine ⟨⟨m.src.subtree, s⟩ :: L₀, ?_, ?_⟩
      · rw [EventGameForm.endState_cons, hL₀, hd, pathCode_snoc, List.append_assoc]
        rfl
      · rintro m' t' heq
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact ⟨s, L₀, hd, rfl⟩

/-- two histories from the same node with the same end are equal.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `h`, `h'`: the two histories
* `x`: their start node

With the unnamed hypotheses that `h` and `h'` are histories from `x` and that they end at the
same node, the result is `h = h'`. -/
theorem embed_treeShaped_aux :
    ∀ (h h' : List (Move (embSig T ag) (Path T))) (x : Path T),
      (embed T ag wp).IsHistory x h → (embed T ag wp).IsHistory x h' →
      EventGameForm.endState x h = EventGameForm.endState x h' → h = h'
  | [], [], _, _, _, _ => rfl
  | [], m' :: t', x, _, hh', he => by
      exfalso
      obtain ⟨L, hL, hc⟩ := embed_pathCode_endState T ag wp _ x hh'
      obtain ⟨s, L', -, rfl⟩ := hc m' t' rfl
      rw [← he] at hL
      simp [EventGameForm.endState] at hL
  | m :: t, [], x, hh, _, he => by
      exfalso
      obtain ⟨L, hL, hc⟩ := embed_pathCode_endState T ag wp _ x hh
      obtain ⟨s, L', -, rfl⟩ := hc m t rfl
      rw [he] at hL
      simp [EventGameForm.endState] at hL
  | m :: t, m' :: t', x, hh, hh', he => by
      obtain ⟨L, hL, hc⟩ := embed_pathCode_endState T ag wp _ x hh
      obtain ⟨s, L₁, hd, rfl⟩ := hc m t rfl
      obtain ⟨L', hL', hc'⟩ := embed_pathCode_endState T ag wp _ x hh'
      obtain ⟨s', L₁', hd', rfl⟩ := hc' m' t' rfl
      rw [he, hL'] at hL
      have hss : s = s' := by
        have := List.append_cancel_left hL
        simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        exact this.1.symm
      subst hss
      have hmm : m = m' :=
        embed_move_ext T ag wp hh.2.1 hh'.2.1 (hh.1.trans hh'.1.symm) (hd.trans hd'.symm)
      subst hmm
      rw [EventGameForm.endState_cons, EventGameForm.endState_cons] at he
      rw [embed_treeShaped_aux t t' m.dst hh.2.2 hh'.2.2 he]

/-- **the image is tree-shaped**: every node is reached by at most one history from the root
(question B6).

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is `(embed T ag wp).TreeShaped .here`. -/
theorem embed_treeShaped : (embed T ag wp).TreeShaped .here :=
  fun h h' hh hh' he => embed_treeShaped_aux T ag wp h h' .here hh hh' he

/-- **the ambiguity agent observes the node** (question B6).

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is `(embed T ag wp).AmbiguityObservesState`. -/
theorem embed_ambiguityObservesState : (embed T ag wp).AmbiguityObservesState := by
  intro i hi x x' h
  cases i with
  | player j => cases hi
  | chance => cases hi
  | amb => exact EInfo.node.inj h

/-- **every move of the image is instantaneous**, and every draw from a node has that node as
its pre-event state, whatever the waypoint flags are (question C6).

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is `(embed T ag wp).InstantSubmoves`. -/
theorem embed_instantSubmoves : (embed T ag wp).InstantSubmoves := by
  intro m _ _
  exact ⟨rfl, fun p hp => (embed_pre_charges T ag wp hp).2⟩

/-- **every play of the image ends with a waypoint move** iff the flag is true at every node with
an outcome node among the successors that it reaches with a weight that is not zero (question
C33).  For a tree without branches of weight zero these are all nodes with an outcome node among
their successors.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is the equivalence of `WaypointBeforeEnd` with: for every position `x` and step `s`
with `stepWeight s ≠ 0` and `nodeEv s.target = none`, `wp x = true`. -/
theorem embed_waypointBeforeEnd_iff :
    (embed T ag wp).WaypointBeforeEnd ↔
      ∀ (x : Path T) (s : Step x.subtree), stepWeight s ≠ (0 : K) →
        nodeEv s.target = none → wp x = true := by
  constructor
  · intro h x s hs hn
    obtain ⟨m, hm, -, hy, hd⟩ := embed_exists_move T ag wp x s hs
    have := h m hm ((embed_isTerminal T ag wp _).2 (by rw [hd, Path.subtree_snoc]; exact hn))
    simpa [embed, hy] using this
  · intro h m hm ht
    obtain ⟨hy, -, s, hd, hs⟩ := embed_isMove T ag wp hm
    have hn := (embed_isTerminal T ag wp _).1 ht
    rw [hd, Path.subtree_snoc] at hn
    have := h m.src s hs hn
    simpa [embed, hy] using this

/-- the flag of reading (a) satisfies the condition of `embed_waypointBeforeEnd_iff`.

* `S`, `O`, `K`, `I`: the tree signature, the outcomes, the scalars and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree
* `ag`: the owner map

The result is `(embed T ag (wpOutcomeChild T)).WaypointBeforeEnd`. -/
theorem embed_waypointBeforeEnd_wpOutcomeChild :
    (embed T ag (wpOutcomeChild T)).WaypointBeforeEnd := by
  rw [embed_waypointBeforeEnd_iff]
  intro x s _ hn
  simp only [wpOutcomeChild, List.any_eq_true]
  refine ⟨s, Step.mem_all s, ?_⟩
  cases ht : s.target <;> simp_all [nodeEv]

/-- **the decision moves of the image**, all agents opened: a charged draw is a decision move iff
it is the move `dec y` of a node whose label `y` has at least two actions.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `p`: the draw at `x`
* `hp`: the hypothesis that the draw law at `x` charges `p`

The result is `isDecision (fun _ => true) p.1 p.2 = true ↔ ∃ y, p.1 = .dec y ∧ 2 ≤ |S.act y|`. -/
theorem embed_isDecision_iff {x : Path T} {p : EEv S.Y × Path T}
    (hp : ((embed T ag wp).pre x).Charges p) :
    (embed T ag wp).isDecision (fun _ => true) p.1 p.2 = true ↔
      ∃ y, p.1 = .dec y ∧ 2 ≤ (S.act y).elems.length := by
  rcases p with ⟨e, y⟩
  cases e <;> simp [EventGameForm.isDecision, EventGameForm.menuAt]

/-- the histories of the image do not depend on the waypoint flags.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `wp'`: a second waypoint flag
* `n`: the bound on the length of the histories
* `x`: the start node

The result is `(embed T ag wp).histories n x = (embed T ag wp').histories n x`. -/
theorem histories_embed_wp (wp' : Path T → Bool) :
    ∀ (n : ℕ) (x : Path T),
      (embed T ag wp).histories n x = (embed T ag wp').histories n x
  | 0, _ => rfl
  | n + 1, x => by
      have ih : (embed T ag wp).histories n = (embed T ag wp').histories n :=
        funext (histories_embed_wp wp' n)
      simp only [EventGameForm.histories, ih]
      rfl

/-- the occurring labels of the image do not depend on the waypoint flags.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `wp'`: a second waypoint flag
* `x`: the start node

The result is the equality of `occLabels` from `x`, all agents opened, for `wp` and `wp'`. -/
theorem occLabels_embed_wp (wp' : Path T → Bool) (x : Path T) :
    occLabels (embed T ag wp) (fun _ => true) x =
      occLabels (embed T ag wp') (fun _ => true) x := by
  simp only [occLabels, histories_embed_wp T ag wp wp']
  rfl

/-- **the unfolding of the image does not read the waypoint flags** (specification, Section 3.3):
with `occLabels_embed_wp`, the round trip does not depend on them.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `wp'`: a second waypoint flag
* `π`: the profile (not read when all agents are opened)
* `occ`: the labels of the tree signature
* `n`: the fuel
* `h`: the history so far
* `x`: the current node

The result is `unfold (embed T ag wp) (fun _ => true) π occ n h x = unfold (embed T ag wp') (fun
_ => true) π occ n h x`. -/
theorem unfold_embed_wp (wp' : Path T → Bool) (π : Profile (embSig T ag) K)
    (occ : List (embSig T ag).Label) :
    ∀ (n : ℕ) (h : List (Move (embSig T ag) (Path T))) (x : Path T),
      unfold (embed T ag wp) (fun _ => true) π occ n h x =
        unfold (embed T ag wp') (fun _ => true) π occ n h x
  | 0, _, _ => rfl
  | n + 1, h, x => by
      have ih : unfold (embed T ag wp) (fun _ => true) π occ n =
          unfold (embed T ag wp') (fun _ => true) π occ n :=
        funext fun h => funext fun x => unfold_embed_wp wp' π occ n h x
      simp only [unfold, ih]
      rfl

end Image

/-! ### The relation "is a renaming of" -/

/-- **`Renaming ψ g U V`**: `V` is `U` with the labels renamed along `ψ.f`, the actions along
`ψ.e`, the outcomes along `g`, and the successors of every ambiguity and chance node re-indexed
along a bijection, the chance probabilities transported (specification, Section 3.4).  The
library's `TIso` keeps the index shapes and its `Ctx φ Reindex` re-indexes at positions that are
not nested; `Renaming.toChain` connects the relation to them.
Mathematically a witness of `V ≅ U` up to renaming, built along the structure of the trees.

* `S`, `S'`: the tree signatures of `U` and of `V`
* `O`, `O'`: the outcomes of `U` and of `V`
* `K`: the scalars, the type of the chance probabilities of both trees
* `ψ`: the signature morphism: the labels `ψ.f` and the actions (`ψ.actBack` back to `S`)
* `g`: the map of the outcomes

Its two unnamed indices are the trees `U : GTree S O K` and `V : GTree S' O' K`; the result is
the type of the witnesses (a `Type`, not a `Prop`). -/
inductive Renaming {S S' : Responsibility.Sig} {O O' K : Type} (ψ : SigHom S S') (g : O → O') :
    GTree S O K → GTree S' O' K → Type
  /-- an outcome node `o` is renamed to the outcome node `g o`

  * `o`: the outcome -/
  | outcome (o : O) : Renaming ψ g (.outcome o) (.outcome (g o))
  /-- a decision node with label `y` is renamed to the node with label `ψ.f y`, the successor at
  the action `b` of `V` matching the successor at `ψ.actBack b` of `U`

  * `y`: the label of the node of `U`
  * `child`, `child'`: the successors in `U` and in `V`
  * `h`: the renamings of the successors -/
  | decision (y : S.Y) {child : S.Act y → GTree S O K}
      {child' : S'.Act (ψ.f y) → GTree S' O' K}
      (h : ∀ b, Renaming ψ g (child (ψ.actBack b)) (child' b)) :
      Renaming ψ g (.decision y child) (.decision (ψ.f y) child')
  /-- an ambiguity node is renamed with its successors re-indexed along `e`

  * `ι`, `ι'`: the index shapes of the successors in `U` and in `V`
  * `e`: the bijection from the indices of `V` to those of `U`
  * `child`, `child'`: the successors in `U` and in `V`
  * `h`: the renamings of the successors, `child (e j)` to `child' j` -/
  | ambiguity (ι ι' : Responsibility.Ix) (e : ι'.T ≃ ι.T) {child : ι.T → GTree S O K}
      {child' : ι'.T → GTree S' O' K} (h : ∀ j, Renaming ψ g (child (e j)) (child' j)) :
      Renaming ψ g (.ambiguity ι child) (.ambiguity ι' child')
  /-- a chance node is renamed with its successors re-indexed along `e` and its probabilities
  transported, `p ∘ e`

  * `ι`, `ι'`: the index shapes of the successors in `U` and in `V`
  * `e`: the bijection from the indices of `V` to those of `U`
  * `p`: the probabilities of the node of `U`
  * `child`, `child'`: the successors in `U` and in `V`
  * `h`: the renamings of the successors, `child (e j)` to `child' j` -/
  | chance (ι ι' : Responsibility.Ix) (e : ι'.T ≃ ι.T) (p : ι.T → K)
      {child : ι.T → GTree S O K} {child' : ι'.T → GTree S' O' K} (h : ∀ j, Renaming ψ g (child
          (e j)) (child' j)) :
      Renaming ψ g (.chance ι p child) (.chance ι' (fun j => p (e j)) child')

section Renaming

variable {S' : Responsibility.Sig} {O' : Type} {ψ : SigHom S S'} {g : O → O'}

/-- a renaming preserves "no unary node" in both directions.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `U`
* `S'`, `O'`: the tree signature and the outcomes of `V`
* `ψ`, `g`: the renaming of the labels and actions, and of the outcomes
* `U`, `V`: the two trees
* `r`: the renaming from `U` to `V`

The result is `U.NoUnary ↔ V.NoUnary`. -/
theorem Renaming.noUnary_iff {U : GTree S O K} {V : GTree S' O' K} (r : Renaming ψ g U V) :
    U.NoUnary ↔ V.NoUnary := by
  induction r with
  | outcome o => exact Iff.rfl
  | decision y h ih =>
      simp only [GTree.NoUnary]
      rw [ix_length_eq (ψ.e y)]
      refine and_congr Iff.rfl ⟨fun hc b => (ih b).1 (hc _), fun hc a => ?_⟩
      have := (ih (ψ.act a)).2 (hc _)
      rwa [SigHom.actBack_act] at this
  | ambiguity ι ι' e h ih =>
      simp only [GTree.NoUnary]
      rw [ix_length_eq e]
      refine and_congr Iff.rfl ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      have := (ih (e.symm i)).2 (hc _)
      rwa [Equiv.apply_symm_apply] at this
  | chance ι ι' e p h ih =>
      simp only [GTree.NoUnary]
      rw [ix_length_eq e]
      refine and_congr Iff.rfl ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      have := (ih (e.symm i)).2 (hc _)
      rwa [Equiv.apply_symm_apply] at this

/-- a renaming preserves "no branch of probability zero" in both directions.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `U`
* `S'`, `O'`: the tree signature and the outcomes of `V`
* `ψ`, `g`: the renaming of the labels and actions, and of the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the probabilities
* `U`, `V`: the two trees
* `r`: the renaming from `U` to `V`

The result is `PosProb U ↔ PosProb V`. -/
theorem Renaming.posProb_iff [Field K] [LinearOrder K] {U : GTree S O K} {V : GTree S' O' K}
    (r : Renaming ψ g U V) : PosProb U ↔ PosProb V := by
  induction r with
  | outcome o => exact Iff.rfl
  | decision y h ih =>
      simp only [PosProb, posB, List.all_eq_true, Responsibility.Ix.mem_elems, true_imp_iff]
        at ih ⊢
      refine ⟨fun hc b => (ih b).1 (hc _), fun hc a => ?_⟩
      have := (ih (ψ.act a)).2 (hc _)
      rwa [SigHom.actBack_act] at this
  | ambiguity ι ι' e h ih =>
      simp only [PosProb, posB, List.all_eq_true, Responsibility.Ix.mem_elems, true_imp_iff]
        at ih ⊢
      refine ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      have := (ih (e.symm i)).2 (hc _)
      rwa [Equiv.apply_symm_apply] at this
  | chance ι ι' e p h ih =>
      simp only [PosProb, posB, List.all_eq_true, Responsibility.Ix.mem_elems, true_imp_iff,
        Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
      refine and_congr ⟨fun hc j => hc _, fun hc i => ?_⟩
        ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      · have := hc (e.symm i)
        rwa [Equiv.apply_symm_apply] at this
      · have := (ih (e.symm i)).2 (hc _)
        rwa [Equiv.apply_symm_apply] at this

/-- one step of the library's re-indexing: `B` is `A` with the successors of some ambiguity and
chance nodes, at positions that are not nested, re-indexed along bijections.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field that the library's
  `Reindex` is stated over
* `A`: the tree before the step
* `B`: the tree after the step

The result is the proposition that a `Ctx (SigHom.id S) Reindex A B` exists. -/
def ReindexStep [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A B : GTree S O K) : Prop :=
  Nonempty (Responsibility.Ctx (SigHom.id S) Responsibility.Reindex A B)

section Chain

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `ReindexStep` is reflexive.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of `ReindexStep`
* `t`: the tree

The result is `ReindexStep t t`. -/
theorem reindexStep_refl : ∀ t : GTree S O K, ReindexStep t t
  | .outcome o => ⟨.outcome o⟩
  | .decision y child =>
      ⟨Responsibility.Ctx.decision (φ := SigHom.id S) y fun b =>
        (reindexStep_refl (child b)).some⟩
  | .ambiguity ι child => ⟨.ambiguity ι fun i => (reindexStep_refl (child i)).some⟩
  | .chance ι p child => ⟨.chance ι p fun i => (reindexStep_refl (child i)).some⟩

/-- a chain at one successor lifts to the node.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of `ReindexStep`
* `ι`: the index shape of the successors
* `N`: the node, as a function of its successors
* `hN`: the hypothesis that steps at all successors give a step at the node
* `c`: the successors
* `i`: the successor that is rewritten
* `t`: the tree it is rewritten to
* `h`: the hypothesis that a chain of steps leads from `c i` to `t`

The result is a chain of steps from `N c` to `N (Function.update c i t)`. -/
theorem chain_lift_one {ι : Responsibility.Ix} (N : (ι.T → GTree S O K) → GTree S O K)
    (hN : ∀ c c', (∀ j, ReindexStep (c j) (c' j)) → ReindexStep (N c) (N c'))
    (c : ι.T → GTree S O K) (i : ι.T) {t : GTree S O K}
    (h : Relation.ReflTransGen ReindexStep (c i) t) :
    Relation.ReflTransGen ReindexStep (N c) (N (Function.update c i t)) := by
  induction h with
  | refl => rw [Function.update_eq_self]
  | tail _ hstep ih =>
      refine ih.tail (hN _ _ fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simpa using hstep
      · simp only [Function.update_of_ne hj]
        exact reindexStep_refl _

/-- chains at all successors lift to the node, one successor after the other.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of `ReindexStep`
* `ι`: the index shape of the successors
* `N`: the node, as a function of its successors
* `hN`: the hypothesis that steps at all successors give a step at the node
* `l`: the list of the successors still to rewrite
* `c`, `c'`: the successors before and after

With the unnamed hypotheses that `c` and `c'` agree outside `l` and that a chain of steps leads
from `c i` to `c' i` for every `i`, the result is a chain of steps from `N c` to `N c'`. -/
theorem chain_lift {ι : Responsibility.Ix} (N : (ι.T → GTree S O K) → GTree S O K)
    (hN : ∀ c c', (∀ j, ReindexStep (c j) (c' j)) → ReindexStep (N c) (N c')) :
    ∀ (l : List ι.T) (c c' : ι.T → GTree S O K), (∀ i, i ∉ l → c i = c' i) →
      (∀ i, Relation.ReflTransGen ReindexStep (c i) (c' i)) →
      Relation.ReflTransGen ReindexStep (N c) (N c')
  | [], c, c', hout, _ => by
      have : c = c' := funext fun i => hout i (by simp)
      rw [this]
  | i :: l, c, c', hout, hch => by
      refine (chain_lift_one N hN c i (hch i)).trans (chain_lift N hN l _ c' ?_ ?_)
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simp
        · rw [Function.update_of_ne hji]
          exact hout j (by simp [hji, hj])
      · intro j
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact .refl
        · rw [Function.update_of_ne hji]
          exact hch j

end Chain

/-- **a renaming decomposes into the library's rewrites**: from the tree with outcomes mapped
along `g` and labels renamed along `ψ`, finitely many steps `Ctx (SigHom.id S') Reindex`
(`ReindexStep`) reach `V`.  This is the form in which the library's (Relabel), (OCon) and
(Reindex) apply.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `U`
* `S'`, `O'`: the tree signature and the outcomes of `V`
* `ψ`, `g`: the renaming of the labels and actions, and of the outcomes
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of `ReindexStep`
* `U`, `V`: the two trees
* `r`: the renaming from `U` to `V`

The result is `Relation.ReflTransGen ReindexStep ((U.mapO g).relabel ψ) V`. -/
theorem Renaming.toChain [Field K] [LinearOrder K] [IsStrictOrderedRing K] {U : GTree S O K}
    {V : GTree S' O' K} (r : Renaming ψ g U V) :
    Relation.ReflTransGen ReindexStep ((U.mapO g).relabel ψ) V := by
  induction r with
  | outcome o => exact .refl
  | decision y h ih =>
      exact chain_lift (ι := S'.act (ψ.f y)) (fun c => .decision (ψ.f y) c)
        (fun c c' hc =>
          ⟨Responsibility.Ctx.decision (φ := SigHom.id S') (ψ.f y) fun b => (hc b).some⟩)
        (S'.act (ψ.f y)).elems _ _ (fun i hi => absurd (Responsibility.Ix.mem_elems _ i) hi) ih
  | ambiguity ι ι' e h ih =>
      refine Relation.ReflTransGen.head ⟨.here (Responsibility.Reindex.amb ι ι' e _)⟩ ?_
      exact chain_lift (ι := ι') (fun c => .ambiguity ι' c)
        (fun c c' hc => ⟨.ambiguity ι' fun j => (hc j).some⟩)
        ι'.elems _ _ (fun i hi => absurd (Responsibility.Ix.mem_elems _ i) hi) ih
  | chance ι ι' e p h ih =>
      refine Relation.ReflTransGen.head ⟨.here (Responsibility.Reindex.chn ι ι' e p _)⟩ ?_
      exact chain_lift (ι := ι') (fun c => .chance ι' (fun j => p (e j)) c)
        (fun c c' hc => ⟨.chance ι' _ fun j => (hc j).some⟩)
        ι'.elems _ _ (fun i hi => absurd (Responsibility.Ix.mem_elems _ i) hi) ih

/-- renaming the outcomes keeps "no unary node".

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `O'`: the new outcomes
* `g`: the map of the outcomes
* `t`: the tree

The result is `(t.mapO g).NoUnary ↔ t.NoUnary`. -/
theorem noUnary_mapO : ∀ t : GTree S O K, (t.mapO g).NoUnary ↔ t.NoUnary
  | .outcome _ => Iff.rfl
  | .decision _ child => and_congr Iff.rfl (forall_congr' fun a => noUnary_mapO (child a))
  | .ambiguity _ child => and_congr Iff.rfl (forall_congr' fun a => noUnary_mapO (child a))
  | .chance _ _ child => and_congr Iff.rfl (forall_congr' fun a => noUnary_mapO (child a))

/-- renaming the outcomes keeps "no branch of probability zero".

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `O'`: the new outcomes
* `g`: the map of the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the probabilities
* `t`: the tree

The result is `posB (t.mapO g) = posB t`. -/
theorem posB_mapO [Field K] [LinearOrder K] : ∀ t : GTree S O K, posB (t.mapO g) = posB t
  | .outcome _ => rfl
  | .decision y child => by simp only [GTree.mapO, posB, posB_mapO (child _)]
  | .ambiguity ι child => by simp only [GTree.mapO, posB, posB_mapO (child _)]
  | .chance ι p child => by simp only [GTree.mapO, posB, posB_mapO (child _)]

end Renaming

/-! ### The round trip: unfold ∘ embed -/

/-- every move of a history is a move of the game form.

* `S`: the signature of the event game form
* `X`: the states
* `K`: the scalars
* `[Zero K]`: the weights are compared with 0
* `G`: the event game form
* `h`: the history
* `x`: its start state

The statement goes on, after the unnamed hypothesis `G.IsHistory x h`, with a move `m` and the
unnamed hypothesis `m ∈ h`; the result is `G.IsMove m`. -/
theorem isHistory_isMove {S : GameSig} {X K : Type} [Zero K] (G : EventGameForm S X K) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h → ∀ m ∈ h, G.IsMove m
  | [], _, _, _, hm => by cases hm
  | m' :: h, _, hh, m, hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hh.2.1
      · exact isHistory_isMove G h _ hh.2.2 m hm

section RoundTrip

variable [DecidableEq I] [DecidableEq O] [DecidableEq K] [Field K]
variable (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)

/-- **the round trip**: embed, then unfold from the root with every agent opened.
Mathematically `unfold ∘ embed`: `treeView (embed T ag wp) (fun _ => true) π .here`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `π`: the profile of the image; never read, since every agent is opened

The result is a tree over the signature of the occurring labels of the image, whose outcomes are
the histories of the image. -/
abbrev roundTrip (π : Profile (embSig T ag) K) :
    GTree (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here))
      (List (Move (embSig T ag) (Path T))) K :=
  treeView (embed T ag wp) (fun _ => true) π .here

/-- **the round trip of a well-formed tree is a well-formed tree**, for every profile that is a
policy and every ordered field: `treeView_wf` with `embed_wf` and `embed_noAbsentMindedness`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `hT`: the hypothesis that `T` is well formed
* `π`: the profile
* `hπ`: the hypothesis that `π` is a policy

The result is `(roundTrip T ag wp π).WF`. -/
theorem roundTrip_wf [LinearOrder K] [IsStrictOrderedRing K] (hT : T.WF)
    (π : Profile (embSig T ag) K) (hπ : π.IsPolicy) : (roundTrip T ag wp π).WF :=
  treeView_wf _ _ π _ (embed_wf T ag wp hT) hπ (embed_noAbsentMindedness T ag wp hT)

/-- the information state of the owner at a decision node is the node's label.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `y`: the label of its node
* `h`: the hypothesis that the node at `x` is a decision node with label `y`

The result is `(embed T ag wp).info (.player (ag y)) x = .label y`. -/
theorem embed_info_dec {x : Path T} {y : S.Y} (h : nodeEv x.subtree = some (.dec y)) :
    (embed T ag wp).info (.player (ag y)) x = .label y := by
  simp only [embed]
  generalize x.subtree = t at h ⊢
  cases t <;> simp_all [nodeEv]

/-- the occurring labels of the image: each is `(dec y, label y)` for a label `y` of the tree.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `l`: the label of the image
* `hl`: the hypothesis that `l` occurs from the root, all agents opened

The result is a label `y` of the tree with `l = (.dec y, .label y)`. -/
theorem occLabels_embed_form {l : (embSig T ag).Label}
    (hl : l ∈ occLabels (embed T ag wp) (fun _ => true) .here) :
    ∃ y, l = (.dec y, .label y) := by
  obtain ⟨h, hh, -, hl⟩ := (mem_occLabels _ _ _ l).1 hl
  simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter] at hl
  obtain ⟨m, ⟨hm, hd⟩, rfl⟩ := hl
  obtain ⟨hy, hn, -⟩ := embed_isMove T ag wp (isHistory_isMove _ h _ hh m hm)
  obtain ⟨y, he⟩ : ∃ y, m.e = .dec y := by
    cases he : m.e <;> simp_all [EventGameForm.isDecision]
  refine ⟨y, ?_⟩
  rw [he] at hn
  simp only [EventGameForm.labelOf, EventGameForm.label, EventGameForm.infoAt, he, hy]
  exact congrArg _ (embed_info_dec T ag wp hn)

/-- the event type of an occurring label is a decision.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `l`: the label of the image
* `hl`: the hypothesis that `l` occurs from the root, all agents opened

The result is `l.1.isDec = true`. -/
theorem occLabels_embed_isDec (l : (embSig T ag).Label)
    (hl : l ∈ occLabels (embed T ag wp) (fun _ => true) .here) : l.1.isDec = true := by
  obtain ⟨y, rfl⟩ := occLabels_embed_form T ag wp hl
  rfl

/-- the actions of a round-trip label, `Fin n`, against the actions of the tree's label, by
position in `Ix.elems`.

* `S`, `O`, `K`, `I`: the tree signature, the outcomes, the scalars and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `T`: the tree
* `ag`: the owner map
* `e`: the event type of the label
* `b`: the information state of the label
* `h`: the proof that `e` is a decision

The result is the bijection `Fin (|menu e b| − 1 + 1) ≃ (S.act (e.getY h)).T`. -/
def rtActEquiv : (e : EEv S.Y) → (b : EInfo S.Y (Path T)) → (h : e.isDec = true) →
    Fin (((embSig T ag).menu e b).length - 1 + 1) ≃ (S.act (e.getY h)).T
  | .dec y, _, _ => ixEquiv (S.act y) _ (by
      have := List.length_pos_iff.2 (S.act y).elems_ne_nil
      simp only [List.length_range]
      omega)

/-- **the renaming map of the round trip** (specification, Section 3.4): the label
`(dec y, label y)` goes to `y`, and the actions go to the tree's actions by position.  The label
map is total without a default label, because only decision labels occur
(`occLabels_embed_isDec`).

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is a signature morphism `SigHom` from the signature of the round trip to `S`. -/
def rtSigHom :
    SigHom (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)) S where
  f := fun l => l.1.1.getY (occLabels_embed_isDec T ag wp l.1 l.2)
  e := fun l => rtActEquiv T ag l.1.1 l.1.2 (occLabels_embed_isDec T ag wp l.1 l.2)

/-- the owner map of the round trip, with the agents read back as `I`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is the owner map `l ↦ ag ((rtSigHom T ag wp).f l)` into `I`. -/
def rtOwner :
    OwnerMap (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)) I :=
  fun l => ag ((rtSigHom T ag wp).f l)

/-- the label map of the round trip is injective.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`

The result is `Function.Injective (rtSigHom T ag wp).f`. -/
theorem rtSigHom_injective : Function.Injective (rtSigHom T ag wp).f := by
  rintro ⟨l, hl⟩ ⟨l', hl'⟩ h
  obtain ⟨y, rfl⟩ := occLabels_embed_form T ag wp hl
  obtain ⟨y', rfl⟩ := occLabels_embed_form T ag wp hl'
  have : y = y' := h
  subst this
  rfl

/-- the owner of a round-trip label is the tree's owner of its image: the hypothesis
`ag' (φ.f y) = ag y` of the library's `RF.IsoInv` and (Relabel), with the agents read back.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `l`: the label of the round trip

The result is `treeOwner (embSig T ag) _ l = .player (rtOwner T ag wp l)`. -/
theorem rtOwner_compat
    (l : (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)).Y) :
    treeOwner (embSig T ag) _ l = .player (rtOwner T ag wp l) := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨y, rfl⟩ := occLabels_embed_form T ag wp hl
  rfl

/-- the outcome at the end of a history of the image; `none` if the history does not end in an
outcome node.

* `S`, `O`, `K`, `I`: the tree signature, the outcomes, the scalars and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `T`: the tree
* `ag`: the owner map
* `h`: the history of the image, from the root

The result is `(endState .here h).outcome?`, an `Option O`. -/
def histOutcome (h : List (Move (embSig T ag) (Path T))) : Option O :=
  (EventGameForm.endState (S := embSig T ag) Path.here h).outcome?

/-- the undesired outcome set of the tree, read on the histories of the image at their end.
Mathematically `{h | outcome(end(h)) ∈ ε}`.

* `S`, `O`, `K`, `I`: the tree signature, the outcomes, the scalars and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `T`: the tree
* `ag`: the owner map
* `ε`: the undesired outcome set of the tree, a predicate on `O`
* `h`: the history of the image

The result is the proposition `ε o` if `h` ends at the outcome `o`, and `False` otherwise. -/
def liftEv (ε : O → Prop) (h : List (Move (embSig T ag) (Path T))) : Prop :=
  match histOutcome T ag h with
  | some o => ε o
  | none => False

/-- the decision of `liftEv T ag ε`, from that of `ε`.

* `S`, `O`, `K`, `I`: the tree signature, the outcomes, the scalars and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `T`: the tree
* `ag`: the owner map
* `ε`: the undesired outcome set
* `[DecidablePred ε]`: the decision of `ε`

The result is `DecidablePred (liftEv T ag ε)`. -/
instance (ε : O → Prop) [DecidablePred ε] : DecidablePred (liftEv T ag ε) := fun h => by
  unfold liftEv
  split <;> infer_instance

/-- **The round trip gives the tree back up to renaming** (ruling 49; question D7): for a
well-formed tree without branches of probability zero and without unary nodes, and for every
profile, the unfolding of the image is a renaming of the tree, the outcomes compared through
`Option O`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `hT`: the hypothesis that `T` is well formed
* `hpos`: the hypothesis that `T` has no branch of probability zero
* `hun`: the hypothesis that `T` has no unary node
* `π`: the profile (never read)

The result is a renaming `Renaming (rtSigHom T ag wp) (histOutcome T ag)` from the round trip to
`T.mapO some` (stated here with `sorry`; the proof is `RoundTripProof.roundTrip_renaming` in
`Trial/Resp/EmbedRoundTrip.lean`). -/
theorem roundTrip_renaming [LinearOrder K] [IsStrictOrderedRing K] (hT : T.WF)
    (hpos : PosProb T) (hun : T.NoUnary) (π : Profile (embSig T ag) K) :
    Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (roundTrip T ag wp π)
      (T.mapO some)) := by
  sorry

/-- **the two hypotheses are needed**: if the round trip of a well-formed tree, for a profile that
is a policy, is a renaming of the tree, then the tree has no branch of probability zero and no unary
node.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `hT`: the hypothesis that `T` is well formed
* `π`: the profile
* `hπ`: the hypothesis that `π` is a policy
* `r`: the hypothesis that the round trip is a renaming of `T.mapO some`

The result is `PosProb T ∧ T.NoUnary`. -/
theorem roundTrip_needs [LinearOrder K] [IsStrictOrderedRing K] (hT : T.WF)
    (π : Profile (embSig T ag) K) (hπ : π.IsPolicy)
    (r : Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (roundTrip T ag wp π)
      (T.mapO some))) :
    PosProb T ∧ T.NoUnary := by
  obtain ⟨r⟩ := r
  refine ⟨?_, (noUnary_mapO T).1 (r.noUnary_iff.1 (treeView_noUnary _ _ _ _))⟩
  have := r.posProb_iff.1 (treeView_posProb _ _ _ _ (embed_wf T ag wp hT) hπ)
  simpa only [PosProb, posB_mapO] using this

end RoundTrip

end SafeAgents.Resp
