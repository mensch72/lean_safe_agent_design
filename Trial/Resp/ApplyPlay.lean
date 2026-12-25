import Trial.Resp.Apply

/-!
# Trial: plays and leaves of the tree view; no responsibility without an own decision (task 4.2)

The backward responsibility of the library is evaluated at a leaf of a tree.  For the tree view of
a well-formed model:

* `leaf_unique`: a history is at one leaf at most, so the backward responsibility for a play is
  well defined;
* `exists_leaf_of_closedLike`: an event of probability not 0 in the closed model contains a
  history at a leaf;
* `exists_move_of_decision`: a decision node on the way to the leaf of a play is a decision move
  of the play with the same label;
* `viewRb_eq_zero_of_no_decision`: **no responsibility without an own decision**: a group none of
  whose members makes a decision move in a play bears no backward responsibility for it, under each
  of the variants 0 to 4.
-/

namespace SafeAgents.Resp

/-! ### Positions of a tree -/

section Tree

variable {K : Type} {Sg : Responsibility.Sig} {O : Type}

/-- a node on the way to a position, with the step taken there, splits the way.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `t`: the tree
* `q`: a position of `t`
* `x`: a proper prefix of `q` with the next step

With the hypothesis that `x` is in the library's list `q.prefixes` (the last unnamed argument),
the result is a position `p` after the step with `q = x.1 ++ (x.2 :: p)`. -/
theorem exists_append_of_mem_prefixes : ∀ {t : Responsibility.GTree Sg O K}
    (q : Responsibility.Path t)
    (x : Σ q : Responsibility.Path t, Responsibility.Step q.subtree), x ∈ q.prefixes →
      ∃ p : Responsibility.Path x.2.target, q = x.1.append (.cons x.2 p)
  | _, .here, _, hx => nomatch hx
  | _, .cons s q, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨q, rfl⟩
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
        obtain ⟨p, hp⟩ := exists_append_of_mem_prefixes q x' hx'
        exact ⟨p, congrArg (Responsibility.Path.cons s) hp⟩

/-- the outcome at a position is the outcome at its part after a node on the way.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `t`: the tree
* `q`: a position of `t`
* `p`: a position of the subtree at `q`

The result is `(q.append p).outcome? = p.outcome?`. -/
theorem outcome_append {t : Responsibility.GTree Sg O K} (q : Responsibility.Path t)
    (p : Responsibility.Path q.subtree) : (q.append p).outcome? = p.outcome? := by
  induction q with
  | here => rfl
  | cons s q ih => exact ih p

/-- a decision node of a group has a label that is owned by a member.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `I`, `[DecidableEq I]`: the agents and their equality test
* `ag`, `Gr`: the owner map and the group
* `t`: the tree

With the hypothesis that the root of `t` is a decision node of the group (the last unnamed
argument), the result is a label `y` of the root with `ag y ∈ Gr`. -/
theorem exists_label_of_isGdec {I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap Sg I)
    (Gr : Responsibility.Group I) : ∀ t : Responsibility.GTree Sg O K, t.isGdec ag Gr = true →
      ∃ y, t.label? = some y ∧ ag y ∈ Gr
  | .decision y _, h => ⟨y, rfl, of_decide_eq_true h⟩
  | .outcome _, h => nomatch h
  | .ambiguity _ _, h => nomatch h
  | .chance _ _ _, h => nomatch h

/-- a leaf whose outcome lies in an event that is empty off a node is below the node.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the event
* `o`: an outcome
* `ho`: it has the property, `P o`
* `t`: the tree
* `q`: the position of the node
* `q'`: the position of the leaf

With the hypotheses `OffPath P q` and `q'.outcome? = some o` (the unnamed arguments), the result
is a position `p` below the node with `q' = q.append p`. -/
theorem exists_append_of_offPath {P : O → Prop} {o : O} (ho : P o) :
    ∀ {t : Responsibility.GTree Sg O K} (q q' : Responsibility.Path t), OffPath P q →
      q'.outcome? = some o → ∃ p : Responsibility.Path q.subtree, q' = q.append p
  | _, .here, q', _, _ => ⟨q', rfl⟩
  | .decision _ _, .cons (.dec a) q, .cons (.dec b) q', h, hq' => by
      by_cases hb : b = a
      · subst hb
        obtain ⟨p, hp⟩ := exists_append_of_offPath ho q q' h.2 hq'
        exact ⟨p, congrArg (Responsibility.Path.cons (.dec b)) hp⟩
      · exact absurd ho (h.1 b hb q' o hq')
  | .ambiguity _ _, .cons (.amb a) q, .cons (.amb b) q', h, hq' => by
      by_cases hb : b = a
      · subst hb
        obtain ⟨p, hp⟩ := exists_append_of_offPath ho q q' h.2 hq'
        exact ⟨p, congrArg (Responsibility.Path.cons (.amb b)) hp⟩
      · exact absurd ho (h.1 b hb q' o hq')
  | .chance _ _ _, .cons (.chn a) q, .cons (.chn b) q', h, hq' => by
      by_cases hb : b = a
      · subst hb
        obtain ⟨p, hp⟩ := exists_append_of_offPath ho q q' h.2 hq'
        exact ⟨p, congrArg (Responsibility.Path.cons (.chn b)) hp⟩
      · exact absurd ho (h.1 b hb q' o hq')
  | .decision _ _, .cons (.dec _) _, .here, _, hq' => nomatch hq'
  | .ambiguity _ _, .cons (.amb _) _, .here, _, hq' => nomatch hq'
  | .chance _ _ _, .cons (.chn _) _, .here, _, hq' => nomatch hq'

/-- a leaf is the only position of its subtree.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `t`: the tree
* `q`: the position of a leaf
* `o`: its outcome (with the unnamed hypothesis `q.outcome? = some o`)
* the last argument: a position of the subtree at `q`

The result is `q.append p = q`. -/
theorem append_eq_of_outcome {t : Responsibility.GTree Sg O K} :
    ∀ (q : Responsibility.Path t) {o : O} (_ : q.outcome? = some o)
      (p : Responsibility.Path q.subtree), q.append p = q := by
  intro q
  induction q with
  | here =>
      intro o hq p
      cases p with
      | here => rfl
      | cons s p => cases s <;> exact nomatch hq
  | cons s q ih => exact fun hq p => congrArg (Responsibility.Path.cons s) (ih hq p)

end Tree

/-! ### Plays and leaves -/

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)

/-- **a history is at one leaf at most** of the view of a well-formed model, so a backward
responsibility at the leaf of a play is a property of the play.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `q`, `q'`: two positions of the view
* `H`, `hq`, `hq'`: a history and the hypotheses that both positions are leaves with it

The result is `q = q'`. -/
theorem leaf_unique (hG : G.WF) (hπ : π.IsPolicy)
    (q q' : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hq' : q'.outcome? = some H) : q = q' := by
  obtain ⟨s, hm, -, -⟩ := nodeProb_treeView G opened π hG hπ x₀ q
  have hH : s.IsPrefix H := by
    have h := outcome_append q .here
    rw [append_eq_of_outcome q hq .here, hq] at h
    exact hm.1 .here H h.symm
  obtain ⟨p, hp⟩ := exists_append_of_offPath hH q q' hm.2 hq'
  rw [hp, append_eq_of_outcome q hq p]

/-- **an event that is possible in the closed model contains a play of the view**: if a set of
histories has a probability that is not 0 for some pure profile and some resolution of ambiguity,
one of its histories is at a leaf.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`, `hG`, `hπ`: as in `leaf_unique`
* `ε`, `[DecidablePred ε]`: the set of histories and its decision
* `κ`: the pure profile of the opened movers
* `ρ`: the resolution of ambiguity per history
* `h`: the hypothesis `closedLike … κ ε ρ (rank x₀) [] x₀ ≠ 0`

The result is a history `H` in `ε` and a position `q` of the view with `q.outcome? = some H`. -/
theorem exists_leaf_of_closedLike (hG : G.WF) (hπ : π.IsPolicy) (ε : List (Move S X) → Prop)
    [DecidablePred ε] (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
    (ρ : HistRes S X)
    (h : closedLike G opened π (occLabels G opened x₀) κ ε ρ (G.rank x₀) [] x₀ ≠ 0) :
    ∃ (H : List (Move S X)) (q : Responsibility.Path (treeView G opened π x₀)),
      ε H ∧ q.outcome? = some H := by
  by_contra hne
  refine h ?_
  rw [← like_treeView_profile G opened π ε hG hπ x₀ ∅ κ ρ]
  exact like_eq_zero _ _ _ _ _ _ _ fun q H hq hH => hne ⟨H, q, hH, hq⟩

/-- **a decision node on the way to a play is a decision move of the play**, with the same label.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`, `hG`, `hπ`: as in `leaf_unique`
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `x`, `hx`: a node on the way to `q` with the step taken there, from the library's
  `q.prefixes`
* `l`, `hl`: a label and the hypothesis that the node is a decision node with the label `l`

The result is a move `m` in `H` that is a decision move of an opened mover and has the label
`l`. -/
theorem exists_move_of_decision (hG : G.WF) (hπ : π.IsPolicy)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (x : Σ q : Responsibility.Path (treeView G opened π x₀), Responsibility.Step q.subtree)
    (hx : x ∈ q.prefixes) {l : (treeSig S (occLabels G opened x₀)).Y}
    (hl : x.1.subtree.label? = some l) :
    ∃ m ∈ H, G.isDecision opened m.e m.y = true ∧ G.labelOf m = l.1 := by
  obtain ⟨p, hp⟩ := exists_append_of_mem_prefixes q x hx
  obtain ⟨s, hm, hs, -⟩ := nodeProb_treeView G opened π hG hπ x₀ x.1
  obtain ⟨h', e, y, rfl, hd, hle⟩ := hs l hl
  have ho : (Responsibility.Path.cons x.2 p).outcome? = some H := by
    rw [← outcome_append x.1, ← hp, hq]
  obtain ⟨m, hpre, he, hy⟩ := hm.1 _ H ho
  refine ⟨m, hpre.subset (List.mem_append_right _ List.mem_cons_self), ?_, ?_⟩
  · rw [he, hy]
    exact hd
  · rw [← hle, ← he, ← hy]
    rfl

/-- no node on the way to a play belongs to a group whose members make no decision move in the
play.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`, `hG`, `hπ`: as in `leaf_unique`
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `x`: a position of the view
* `Gr`: the group
* `hno`: the hypothesis that no decision move of `H` is made by a member of `Gr`

The result is that no node `x` on the way to `q` is a decision node of the group. -/
theorem isGdec_false_of_no_decision (hG : G.WF) (hπ : π.IsPolicy)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (Gr : Responsibility.Group S.M)
    (hno : ∀ m ∈ H, G.isDecision opened m.e m.y = true → S.owner m.e ∉ Gr) :
    ∀ x ∈ q.prefixes, x.1.subtree.isGdec (treeOwner S (occLabels G opened x₀)) Gr = false := by
  intro x hx
  rw [Bool.eq_false_iff]
  intro hgd
  obtain ⟨l, hlab, hown⟩ := exists_label_of_isGdec _ Gr _ hgd
  obtain ⟨m, hm, hd, hl⟩ := exists_move_of_decision G opened π x₀ hG hπ q hq x hx hlab
  refine hno m hm hd ?_
  have he : m.e = l.1.1 := congrArg Prod.fst hl
  rw [he]
  exact hown

end View

/-! ### No responsibility without an own decision -/

section Own

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- a sum over the group's decision nodes on a way without such nodes is 0.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`, `I`, `[DecidableEq I]`: the tree signature, the outcomes and the agents
* `ag`, `Gr`: the owner map and the group
* `T`: the tree
* `Δ`: a value for every step from every node
* `q`: a position of `T`
* `h`: the hypothesis that no node on the way to `q` belongs to the group

The result is `pathSum ag Gr T Δ q = 0` for the library's `pathSum`. -/
theorem pathSum_eq_zero_of_isGdec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Sg : Responsibility.Sig} {O I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap Sg I)
    (Gr : Responsibility.Group I) {T : Responsibility.GTree Sg O K}
    (Δ : (q : Responsibility.Path T) → Responsibility.Step q.subtree → K)
    (q : Responsibility.Path T) (h : ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag Gr = false) :
    Responsibility.pathSum ag Gr T Δ q = 0 := by
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact ite_eq_right (by rw [h x hx]; exact Bool.false_ne_true)

/-- **no responsibility without an own decision** (variants 0 to 4): if no member of the group
makes a decision move in the play, the group bears no backward responsibility for it.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `Gr`: the group
* `hno`: the hypothesis that no decision move of `H` (a move of an opened player with at least two
  actions) is made by a member of `Gr`

The result is `R_b(Gr; H) = 0` for each of the measures `clbodm K`, `lbods K`,
`quwods (ownerInfos K)`, `odquws (ownerInfos K)`, `odquwns (ownerInfos K)` (variants 0 to 4). -/
theorem viewRb_eq_zero_of_no_decision (hG : G.WF) (hπ : π.IsPolicy)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (Gr : Responsibility.Group S.M)
    (hno : ∀ m ∈ H, G.isDecision opened m.e m.y = true → S.owner m.e ∉ Gr) :
    viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q = 0 ∧
      viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q = 0 ∧
      viewRb (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q = 0 ∧
      viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q = 0 ∧
      viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q = 0 := by
  have h := isGdec_false_of_no_decision G opened π x₀ hG hπ q hq Gr hno
  refine ⟨?_, pathSum_eq_zero_of_isGdec _ Gr _ q h, pathSum_eq_zero_of_isGdec _ Gr _ q h,
    pathSum_eq_zero_of_isGdec _ Gr _ q h, pathSum_eq_zero_of_isGdec _ Gr _ q h⟩
  refine ite_eq_right fun hany => ?_
  obtain ⟨x, hx, hP⟩ := List.any_eq_true.1 hany
  rw [h x hx] at hP
  exact Bool.false_ne_true hP

end Own

end SafeAgents.Resp
