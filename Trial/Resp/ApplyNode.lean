import Trial.Resp.ApplyPlay

/-!
# Trial: every possible decision draw is a node of the tree view (task 4.2)

`nodeProb_treeView` gives a partial history for every node of the tree view.  This file proves the
converse for the draws of decision moves, which round 2 of the work left open:

* `NodeJoin`: every position of a part of a contracted node is a position of the whole, with the
  events that mark it (the converse of `NodeSplit`); `mkChance_join`, `mkAmbiguity_join`,
  `decision_join`, `unfoldNode_join`;
* `exists_node_of_draw`: if a history at a leaf passes through the draw of a decision move after
  the moves `k`, then some decision node with the label of the draw is marked by the partial
  history of this draw;
* `exists_node_of_possible`: the same for every draw of a decision move that has a probability
  that is not 0 in the closed model, for some pure profile and some resolution of ambiguity.
-/

namespace SafeAgents.Resp

/-! ### Positions of the parts -/

section Join

variable {K : Type} {Sg : Responsibility.Sig} {O α : Type}

/-- **every position of a part is a position of the whole**: for every entry `a ∈ xs` and every
position of the part `f a` there is a position of `t` with the same subtree, and an event that
marks the former and contains no outcome of the other parts marks the latter.  The converse of
`NodeSplit`.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `t`: the tree
* `xs`: the entries
* `f`: the part of an entry

The result is a proposition. -/
def NodeJoin (t : Responsibility.GTree Sg O K) (xs : List α)
    (f : α → Responsibility.GTree Sg O K) : Prop :=
  ∀ a ∈ xs, ∀ q' : Responsibility.Path (f a), ∃ q : Responsibility.Path t,
    q.subtree = q'.subtree ∧ ∀ P : O → Prop,
      (∀ b ∈ xs, b ≠ a → AllLeaves (fun o => ¬ P o) (f b)) → Marks P q' → Marks P q

/-- a position is carried along an equality of trees, and the events that mark it with it.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `t`, `t'`, `h`: two trees and the proof that they are equal
* `q`: a position of `t`

The result is a position `q'` of `t'` with the same subtree such that every event that marks `q`
marks `q'`. -/
theorem exists_path_of_eq_mp {t t' : Responsibility.GTree Sg O K} (h : t = t')
    (q : Responsibility.Path t) :
    ∃ q' : Responsibility.Path t', q'.subtree = q.subtree ∧
      ∀ P : O → Prop, Marks P q → Marks P q' := by
  subst h
  exact ⟨q, rfl, fun _ h => h⟩

/-- every position of a subtree of a contracted chance node is a position of the node.

* `K`, `[Zero K]`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`: the default tree
* `f`: the pair (weight, subtree) of an entry
* `xs`: the list

For a list `xs` without repetitions (the last unnamed argument), the result is
`NodeJoin (mkChance d (xs.map f)) xs (fun a => (f a).2)`. -/
theorem mkChance_join [Zero K] {d : Responsibility.GTree Sg O K}
    {f : α → K × Responsibility.GTree Sg O K} :
    ∀ xs : List α, xs.Nodup → NodeJoin (mkChance d (xs.map f)) xs (fun a => (f a).2)
  | [], _ => fun _ ha => nomatch ha
  | [a], _ => fun a' ha' q' => by
      obtain rfl := List.mem_singleton.1 ha'
      exact ⟨q', rfl, fun _ _ h => h⟩
  | a :: b :: l, hnd => by
      intro a' ha' q'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
      have hlt : ∀ j : Fin ((l.map f).length + 1 + 1), j.val < (a :: b :: l).length :=
        fun j => by simpa using j.isLt
      have heq : ∀ j : Fin ((l.map f).length + 1 + 1),
          (((a :: b :: l).map f).getD j.val (0, d)).2 =
            (f ((a :: b :: l)[j.val]'(hlt j))).2 := fun j => by
        rw [getD_map_eq f (0, d) _ _ (hlt j)]
      have hi' : i < (l.map f).length + 1 + 1 := by simpa using hi
      obtain ⟨q, hsub, hq⟩ := exists_path_of_eq_mp (heq ⟨i, hi'⟩).symm q'
      refine ⟨.cons (.chn (⟨i, hi'⟩ : Fin ((l.map f).length + 1 + 1))) q, hsub,
        fun P hoff hm => ⟨(hq P hm).1, fun j hj => ?_, (hq P hm).2⟩⟩
      show AllLeaves (fun o => ¬ P o) (((a :: b :: l).map f).getD j.val (0, d)).2
      rw [heq j]
      exact hoff _ (List.getElem_mem (hlt j)) fun h =>
        hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))

/-- every position of a subtree of a contracted ambiguity node is a position of the node.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`: the default tree
* `f`: the subtree of an entry
* `xs`: the list

For a list `xs` without repetitions (the last unnamed argument), the result is
`NodeJoin (mkAmbiguity d (xs.map f)) xs f`. -/
theorem mkAmbiguity_join {d : Responsibility.GTree Sg O K}
    {f : α → Responsibility.GTree Sg O K} :
    ∀ xs : List α, xs.Nodup → NodeJoin (mkAmbiguity d (xs.map f)) xs f
  | [], _ => fun _ ha => nomatch ha
  | [a], _ => fun a' ha' q' => by
      obtain rfl := List.mem_singleton.1 ha'
      exact ⟨q', rfl, fun _ _ h => h⟩
  | a :: b :: l, hnd => by
      intro a' ha' q'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
      have hlt : ∀ j : Fin ((l.map f).length + 1 + 1), j.val < (a :: b :: l).length :=
        fun j => by simpa using j.isLt
      have heq : ∀ j : Fin ((l.map f).length + 1 + 1),
          ((a :: b :: l).map f).getD j.val d =
            f ((a :: b :: l)[j.val]'(hlt j)) := fun j => getD_map_eq f d _ _ (hlt j)
      have hi' : i < (l.map f).length + 1 + 1 := by simpa using hi
      obtain ⟨q, hsub, hq⟩ := exists_path_of_eq_mp (heq ⟨i, hi'⟩).symm q'
      refine ⟨.cons (.amb (⟨i, hi'⟩ : Fin ((l.map f).length + 1 + 1))) q, hsub,
        fun P hoff hm => ⟨(hq P hm).1, fun j hj => ?_, (hq P hm).2⟩⟩
      show AllLeaves (fun o => ¬ P o) (((a :: b :: l).map f).getD j.val d)
      rw [heq j]
      exact hoff _ (List.getElem_mem (hlt j)) fun h =>
        hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))

/-- every position of a subtree of a decision node, whose actions have distinct entries, is a
position of the node.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `S`: the signature of the model, whose actions are the entries
* `d`: the default tree
* `f`: the tree of an action of the model
* `y`: the label of the node
* `o`: the action of the model for every action of the node
* `xs`: the list of these actions
* `ho`: the hypothesis that `o` gives an action in `xs` at every position
* `hsurj`: the hypothesis that `o` gives every action in `xs`
* `hinj`: the hypothesis that `o` gives distinct actions to distinct positions

The result is `NodeJoin` of the decision node for `xs` and `f`. -/
theorem decision_join {S : GameSig} {d : Responsibility.GTree Sg O K}
    {f : S.A → Responsibility.GTree Sg O K} (y : Sg.Y) (o : Sg.Act y → Option S.A)
    (xs : List S.A) (ho : ∀ i, ∃ a ∈ xs, o i = some a) (hsurj : ∀ a ∈ xs, ∃ i, o i = some a)
    (hinj : ∀ i j a, o i = some a → o j = some a → i = j) :
    NodeJoin (.decision y fun i => match o i with
      | some a => f a
      | none => d) xs f := by
  intro a ha q'
  have heq : ∀ (j : Sg.Act y) (a : S.A), o j = some a →
      (match o j with
        | some a => f a
        | none => d) = f a := fun j a h => by rw [h]
  obtain ⟨i, hi⟩ := hsurj a ha
  obtain ⟨q, hsub, hq⟩ := exists_path_of_eq_mp (heq i a hi).symm q'
  refine ⟨.cons (.dec i) q, hsub, fun P hoff hm => ⟨(hq P hm).1, fun j hj => ?_, (hq P hm).2⟩⟩
  obtain ⟨b, hb, hjb⟩ := ho j
  show AllLeaves (fun o => ¬ P o) (match o j with
    | some a => f a
    | none => d)
  rw [heq j b hjb]
  exact hoff b hb fun h => hj (hinj j i a (h ▸ hjb) hi)

end Join

/-! ### The nodes of the unfolding -/

section Nodes

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

omit [LinearOrder K] in
/-- every history in the part after an action begins with the action.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`, `a`: as in `unfoldAfter`
* `hland`: the hypothesis that the landing law has mass one

The result is that every outcome of `unfoldAfter … a` begins with `h` and a move with the draw
`(e, y)` and the action `a`. -/
theorem unfoldAfter_acted (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X) (a : S.A)
    (hland : (G.land e y a).mass = 1) :
    AllLeaves (PartHist.acted h e y a).IsPrefix (unfoldAfter G opened π occ n h x e y a) := by
  refine mkChance_allLeaves_of_ne_nil _ (by simpa using (normal_entries_ok hland).1)
    fun p hp => ?_
  obtain ⟨xw, -, rfl⟩ := List.mem_map.1 hp
  exact fun q o hq => ⟨_, unfold_leaves_prefix G opened π occ n _ _ q o hq, rfl, rfl, rfl⟩

omit [LinearOrder K] in
/-- the part after the draw of a decision move is a decision node with the label of the draw.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `hdec`: the hypothesis that the draw `(e, y)` is one of a decision move of an opened mover
* `hl`: the hypothesis that its label is in `occ`

The result is `(unfoldNode … e y).label? = some (label e y)`. -/
theorem unfoldNode_label (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X)
    (hdec : G.isDecision opened e y = true) (hl : G.label e y ∈ occ) :
    (unfoldNode G opened π occ n h x e y).label? = some ⟨G.label e y, hl⟩ := by
  have hk : S.kind (S.owner e) = Kind.player := by
    simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hdec
    exact hdec.1.2
  unfold unfoldNode
  rw [hk]
  dsimp only
  rw [ite_eq_left hdec, dite_eq_left hl]
  rfl

/-- **the parts after a draw are positions of the node**: the node of the mover has the outcomes
of the parts after some actions of the menu, and every position of such a part is a position of
the node.  The counterpart of `unfoldNode_parts` for `NodeJoin`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `hmenu`, `hnd`: the hypotheses that the menu at the draw is not empty and has no repetitions
* `hocc`: the hypothesis that the label of a decision move is in `occ`
* `hπ`: the hypothesis that `π` is a policy

The result is a list `as` of actions of the menu for which the two statements hold. -/
theorem unfoldNode_join (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X)
    (hmenu : G.menuAt e y ≠ []) (hnd : (G.menuAt e y).Nodup)
    (hocc : G.isDecision opened e y = true → G.label e y ∈ occ) (hπ : π.IsPolicy) :
    ∃ as : List S.A, (∀ a ∈ as, a ∈ G.menuAt e y) ∧
      (∀ P : List (Move S X) → Prop,
        (∀ a ∈ as, AllLeaves P (unfoldAfter G opened π occ n h x e y a)) →
          AllLeaves P (unfoldNode G opened π occ n h x e y)) ∧
      NodeJoin (unfoldNode G opened π occ n h x e y) as (unfoldAfter G opened π occ n h x e y) := by
  have hpos : 0 < (G.menuAt e y).length := List.length_pos_iff.2 hmenu
  have hamb : ∀ as : List S.A, as ≠ [] → as.Nodup →
      (∀ P : List (Move S X) → Prop,
        (∀ a ∈ as, AllLeaves P (unfoldAfter G opened π occ n h x e y a)) →
          AllLeaves P (mkAmbiguity (.outcome h) (as.map (unfoldAfter G opened π occ n h x e y)))) ∧
        NodeJoin (mkAmbiguity (.outcome h) (as.map (unfoldAfter G opened π occ n h x e y))) as
          (unfoldAfter G opened π occ n h x e y) := by
    intro as hne hnd
    refine ⟨fun P hP => ?_, mkAmbiguity_join as hnd⟩
    refine mkAmbiguity_allLeaves_of_ne_nil _ (by simpa using hne) fun t ht => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact hP a ha
  have h1ne : (G.menuAt e y).take 1 ≠ [] := by
    rw [ne_eq, List.take_eq_nil_iff]
    simp [hmenu]
  have h1nd : ((G.menuAt e y).take 1).Nodup := hnd.sublist (List.take_sublist _ _)
  unfold unfoldNode
  split
  · exact ⟨_, fun _ h => h, hamb _ hmenu hnd⟩
  · exact ⟨_, fun _ h => List.mem_of_mem_take h, hamb _ h1ne h1nd⟩
  · split
    · rename_i hdec
      have hl := hocc hdec
      rw [dite_eq_left hl]
      have hlen : (G.menuAt e y).length - 1 + 1 = (G.menuAt e y).length := Nat.sub_add_cancel hpos
      have hlt : ∀ i : (treeSig S occ).Act ⟨G.label e y, hl⟩, i.val < (G.menuAt e y).length :=
        fun i => lt_of_lt_of_eq i.isLt hlen
      have ho : ∀ i : (treeSig S occ).Act ⟨G.label e y, hl⟩,
          ∃ a ∈ G.menuAt e y, (G.menuAt e y)[i.val]? = some a := fun i =>
        ⟨_, List.getElem_mem (hlt i), List.getElem?_eq_getElem (hlt i)⟩
      refine ⟨G.menuAt e y, fun _ h => h, fun P hP => ?_, ?_⟩
      · refine decision_allLeaves fun i => ?_
        obtain ⟨a, ha, hia⟩ := ho i
        rw [hia]
        exact hP a ha
      · refine decision_join (Sg := treeSig S occ) _ _ _ ho (fun a ha => ?_) fun i j a hi hj => ?_
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          exact ⟨(⟨i, lt_of_lt_of_eq hi hlen.symm⟩ : Fin ((G.menuAt e y).length - 1 + 1)),
            List.getElem?_eq_getElem hi⟩
        · exact Fin.ext ((List.Nodup.getElem?_inj (hlt i) hnd).1 (hi.trans hj.symm))
    · split
      · exact ⟨_, fun _ h => List.mem_of_mem_take h, hamb _ h1ne h1nd⟩
      · have hprob := hπ.prob e (G.infoAt e y) hmenu
        obtain ⟨hne, hnd'⟩ := normal_entries_ok hprob.2
        refine ⟨(π e (G.infoAt e y)).normal.entries.map Prod.fst, fun a ha => ?_,
          fun P hP => ?_, fun a ha q' => ?_⟩
        · obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 ha
          exact hπ.onMenu _ _ _ (charges_of_mem_normal haw)
        · refine mkChance_allLeaves_of_ne_nil _ (by simpa using hne) fun p hp => ?_
          obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 hp
          exact hP aw.1 (List.mem_map_of_mem haw)
        · obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 ha
          obtain ⟨q, hsub, hq⟩ := mkChance_join (d := .outcome h) (f := fun aw : S.A × K =>
            (aw.2, unfoldAfter G opened π occ n h x e y aw.1)) _ hnd' aw haw q'
          refine ⟨q, hsub, fun P hoff hm => hq P (fun bw hbw hne' => ?_) hm⟩
          exact hoff bw.1 (List.mem_map_of_mem hbw) fun h => hne' (normal_entries_inj hbw haw h)

/-- **every draw of a decision move on a play is a node** of the unfolding: if a history `H` at a
leaf continues the moves `k` with a decision move `m`, then a decision node with the label of `m`
is marked by the partial history that ends with the draw of `m`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `n`, `h`, `x`: the fuel, the history before the state and the state
* bound in the statement: a position of the unfolding and a history
* and: the moves before the draw and the move

Its unnamed arguments are, in order, the hypothesis that `occ` contains the label of every
decision move on a history from `x` of at most `n` moves, and the hypotheses that `H` is the
outcome at `q₀`, that `H` begins with `k ++ [m]`, that `k` begins with `h`, and that `m` is a
decision move of an opened mover.  The result is a position `q` of the unfolding whose node has the
label of `m` and is marked by `PartHist.drawn k m.e m.y`. -/
theorem exists_node_of_draw (hG : G.WF) (hπ : π.IsPolicy) :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X),
      (∀ h', G.IsHistory x h' → h'.length ≤ n → ∀ l ∈ G.decisionLabels opened h', l ∈ occ) →
      ∀ (q₀ : Responsibility.Path (unfold G opened π occ n h x)) (H : List (Move S X)),
        q₀.outcome? = some H → ∀ (k : List (Move S X)) (m : Move S X), k ++ [m] <+: H →
          h <+: k → G.isDecision opened m.e m.y = true →
            ∃ q : Responsibility.Path (unfold G opened π occ n h x),
              (∃ l, q.subtree.label? = some l ∧ l.1 = G.label m.e m.y) ∧
                Marks (PartHist.drawn k m.e m.y).IsPrefix q := by
  have hstop : ∀ (h H k : List (Move S X)) (m : Move S X), H = h → k ++ [m] <+: H →
      h <+: k → False := by
    intro h H k m h1 hpre hk
    have h2 := hpre.length_le
    have h3 := hk.length_le
    rw [h1, List.length_append, List.length_singleton] at h2
    omega
  intro n
  induction n with
  | zero =>
      intro h x _ q₀ H hq₀ k m hpre hk _
      exact (hstop h H k m (allLeaves_outcome (P := fun o => o = h) rfl q₀ H hq₀) hpre hk).elim
  | succ n ih =>
      intro h x hocc q₀ H hq₀ k m hpre hk hdec
      by_cases ht : G.isTerminal x = true
      · have hnil : (G.pre x).normal.entries = [] := by
          have : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          simp [FinDist.normal, FinDist.support, this]
        have hun : AllLeaves (fun o => o = h) (unfold G opened π occ (n + 1) h x) := by
          rw [unfold_succ, hnil]
          exact allLeaves_outcome rfl
        exact (hstop h H k m (hun q₀ H hq₀) hpre hk).elim
      have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      obtain ⟨hne, hnd⟩ := normal_entries_ok hmass
      -- the labels of the draws at `x`
      have hlab : ∀ p, (G.pre x).Charges p → G.isDecision opened p.1 p.2 = true →
          G.label p.1 p.2 ∈ occ := fun p hp hd => by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
        obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x p hp a ha).2
        refine hocc [⟨x, p.1, p.2, a, x'⟩] ⟨rfl, ⟨hp, ha, hx'⟩, trivial⟩ (by simp) _ ?_
        rw [decisionLabels_cons_of G opened _ _ hd]
        exact List.mem_cons_self
      -- the parts after the draws
      have hnode := fun p (hp : (G.pre x).Charges p) =>
        unfoldNode_join G opened π occ n h x p.1 p.2 (hG.menu_ok x p hp).1 (hG.menu_ok x p hp).2
          (hlab p hp) hπ
      have hdrawn : ∀ p, (G.pre x).Charges p → AllLeaves (PartHist.drawn h p.1 p.2).IsPrefix
          (unfoldNode G opened π occ n h x p.1 p.2) := fun p hp => by
        obtain ⟨as, has, hl, -⟩ := hnode p hp
        refine hl _ fun a ha q o hq => ?_
        obtain ⟨m', hm', he, hy, -⟩ := unfoldAfter_acted G opened π occ n h x p.1 p.2 a
          (hG.land_prob x p hp a (has a ha)).2 q o hq
        exact ⟨m', hm', he, hy⟩
      -- the parts on the way to the leaf
      obtain ⟨pw, hpw, q₁, hq₁⟩ : ∃ pw ∈ (G.pre x).normal.entries,
          ∃ q₁ : Responsibility.Path (unfoldNode G opened π occ n h x pw.1.1 pw.1.2),
            q₁.outcome? = some H := by
        have hall : AllLeaves (fun o => ∃ pw ∈ (G.pre x).normal.entries,
            ∃ q₁ : Responsibility.Path (unfoldNode G opened π occ n h x pw.1.1 pw.1.2),
              q₁.outcome? = some o) (unfold G opened π occ (n + 1) h x) := by
          rw [unfold_succ]
          refine mkChance_allLeaves_of_ne_nil _ (by simpa using hne) fun p hp => ?_
          obtain ⟨pw, hpw, rfl⟩ := List.mem_map.1 hp
          exact fun q o ho => ⟨pw, hpw, q, ho⟩
        exact hall q₀ H hq₀
      have hp := charges_of_mem_normal hpw
      obtain ⟨as, has, hleaf, hjoin⟩ := hnode pw.1 hp
      obtain ⟨a, ha, q₂, hq₂⟩ : ∃ a ∈ as,
          ∃ q₂ : Responsibility.Path (unfoldAfter G opened π occ n h x pw.1.1 pw.1.2 a),
            q₂.outcome? = some H :=
        hleaf (fun o => ∃ a ∈ as,
          ∃ q₂ : Responsibility.Path (unfoldAfter G opened π occ n h x pw.1.1 pw.1.2 a),
            q₂.outcome? = some o) (fun a ha q o ho => ⟨a, ha, q, ho⟩) q₁ H hq₁
      have hland := hG.land_prob x pw.1 hp a (has a ha)
      obtain ⟨hne', hnd'⟩ := normal_entries_ok hland.2
      obtain ⟨xw, hxw, q₃, hq₃⟩ : ∃ xw ∈ (G.land pw.1.1 pw.1.2 a).normal.entries,
          ∃ q₃ : Responsibility.Path
            (unfold G opened π occ n (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1),
            q₃.outcome? = some H := by
        have hall : AllLeaves (fun o => ∃ xw ∈ (G.land pw.1.1 pw.1.2 a).normal.entries,
            ∃ q₃ : Responsibility.Path
              (unfold G opened π occ n (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1),
              q₃.outcome? = some o) (unfoldAfter G opened π occ n h x pw.1.1 pw.1.2 a) := by
          refine mkChance_allLeaves_of_ne_nil _ (by simpa using hne') fun p hp => ?_
          obtain ⟨xw, hxw, rfl⟩ := List.mem_map.1 hp
          exact fun q o ho => ⟨xw, hxw, q, ho⟩
        exact hall q₂ H hq₂
      have hH₀ := unfold_leaves_prefix G opened π occ n _ _ q₃ H hq₃
      -- an event below the draw is marked in the whole tree
      have h₁ : ∀ (P : List (Move S X) → Prop),
          (∀ H, P H → (PartHist.drawn h pw.1.1 pw.1.2).IsPrefix H) →
            ∀ q' : Responsibility.Path (unfoldNode G opened π occ n h x pw.1.1 pw.1.2),
              Marks P q' → ∃ q : Responsibility.Path (unfold G opened π occ (n + 1) h x),
                q.subtree = q'.subtree ∧ Marks P q := by
        intro P hP q' hm
        obtain ⟨q, hsub, hq⟩ := mkChance_join (d := .outcome h) (f := fun pw : (S.E × X) × K =>
          (pw.2, unfoldNode G opened π occ n h x pw.1.1 pw.1.2)) _ hnd pw hpw q'
        refine ⟨q, hsub, hq P (fun pw' hpw' hne' r o ho hPo => hne' ?_) hm⟩
        obtain ⟨m₁, hm₁, he, hy⟩ := hP o hPo
        obtain ⟨m₂, hm₂, he', hy'⟩ := hdrawn pw'.1 (charges_of_mem_normal hpw') r o ho
        obtain rfl := snoc_prefix_unique hm₁ hm₂
        exact normal_entries_inj hpw' hpw (Prod.ext (he'.symm.trans he) (hy'.symm.trans hy))
      rcases hk with ⟨t, rfl⟩
      cases t with
      | nil =>
          -- the draw is the next one
          rw [List.append_nil] at hpre ⊢
          obtain rfl := snoc_prefix_unique hpre hH₀
          have hl := hlab pw.1 hp hdec
          obtain ⟨q, hsub, hq⟩ := h₁ (PartHist.drawn h pw.1.1 pw.1.2).IsPrefix (fun _ hH => hH)
            .here ⟨hdrawn pw.1 hp, trivial⟩
          refine ⟨q, ⟨⟨G.label pw.1.1 pw.1.2, hl⟩, ?_, rfl⟩, hq⟩
          rw [hsub]
          exact unfoldNode_label G opened π occ n h x _ _ hdec hl
      | cons m₀ t =>
          -- the draw comes after the next move
          have hk₀ : h ++ [m₀] <+: h ++ m₀ :: t := ⟨t, by simp⟩
          obtain rfl := snoc_prefix_unique ((hk₀.trans (List.prefix_append _ _)).trans hpre) hH₀
          have hm₀ : G.IsMove ⟨x, pw.1.1, pw.1.2, a, xw.1⟩ :=
            ⟨hp, has a ha, charges_of_mem_normal hxw⟩
          obtain ⟨q', ⟨l, hl, hl'⟩, hm'⟩ := ih _ _ (fun h' hh' hn l hl =>
            hocc (⟨x, pw.1.1, pw.1.2, a, xw.1⟩ :: h') ⟨rfl, hm₀, hh'⟩ (by simpa using hn) l
              (mem_decisionLabels_cons G opened _ hl)) q₃ H hq₃ _ m hpre hk₀ hdec
          have hP : ∀ o, (PartHist.drawn (h ++ ⟨x, pw.1.1, pw.1.2, a, xw.1⟩ :: t) m.e
              m.y).IsPrefix o → h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩] <+: o := fun o ⟨m', hm', _⟩ =>
            hk₀.trans (prefix_of_snoc hm')
          obtain ⟨q'', hsub₃, hq₃'⟩ := mkChance_join (d := .outcome h) (f := fun xw : X × K =>
            (xw.2, unfold G opened π occ n (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)) _ hnd' xw
              hxw q'
          obtain ⟨q₂', hsub₂, hq₂'⟩ := hjoin a ha q''
          have hm₂ : Marks (PartHist.drawn (h ++ ⟨x, pw.1.1, pw.1.2, a, xw.1⟩ :: t) m.e
              m.y).IsPrefix q₂' := by
            refine hq₂' _ (fun b hb hne' r o ho hPo => hne' ?_)
              (hq₃' _ (fun xw' hxw' hne' r o ho hPo => hne' ?_) hm')
            · obtain ⟨m₂, hm₂, -, -, hb₂⟩ := unfoldAfter_acted G opened π occ n h x _ _ b
                (hG.land_prob x pw.1 hp b (has b hb)).2 r o ho
              obtain rfl := snoc_prefix_unique (hP o hPo) hm₂
              exact hb₂.symm
            · have h2 := snoc_prefix_unique (hP o hPo)
                (unfold_leaves_prefix G opened π occ n _ _ r o ho)
              exact normal_entries_inj hxw' hxw (congrArg Move.dst h2).symm
          obtain ⟨q, hsub₁, hq₁'⟩ := h₁ _ (fun o ho => ⟨_, hP o ho, rfl, rfl⟩) q₂' hm₂
          exact ⟨q, ⟨l, (congrArg Responsibility.GTree.label?
            (hsub₁.trans (hsub₂.trans hsub₃))).trans hl, hl'⟩, hq₁'⟩

end Nodes

/-! ### The nodes of the tree view -/

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)

/-- **every possible draw of a decision move is a node of the tree view** (task 4.1, the converse
of `nodeProb_treeView` for decision draws): if after the moves `k` the draw `(e, y)` of a decision
move has a probability that is not 0 in the closed model, for some pure profile and some
resolution of ambiguity, then a decision node of the view with the label of the draw is marked by
the partial history that ends with it.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `k`: the moves before the draw
* `e`, `y`: the draw, an event type and a pre-event state
* `hdec`: the hypothesis that the draw is one of a decision move of an opened mover
* `κ`: a pure profile of the opened movers
* `ρ`: a resolution of ambiguity per history
* `h0`: the hypothesis that the histories that begin with `k` and this draw have a probability
  that is not 0 under `κ` and `ρ`

The result is a position `q` of the view whose node is a decision node with the label
`G.label e y`, and which is marked by `PartHist.drawn k e y`. -/
theorem exists_node_of_possible (hG : G.WF) (hπ : π.IsPolicy) (k : List (Move S X)) (e : S.E)
    (y : X) (hdec : G.isDecision opened e y = true)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (h0 : closedLike G opened π (occLabels G opened x₀) κ (PartHist.drawn k e y).IsPrefix ρ
      (G.rank x₀) [] x₀ ≠ 0) :
    ∃ q : Responsibility.Path (treeView G opened π x₀),
      (∃ l, q.subtree.label? = some l ∧ l.1 = G.label e y) ∧
        Marks (PartHist.drawn k e y).IsPrefix q := by
  obtain ⟨H, q₀, ⟨m, hm, rfl, rfl⟩, hq₀⟩ :=
    exists_leaf_of_closedLike G opened π x₀ hG hπ _ κ ρ h0
  exact exists_node_of_draw G opened π _ hG hπ _ _ _ (fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩) q₀ H hq₀ k m hm (List.nil_prefix) hdec

end View

end SafeAgents.Resp
