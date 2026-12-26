import SafeAgents.Resp.UnfoldMark
import SafeAgents.Resp.UnfoldLike

/-!
# Partial histories and the parts of one move of the unfolding (task 4.1)

Tools for `SafeAgents/Resp/UnfoldReach.lean`:

* `PartHist`, `PartHist.IsPrefix`: a partial history (some complete moves, then possibly the next
  draw, then possibly the action at that draw) and the histories that begin with it;
* `mkChance_chanceOne`, `mkAmbiguity_chanceOne`: total weight one at contracted nodes;
* `unfold_leaves_prefix`: every outcome of the unfolding from `h` begins with `h`;
* `unfoldAfter_parts`, `unfoldNode_parts`: the part after an action and the part after a draw are
  made of their roots and of disjoint parts, with total weights one.
-/

namespace SafeAgents.Resp

/-! ### Partial histories -/

/-- **A partial history**: what has happened when the play is at a node of the unfolding.

* `S`: the signature
* `X`: the states

The result is the type with the three cases below. -/
inductive PartHist (S : GameSig) (X : Type) : Type
  /-- complete moves, the next draw not yet made

  * `h`: the moves made -/
  | moves (h : List (Move S X))
  /-- complete moves and the next draw, the action not yet taken

  * `h`: the moves made
  * `e`, `y`: the draw, an event type and a pre-event state -/
  | drawn (h : List (Move S X)) (e : S.E) (y : X)
  /-- complete moves, the next draw and the action, the landing state not yet drawn

  * `h`: the moves made
  * `e`, `y`: the draw, an event type and a pre-event state
  * `a`: the action -/
  | acted (h : List (Move S X)) (e : S.E) (y : X) (a : S.A)

section PartHist

variable {S : GameSig} {X : Type}

/-- **the histories that begin with a partial history**.

* `S`, `X`: the signature and the states

Applied to a partial history `s` and a history `H` (the unnamed arguments), the result is the
proposition that `H` begins with the moves of `s` and that its next move has the draw and the
action of `s`, as far as `s` fixes them. -/
def PartHist.IsPrefix : PartHist S X → List (Move S X) → Prop
  | .moves h, H => h <+: H
  | .drawn h e y, H => ∃ m : Move S X, h ++ [m] <+: H ∧ m.e = e ∧ m.y = y
  | .acted h e y a, H => ∃ m : Move S X, h ++ [m] <+: H ∧ m.e = e ∧ m.y = y ∧ m.a = a

/-- it is decidable whether a history begins with a partial history.

* `S`, `X`: the signature and the states
* `[DecidableEq X]`: the equality test of states
* `s`: the partial history

The result is a decision of `s.IsPrefix`. -/
instance [DecidableEq X] (s : PartHist S X) : DecidablePred s.IsPrefix := fun H =>
  match s with
  | .moves h => inferInstanceAs (Decidable (h <+: H))
  | .drawn h e y =>
      decidable_of_iff (∃ m ∈ H, h ++ [m] <+: H ∧ m.e = e ∧ m.y = y)
        ⟨fun ⟨m, _, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, hm.1.subset (by simp), hm⟩⟩
  | .acted h e y a =>
      decidable_of_iff (∃ m ∈ H, h ++ [m] <+: H ∧ m.e = e ∧ m.y = y ∧ m.a = a)
        ⟨fun ⟨m, _, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, hm.1.subset (by simp), hm⟩⟩

/-- the move after a common beginning is determined by the history.

* `S`, `X`: the signature and the states
* `h`: the common beginning
* `m`, `m'`: two moves
* `H`: the history
* `h1`, `h2`: the hypotheses that `H` begins with `h ++ [m]` and with `h ++ [m']`

The result is `m = m'`. -/
theorem snoc_prefix_unique {h H : List (Move S X)} {m m' : Move S X} (h1 : h ++ [m] <+: H)
    (h2 : h ++ [m'] <+: H) : m = m' := by
  obtain ⟨t, rfl⟩ := h1
  obtain ⟨t', ht⟩ := h2
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.nil_append, List.cons.injEq] at ht
  exact ht.1.symm

/-- a history that begins with `h ++ [m]` begins with `h`.

* `S`, `X`: the signature and the states
* `h`, `m`, `H`: the beginning, a move and the history
* `h1`: the hypothesis that `H` begins with `h ++ [m]`

The result is `h <+: H`. -/
theorem prefix_of_snoc {h H : List (Move S X)} {m : Move S X} (h1 : h ++ [m] <+: H) : h <+: H :=
  (List.prefix_append h [m]).trans h1

end PartHist

/-! ### Total weights of contracted nodes -/

section ChanceOne

variable {K : Type} [Field K] {Sg : Responsibility.Sig} {O : Type}

/-- a contracted chance node whose weights sum to one keeps `ChanceOne`.

* `K`, `[Field K]`, `Sg`, `O`: the scalars, their arithmetic, the tree signature, the outcomes
* `d`: the default tree
* `l`: the list

For a list `l` of (weight, subtree) pairs whose subtrees satisfy `ChanceOne` and whose weights
sum to one (the unnamed arguments), the result is `ChanceOne (mkChance d l)`. -/
theorem mkChance_chanceOne {d : Responsibility.GTree Sg O K} :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, ChanceOne p.2) →
      (l.map Prod.fst).sum = 1 → ChanceOne (mkChance d l)
  | [], _, h => by simp at h
  | [p], h, _ => h p List.mem_cons_self
  | p :: q :: l, h, hs => by
      have hget : ∀ i : Fin (l.length + 1 + 1),
          (p :: q :: l).getD i.val (0, d) = (p :: q :: l)[i.val]'(by simpa using i.isLt) :=
        fun i => by simpa using getD_map_eq id (0, d) (p :: q :: l) i.val (by simpa using i.isLt)
      refine ⟨?_, fun i => ?_⟩
      · refine Eq.trans (sum_finRange_eq (p :: q :: l) _ (by simp) _ Prod.fst fun i hi => ?_) hs
        exact congrArg Prod.fst (hget i)
      · show ChanceOne ((p :: q :: l).getD i.val (0, d)).2
        rw [hget i]
        exact h _ (List.getElem_mem _)

/-- a contracted ambiguity node keeps `ChanceOne`.

* `K`, `[Field K]`, `Sg`, `O`: the scalars, their arithmetic, the tree signature, the outcomes
* `d`: the default tree
* `l`: the list

For a list `l` of trees with `ChanceOne` that is not empty (the unnamed arguments), the result is
`ChanceOne (mkAmbiguity d l)`. -/
theorem mkAmbiguity_chanceOne {d : Responsibility.GTree Sg O K} :
    ∀ l : List (Responsibility.GTree Sg O K), l ≠ [] → (∀ t ∈ l, ChanceOne t) →
      ChanceOne (mkAmbiguity d l)
  | [], h, _ => absurd rfl h
  | [t], _, h => h t List.mem_cons_self
  | t :: u :: l, _, h => fun i => by
      show ChanceOne ((t :: u :: l).getD i.val d)
      have hget : (t :: u :: l).getD i.val d = (t :: u :: l)[i.val]'(by simpa using i.isLt) := by
        simpa using getD_map_eq id d (t :: u :: l) i.val (by simpa using i.isLt)
      rw [hget]
      exact h _ (List.getElem_mem _)

end ChanceOne

/-! ### The parts of one move of the unfolding -/

section Parts

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

omit [LinearOrder K] in
/-- an entry of the canonical form is determined by its point.

* `K`, `[Field K]`, `[DecidableEq K]`: the scalars, their arithmetic and equality test
* `α`, `[DecidableEq α]`: the points and their equality test
* `d`: the weighted list
* `p`, `p'`, `hp`, `hp'`: two entries of `d.normal`
* `h`: the hypothesis that they have the same point

The result is `p = p'`. -/
theorem normal_entries_inj {α : Type} [DecidableEq α] {d : FinDist K α} {p p' : α × K}
    (hp : p ∈ d.normal.entries) (hp' : p' ∈ d.normal.entries) (h : p.1 = p'.1) : p = p' := by
  simp only [FinDist.normal, List.mem_map] at hp hp'
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨b, -, rfl⟩ := hp'
  simp only at h
  rw [h]

omit [LinearOrder K] in
/-- the canonical form of a weighted list of mass one has no repeated entry and is not empty.

* `K`, `[Field K]`, `[DecidableEq K]`: the scalars, their arithmetic and equality test
* `α`, `[DecidableEq α]`: the points and their equality test
* `d`, `h`: the weighted list and the hypothesis that its mass is one

The result is `d.normal.entries ≠ [] ∧ d.normal.entries.Nodup`. -/
theorem normal_entries_ok {α : Type} [DecidableEq α] {d : FinDist K α} (h : d.mass = 1) :
    d.normal.entries ≠ [] ∧ d.normal.entries.Nodup := by
  obtain ⟨a, ha⟩ := exists_charges_of_mass h
  exact ⟨normal_ne_nil_of_charges ha,
    (List.nodup_dedup d.support).map fun _ _ h => congrArg Prod.fst h⟩

omit [LinearOrder K] in
/-- every outcome of the unfolding from the history `h` begins with `h`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`: the fuel
* `h`: the history so far
* `x`: the state

For a fuel `n`, a history `h` and a state `x` (the unnamed arguments), the result is
`AllLeaves (h <+: ·) (unfold G opened π occ n h x)`. -/
theorem unfold_leaves_prefix : ∀ (n : ℕ) (h : List (Move S X)) (x : X),
    AllLeaves (fun H => h <+: H) (unfold G opened π occ n h x)
  | 0, h, _ => allLeaves_outcome (List.prefix_refl h)
  | n + 1, h, x => by
      have hd : AllLeaves (fun H => h <+: H) (Responsibility.GTree.outcome h :
          Responsibility.GTree (treeSig S occ) (List (Move S X)) K) :=
        allLeaves_outcome (List.prefix_refl h)
      have hafter : ∀ (e : S.E) (y : X) (a : S.A),
          AllLeaves (fun H => h <+: H) (unfoldAfter G opened π occ n h x e y a) := by
        intro e y a
        refine mkChance_allLeaves hd _ fun p hp => ?_
        obtain ⟨xw, -, rfl⟩ := List.mem_map.1 hp
        exact fun q o hq => prefix_of_snoc (unfold_leaves_prefix n _ _ q o hq)
      rw [unfold_succ]
      refine mkChance_allLeaves hd _ fun p hp => ?_
      obtain ⟨pw, -, rfl⟩ := List.mem_map.1 hp
      show AllLeaves _ (unfoldNode G opened π occ n h x pw.1.1 pw.1.2)
      have hamb : ∀ as : List S.A, AllLeaves (fun H => h <+: H) (mkAmbiguity (.outcome h)
          (as.map (unfoldAfter G opened π occ n h x pw.1.1 pw.1.2))) := fun as => by
        refine mkAmbiguity_allLeaves hd _ fun t ht => ?_
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
        exact hafter _ _ a
      unfold unfoldNode
      split
      · exact hamb _
      · exact hamb _
      · split
        · split
          · refine decision_allLeaves fun i => ?_
            split
            · exact hafter _ _ _
            · exact hd
          · exact hd
        · split
          · exact hamb _
          · refine mkChance_allLeaves hd _ fun p hp => ?_
            obtain ⟨aw, -, rfl⟩ := List.mem_map.1 hp
            exact hafter _ _ aw.1

omit [LinearOrder K] in
/-- **the part after an action**: it is made of its root and of the unfoldings after the landing
states, its outcomes begin with the action, and its total weights are one.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`, `a`: as in `unfoldAfter`
* `hland`: the hypothesis that the landing law has mass one
* `ih`: the hypothesis `ChanceOne` for the unfoldings after the landing states

The result is the conjunction of the three statements. -/
theorem unfoldAfter_parts (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X) (a : S.A)
    (hland : (G.land e y a).mass = 1)
    (ih : ∀ x', (G.land e y a).Charges x' →
      ChanceOne (unfold G opened π occ n (h ++ [⟨x, e, y, a, x'⟩]) x')) :
    ChanceOne (unfoldAfter G opened π occ n h x e y a) ∧
      AllLeaves (PartHist.acted h e y a).IsPrefix (unfoldAfter G opened π occ n h x e y a) ∧
      NodeSplit (unfoldAfter G opened π occ n h x e y a) (G.land e y a).normal.entries
        (fun xw => unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1) none := by
  obtain ⟨hne, hnd⟩ := normal_entries_ok hland
  refine ⟨mkChance_chanceOne _ (fun p hp => ?_) ?_,
    mkChance_allLeaves_of_ne_nil _ (by simpa using hne) fun p hp => ?_,
    mkChance_split (f := fun xw : X × K =>
      (xw.2, unfold G opened π occ n (h ++ [(⟨x, e, y, a, xw.1⟩ : Move S X)]) xw.1)) _ hne hnd⟩
  · obtain ⟨xw, hxw, rfl⟩ := List.mem_map.1 hp
    exact ih xw.1 (charges_of_mem_normal hxw)
  · rw [List.map_map]
    exact (normal_sum _).trans hland
  · obtain ⟨xw, -, rfl⟩ := List.mem_map.1 hp
    exact fun q o hq => ⟨_, unfold_leaves_prefix G opened π occ n _ _ q o hq, rfl, rfl, rfl⟩

/-- **the part after a draw**: it is made of its root and of the parts after some actions of the
menu, and it inherits their outcomes and their total weights.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `hmenu`, `hnd`: the hypotheses that the menu at the draw is not empty and has no repetitions
* `hocc`: the hypothesis that the label of a decision move is in `occ`
* `hπ`: the hypothesis that `π` is a policy

The result is a list `as` of actions of the menu (all of them at a decision or ambiguity node,
the first at a forced move, those of non-zero weight for a closed player) and the label `L` of the
root (the label of the draw at a decision move, else `none`) for which the three statements
hold. -/
theorem unfoldNode_parts (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X)
    (hmenu : G.menuAt e y ≠ []) (hnd : (G.menuAt e y).Nodup)
    (hocc : G.isDecision opened e y = true → G.label e y ∈ occ) (hπ : π.IsPolicy) :
    ∃ (as : List S.A) (L : Option (treeSig S occ).Y), (∀ a ∈ as, a ∈ G.menuAt e y) ∧
      (∀ l, L = some l → G.isDecision opened e y = true ∧ G.label e y = l.1) ∧
      NodeSplit (unfoldNode G opened π occ n h x e y) as (unfoldAfter G opened π occ n h x e y)
        L ∧
      (∀ P : List (Move S X) → Prop,
        (∀ a ∈ as, AllLeaves P (unfoldAfter G opened π occ n h x e y a)) →
          AllLeaves P (unfoldNode G opened π occ n h x e y)) ∧
      ((∀ a ∈ as, ChanceOne (unfoldAfter G opened π occ n h x e y a)) →
        ChanceOne (unfoldNode G opened π occ n h x e y)) := by
  have hpos : 0 < (G.menuAt e y).length := List.length_pos_iff.2 hmenu
  -- the statement for an ambiguity node over a list of actions
  have hamb : ∀ as : List S.A, as ≠ [] → as.Nodup →
      (∀ l : (treeSig S occ).Y, none = some l →
          G.isDecision opened e y = true ∧ G.label e y = l.1) ∧
        NodeSplit (mkAmbiguity (.outcome h) (as.map (unfoldAfter G opened π occ n h x e y))) as
          (unfoldAfter G opened π occ n h x e y) none ∧
        (∀ P : List (Move S X) → Prop,
          (∀ a ∈ as, AllLeaves P (unfoldAfter G opened π occ n h x e y a)) →
            AllLeaves P
              (mkAmbiguity (.outcome h) (as.map (unfoldAfter G opened π occ n h x e y)))) ∧
        ((∀ a ∈ as, ChanceOne (unfoldAfter G opened π occ n h x e y a)) →
          ChanceOne
            (mkAmbiguity (.outcome h) (as.map (unfoldAfter G opened π occ n h x e y)))) := by
    intro as hne hnd
    refine ⟨fun _ hl => (nomatch hl), mkAmbiguity_split as hne hnd, fun P hP => ?_,
      fun hP => ?_⟩
    · refine mkAmbiguity_allLeaves_of_ne_nil _ (by simpa using hne) fun t ht => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact hP a ha
    · refine mkAmbiguity_chanceOne _ (by simpa using hne) fun t ht => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact hP a ha
  have h1ne : (G.menuAt e y).take 1 ≠ [] := by
    rw [ne_eq, List.take_eq_nil_iff]
    simp [hmenu]
  have h1nd : ((G.menuAt e y).take 1).Nodup := hnd.sublist (List.take_sublist _ _)
  unfold unfoldNode
  split
  · exact ⟨_, none, fun _ h => h, hamb _ hmenu hnd⟩
  · exact ⟨_, none, fun _ h => List.mem_of_mem_take h, hamb _ h1ne h1nd⟩
  · split
    · rename_i hdec
      have hl := hocc hdec
      rw [dite_eq_left hl]
      have hlt : ∀ i : (treeSig S occ).Act ⟨G.label e y, hl⟩, i.val < (G.menuAt e y).length :=
        fun i => lt_of_lt_of_eq i.isLt (Nat.sub_add_cancel hpos)
      have ho : ∀ i : (treeSig S occ).Act ⟨G.label e y, hl⟩,
          ∃ a ∈ G.menuAt e y, (G.menuAt e y)[i.val]? = some a := fun i =>
        ⟨_, List.getElem_mem (hlt i), List.getElem?_eq_getElem (hlt i)⟩
      refine ⟨G.menuAt e y, some ⟨G.label e y, hl⟩, fun _ h => h, fun l h => ?_, ?_,
        fun P hP => ?_, fun hP i => ?_⟩
      · exact ⟨hdec, congrArg Subtype.val (Option.some.inj h)⟩
      · refine decision_split (Sg := treeSig S occ) _ _ _ ho fun i j a hi hj => ?_
        exact Fin.ext ((List.Nodup.getElem?_inj (hlt i) hnd).1 (hi.trans hj.symm))
      · refine decision_allLeaves fun i => ?_
        obtain ⟨a, ha, hia⟩ := ho i
        rw [hia]
        exact hP a ha
      · obtain ⟨a, ha, hia⟩ := ho i
        show ChanceOne (match (G.menuAt e y)[i.val]? with
          | some a => unfoldAfter G opened π occ n h x e y a
          | none => .outcome h)
        rw [hia]
        exact hP a ha
    · split
      · exact ⟨_, none, fun _ h => List.mem_of_mem_take h, hamb _ h1ne h1nd⟩
      · have hprob := hπ.prob e (G.infoAt e y) hmenu
        obtain ⟨hne, hnd'⟩ := normal_entries_ok hprob.2
        refine ⟨(π e (G.infoAt e y)).normal.entries.map Prod.fst, none, fun a ha => ?_,
          fun _ hl => (nomatch hl), fun q => ?_, fun P hP => ?_, fun hP => ?_⟩
        · obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 ha
          exact hπ.onMenu _ _ _ (charges_of_mem_normal haw)
        · rcases mkChance_split (f := fun aw : S.A × K =>
            (aw.2, unfoldAfter G opened π occ n h x e y aw.1)) _ hne hnd' q with hr | hr
          · exact Or.inl hr
          · obtain ⟨aw, haw, q', hsub, hq'⟩ := hr
            refine Or.inr ⟨aw.1, List.mem_map_of_mem haw, q', hsub, fun P hoff hm => ?_⟩
            refine hq' P (fun bw hbw hne' => ?_) hm
            exact hoff bw.1 (List.mem_map_of_mem hbw) fun h =>
              hne' (normal_entries_inj hbw haw h)
        · refine mkChance_allLeaves_of_ne_nil _ (by simpa using hne) fun p hp => ?_
          obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 hp
          exact hP aw.1 (List.mem_map_of_mem haw)
        · refine mkChance_chanceOne _ (fun p hp => ?_) ?_
          · obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 hp
            exact hP aw.1 (List.mem_map_of_mem haw)
          · rw [List.map_map]
            exact (normal_sum _).trans hprob.2

end Parts

end SafeAgents.Resp
