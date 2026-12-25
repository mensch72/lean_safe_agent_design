import Trial.Resp.Embed

/-!
# Trial: tools for the round trip (task 4.1)

Lemmas for the proof of `roundTrip_renaming` in `Trial/Resp/EmbedRoundTrip.lean`:

* the canonical form `FinDist.normal` of a point mass and of a list with distinct points and
  weights that are not zero (`normal_pure_entries`, `normal_entries_of_nodup`);
* `snoc_injective`: extending a path by a step is injective in the step;
* the relation `Renaming` built from the contracted nodes `mkAmbiguity` and `mkChance` of the
  unfolding (`renaming_mkAmbiguity`, `renaming_mkChance`) and from the steps of the target tree
  (`renaming_outcome_of`, `renaming_amb_of`, `renaming_chn_of`);
* facts on the steps of a tree: `noUnary_target`, `posB_target`, `stepWeight_ne_zero_of_posB`,
  `two_le_stepAll`, `height_pos_of_nodeEv`.

The library's namespace is not opened at file level (plan Section 8.6, rule 25).
-/

namespace SafeAgents.Resp

open Responsibility (GTree Path Step OwnerMap SigHom)

/-! ### The canonical form of a weighted list -/

section Normal

variable {α K : Type} [DecidableEq α]

/-- the weight of a point that is not listed is zero.

* `α`, `K`: the points and the scalars
* `[DecidableEq α]`, `[AddMonoid K]`: the equality test on the points and the sum of weights
* `L`: the weighted list
* `a`: the point
* `h`: the hypothesis that `a` is not among the points of `L`

The result is `weight ⟨L⟩ a = 0`. -/
theorem weight_eq_zero_of_not_mem [AddMonoid K] {L : List (α × K)} {a : α}
    (h : a ∉ L.map Prod.fst) : (⟨L⟩ : FinDist K α).weight a = 0 := by
  have : L.filter (fun p => decide (p.1 = a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hpa
    exact h (List.mem_map.2 ⟨p, hp, by simpa using hpa⟩)
  simp [FinDist.weight, this]

/-- in a list with distinct points, the weight of a listed point is its listed weight.

* `α`, `K`: the points and the scalars
* `[DecidableEq α]`, `[AddMonoid K]`: the equality test on the points and the sum of weights
* `L`: the weighted list
* the unnamed hypothesis: the points of `L` are distinct
* `p`: an entry of `L` (with the unnamed hypothesis `p ∈ L`)

The result is `weight ⟨L⟩ p.1 = p.2`. -/
theorem weight_of_nodup [AddMonoid K] : ∀ (L : List (α × K)), (L.map Prod.fst).Nodup →
    ∀ p ∈ L, (⟨L⟩ : FinDist K α).weight p.1 = p.2
  | [], _, _, hp => by cases hp
  | q :: L, hnd, p, hp => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hp with rfl | hp
      · have h0 := weight_eq_zero_of_not_mem (K := K) hnd.1
        simp only [FinDist.weight] at h0 ⊢
        simp [h0]
      · have hne : ¬ q.1 = p.1 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
        have ih := weight_of_nodup L hnd.2 p hp
        simp only [FinDist.weight] at ih ⊢
        simp [hne, ih]

/-- **the canonical form of a list with distinct points and weights that are not zero is the
list itself.**

* `α`, `K`: the points and the scalars
* `[DecidableEq α]`, `[AddMonoid K]`, `[DecidableEq K]`: the equality tests on the points and
  the weights, and the sum of weights
* `L`: the weighted list
* `hnd`: the hypothesis that the points of `L` are distinct
* `hne`: the hypothesis that no listed weight is zero

The result is `(⟨L⟩ : FinDist K α).normal.entries = L`. -/
theorem normal_entries_of_nodup [AddMonoid K] [DecidableEq K] {L : List (α × K)}
    (hnd : (L.map Prod.fst).Nodup)
    (hne : ∀ p ∈ L, p.2 ≠ 0) : (⟨L⟩ : FinDist K α).normal.entries = L := by
  have hs : (⟨L⟩ : FinDist K α).support = L.map Prod.fst := by
    simp only [FinDist.support]
    rw [List.filter_eq_self.2 fun p hp => by simpa using hne p hp]
  simp only [FinDist.normal, hs, hnd.dedup, List.map_map]
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun p hp => Prod.ext rfl (weight_of_nodup L hnd p hp)

/-- the canonical form of a point mass is the point with weight 1.

* `α`, `K`: the points and the scalars
* `[DecidableEq α]`, `[AddMonoid K]`, `[DecidableEq K]`, `[One K]`: the equality tests on the
  points and the weights, the sum of weights and the weight 1
* `[NeZero (1 : K)]`: the weight 1 is not zero
* `a`: the point

The result is `(pure a).normal.entries = [(a, 1)]`. -/
theorem normal_pure_entries [AddMonoid K] [DecidableEq K] [One K] [NeZero (1 : K)] (a : α) :
    (FinDist.pure a : FinDist K α).normal.entries = [(a, 1)] :=
  normal_entries_of_nodup (L := [(a, (1 : K))]) (by simp) (by simp)

end Normal

variable {S : Responsibility.Sig} {O K : Type}

/-- extending a path by a step is injective in the step.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `p`: the path
* `s`, `s'`: the steps at the end of `p`

The result is `p.snoc s = p.snoc s' → s = s'`. -/
theorem snoc_injective : ∀ {t : GTree S O K} (p : Path t) (s s' : Step p.subtree),
    p.snoc s = p.snoc s' → s = s'
  | _, .here, s, s', h => by
      simp only [Path.snoc] at h
      injection h
  | _, .cons _ p, s, s', h => by
      simp only [Path.snoc, Path.cons.injEq, heq_eq_eq, true_and] at h
      exact snoc_injective p s s' h

/-! ### Facts on the steps of a tree -/

/-- the successors of a tree without unary nodes have no unary nodes.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `h`: the hypothesis `t.NoUnary`
* `s`: the step

The result is `s.target.NoUnary`. -/
theorem noUnary_target {t : GTree S O K} (h : t.NoUnary) (s : Step t) : s.target.NoUnary := by
  cases s <;> exact h.2 _

/-- a node with a move of a tree without unary nodes has at least two steps.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `e`: the event type of the node's move
* `h`: the hypothesis `t.NoUnary`
* `hn`: the hypothesis `nodeEv t = some e`

The result is `2 ≤ (Step.all t).length`. -/
theorem two_le_stepAll {t : GTree S O K} {e : EEv S.Y} (h : t.NoUnary)
    (hn : nodeEv t = some e) : 2 ≤ (Step.all t).length := by
  cases t <;> simp_all [nodeEv, Step.all, GTree.NoUnary]

/-- a node with a move has positive height.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `t`: the tree
* `e`: the event type of the node's move
* `hn`: the hypothesis `nodeEv t = some e`

The result is `0 < height t`. -/
theorem height_pos_of_nodeEv {t : GTree S O K} {e : EEv S.Y} (hn : nodeEv t = some e) :
    0 < height t := by
  cases t <;> simp_all [nodeEv, height]

section Pos

variable [Field K] [LinearOrder K]

/-- the successors of a tree with positive chance probabilities have positive chance
probabilities.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the probabilities
* `t`: the tree
* `h`: the hypothesis `posB t = true`
* `s`: the step

The result is `posB s.target = true`. -/
theorem posB_target {t : GTree S O K} (h : posB t = true) (s : Step t) :
    posB s.target = true := by
  cases s <;> simp only [posB, Bool.and_eq_true, List.all_eq_true] at h
  · exact h _ (Responsibility.Ix.mem_elems _ _)
  · exact h _ (Responsibility.Ix.mem_elems _ _)
  · exact h.2 _ (Responsibility.Ix.mem_elems _ _)

/-- the weight of a step of a tree with positive chance probabilities is not zero.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the
  probabilities
* `t`: the tree
* `h`: the hypothesis `posB t = true`
* `s`: the step

The result is `stepWeight s ≠ 0`. -/
theorem stepWeight_ne_zero_of_posB [IsStrictOrderedRing K] {t : GTree S O K}
    (h : posB t = true) (s : Step t) : stepWeight s ≠ (0 : K) := by
  cases s with
  | dec a => exact one_ne_zero
  | amb i => exact one_ne_zero
  | chn i =>
      simp only [posB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact (h.1 _ (Responsibility.Ix.mem_elems _ _)).ne'

end Pos

/-! ### The relation `Renaming` from contracted nodes -/

section Build

variable {S₁ : Responsibility.Sig} {O₁ : Type} {ψ : SigHom S₁ S} {g : O₁ → O}

/-- an ambiguity node of the unfolding with at least two successors is a renaming of an
ambiguity node whose successors are renamings along a bijection of the indices.

* `S₁`, `S`, `O₁`, `O`, `K`: the signatures, the outcomes and the scalars of the two trees
* `ψ`, `g`: the signature morphism and the map of the outcomes
* `d`: the default tree of `mkAmbiguity` (not reached)
* `L`: the list of the successors
* `h2`: the hypothesis `2 ≤ L.length`
* `ι`: the index shape of the target node
* `e`: the bijection from the indices of the target to the positions of `L`
* `child`: the successors of the target
* `h`: the renamings of the successors, `L[e j]` to `child j`

The result is a renaming from `mkAmbiguity d L` to `.ambiguity ι child`. -/
theorem renaming_mkAmbiguity (d : GTree S₁ O₁ K) (L : List (GTree S₁ O₁ K))
    (h2 : 2 ≤ L.length) (ι : Responsibility.Ix) (e : ι.T ≃ Fin L.length)
    (child : ι.T → GTree S O K) (h : ∀ j, Nonempty (Renaming ψ g L[e j] (child j))) :
    Nonempty (Renaming ψ g (mkAmbiguity d L) (.ambiguity ι child)) := by
  match L, h2, e, h with
  | t :: u :: l, _, e, h =>
      refine ⟨Renaming.ambiguity (.fin (l.length + 1)) ι e fun j => ?_⟩
      have hx : (t :: u :: l).getD (e j).val d = (t :: u :: l)[e j] := by
        simp [List.getD, List.getElem?_eq_getElem (e j).isLt]
      show Renaming ψ g ((t :: u :: l).getD (e j).val d) (child j)
      rw [hx]
      exact (h j).some

/-- a chance node of the unfolding with at least two successors is a renaming of a chance node
whose probabilities and successors agree along a bijection of the indices.

* `S₁`, `S`, `O₁`, `O`, `K`: the signatures, the outcomes and the scalars of the two trees
* `[Zero K]`: the weight 0 of the default entry of `mkChance`
* `ψ`, `g`: the signature morphism and the map of the outcomes
* `d`: the default tree of `mkChance` (not reached)
* `L`: the list of the weights and successors
* `h2`: the hypothesis `2 ≤ L.length`
* `ι`: the index shape of the target node
* `e`: the bijection from the indices of the target to the positions of `L`
* `p`, `child`: the probabilities and the successors of the target
* `hp`: the hypothesis that the probabilities agree, `p j = L[e j].1`
* `h`: the renamings of the successors, `L[e j].2` to `child j`

The result is a renaming from `mkChance d L` to `.chance ι p child`. -/
theorem renaming_mkChance [Zero K] (d : GTree S₁ O₁ K) (L : List (K × GTree S₁ O₁ K))
    (h2 : 2 ≤ L.length) (ι : Responsibility.Ix) (e : ι.T ≃ Fin L.length) (p : ι.T → K)
    (child : ι.T → GTree S O K) (hp : ∀ j, p j = L[e j].1)
    (h : ∀ j, Nonempty (Renaming ψ g L[e j].2 (child j))) :
    Nonempty (Renaming ψ g (mkChance d L) (.chance ι p child)) := by
  match L, h2, e, hp, h with
  | t :: u :: l, _, e, hp, h =>
      have hp' : p = fun j => ((t :: u :: l).getD (e j).val (0, d)).1 := by
        funext j
        rw [hp j]
        simp [List.getD, List.getElem?_eq_getElem (e j).isLt]
      subst hp'
      refine ⟨Renaming.chance (.fin (l.length + 1)) ι e _ fun j => ?_⟩
      have hx : (t :: u :: l).getD (e j).val (0, d) = (t :: u :: l)[e j] := by
        simp [List.getD, List.getElem?_eq_getElem (e j).isLt]
      show Renaming ψ g ((t :: u :: l).getD (e j).val (0, d)).2 (child j)
      rw [hx]
      exact (h j).some

/-- an outcome node of the unfolding is a renaming of a tree without a move whose outcome is
the image of the node's.

* `S₁`, `S`, `O₁`, `O`, `K`: the signatures, the outcomes and the scalars of the two trees
* `ψ`, `g`: the signature morphism and the map of the outcomes
* `o₁`: the outcome of the node
* `t`: the target tree
* `hn`: the hypothesis that `t` has no move
* `hg`: the hypothesis that `g o₁` is the outcome of `t`

The result is a renaming from `.outcome o₁` to `t`. -/
theorem renaming_outcome_of (o₁ : O₁) (t : GTree S O K) (hn : nodeEv t = none)
    (hg : ∀ o, t = .outcome o → g o₁ = o) :
    Nonempty (Renaming ψ g (.outcome o₁ : GTree S₁ O₁ K) t) := by
  cases t with
  | outcome o =>
      obtain rfl := hg o rfl
      exact ⟨Renaming.outcome o₁⟩
  | decision y child => simp [nodeEv] at hn
  | ambiguity ι child => simp [nodeEv] at hn
  | chance ι p child => simp [nodeEv] at hn

/-- the step at the position of an index in `Ix.elems`, for an ambiguity node.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `ι`, `child`: the index shape and the successors of the node
* `j`: the index

The result is `(Step.all (.ambiguity ι child))[idxOf j]? = some (.amb j)`. -/
theorem stepAll_amb_idxOf (ι : Responsibility.Ix) (child : ι.T → GTree S O K) (j : ι.T) :
    (Step.all (.ambiguity ι child))[ι.elems.idxOf j]? = some (Step.amb j) := by
  have hj := List.idxOf_lt_length_of_mem (ι.mem_elems j)
  simp [Step.all, List.getElem?_eq_getElem hj]

/-- the step at the position of an index in `Ix.elems`, for a chance node.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `ι`, `p`, `child`: the index shape, the probabilities and the successors of the node
* `j`: the index

The result is `(Step.all (.chance ι p child))[idxOf j]? = some (.chn j)`. -/
theorem stepAll_chn_idxOf (ι : Responsibility.Ix) (p : ι.T → K) (child : ι.T → GTree S O K)
    (j : ι.T) : (Step.all (.chance ι p child))[ι.elems.idxOf j]? = some (Step.chn j) := by
  have hj := List.idxOf_lt_length_of_mem (ι.mem_elems j)
  simp [Step.all, List.getElem?_eq_getElem hj]

/-- the step at the position of an action in `Ix.elems`, for a decision node.

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars
* `y`, `child`: the label and the successors of the node
* `a`: the action

The result is `(Step.all (.decision y child))[idxOf a]? = some (.dec a)`. -/
theorem stepAll_dec_idxOf (y : S.Y) (child : S.Act y → GTree S O K) (a : S.Act y) :
    (Step.all (.decision y child))[(S.act y).elems.idxOf a]? = some (Step.dec a) := by
  have hj := List.idxOf_lt_length_of_mem ((S.act y).mem_elems a)
  simp [Step.all, List.getElem?_eq_getElem hj]

/-- **an ambiguity node of the unfolding against the steps of the target**: if the list `L` has
one tree per step of an ambiguity node `t`, each a renaming of the step's target, then
`mkAmbiguity d L` is a renaming of `t`.

* `S₁`, `S`, `O₁`, `O`, `K`: the signatures, the outcomes and the scalars of the two trees
* `ψ`, `g`: the signature morphism and the map of the outcomes
* `O'`: the outcomes of the target after the map `g'`; `g` maps into `O'`
* `g'`: the map of the outcomes of the target (`t.mapO g'` is the target)
* `d`: the default tree of `mkAmbiguity`
* `L`: the list of the successors
* `t`: the tree whose root is an ambiguity node
* `hn`: the hypothesis `nodeEv t = some .amb`
* `hlen`: the hypothesis that `L` has one entry per step of `t`
* `h2`: the hypothesis `2 ≤ L.length`
* `H`: the renamings, entry `k` of `L` (named `u`) to the target of step `k` of `Step.all t`

The result is a renaming from `mkAmbiguity d L` to `t.mapO g'`. -/
theorem renaming_amb_of {O' : Type} {g : O₁ → O'} (g' : O → O') (d : GTree S₁ O₁ K)
    (L : List (GTree S₁ O₁ K)) (t : GTree S O K) (hn : nodeEv t = some .amb)
    (hlen : L.length = (Step.all t).length) (h2 : 2 ≤ L.length)
    (H : ∀ (k : ℕ) (s : Step t) (u : GTree S₁ O₁ K), L[k]? = some u →
      (Step.all t)[k]? = some s → Nonempty (Renaming ψ g u (s.target.mapO g'))) :
    Nonempty (Renaming ψ g (mkAmbiguity d L) (t.mapO g')) := by
  cases t with
  | outcome o => simp [nodeEv] at hn
  | decision y child => simp [nodeEv] at hn
  | chance ι p child => simp [nodeEv] at hn
  | ambiguity ι child =>
      have hl : L.length = ι.elems.length := by simpa [Step.all] using hlen
      exact renaming_mkAmbiguity d L h2 ι (ixEquiv ι L.length hl).symm _ fun j =>
        H _ (.amb j) _ (List.getElem?_eq_getElem _) (stepAll_amb_idxOf ι child j)

/-- **a chance node of the unfolding against the steps of the target**: if the list `L` has one
weight and tree per step of a chance node `t`, the weight that of the step and the tree a
renaming of the step's target, then `mkChance d L` is a renaming of `t`.

* `S₁`, `S`, `O₁`, `O`, `K`: the signatures, the outcomes and the scalars of the two trees
* `[One K]`, `[Zero K]`: the weights 1 and 0
* `ψ`, `g`: the signature morphism and the map of the outcomes
* `O'`: the outcomes of the target after the map `g'`; `g` maps into `O'`
* `g'`: the map of the outcomes of the target (`t.mapO g'` is the target)
* `d`: the default tree of `mkChance`
* `L`: the list of the weights and successors
* `t`: the tree whose root is a chance node
* `hn`: the hypothesis `nodeEv t = some .chn`
* `hlen`: the hypothesis that `L` has one entry per step of `t`
* `h2`: the hypothesis `2 ≤ L.length`
* `H`: for entry `k` of `L` (named `u`) and step `k` of `Step.all t`, the weights agree and the
  tree is a renaming of the step's target

The result is a renaming from `mkChance d L` to `t.mapO g'`. -/
theorem renaming_chn_of [One K] [Zero K] {O' : Type} {g : O₁ → O'} (g' : O → O')
    (d : GTree S₁ O₁ K) (L : List (K × GTree S₁ O₁ K)) (t : GTree S O K)
    (hn : nodeEv t = some .chn) (hlen : L.length = (Step.all t).length) (h2 : 2 ≤ L.length)
    (H : ∀ (k : ℕ) (s : Step t) (u : K × GTree S₁ O₁ K), L[k]? = some u →
      (Step.all t)[k]? = some s →
      u.1 = stepWeight s ∧ Nonempty (Renaming ψ g u.2 (s.target.mapO g'))) :
    Nonempty (Renaming ψ g (mkChance d L) (t.mapO g')) := by
  cases t with
  | outcome o => simp [nodeEv] at hn
  | decision y child => simp [nodeEv] at hn
  | ambiguity ι child => simp [nodeEv] at hn
  | chance ι p child =>
      have hl : L.length = ι.elems.length := by simpa [Step.all] using hlen
      exact renaming_mkChance d L h2 ι (ixEquiv ι L.length hl).symm _ _
        (fun j => ((H _ (.chn j) _ (List.getElem?_eq_getElem _)
          (stepAll_chn_idxOf ι p child j)).1).symm)
        fun j => (H _ (.chn j) _ (List.getElem?_eq_getElem _) (stepAll_chn_idxOf ι p child j)).2

end Build

end SafeAgents.Resp
