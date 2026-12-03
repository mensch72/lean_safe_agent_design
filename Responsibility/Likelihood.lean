import Responsibility.Tree

set_option linter.unusedSectionVars false

/-!
# Prospects and likelihoods

Given a group `G` (via the agent assignment `ag`), a profile `σ` (used at `G`'s information
sets), a profile `τ` (used at the other agents' information sets) and a resolution `r` of all
ambiguity, the play from any node is a Markov process whose only randomness comes from
chance nodes.  `like ag G ε σ τ t r` is the resulting probability of the event `ε` — the
paper's *likelihood* `ℓ(ε | v, σ, ζ)`, where the scenario `ζ` corresponds to the pair
`(τ, r)` (the "true node" of a scenario is handled separately in `Values.lean`).
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the likelihood of `ε` when `G` plays `σ`, the others play `τ` and ambiguity is resolved
by `r` -/
def like {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] (σ τ : Profile S) : (t : GTree S O K) → Res t → K
  | .outcome o, _ => if ε o then 1 else 0
  | .decision y child, r =>
      let a := if ag y ∈ G then σ y else τ y
      like ag G ε σ τ (child a) (r a)
  | .ambiguity _ child, (i, r) => like ag G ε σ τ (child i) (r i)
  | .chance ι p child, r => (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum

/-! ### Basic facts about well-formedness -/

theorem GTree.WF.decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).WF) (a : S.Act y) : (child a).WF := by
  simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 a (Ix.mem_elems _ a)

/-- no absent-mindedness: the label of a decision node does not occur below it -/
theorem GTree.WF.countLabel_child {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).WF) (a : S.Act y) : (child a).countLabel y = 0 := by
  simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1 a (Ix.mem_elems _ a)

theorem GTree.WF.ambiguity {ι : Ix} {child : ι.T → GTree S O K}
    (h : (GTree.ambiguity ι child).WF) (i : ι.T) : (child i).WF := by
  simp only [GTree.WF, GTree.wfB, List.all_eq_true] at h
  exact h i (Ix.mem_elems _ i)

theorem GTree.WF.chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).WF) :
    (∀ i, 0 ≤ p i) ∧ (ι.elems.map p).sum = 1 ∧ ∀ i, (child i).WF := by
  simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun i => h.1.1 i (Ix.mem_elems _ i), h.1.2, fun i => h.2 i (Ix.mem_elems _ i)⟩

/-! The Boolean checker `wfB` agrees with the propositional well-formedness conditions, for
every ordered field `K` (for `ℝ` the `decide`s are classical, for `ℚ` they compute). -/

theorem GTree.wf_outcome (o : O) : (GTree.outcome o : GTree S O K).WF := rfl

theorem GTree.wf_decision_iff {y : S.Y} {child : S.Act y → GTree S O K} :
    (GTree.decision y child).WF ↔ (∀ a, (child a).countLabel y = 0) ∧ ∀ a, (child a).WF := by
  simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => h1 a (Ix.mem_elems _ a), fun a => h2 a (Ix.mem_elems _ a)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a _ => h1 a, fun a _ => h2 a⟩

theorem GTree.wf_ambiguity_iff {ι : Ix} {child : ι.T → GTree S O K} :
    (GTree.ambiguity ι child).WF ↔ ∀ i, (child i).WF := by
  simp only [GTree.WF, GTree.wfB, List.all_eq_true]
  exact ⟨fun h i => h i (Ix.mem_elems _ i), fun h i _ => h i⟩

theorem GTree.wf_chance_iff {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} :
    (GTree.chance ι p child).WF ↔
      (∀ i, 0 ≤ p i) ∧ (ι.elems.map p).sum = 1 ∧ ∀ i, (child i).WF := by
  simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i => h1 i (Ix.mem_elems _ i), h2, fun i => h3 i (Ix.mem_elems _ i)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i _ => h1 i, h2⟩, fun i _ => h3 i⟩

/-- well-formedness is inherited by subtrees -/
theorem GTree.WF.subtree {t : GTree S O K} (h : t.WF) : (p : Path t) → p.subtree.WF
  | .here => h
  | .cons (.dec a) p => (h.decision a).subtree p
  | .cons (.amb i) p => (h.ambiguity i).subtree p
  | .cons (.chn i) p => (h.chance.2.2 i).subtree p

section
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (σ τ : Profile S)

/-- the likelihood from the node at path `q`, using the restriction of a global resolution -/
def likeAt (T : GTree S O K) (r : Res T) (q : Path T) : K :=
  like ag G ε σ τ q.subtree (r.restrict q)

/-! ### Likelihoods are probabilities -/

theorem like_nonneg : (t : GTree S O K) → t.WF → (r : Res t) → 0 ≤ like ag G ε σ τ t r
  | .outcome o, _, _ => by
      simp only [like]
      split_ifs <;> norm_num
  | .decision y child, h, r => by
      simp only [like]
      exact like_nonneg (child _) (h.decision _) (r _)
  | .ambiguity ι child, h, (i, r) => by
      simp only [like]
      exact like_nonneg (child i) (h.ambiguity i) (r i)
  | .chance ι p child, h, r => by
      simp only [like]
      obtain ⟨hp, -, hc⟩ := h.chance
      refine List.sum_nonneg ?_
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ i - rfl
      exact mul_nonneg (hp i) (like_nonneg (child i) (hc i) (r i))

theorem like_le_one : (t : GTree S O K) → t.WF → (r : Res t) → like ag G ε σ τ t r ≤ 1
  | .outcome o, _, _ => by
      simp only [like]
      split_ifs <;> norm_num
  | .decision y child, h, r => by
      simp only [like]
      exact like_le_one (child _) (h.decision _) (r _)
  | .ambiguity ι child, h, (i, r) => by
      simp only [like]
      exact like_le_one (child i) (h.ambiguity i) (r i)
  | .chance ι p child, h, r => by
      simp only [like]
      obtain ⟨hp, hsum, hc⟩ := h.chance
      calc (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
          ≤ (ι.elems.map fun i => p i).sum := by
            refine List.sum_le_sum fun i _ => ?_
            exact mul_le_of_le_one_right (hp i) (like_le_one (child i) (hc i) (r i))
        _ = 1 := hsum

theorem likeAt_nonneg {T : GTree S O K} (hT : T.WF) (r : Res T) (q : Path T) :
    0 ≤ likeAt ag G ε σ τ T r q :=
  like_nonneg ag G ε σ τ _ (hT.subtree q) _

theorem likeAt_le_one {T : GTree S O K} (hT : T.WF) (r : Res T) (q : Path T) :
    likeAt ag G ε σ τ T r q ≤ 1 :=
  like_le_one ag G ε σ τ _ (hT.subtree q) _

end

end Responsibility
