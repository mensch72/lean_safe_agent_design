import Responsibility.Results.Weighted

/-!
# eodpsuw = odrsuw where no chance node separates two nodes of one information set

The agreement lemma of `Results/Weighted.lean` (`eodpsuw_eq_odrsuw_of_noStraddle`) needs that no
cell has two members; `eodpsuw_eq_odrsuw_of_noChance` gives it on chance-free trees.  Here the
weaker, decidable condition `GTree.noChanceSplit`: at every chance node, distinct children
carry disjoint sets of labels.  Under a full profile and a resolution two positions with the
same label can only differ by a chance step (decision and ambiguity steps are fixed, and no
label occurs twice on a path), so every cell is a singleton and eodpsuw is odrsuw, eodpsuw.t is
odrsuw.t (`eodpsuw_eq_odrsuw_of_noChanceSplit`, `eodpsuw_t_eq_odrsuw_t_of_noChanceSplit`).  The condition
holds on every chance-free tree and on the hook trees of `Examples/Hook.lean`, with and
without the board.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-- no chance node has a label below two of its children -/
def GTree.noChanceSplit : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => (child a).noChanceSplit
  | .ambiguity ι child => ι.elems.all fun i => (child i).noChanceSplit
  | .chance ι _ child => (ι.elems.all fun i => (child i).noChanceSplit) &&
      ι.elems.all fun i => ι.elems.all fun j =>
        decide (i = j) || (child i).decLabels.all fun y => !decide (y ∈ (child j).decLabels)

namespace GTree

theorem noChanceSplit_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).noChanceSplit = true) (a : S.Act y) :
    (child a).noChanceSplit = true := by
  simp only [noChanceSplit, List.all_eq_true] at h
  exact h a (Ix.mem_elems _ a)

theorem noChanceSplit_ambiguity {ι : Ix} {child : ι.T → GTree S O K}
    (h : (GTree.ambiguity ι child).noChanceSplit = true) (i : ι.T) :
    (child i).noChanceSplit = true := by
  simp only [noChanceSplit, List.all_eq_true] at h
  exact h i (Ix.mem_elems _ i)

theorem noChanceSplit_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).noChanceSplit = true) (i : ι.T) :
    (child i).noChanceSplit = true := by
  simp only [noChanceSplit, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 i (Ix.mem_elems _ i)

theorem noChanceSplit_disj {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).noChanceSplit = true) {i j : ι.T} (hij : i ≠ j) {y : S.Y}
    (hi : y ∈ (child i).decLabels) (hj : y ∈ (child j).decLabels) : False := by
  simp only [noChanceSplit, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h.2 i (Ix.mem_elems _ i) j (Ix.mem_elems _ j) with e | e
  · exact hij e
  · exact e y hi hj

end GTree

/-- under `noChanceSplit`, a full profile and a resolution reach at most one position of each
label -/
theorem Path.reachP_label_unique' (π : Profile S) : ∀ {t : GTree S O K}, t.WF →
    t.noChanceSplit = true →
    ∀ (r : Res t) (q q' : Path t) (y : S.Y), q.subtree.label? = some y →
      q'.subtree.label? = some y → Path.reachP π r q = true → Path.reachP π r q' = true → q = q'
  | _, _, _, _, .here, .here, _, _, _, _, _ => rfl
  | .decision z child, hT, _, _, .here, .cons (.dec a) q', y, hy, hy', _, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q', hy'⟩)
  | .decision z child, hT, _, _, .cons (.dec a) q, .here, y, hy, hy', _, _ => by
      have hz : z = y := Option.some.inj hy'
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q, hy⟩)
  | .decision z child, hT, hc, r, .cons (.dec a) q, .cons (.dec b) q', y, hy, hy', h1, h2 => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain rfl : a = b := h1.1.symm.trans h2.1
      exact congrArg _ (Path.reachP_label_unique' π (hT.decision a)
        (GTree.noChanceSplit_decision hc a) (r a) q q' y hy hy' h1.2 h2.2)
  | .ambiguity _ _, _, _, _, .here, .cons _ _, _, hy, _, _, _ => by simp [GTree.label?] at hy
  | .ambiguity _ _, _, _, _, .cons _ _, .here, _, _, hy', _, _ => by simp [GTree.label?] at hy'
  | .ambiguity ι child, hT, hc, (i, r), .cons (.amb j) q, .cons (.amb k) q', y, hy, hy', h1, h2 => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain rfl : j = k := h1.1.symm.trans h2.1
      exact congrArg _ (Path.reachP_label_unique' π (hT.ambiguity j)
        (GTree.noChanceSplit_ambiguity hc j) (r j) q q' y hy hy' h1.2 h2.2)
  | .chance _ _ _, _, _, _, .here, .cons _ _, _, hy, _, _, _ => by simp [GTree.label?] at hy
  | .chance _ _ _, _, _, _, .cons _ _, .here, _, _, hy', _, _ => by simp [GTree.label?] at hy'
  | .chance ι p child, hT, hc, r, .cons (.chn j) q, .cons (.chn k) q', y, hy, hy', h1, h2 => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      by_cases hjk : j = k
      · subst hjk
        exact congrArg _ (Path.reachP_label_unique' π (hT.chance.2.2 j)
          (GTree.noChanceSplit_chance hc j) (r j) q q' y hy hy' h1.2 h2.2)
      · exact (GTree.noChanceSplit_disj hc hjk (GTree.mem_decLabels_of_label (t := child j) q hy)
          (GTree.mem_decLabels_of_label (t := child k) q' hy')).elim

/-- so no cell has two members -/
theorem cellE_single_of_noChanceSplit {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    {T : GTree S O K} (hT : T.WF) (hc : T.noChanceSplit = true) (τ h : Profile S) (r : Res T)
    (p : Path T) :
    ∀ q ∈ cellE ownerInfo ag G T τ h r p, ∀ q' ∈ cellE ownerInfo ag G T τ h r p, q = q' := by
  intro q hq q' hq'
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hq
  obtain ⟨h1', h2'⟩ := (mem_cellE ownerInfo ag G).1 hq'
  rcases (mem_ownerInfo_cls_iff ag G p q).1 h1 with rfl | ⟨y, hp, hy⟩
  · rcases (mem_ownerInfo_cls_iff ag G q q').1 h1' with rfl | ⟨y', hp', hy'⟩
    · rfl
    · exact Path.reachP_label_unique' _ hT hc r q q' y' hp' hy' h2 h2'
  · rcases (mem_ownerInfo_cls_iff ag G p q').1 h1' with rfl | ⟨y', hp', hy'⟩
    · exact Path.reachP_label_unique' _ hT hc r q q' y hy hp h2 h2'
    · rw [hp] at hp'
      cases hp'
      exact Path.reachP_label_unique' _ hT hc r q q' y hy hy' h2 h2'

/-- **Agreement**: where no chance node separates two nodes of one information set, eodpsuw is
odrsuw -/
theorem eodpsuw_eq_odrsuw_of_noChanceSplit {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.noChanceSplit = true) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodpsuw (ownerInfos K)).Rb S ag T ε G p = (odrsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodpsuw (ownerInfos K)).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  eodpsuw_eq_odrsuw_of_noStraddle S ag T hT ε G (cellE_single_of_noChanceSplit ag G hT hc) p

/-- and eodpsuw.t is odrsuw.t -/
theorem eodpsuw_t_eq_odrsuw_t_of_noChanceSplit {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.noChanceSplit = true) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodpsuw_t K).Rb S ag T ε G p = (odrsuw_t K).Rb S ag T ε G p ∧ (eodpsuw_t K).Rf S ag T ε G p = (odrsuw_t K).Rf S ag T ε G p := by
  refine ⟨Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_,
    Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_⟩
  · exact (eodpsuw_eq_odrsuw_of_noChanceSplit S (agFict ag M) T hT hc ε {none} p).1
  · exact (eodpsuw_eq_odrsuw_of_noChanceSplit S (agFict ag M) T hT hc ε {none} p).2

end Responsibility
