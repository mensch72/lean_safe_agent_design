import Responsibility.Results.CalbSeq
import Responsibility.Results.Interior

/-!
# Round 4 (agent C): (SEQ) for the interiors 6^o, 6^l

`RF.interior_SEQ`, `RF.labelInterior_SEQ`: both interiors of a function with (SEQ) and
(OccOnly) have (SEQ).  Every supergroup `G ∪ H` (every fictitious group owning a superset of
`G`'s labels) contains the hole's member `i`, so (SEQ) applies to it; its value in the hole
taken alone is the group's (the hole has only `i`'s labels), so the minimum of the sums is the
minimum of the values at the lottery plus that common value.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- **the interior keeps (SEQ)** -/
theorem interior_SEQ (hS : R.SEQ) (hO : R.OccOnly) : R.interior.SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  have hs1 := hp.subtree.1
  have hA := fun (H : Group I) =>
    hS S ag (G ∪ H) i ε T T' u σ₀ g pw pw' hp hwf (Finset.mem_union_left _ hi) hdec hown hamb
      hopt hctx hS2 hclean
  have hocc : ∀ (H : Group I) (q : Path pw.subtree),
      R.Rb S ag pw.subtree ε (G ∪ H) q = R.Rb S ag pw.subtree ε G q := fun H q =>
    (hO S ag ag pw.subtree ε (G ∪ H) G (fun y hy => by
      have hyi := hown y (hs1 ▸ hy)
      exact iff_of_true (hyi ▸ Finset.mem_union_left _ hi) (hyi ▸ hi)) q).1
  refine ⟨fun q' hq ho => ?_, fun q q' hqo hqo' => ?_⟩
  · exact R.interior_Rb_eq_of (ag := ag) (ag' := ag) (T := T') (T' := T) (ε := ε) (ε' := ε)
      (G := G) (p := q') (p' := g.back q') rfl fun H _ => (hA H).1 q' hq ho
  · have hu : R.interior.Rb S ag pw.subtree ε G q = R.Rb S ag pw.subtree ε G q := by
      apply le_antisymm
      · have := R.interior_Rb_le ag pw.subtree ε (G := G) (Finset.empty_subset _) q
        rwa [Finset.union_empty] at this
      · exact R.le_interior_Rb ag pw.subtree ε fun H _ => (hocc H q).ge
    rw [hu]
    apply le_antisymm
    · have : R.interior.Rb S ag T ε G (pw.append q) - R.Rb S ag pw.subtree ε G q ≤
          R.interior.Rb S ag T' ε G (pw'.append q') := by
        refine R.le_interior_Rb ag T' ε fun H hH => ?_
        have e := (hA H).2 q q' hqo hqo'
        rw [hocc H q] at e
        linarith [R.interior_Rb_le ag T ε (G := G) hH (pw.append q)]
      linarith
    · refine R.le_interior_Rb ag T ε fun H hH => ?_
      have e := (hA H).2 q q' hqo hqo'
      rw [hocc H q] at e
      linarith [R.interior_Rb_le ag T' ε (G := G) hH (pw'.append q')]

/-- **the label interior keeps (SEQ)** -/
theorem labelInterior_SEQ (hS : R.SEQ) (hO : R.OccOnly) : R.labelInterior.SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  have hs1 := hp.subtree.1
  have hiL : ∀ z ∈ u.decLabels, z ∈ labelsOf ag G := fun z hz =>
    mem_labelsOf.2 ((hown z hz).symm ▸ hi)
  have hA := fun (M : Finset S.Y) (hM : labelsOf ag G ⊆ M) =>
    hS S (agFict ag M) {none} none ε T T' u σ₀ g pw pw' hp hwf (Finset.mem_singleton_self _)
      hdec (fun z hz => by
        have := (agFict_mem_iff ag M z).2 (hM (hiL z hz))
        exact Finset.mem_singleton.1 this)
      hamb hopt hctx hS2 (Path.clean_fict ag i M pw hclean fun b hb =>
        hM (mem_labelsOf.2 ((Path.ag_of_clean ag i pw hclean b hb).symm ▸ hi)))
  have hocc : ∀ (M : Finset S.Y) (hM : labelsOf ag G ⊆ M) (q : Path pw.subtree),
      R.Rb S (agFict ag M) pw.subtree ε {none} q =
        R.Rb S (agFict ag (labelsOf ag G)) pw.subtree ε {none} q := fun M hM q =>
    (hO S (agFict ag M) (agFict ag (labelsOf ag G)) pw.subtree ε {none} {none} (fun y hy => by
      have hyL := hiL y (hs1 ▸ hy)
      exact iff_of_true ((agFict_mem_iff ag M y).2 (hM hyL)) ((agFict_mem_iff ag _ y).2 hyL)) q).1
  refine ⟨fun q' hq ho => ?_, fun q q' hqo hqo' => ?_⟩
  · exact R.labelInterior_Rb_eq_of ag G ε ε fun M hM => (hA M hM).1 q' hq ho
  · have hu : R.labelInterior.Rb S ag pw.subtree ε G q =
        R.Rb S (agFict ag (labelsOf ag G)) pw.subtree ε {none} q := by
      apply le_antisymm
      · exact R.labelInterior_Rb_le ag pw.subtree ε subset_rfl q
      · exact R.le_labelInterior_Rb ag pw.subtree ε fun M hM => (hocc M hM q).ge
    rw [hu]
    apply le_antisymm
    · have : R.labelInterior.Rb S ag T ε G (pw.append q) -
          R.Rb S (agFict ag (labelsOf ag G)) pw.subtree ε {none} q ≤
          R.labelInterior.Rb S ag T' ε G (pw'.append q') := by
        refine R.le_labelInterior_Rb ag T' ε fun M hM => ?_
        have e := (hA M hM).2 q q' hqo hqo'
        rw [hocc M hM q] at e
        linarith [R.labelInterior_Rb_le ag T ε hM (pw.append q)]
      linarith
    · refine R.le_labelInterior_Rb ag T ε fun M hM => ?_
      have e := (hA M hM).2 q q' hqo hqo'
      rw [hocc M hM q] at e
      linarith [R.labelInterior_Rb_le ag T' ε hM (pw'.append q')]

end RF

/-- **6^o satisfies (SEQ)** -/
theorem odrsuw_o_SEQ : (odrsuw_o.SEQ (K := K)) := RF.interior_SEQ _ odrsuw_SEQ odrsuw_occOnly
/-- **6^l satisfies (SEQ)** -/
theorem odrsuw_l_SEQ : (odrsuw_l.SEQ (K := K)) := RF.labelInterior_SEQ _ odrsuw_SEQ odrsuw_occOnly

end Responsibility
