import Responsibility.Results.AtomMax
import Responsibility.Results.RecallGSA

/-!
# Round 4 (agent C): the atom maximum is subadditive; odrsuw.ck has (GSA), (GSA-pgr)

The atom of a label of `G` is the same in every group containing `G` (`atomOf_mono`), and a
label of `G ∪ G'` is a label of `G` or of `G'`.  So every atom of `G ∪ G'` is an atom of `G` or
of `G'`, and the atom maximum of `G ∪ G'` is the larger of those of `G` and `G'`
(`RF.atomMax_GSA`), at most their sum when the base is nonnegative.  odrsuw.ck is the atom
maximum of the (NUR)-corrected variant 6, whose values are nonnegative: `odrsuw_ck_GSA`,
`odrsuw_ck_GSApgr`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF K)

theorem atomMax_union_le {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K)
    (G G' : Group I) (f : Finset S.Y → K) (hf : 0 ≤ f ∅) :
    (atomFam ag T (G ∪ G')).sup' ⟨∅, empty_mem_atomFam⟩ f ≤
      (atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩ f +
        (atomFam ag T G').sup' ⟨∅, empty_mem_atomFam⟩ f := by
  have hA : 0 ≤ (atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩ f :=
    hf.trans (Finset.le_sup' f empty_mem_atomFam)
  have hB : 0 ≤ (atomFam ag T G').sup' ⟨∅, empty_mem_atomFam⟩ f :=
    hf.trans (Finset.le_sup' f empty_mem_atomFam)
  refine Finset.sup'_le _ _ fun M hM => ?_
  rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
  · have := Finset.le_sup' f (empty_mem_atomFam (ag := ag) (T := T) (G := G))
    linarith
  · rcases Finset.mem_union.1 (mem_labelsOf.1 hy) with h | h
    · have hyG : y ∈ labelsOf ag G := mem_labelsOf.2 h
      rw [atomOf_mono Finset.subset_union_left hyG]
      have := Finset.le_sup' f (mem_atomFam.2 (Or.inr ⟨y, hyG, rfl⟩) : atomOf ag T G y ∈ atomFam ag T G)
      linarith
    · have hyG : y ∈ labelsOf ag G' := mem_labelsOf.2 h
      rw [atomOf_mono Finset.subset_union_right hyG]
      have := Finset.le_sup' f (mem_atomFam.2 (Or.inr ⟨y, hyG, rfl⟩) : atomOf ag T G' y ∈ atomFam ag T G')
      linarith

/-- **the atom maximum of a nonnegative base has (GSA)** -/
theorem atomMax_GSA
    (hb : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rb S ag T ε G p)
    (hf : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rf S ag T ε G p) :
    R.atomMax.GSA := fun S ag T _ ε _ G G' p =>
  ⟨atomMax_union_le ag T G G' _ (hb S _ T ε _ p), atomMax_union_le ag T G G' _ (hf S _ T ε _ p)⟩

end RF

/-- **odrsuw.ck has (GSA)** -/
theorem odrsuw_ck_GSA : (odrsuw_ck (K := K)).GSA :=
  RF.atomMax_GSA _ (fun _ _ _ _ _ _ _ => le_max_right _ _)
    (fun _ _ _ _ _ _ _ => Rf_odrsuw_nonneg _ _ _ _ _)

/-- **odrsuw.ck has (GSA-pgr)** -/
theorem odrsuw_ck_GSApgr : (odrsuw_ck (K := K)).GSApgr := RF.GSA_GSApgr _ odrsuw_ck_GSA

end Responsibility
