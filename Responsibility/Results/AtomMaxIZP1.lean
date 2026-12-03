import Responsibility.Results.GapsBIZP1
import Responsibility.Results.AtomMax
import Responsibility.Results.NURizp_odrsuw

/-!
# (IZP′) with a single removed branch for the atom maximum: odrsuw.ck has (IZP1′)

`Results/GapsBIZP1.lean` proves `RF.atomClosure_IZP1'` through two facts about a deletion `h`
of a single probability-`0` branch whose labels do not survive: every union of atoms of the old
tree is one of the new tree, and every union of atoms `M` of the new tree extends to a union of
atoms `M̃` of the old tree that agrees with `M` outside the removed labels (`IZP1.atomSets_old`,
`IZP1.atomSets_ext`, restated here from that proof).  For single atoms this gives: for a label
`x` that is not removed, the atoms of `x` in the two trees agree outside the removed labels
(`IZP1.atomOf_agree`).  An atom of either tree that meets the labels of the new tree is the atom
of such an `x`, and one that does not is invisible to a base depending only on occurring labels
(`RF.OccOnly`).  So the atom maximum of a base with (IZP′) and `OccOnly` has (IZP1′)
(`RF.atomMax_IZP1'`), and odrsuw.ck = the atom maximum of the corrected variant 6 has it
(`odrsuw_ck_IZP1'`, with `odrsuw_c_IZP'`, `odrsuw_c_occOnly`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace IZP1

variable {S : Sig} {O : Type} {I : Type} [DecidableEq I]

theorem remB_not_dec {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (hc : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0) :
    ∀ z ∈ remB h, z ∉ T'.decLabels := fun z hz hz' => by
  obtain ⟨l, hl, hzl⟩ := (mem_remB_iff h z).1 hz
  exact GTree.countLabel_ne_zero_of_mem_decLabels hz' (hc l hl z
    (GTree.countLabel_ne_zero_of_mem_decLabels hzl))

/-- unions of atoms of the old tree are unions of atoms of the new tree -/
theorem atomSets_old {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (ag : OwnerMap S I) (G : Group I) : ∀ M ∈ atomSets ag T G, M ∈ atomSets ag T' G := fun M hM =>
  mem_atomSets.2 ⟨(mem_atomSets.1 hM).1, fun pr hpr he =>
    (mem_atomSets.1 hM).2 pr (nest_sub h pr.1 pr.2 hpr) he⟩

/-- unions of atoms of the new tree extend to unions of atoms of the old tree, agreeing outside
the removed labels (the construction of `RF.atomClosure_IZP1'`) -/
theorem atomSets_ext {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (hlen : h.locals.length = 1) (hcB : ∀ z ∈ remB h, z ∉ T'.decLabels)
    (ag : OwnerMap S I) (G : Group I) :
    ∀ M ∈ atomSets ag T' G, ∃ M' ∈ atomSets ag T G, ∀ z, z ∉ remB h → (z ∈ M ↔ z ∈ M') := by
  intro M hM
  have hcl := (mem_atomSets.1 hM).2
  have hML := (mem_atomSets.1 hM).1
  classical
  let M' : Finset S.Y := M.filter (fun z => z ∉ remB h) ∪
    (labelsOf ag G).filter (fun c => c ∈ remB h ∧ ∃ x ∈ ancL h, x ∈ M ∧ ag x = ag c)
  have hmem : ∀ z, z ∈ M' ↔ (z ∈ M ∧ z ∉ remB h) ∨
      (z ∈ labelsOf ag G ∧ z ∈ remB h ∧ ∃ x ∈ ancL h, x ∈ M ∧ ag x = ag z) := fun z => by
    simp only [M', Finset.mem_union, Finset.mem_filter]
  refine ⟨M', mem_atomSets.2 ⟨fun z hz => ?_, fun pr hpr he => ?_⟩, fun z hzB => ?_⟩
  · rcases (hmem z).1 hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hML h1
    · exact h1
  · obtain ⟨u, v⟩ := pr
    simp only at he ⊢
    by_cases hu : u ∈ remB h
    · have hv := nest_rem h hcB u v hpr hu
      rw [hmem, hmem]
      have hlab : u ∈ labelsOf ag G ↔ v ∈ labelsOf ag G := by
        rw [mem_labelsOf, mem_labelsOf, he]
      simp only [hu, hv, not_true_eq_false, and_false, false_or, true_and, he, hlab]
    · by_cases hv : v ∈ remB h
      · have hua := nest_into h hcB u v hpr hu hv
        rw [hmem, hmem]
        simp only [hu, hv, not_false_eq_true, and_true, not_true_eq_false, and_false, false_or,
          true_and]
        constructor
        · rintro (huM | ⟨-, hc', -⟩)
          · exact ⟨mem_labelsOf.2 (he ▸ mem_labelsOf.1 (hML huM)), u, hua, huM, he⟩
          · exact hc'.elim
        · rintro ⟨-, x, hx, hxM, hxag⟩
          left
          rcases ancL_chain h hlen x hx u hua with e | p | p
          · exact e ▸ hxM
          · exact (hcl (x, u) p (hxag.trans he.symm)).1 hxM
          · exact (hcl (u, x) p (he.trans hxag.symm)).2 hxM
      · have hp := nest_keep h u v hpr hu hv
        rw [hmem, hmem]
        simp only [hu, hv, not_false_eq_true, and_true, false_and, and_false, or_false]
        exact hcl (u, v) hp he
  · rw [hmem]
    simp only [hzB, not_false_eq_true, and_true, false_and, and_false, or_false]

/-- the atoms of a label that is not removed agree outside the removed labels -/
theorem atomOf_agree {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (hlen : h.locals.length = 1) (hcB : ∀ z ∈ remB h, z ∉ T'.decLabels)
    (ag : OwnerMap S I) (G : Group I) {x z : S.Y} (hx : x ∉ remB h) (hz : z ∉ remB h) :
    z ∈ atomOf ag T G x ↔ z ∈ atomOf ag T' G x := by
  rw [mem_atomOf, mem_atomOf]
  constructor
  · rintro ⟨hzL, hall⟩
    refine ⟨hzL, fun M hM hxM => ?_⟩
    obtain ⟨M', hM', hag⟩ := atomSets_ext h hlen hcB ag G M hM
    exact (hag z hz).2 (hall M' hM' ((hag x hx).1 hxM))
  · rintro ⟨hzL, hall⟩
    exact ⟨hzL, fun M hM hxM => hall M (atomSets_old h ag G M hM) hxM⟩

/-- every atom of the old tree agrees on the labels of the new tree with an atom of the new
tree, and conversely -/
theorem atomFam_match {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (hlen : h.locals.length = 1) (hcB : ∀ z ∈ remB h, z ∉ T'.decLabels)
    (ag : OwnerMap S I) (G : Group I) :
    (∀ M ∈ atomFam ag T G, ∃ A ∈ atomFam ag T' G, ∀ z ∈ T'.decLabels, (z ∈ M ↔ z ∈ A)) ∧
    (∀ A ∈ atomFam ag T' G, ∃ M ∈ atomFam ag T G, ∀ z ∈ T'.decLabels, (z ∈ A ↔ z ∈ M)) := by
  constructor
  · intro M hM
    by_cases hx : ∃ x ∈ M, x ∈ T'.decLabels
    · obtain ⟨x, hxM, hxd⟩ := hx
      have hxB : x ∉ remB h := fun hb => hcB x hb hxd
      rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
      · simp at hxM
      · have hxL : x ∈ labelsOf ag G := atomOf_subset_labelsOf y hxM
        refine ⟨atomOf ag T' G x, mem_atomFam.2 (Or.inr ⟨x, hxL, rfl⟩), fun z hz => ?_⟩
        rw [← atomOf_eq_of_mem hy hxM]
        exact atomOf_agree h hlen hcB ag G hxB (fun hb => hcB z hb hz)
    · refine ⟨∅, empty_mem_atomFam, fun z hz => ?_⟩
      simp only [Finset.notMem_empty, iff_false]
      exact fun hzM => hx ⟨z, hzM, hz⟩
  · intro A hA
    by_cases hx : ∃ x ∈ A, x ∈ T'.decLabels
    · obtain ⟨x, hxA, hxd⟩ := hx
      have hxB : x ∉ remB h := fun hb => hcB x hb hxd
      rcases mem_atomFam.1 hA with rfl | ⟨y, hy, rfl⟩
      · simp at hxA
      · have hxL : x ∈ labelsOf ag G := atomOf_subset_labelsOf y hxA
        refine ⟨atomOf ag T G x, mem_atomFam.2 (Or.inr ⟨x, hxL, rfl⟩), fun z hz => ?_⟩
        rw [← atomOf_eq_of_mem hy hxA]
        exact (atomOf_agree h hlen hcB ag G hxB (fun hb => hcB z hb hz)).symm
    · refine ⟨∅, empty_mem_atomFam, fun z hz => ?_⟩
      simp only [Finset.notMem_empty, iff_false]
      exact fun hzA => hx ⟨z, hzA, hz⟩

end IZP1

namespace RF

open IZP1

variable (R : RF K)

/-- **(IZP′) with a single removed branch for an atom maximum** -/
theorem atomMax_IZP1' (hO : R.OccOnly) (hR : R.IZP') : R.atomMax.IZP1' := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  obtain ⟨hlen, hc⟩ := hcond
  have hcB := remB_not_dec h hc
  obtain ⟨hMA, hAM⟩ := atomFam_match h hlen hcB ag G
  have occ : ∀ M A : Finset S.Y, (∀ z ∈ T'.decLabels, (z ∈ M ↔ z ∈ A)) →
      R.Rb S (agFict ag M) T' ε {none} q = R.Rb S (agFict ag A) T' ε {none} q ∧
        R.Rf S (agFict ag M) T' ε {none} q = R.Rf S (agFict ag A) T' ε {none} q :=
    fun M A hag => hO S (agFict ag M) (agFict ag A) T' ε {none} {none} (fun z hz => by
      rw [agFict_mem_iff, agFict_mem_iff]; exact hag z hz) q
  constructor
  · intro hq
    apply le_antisymm
    · refine R.atomMax_Rb_le ag T' ε fun A hA => ?_
      obtain ⟨M, hM, hag⟩ := hAM A hA
      rw [(occ A M hag).1, (hR S (agFict ag M) hT hT' h ε {none} hc q).1 hq]
      exact R.le_atomMax_Rb ag T ε hM _
    · refine R.atomMax_Rb_le ag T ε fun M hM => ?_
      obtain ⟨A, hA, hag⟩ := hMA M hM
      rw [← (hR S (agFict ag M) hT hT' h ε {none} hc q).1 hq, (occ M A hag).1]
      exact R.le_atomMax_Rb ag T' ε hA q
  · intro hq
    apply le_antisymm
    · refine R.atomMax_Rf_le ag T' ε fun A hA => ?_
      obtain ⟨M, hM, hag⟩ := hAM A hA
      rw [(occ A M hag).2, (hR S (agFict ag M) hT hT' h ε {none} hc q).2 hq]
      exact R.le_atomMax_Rf ag T ε hM _
    · refine R.atomMax_Rf_le ag T ε fun M hM => ?_
      obtain ⟨A, hA, hag⟩ := hMA M hM
      rw [← (hR S (agFict ag M) hT hT' h ε {none} hc q).2 hq, (occ M A hag).2]
      exact R.le_atomMax_Rf ag T' ε hA q

end RF

/-- **odrsuw.ck has (IZP′) for a single removed branch** -/
theorem odrsuw_ck_IZP1' : (odrsuw_ck (K := K)).IZP1' := RF.atomMax_IZP1' _ odrsuw_c_occOnly odrsuw_c_IZP'

end Responsibility
