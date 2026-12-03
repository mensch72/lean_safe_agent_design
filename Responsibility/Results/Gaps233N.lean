import Responsibility.Results.RecallGSA

/-!
# Round 4 (agent C): (GSApgr) for variant 8 (odrsuw.i)

`RF.labelClosure_GSApgr`: the label closure keeps (GSA-pgr), as the atom closure does
(`RF.atomClosure_GSApgr`): a set of labels of `G ∪ G'` is the union of its labels of `G` and its
other labels (labels of `G'`); the fictitious group owning it is the union of the two fictitious
groups of a two-agent assignment, which inherits perfect group recall.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF ℚ)

theorem labelClosure_GSApgr (hO : R.OwnOnly) (h : R.GSApgr) : R.labelClosure.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  have split : ∀ M ⊆ labelsOf ag (G ∪ G'),
      R.Rb S (agFict ag M) T ε {none} p ≤ R.labelClosure.Rb S ag T ε G p + R.labelClosure.Rb S ag T ε G' p ∧
      R.Rf S (agFict ag M) T ε {none} p ≤ R.labelClosure.Rf S ag T ε G p + R.labelClosure.Rf S ag T ε G' p := by
    intro M hMsub
    set M₁ := M.filter fun y => ag y ∈ G
    set M₂ := M.filter fun y => ag y ∉ G
    have hM₁ : M₁ ⊆ labelsOf ag G := fun y hy => mem_labelsOf.2 (Finset.mem_filter.1 hy).2
    have hM₂ : M₂ ⊆ labelsOf ag G' := fun y hy => by
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      have := mem_labelsOf.1 (hMsub hy1)
      exact mem_labelsOf.2 ((Finset.mem_union.1 this).resolve_left hy2)
    let ag₂ : S.Y → Option Bool := fun y => if y ∈ M then some (decide (ag y ∈ G)) else none
    have e₀ : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some true} ∪ {some false} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · simp only [ag₂, if_pos hy, Finset.mem_union, Finset.mem_singleton, Option.some.injEq]
        cases decide (ag y ∈ G) <;> simp [hy]
      · simp [ag₂, hy]
    have e₁ : ∀ y, agFict ag M₁ y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some true} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · by_cases hg : ag y ∈ G <;> simp [ag₂, M₁, hy, hg]
      · simp [ag₂, M₁, hy]
    have e₂ : ∀ y, agFict ag M₂ y ∈ ({none} : Finset (Option I)) ↔
        ag₂ y ∈ ({some false} : Finset (Option Bool)) := fun y => by
      rw [agFict_mem_iff]
      by_cases hy : y ∈ M
      · by_cases hg : ag y ∈ G <;> simp [ag₂, M₂, hy, hg]
      · simp [ag₂, M₂, hy]
    have hpgr₂ : T.PerfectGroupRecall ag₂ ({some true} ∪ {some false}) := by
      refine hpgr.mono fun y hy => ?_
      have := (e₀ y).2 hy
      rw [agFict_mem_iff] at this
      exact mem_labelsOf.1 (hMsub this)
    obtain ⟨hb, hf⟩ := h S ag₂ T hT ε {some true} {some false} hpgr₂ p
    have k₀ := hO S (agFict ag M) ag₂ T ε {none} _ e₀ p
    have k₁ := hO S (agFict ag M₁) ag₂ T ε {none} _ e₁ p
    have k₂ := hO S (agFict ag M₂) ag₂ T ε {none} _ e₂ p
    refine ⟨?_, ?_⟩
    · rw [k₀.1]
      refine hb.trans (add_le_add ?_ ?_)
      · rw [← k₁.1]; exact R.le_labelClosure_Rb ag T ε hM₁ p
      · rw [← k₂.1]; exact R.le_labelClosure_Rb ag T ε hM₂ p
    · rw [k₀.2]
      refine hf.trans (add_le_add ?_ ?_)
      · rw [← k₁.2]; exact R.le_labelClosure_Rf ag T ε hM₁ p
      · rw [← k₂.2]; exact R.le_labelClosure_Rf ag T ε hM₂ p
  exact ⟨R.labelClosure_Rb_le ag T ε fun M hM => (split M hM).1,
    R.labelClosure_Rf_le ag T ε fun M hM => (split M hM).2⟩

end RF

/-- **6^n = variant 8 has (GSA-pgr)** -/
theorem odrsuw_i_GSApgr : (odrsuw_i ℚ).GSApgr := RF.labelClosure_GSApgr _ odrsuw_ownOnly odrsuw_GSApgr

end Responsibility
