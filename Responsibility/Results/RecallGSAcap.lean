import Responsibility.Results.RecallGSA
import Responsibility.Results.Cap

/-!
# (GSA-pgr) for the capped atom closures odrsuw.tv, eodpsuw.tv, eodksuw.tv

`min(·, 1)` keeps subadditivity of nonnegative values: if `x ≤ a + b` with `a, b ≥ 0`, then
`min(x, 1) ≤ min(a, 1) + min(b, 1)` (`RF.cap_GSApgr`).  The atom closures are nonnegative
(each is at least its base at the empty union of atoms).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem min_one_le_add {x a b : K} (hx : x ≤ a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min x 1 ≤ min a 1 + min b 1 := by
  rcases le_total a 1 with h1 | h1 <;> rcases le_total b 1 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; linarith [min_le_left x 1]
  · rw [min_eq_left h1, min_eq_right h2]; linarith [min_le_right x 1]
  · rw [min_eq_right h1, min_eq_left h2]; linarith [min_le_right x 1]
  · rw [min_eq_right h1, min_eq_right h2]; linarith [min_le_right x 1]

namespace RF

variable (R : RF K)

/-- the cap keeps (GSA-pgr) of a nonnegative function -/
theorem cap_GSApgr (h : R.GSApgr)
    (hnn : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (p : Path T),
      0 ≤ R.Rb S ag T ε G p ∧ 0 ≤ R.Rf S ag T ε G p) : R.cap.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  obtain ⟨hb, hf⟩ := h S ag T hT ε G G' hpgr p
  exact ⟨min_one_le_add hb (hnn S ag T ε G p).1 (hnn S ag T ε G' p).1,
    min_one_le_add hf (hnn S ag T ε G p).2 (hnn S ag T ε G' p).2⟩

/-- an atom closure of a nonnegative function is nonnegative -/
theorem atomClosure_nonneg
    (hnn : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (p : Path T),
      0 ≤ R.Rb S ag T ε G p ∧ 0 ≤ R.Rf S ag T ε G p)
    {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T) :
    0 ≤ R.atomClosure.Rb S ag T ε G p ∧ 0 ≤ R.atomClosure.Rf S ag T ε G p :=
  ⟨(hnn S (agFict ag ∅) T ε {none} p).1.trans (R.le_atomClosure_Rb ag T ε (empty_mem_atomSets ag T G) p),
    (hnn S (agFict ag ∅) T ε {none} p).2.trans (R.le_atomClosure_Rf ag T ε (empty_mem_atomSets ag T G) p)⟩

end RF

/-- **odrsuw.tv has (GSA-pgr)** -/
theorem odrsuw_tv_GSApgr : (odrsuw_tv K).GSApgr :=
  (odrsuw_t K).cap_GSApgr odrsuw_t_GSApgr (RF.atomClosure_nonneg _ fun _ _ _ _ _ _ p =>
    ⟨Rb_odrsuw_nonneg _ _ _ _ p, Rf_odrsuw_nonneg _ _ _ _ p⟩)

/-- **eodpsuw.tv has (GSA-pgr)** -/
theorem eodpsuw_tv_GSApgr : (eodpsuw_tv K).GSApgr :=
  (eodpsuw_t K).cap_GSApgr eodpsuw_t_GSApgr (RF.atomClosure_nonneg _ fun _ _ _ _ _ _ p =>
    ⟨Rb_eodpsuw_nonneg _ _ _ _ p, Rf_eodpsuw_nonneg _ _ _ _ p⟩)

/-- **eodksuw.tv has (GSA-pgr)** -/
theorem eodksuw_tv_GSApgr : (eodksuw_tv K).GSApgr :=
  (eodksuw_t K).cap_GSApgr eodksuw_t_GSApgr (RF.atomClosure_nonneg _ fun _ _ _ _ _ _ p =>
    ⟨Rb_eodksuw_nonneg _ _ _ _ p, Rf_eodksuw_nonneg _ _ _ _ p⟩)

/-- (GSA-pgr) for the nine functions: odrsuw, eodpsuw, eodksuw, their atom closures and caps -/
theorem candidates_GSApgr :
    (odrsuw (ownerInfos K)).GSApgr ∧ (eodpsuw (ownerInfos K)).GSApgr ∧ (eodksuw (ownerInfos K)).GSApgr ∧
      (odrsuw_t K).GSApgr ∧ (eodpsuw_t K).GSApgr ∧ (eodksuw_t K).GSApgr ∧
      (odrsuw_tv K).GSApgr ∧ (eodpsuw_tv K).GSApgr ∧ (eodksuw_tv K).GSApgr :=
  ⟨odrsuw_GSApgr, eodpsuw_GSApgr, eodksuw_GSApgr, odrsuw_t_GSApgr, eodpsuw_t_GSApgr, eodksuw_t_GSApgr,
    odrsuw_tv_GSApgr, eodpsuw_tv_GSApgr, eodksuw_tv_GSApgr⟩

end Responsibility
