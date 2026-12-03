import Responsibility.Results.ReachSim
import Responsibility.Results.Variant_odqsuw

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies (AMF)

Removing a possibility of an ambiguity node: a scenario of the new tree is matched by the
scenario of the old tree that resolves the node the same way (`AMF.bkRes`).  Likelihoods agree
everywhere, reachable positions map to reachable positions, so every risk at a remaining
decision node of the new tree is bounded by the risk at its image (`ReachSpecLe.Rf_odrsuw_le`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section AMF_odrsuw
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the scenario relation of (AMF): the old node is resolved as the new one -/
def AMF.Rel : ∀ {t t' : GTree S O K}, AMF t t' → Res t → Res t' → Prop
  | _, _, l, r, r' => r = AMF.bkRes l r'

theorem AMF.reachSpecLe : ReachSpecLe (K := K) ag G ε AMF.bk (fun _ => True) AMF.Rel where
  ex l _ _ r' := ⟨AMF.bkRes l r', rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    subst hrel
    cases l with
    | remove ι child =>
      obtain ⟨i, r'⟩ := r'
      rfl
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' _
    subst hrel
    exact AMF.likeAt_bk ag G ε l r' σ τ q'
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
    subst hrel
    cases l with
    | remove ι child =>
      obtain ⟨i, r'⟩ := r'
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | amb j =>
          obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq'
          have hij : i = j := of_decide_eq_true h1
          exact (Bool.and_eq_true _ _).mpr ⟨by simp [hij], hq⟩

variable {T T' : GTree S O K}

theorem Rf_odrsuw_AMF_le (hT : T.WF) (h : Ctx (SigHom.id S) AMF T T') (q' : Path T')
    (hq : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' ≤ Rf_odrsuw ownerInfo ag G ε T (h.back AMF.bk q') :=
  (AMF.reachSpecLe ag G ε).Rf_odrsuw_le h hT (fun _ _ => trivial)
    (Ctx.back_label AMF.bk h fun l _ => AMF.lab l) q' hq

end AMF_odrsuw

/-- variant 6 satisfies (AMF) -/
theorem odrsuw_AMF : (odrsuw (ownerInfos K)).AMF := fun _ ag _ _ hT _ h _ _ G q hq =>
  Rf_odrsuw_AMF_le ag G _ hT h q hq

end Responsibility
