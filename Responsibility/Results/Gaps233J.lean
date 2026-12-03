import Responsibility.Results.Gaps233G

/-!
# Round 4 (agent C): (Reindex) for variant 5 and 5^c

A full local specification for re-indexing the successors of an ambiguity or chance node:
the same branch is selected and *every* branch is resolved alike (`Reindex.FRel`; the relation
of `Results/WeightedInv.lean` only fixes the selected branch).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- the full scenario relation of (Reindex) -/
def Reindex.FRel : ∀ {t t' : GTree S O ℚ}, Reindex t t' → Res t → Res t' → Prop
  | _, _, .amb _ _ e _, (i, f), (j, g) => i = e j ∧ ∀ j', g j' = f (e j')
  | _, _, .chn _ _ e _ _, f, g => ∀ j, g j = f (e j)

theorem Reindex.castT_family' {κ : Type} (c : κ → GTree S O K) (g : ∀ k, Res (c k)) {k₁ k₂ : κ}
    (hk : k₁ = k₂) (h : c k₁ = c k₂) : Res.castT h (g k₁) = g k₂ := by
  subst hk; rfl

section spec
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem Reindex.flike {t t' : GTree S O ℚ} (l : Reindex t t') {r : Res t} {r' : Res t'}
    (hrel : Reindex.FRel l r r') (σ τ : Profile S) :
    like ag G ε σ τ t' r' = like ag G ε σ τ t r := by
  cases l with
  | amb ι ι' e child =>
    obtain ⟨i, f⟩ := r
    obtain ⟨j, g⟩ := r'
    obtain ⟨rfl, h2⟩ := hrel
    show like ag G ε σ τ (child (e j)) (g j) = like ag G ε σ τ (child (e j)) (f (e j))
    rw [h2]
  | chn ι ι' e p child =>
    replace hrel : ∀ j, r' j = r (e j) := hrel
    show (ι'.elems.map fun j => p (e j) * like ag G ε σ τ (child (e j)) (r' j)).sum =
      (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
    simp only [hrel]
    exact Ix.sum_map_equiv e fun i => p i * like ag G ε σ τ (child i) (r i)

theorem Reindex.fullSpec : FullSpec ag G ε Reindex.bk (fun _ => True) Reindex.FRel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | amb ι ι' e child =>
      obtain ⟨j, g⟩ := r'
      exact ⟨(e j, fun i => Res.castT (congrArg child (e.apply_symm_apply i)) (g (e.symm i))),
        rfl, fun j' =>
          (Reindex.castT_family' (fun j => child (e j)) g (e.symm_apply_apply j') _).symm⟩
    | chn ι ι' e p child =>
      exact ⟨fun i => Res.castT (congrArg child (e.apply_symm_apply i)) (r' (e.symm i)),
        fun j => (Reindex.castT_family' (fun j => child (e j)) r' (e.symm_apply_apply j) _).symm⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | amb ι ι' e child =>
      obtain ⟨i, f⟩ := r
      exact ⟨(e.symm i, fun j => f (e j)), (e.apply_symm_apply i).symm, fun _ => rfl⟩
    | chn ι ι' e p child => exact ⟨fun j => r (e j), fun _ => rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    exact Reindex.flike ag G ε l hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q'
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact Reindex.flike ag G ε (.amb ι ι' e child) hrel σ τ
      | cons s q =>
        obtain ⟨i, f⟩ := r
        obtain ⟨j, g⟩ := r'
        obtain ⟨-, h2⟩ := hrel
        cases s with
        | amb j₁ =>
          show likeAt ag G ε σ τ (child (e j₁)) (g j₁) q =
            likeAt ag G ε σ τ (child (e j₁)) (f (e j₁)) q
          rw [h2 j₁]
    | chn ι ι' e p child =>
      cases q' with
      | here => exact Reindex.flike ag G ε (.chn ι ι' e p child) hrel σ τ
      | cons s q =>
        replace hrel : ∀ j, r' j = r (e j) := hrel
        cases s with
        | chn j₁ =>
          show likeAt ag G ε σ τ (child (e j₁)) (r' j₁) q =
            likeAt ag G ε σ τ (child (e j₁)) (r (e j₁)) q
          rw [hrel j₁]

end spec

theorem Reindex.surj_local {t t' : GTree S O K} (l : Reindex t t') (q : Path t) (y : S.Y)
    (hy : q.subtree.label? = some y) :
    ∃ q' : Path t', Reindex.bk l q' = q ∧ q'.subtree.label? = some y := by
  cases l with
  | amb ι ι' e child =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb i₀ =>
        obtain ⟨j, rfl⟩ := e.surjective i₀
        exact ⟨.cons (.amb j) q₀, rfl, hy⟩
  | chn ι ι' e p child =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn i₀ =>
        obtain ⟨j, rfl⟩ := e.surjective i₀
        exact ⟨.cons (.chn j) q₀, rfl, hy⟩

/-- **variant 5 satisfies (Reindex)** -/
theorem odqsuw_Reindex : (odqsuw (ownerInfos ℚ)).Reindex :=
  FullSpec.odqsuw_inv (bk := Reindex.bk) (cond := fun _ _ _ _ _ _ _ _ _ => True)
    (Good := fun _ => True) (Rel := Reindex.FRel) (fun ag G ε _ => Reindex.fullSpec ag G ε)
    (by intros; trivial)
    (by
      intro I O _ S ag G ε _ T T' h hT _
      exact ⟨_, _, Ctx.simSpecIM Reindex.bk h hT (UniqM.false T)
        (UniqM.false T') (fun _ _ => trivial) (fun _ h => h)
        (Reindex.localSpec (K := ℚ) ag G ε (Occ · T')).toLocalSpecIM⟩)
    (by
      intro I O _ S ag G T T' h _ _ q y _ hy
      exact Ctx.back_surj Reindex.bk (fun _ => True) h
        (fun l _ q y _ hy => Reindex.surj_local l q y hy) q y trivial hy)

/-- **5^c satisfies (Reindex)** -/
theorem odqsuw_g_Reindex : (odqsuw (ownerInfos ℚ)).closure.Reindex := RF.closure_Reindex _ odqsuw_Reindex

end Responsibility
