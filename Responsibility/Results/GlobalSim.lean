import Responsibility.Results.AddLabel

set_option linter.unusedSectionVars false

/-!
# Global scenario transport along a derivation

For responsibility functions that aggregate over the scenarios *outside* the path sum
(variant 5, `Results/Family.lean`), the per-position simulations `DomΦ`/`DomΦ'` of
`Results/AddLabel.lean` are not enough: a resolution of the new tree has to be matched with
one resolution of the old tree such that the likelihoods agree at *all* positions at once.
This file builds such transports along a `Ctx` derivation over the signature morphism
`S.addLabelHom ι` from transports for the local rewrite, and proves the likelihood
equations position by position.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix} {L : GTree S O K → GTree (S.addLabel ι) O K → Type}

/-- resolution transports for a local rewrite, in both directions -/
structure ResTrans (L : GTree S O K → GTree (S.addLabel ι) O K → Type) where
  fwd : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Res t → Res t'
  bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Res t' → Res t

namespace Ctx

/-- resolutions of the old tree, transported to the new tree -/
def resFwd (R : ResTrans L) : {T : GTree S O K} → {T' : GTree (S.addLabel ι) O K} →
    Ctx (S.addLabelHom ι) L T T' → Res T → Res T'
  | _, _, .outcome _, _ => ()
  | _, _, .here l, r => R.fwd l r
  | _, _, .decision _ h, r => fun b => resFwd R (h b) (r b)
  | _, _, .ambiguity _ h, (i, r) => (i, fun j => resFwd R (h j) (r j))
  | _, _, .chance _ _ h, r => fun j => resFwd R (h j) (r j)

/-- resolutions of the new tree, transported back to the old tree -/
def resBk (R : ResTrans L) : {T : GTree S O K} → {T' : GTree (S.addLabel ι) O K} →
    Ctx (S.addLabelHom ι) L T T' → Res T' → Res T
  | _, _, .outcome _, _ => ()
  | _, _, .here l, r' => R.bk l r'
  | _, _, .decision _ h, r' => fun a => resBk R (h a) (r' a)
  | _, _, .ambiguity _ h, (i, r') => (i, fun j => resBk R (h j) (r' j))
  | _, _, .chance _ _ h, r' => fun j => resBk R (h j) (r' j)

variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {Φ : Profile (S.addLabel ι) → Profile S}
  (bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Path t' → Path t)
  (R : ResTrans L) (M : S.Y → Prop)

/-- `likeAt` at the root is `like` (stated separately because `Res.restrict` only reduces once
the tree is a constructor) -/
theorem _root_.Responsibility.likeAt_here {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (σ τ : Profile S) (t : GTree S O K) (r : Res t) :
    likeAt ag G ε σ τ t r .here = like ag G ε σ τ t r := by
  cases t <;> rfl

/-- the likelihood of a transported resolution agrees with the original one, provided it does
so for the local rewrites (`hloc`) -/
theorem like_resFwd (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r : Res t) (σ' τ' : Profile (S.addLabel ι)),
          like ag' G ε σ' τ' t' (R.fwd l r) = like ag G ε (Φ σ') (Φ τ') t r) →
      T.WF → UniqM M T → ∀ (r : Res T) (σ' τ' : Profile (S.addLabel ι)),
        like ag' G ε σ' τ' T' (h.resFwd R r) = like ag G ε (Φ σ') (Φ τ') T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, _, hloc, hwf, hU, r, σ', τ' => hloc l List.mem_cons_self hwf hU r σ' τ'
  | _, _, .decision y hc, hΦ, hloc, hwf, hU, r, σ', τ' => by
      show like ag' G ε σ' τ' (.decision (some y) _) (fun b => resFwd R (hc b) (r b)) =
        like ag G ε (Φ σ') (Φ τ') (.decision y _) r
      simp only [like]
      rw [hag y, hΦ σ' y ⟨.here, rfl⟩, hΦ τ' y ⟨.here, rfl⟩]
      generalize (if ag y ∈ G then σ' (some y) else τ' (some y)) = a
      exact like_resFwd hag (hc a) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.dec a) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
        (hU.step (.dec a)) (r a) σ' τ'
  | _, _, .ambiguity κ hc, hΦ, hloc, hwf, hU, (i, r), σ', τ' =>
      like_resFwd hag (hc i) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.amb i) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
        (hU.step (.amb i)) (r i) σ' τ'
  | _, _, .chance κ p hc, hΦ, hloc, hwf, hU, r, σ', τ' => by
      show like ag' G ε σ' τ' (.chance κ p _) (fun j => resFwd R (hc j) (r j)) =
        like ag G ε (Φ σ') (Φ τ') (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ => congrArg (p j * ·) (like_resFwd hag (hc j)
        (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r j) σ' τ')

theorem like_resBk (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r' : Res t') (σ' τ' : Profile (S.addLabel ι)),
          like ag' G ε σ' τ' t' r' = like ag G ε (Φ σ') (Φ τ') t (R.bk l r')) →
      T.WF → UniqM M T → ∀ (r' : Res T') (σ' τ' : Profile (S.addLabel ι)),
        like ag' G ε σ' τ' T' r' = like ag G ε (Φ σ') (Φ τ') T (h.resBk R r')
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, _, hloc, hwf, hU, r', σ', τ' => hloc l List.mem_cons_self hwf hU r' σ' τ'
  | _, _, .decision y hc, hΦ, hloc, hwf, hU, r', σ', τ' => by
      show like ag' G ε σ' τ' (.decision (some y) _) r' =
        like ag G ε (Φ σ') (Φ τ') (.decision y _) (fun a => resBk R (hc a) (r' a))
      simp only [like]
      rw [hag y, hΦ σ' y ⟨.here, rfl⟩, hΦ τ' y ⟨.here, rfl⟩]
      generalize (if ag y ∈ G then σ' (some y) else τ' (some y)) = a
      exact like_resBk hag (hc a) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.dec a) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
        (hU.step (.dec a)) (r' a) σ' τ'
  | _, _, .ambiguity κ hc, hΦ, hloc, hwf, hU, (i, r'), σ', τ' =>
      like_resBk hag (hc i) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.amb i) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i)
        (hU.step (.amb i)) (r' i) σ' τ'
  | _, _, .chance κ p hc, hΦ, hloc, hwf, hU, r', σ', τ' => by
      show like ag' G ε σ' τ' (.chance κ p _) r' =
        like ag G ε (Φ σ') (Φ τ') (.chance κ p _) (fun j => resBk R (hc j) (r' j))
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ => congrArg (p j * ·) (like_resBk hag (hc j)
        (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r' j) σ' τ')

/-- the likelihoods of a transported resolution agree with the original ones at every
position, provided they do so for the local rewrites (`hloc` at their roots, `hpos` at all
their positions) -/
theorem likeAt_resFwd (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r : Res t) (σ' τ' : Profile (S.addLabel ι)),
          like ag' G ε σ' τ' t' (R.fwd l r) = like ag G ε (Φ σ') (Φ τ') t r) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r : Res t) (σ' τ' : Profile (S.addLabel ι)) (q' : Path t'),
          likeAt ag' G ε σ' τ' t' (R.fwd l r) q' =
            likeAt ag G ε (Φ σ') (Φ τ') t r (bk l q')) →
      T.WF → UniqM M T → ∀ (r : Res T) (σ' τ' : Profile (S.addLabel ι)) (q' : Path T'),
        likeAt ag' G ε σ' τ' T' (h.resFwd R r) q' =
          likeAt ag G ε (Φ σ') (Φ τ') T r (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here l, _, _, hpos, hwf, hU, r, σ', τ', q' => hpos l List.mem_cons_self hwf hU r σ' τ' q'
  | _, _, .decision y hc, hΦ, hloc, _, hwf, hU, r, σ', τ', .here =>
      like_resFwd ag ag' G ε R M hag (.decision y hc) hΦ hloc hwf hU r σ' τ'
  | _, _, .decision y hc, hΦ, hloc, hpos, hwf, hU, r, σ', τ', .cons (.dec b) q' =>
      likeAt_resFwd hag (hc b) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.dec b) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) (r b) σ' τ' q'
  | _, _, .ambiguity κ hc, hΦ, hloc, _, hwf, hU, (i, r), σ', τ', .here =>
      like_resFwd ag ag' G ε R M hag (.ambiguity κ hc) hΦ hloc hwf hU (i, r) σ' τ'
  | _, _, .ambiguity κ hc, hΦ, hloc, hpos, hwf, hU, (i, r), σ', τ', .cons (.amb j) q' =>
      likeAt_resFwd hag (hc j) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.amb j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) (r j) σ' τ' q'
  | _, _, .chance κ p hc, hΦ, hloc, _, hwf, hU, r, σ', τ', .here =>
      like_resFwd ag ag' G ε R M hag (.chance κ p hc) hΦ hloc hwf hU r σ' τ'
  | _, _, .chance κ p hc, hΦ, hloc, hpos, hwf, hU, r, σ', τ', .cons (.chn j) q' =>
      likeAt_resFwd hag (hc j) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r j) σ' τ' q'

/-- the same for resolutions transported back -/
theorem likeAt_resBk (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ σ' z, Occ (some z) T' → Φ σ' z = σ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r' : Res t') (σ' τ' : Profile (S.addLabel ι)),
          like ag' G ε σ' τ' t' r' = like ag G ε (Φ σ') (Φ τ') t (R.bk l r')) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r' : Res t') (σ' τ' : Profile (S.addLabel ι)) (q' : Path t'),
          likeAt ag' G ε σ' τ' t' r' q' =
            likeAt ag G ε (Φ σ') (Φ τ') t (R.bk l r') (bk l q')) →
      T.WF → UniqM M T → ∀ (r' : Res T') (σ' τ' : Profile (S.addLabel ι)) (q' : Path T'),
        likeAt ag' G ε σ' τ' T' r' q' =
          likeAt ag G ε (Φ σ') (Φ τ') T (h.resBk R r') (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here l, _, _, hpos, hwf, hU, r', σ', τ', q' => hpos l List.mem_cons_self hwf hU r' σ' τ' q'
  | _, _, .decision y hc, hΦ, hloc, _, hwf, hU, r', σ', τ', .here =>
      like_resBk ag ag' G ε R M hag (.decision y hc) hΦ hloc hwf hU r' σ' τ'
  | _, _, .decision y hc, hΦ, hloc, hpos, hwf, hU, r', σ', τ', .cons (.dec b) q' =>
      likeAt_resBk hag (hc b) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.dec b) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) (r' b) σ' τ' q'
  | _, _, .ambiguity κ hc, hΦ, hloc, _, hwf, hU, (i, r'), σ', τ', .here =>
      like_resBk ag ag' G ε R M hag (.ambiguity κ hc) hΦ hloc hwf hU (i, r') σ' τ'
  | _, _, .ambiguity κ hc, hΦ, hloc, hpos, hwf, hU, (i, r'), σ', τ', .cons (.amb j) q' =>
      likeAt_resBk hag (hc j) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.amb j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) (r' j) σ' τ' q'
  | _, _, .chance κ p hc, hΦ, hloc, _, hwf, hU, r', σ', τ', .here =>
      like_resBk ag ag' G ε R M hag (.chance κ p hc) hΦ hloc hwf hU r' σ' τ'
  | _, _, .chance κ p hc, hΦ, hloc, hpos, hwf, hU, r', σ', τ', .cons (.chn j) q' =>
      likeAt_resBk hag (hc j) (fun σ'' z hz => hΦ σ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r' j) σ' τ' q'

end Ctx

/-! ### The same over the identity morphism (no profile transport) -/

section idmorph
variable {L : GTree S O K → GTree S O K → Type}

/-- a backward resolution transport for a local rewrite over the same signature -/
structure ResTransId (L : GTree S O K → GTree S O K → Type) where
  bk : ∀ {t t' : GTree S O K}, L t t' → Res t' → Res t

namespace Ctx

/-- resolutions of the new tree transported back along a derivation over `SigHom.id` -/
def resBkId (R : ResTransId L) : {T T' : GTree S O K} → Ctx (SigHom.id S) L T T' → Res T' → Res T
  | _, _, .outcome _, _ => ()
  | _, _, .here l, r' => R.bk l r'
  | _, _, .decision _ h, r' => fun a => resBkId R (h a) (r' a)
  | _, _, .ambiguity _ h, (i, r') => (i, fun j => resBkId R (h j) (r' j))
  | _, _, .chance _ _ h, r' => fun j => resBkId R (h j) (r' j)

variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t) (R : ResTransId L)

theorem like_resBkId : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
    (∀ {t t'} (l : L t t') (r' : Res t') (σ τ : Profile S),
      like ag G ε σ τ t' r' = like ag G ε σ τ t (R.bk l r')) →
    ∀ (r' : Res T') (σ τ : Profile S), like ag G ε σ τ T' r' = like ag G ε σ τ T (h.resBkId R r')
  | _, _, .outcome _, _, _, _, _ => rfl
  | _, _, .here l, hloc, r', σ, τ => hloc l r' σ τ
  | _, _, .decision y hc, hloc, r', σ, τ => by
      show like ag G ε σ τ (.decision y _) r' =
        like ag G ε σ τ (.decision y _) (fun a => resBkId R (hc a) (r' a))
      simp only [like]
      exact like_resBkId (hc _) hloc (r' _) σ τ
  | _, _, .ambiguity κ hc, hloc, (i, r'), σ, τ => like_resBkId (hc i) hloc (r' i) σ τ
  | _, _, .chance κ p hc, hloc, r', σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' =
        like ag G ε σ τ (.chance κ p _) (fun j => resBkId R (hc j) (r' j))
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ => congrArg (p j * ·) (like_resBkId (hc j) hloc (r' j) σ τ)

theorem likeAt_resBkId : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
    (∀ {t t'} (l : L t t') (r' : Res t') (σ τ : Profile S),
      like ag G ε σ τ t' r' = like ag G ε σ τ t (R.bk l r')) →
    (∀ {t t'} (l : L t t') (r' : Res t') (σ τ : Profile S) (q' : Path t'),
      likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t (R.bk l r') (bk l q')) →
    ∀ (r' : Res T') (σ τ : Profile S) (q' : Path T'),
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T (h.resBkId R r') (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, .here => rfl
  | _, _, .here l, _, hpos, r', σ, τ, q' => hpos l r' σ τ q'
  | _, _, .decision y hc, hloc, _, r', σ, τ, .here =>
      like_resBkId ag G ε R (.decision y hc) hloc r' σ τ
  | _, _, .decision y hc, hloc, hpos, r', σ, τ, .cons (.dec b) q' =>
      likeAt_resBkId (hc b) hloc hpos (r' b) σ τ q'
  | _, _, .ambiguity κ hc, hloc, _, (i, r'), σ, τ, .here =>
      like_resBkId ag G ε R (.ambiguity κ hc) hloc (i, r') σ τ
  | _, _, .ambiguity κ hc, hloc, hpos, (i, r'), σ, τ, .cons (.amb j) q' =>
      likeAt_resBkId (hc j) hloc hpos (r' j) σ τ q'
  | _, _, .chance κ p hc, hloc, _, r', σ, τ, .here =>
      like_resBkId ag G ε R (.chance κ p hc) hloc r' σ τ
  | _, _, .chance κ p hc, hloc, hpos, r', σ, τ, .cons (.chn j) q' =>
      likeAt_resBkId (hc j) hloc hpos (r' j) σ τ q'

end Ctx

end idmorph

/-! ### Likelihoods at positions of a relabelled tree -/

section relabel
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem likeAt_relabelA (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path (t.relabel (S.addLabelHom ι))),
      likeAt ag' G ε σ' τ' (t.relabel (S.addLabelHom ι)) r.relabelA q =
        likeAt ag G ε (Profile.pullA σ') (Profile.pullA τ') t r (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, r, .here => like_relabelA ag ag' G ε hag σ' τ' _ r
  | .decision _ child, r, .cons (.dec b) q => likeAt_relabelA hag σ' τ' (r b) q
  | .ambiguity _ _, r, .here => like_relabelA ag ag' G ε hag σ' τ' _ r
  | .ambiguity _ _, (_, r), .cons (.amb j) q => likeAt_relabelA hag σ' τ' (r j) q
  | .chance _ _ _, r, .here => like_relabelA ag ag' G ε hag σ' τ' _ r
  | .chance _ _ _, r, .cons (.chn j) q => likeAt_relabelA hag σ' τ' (r j) q

theorem likeAt_relabelBackA (hag : ∀ y, ag' (some y) = ag y) (σ' τ' : Profile (S.addLabel ι)) :
    ∀ {t : GTree S O K} (r' : Res (t.relabel (S.addLabelHom ι))) (q : Path (t.relabel (S.addLabelHom ι))),
      likeAt ag' G ε σ' τ' (t.relabel (S.addLabelHom ι)) r' q =
        likeAt ag G ε (Profile.pullA σ') (Profile.pullA τ') t r'.relabelBackA
          (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, r', .here => like_relabelBackA ag ag' G ε hag σ' τ' _ r'
  | .decision _ child, r', .cons (.dec b) q => likeAt_relabelBackA hag σ' τ' (r' b) q
  | .ambiguity _ _, r', .here => like_relabelBackA ag ag' G ε hag σ' τ' _ r'
  | .ambiguity _ _, (_, r'), .cons (.amb j) q => likeAt_relabelBackA hag σ' τ' (r' j) q
  | .chance _ _ _, r', .here => like_relabelBackA ag ag' G ε hag σ' τ' _ r'
  | .chance _ _ _, r', .cons (.chn j) q => likeAt_relabelBackA hag σ' τ' (r' j) q

/-- likelihoods at a position only depend on the profiles at labels occurring in the tree -/
theorem likeAt_congr_labels {σ σ' τ τ' : Profile S} (t : GTree S O K)
    (h : ∀ y, Occ y t → σ y = σ' y ∧ τ y = τ' y) (r : Res t) (q : Path t) :
    likeAt ag G ε σ τ t r q = likeAt ag G ε σ' τ' t r q :=
  like_congr_labels ag G ε q.subtree (fun y hy => h y (Occ.of_path q hy)) _

end relabel

end Responsibility
