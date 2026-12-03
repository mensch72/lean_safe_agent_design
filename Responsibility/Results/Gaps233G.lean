import Responsibility.Results.IST_odqsuw

/-!
# Round 4 (agent C): invariances of variant 5 by full scenario correspondences

Variant 5 maximises over the whole information class, reachable or not, so the scenario
correspondences of `Results/ReachSim.lean` (likelihoods agreeing at the reachable positions)
are not enough.  A *full* local specification (`FullSpec`) relates the resolutions of the two
sides of a local rewrite so that

* every resolution of either side has a related one of the other (`ex`, `ex'`),
* related resolutions have the same likelihood at the root (`root`) and at *every* position of
  the new side and its image (`pos`).

Lifted along a derivation (`Ctx.RelRes`), related resolutions have the same likelihoods at all
corresponding positions (`FullSpec.likeAt_rel`).  With the prefix correspondence of a
`SimSpecIM` and the back map hitting every labelled position of the old tree whose label occurs
in the new one, the per-scenario risks of corresponding decision steps agree, hence the
scenario maxima: `FullSpec.Rb_odqsuw_eq`, `FullSpec.Rf_odqsuw_eq` (the argument of `IST.Rb_odqsuw_eq`,
`Results/IST_odqsuw.lean`, for an abstract rewrite).

Instances: (INP) (all branches resolved alike) and (IZP′) (the removed zero-probability
branch is resolved arbitrarily; its labels occur nowhere else).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}
variable {L : GTree S O K → GTree S O K → Type}

section spec
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
variable (Good : ∀ {t t' : GTree S O K}, L t t' → Prop)

/-- local data of a full scenario correspondence -/
structure FullSpec (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop where
  ex : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r' : Res t', ∃ r, Rel l r r'
  ex' : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r : Res t, ∃ r', Rel l r r'
  root : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ σ τ : Profile S, like ag G ε σ τ t' r' = like ag G ε σ τ t r
  pos : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (σ τ : Profile S) (q' : Path t'),
    likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t r (bk l q')

variable {ag G ε bk Good} {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}

namespace FullSpec

variable (hF : FullSpec ag G ε bk Good Rel)
include hF

theorem relRes_ex : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r' : Res T', ∃ r : Res T, Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r' => hF.ex l hwf (hg _ List.mem_cons_self) r'
  | _, _, .decision _ hc, hwf, hg, r' =>
      have ih := fun a => relRes_ex (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r' a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r') =>
      have ih := fun j => relRes_ex (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r' =>
      have ih := fun j => relRes_ex (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem relRes_ex' : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r : Res T, ∃ r' : Res T', Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r => hF.ex' l hwf (hg _ List.mem_cons_self) r
  | _, _, .decision _ hc, hwf, hg, r =>
      have ih := fun a => relRes_ex' (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r) =>
      have ih := fun j => relRes_ex' (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r =>
      have ih := fun j => relRes_ex' (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem like_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ σ τ : Profile S, like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ => hF.root l hwf (hg _ List.mem_cons_self) hrel σ τ
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.decision y _) r' = like ag G ε σ τ (.decision y _) r
      simp only [like]
      exact like_rel (hc _) (hwf.decision _)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hx⟩)) (r _) (r' _) (hrel _) σ τ
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact like_rel (hc i) (hwf.ambiguity i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) (r i) (r' i) (hrel i) σ τ
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' = like ag G ε σ τ (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ =>
        congrArg (p j * ·) (like_rel (hc j) (hwf.chance.2.2 j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j) σ τ)

/-- related scenarios have the same likelihoods at all corresponding positions -/
theorem likeAt_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (σ τ : Profile S) (q' : Path T'),
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ, q' =>
      hF.pos l hwf (hg _ List.mem_cons_self) hrel σ τ q'
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hF.like_rel (.decision y hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .cons (.dec b) q' =>
      likeAt_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        σ τ q'
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ (.ambiguity κ _) (i', r')).trans
        ((hF.like_rel (.ambiguity κ hc) hwf hg (i, r) (i', r') hrel σ τ).trans
          (likeAt_here ag G ε σ τ (.ambiguity κ _) (i, r)).symm)
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .cons (.amb j) q' => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact likeAt_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q'
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hF.like_rel (.chance κ p hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .cons (.chn j) q' =>
      likeAt_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q'

end FullSpec

end spec

/-! ### Variant 5 along a full correspondence -/

section v5
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K} (f : Path T' → Path T)
  (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y)
  (hsurj : ∀ (q : Path T) (y : S.Y), Occ y T' → q.subtree.label? = some y →
    ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y)

include hlab hsurj in
theorem cmax_eq_of_surj (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    {F : Path T → K} {F' : Path T' → K}
    (hF : ∀ q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q', F' q'' = F (f q'')) :
    cmax ownerInfo ag G T' q' F' = cmax ownerInfo ag G T (f q') F := by
  have hb := hlab q' z hq'
  unfold cmax
  apply le_antisymm
  · refine lmax_le F' (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T' ag G q'))
      fun q'' hq'' => ?_
    rw [hF q'' hq'']
    exact le_lmax F ((ownerInfo_mem_cls ag G hb _).2
      (hlab q'' z ((ownerInfo_mem_cls ag G hq' q'').1 hq'')))
  · refine lmax_le F (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T ag G _))
      fun q hq => ?_
    obtain ⟨q'', hq''b, hq''l⟩ := hsurj q z ⟨q', hq'⟩ ((ownerInfo_mem_cls ag G hb q).1 hq)
    have hm : q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q' :=
      (ownerInfo_mem_cls ag G hq' q'').2 hq''l
    rw [← hq''b, ← hF q'' hm]
    exact le_lmax F' hm

variable {τ : Profile S} {r : Res T} {r' : Res T'}

include hlab hsurj in
theorem term_eq_of_surj
    (H : ∀ σ q'', likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    (cmax ownerInfo ag G T' q' fun q'' =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T' r' q'') -
          (pmin fun σ => likeAt ag G ε σ τ T' r' q'')) =
      cmax ownerInfo ag G T (f q') fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) :=
  cmax_eq_of_surj ag G f hlab hsurj q' hq' fun q'' _ => by
    congr 1 <;> exact pmin_congr fun σ => H _ q''

variable {M M' : S.Y → Prop}

include hsurj in
theorem pathSum_odqsuw_eq_of_surj (hs : SimSpecIM ag G ε f M M')
    (H : ∀ σ q'', likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (q' : Path T') :
    pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eq_zero_of_single ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  unfold riskZ
  rw [hs1, hs2]
  simp only
  exact (term_eq_of_surj ag G ε f hs.lab hsurj H q' hy a).symm

include hsurj in
/-- **variant 5 is invariant along a two-sided full scenario correspondence** -/
theorem Rb_odqsuw_eq_of_full (hs : SimSpecIM ag G ε f M M')
    (H1 : ∀ r' : Res T', ∃ r : Res T, ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (H2 : ∀ r : Res T, ∃ r' : Res T', ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (q' : Path T') :
    Rb_odqsuw ownerInfo ag G ε T' q' = Rb_odqsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_odqsuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hr⟩ := H1 r'
    rw [pathSum_odqsuw_eq_of_surj ag G ε f hsurj hs (fun σ q'' => hr σ τ q'') q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hr⟩ := H2 r
    rw [← pathSum_odqsuw_eq_of_surj ag G ε f hsurj hs (fun σ q'' => hr σ τ q'') q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q') τ r'

include hlab hsurj in
theorem rhoDec_odqsuw_eq_of_full
    (H1 : ∀ r' : Res T', ∃ r : Res T, ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (H2 : ∀ r : Res T, ∃ r' : Res T', ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    rhoDec ownerInfo ag G ε T' q' z a = rhoDec ownerInfo ag G ε T (f q') z a := by
  unfold rhoDec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hr⟩ := H1 r'
    rw [term_eq_of_surj ag G ε f hlab hsurj (fun σ q'' => hr σ τ q'') q' hq' a]
    exact le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (f q') fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hr⟩ := H2 r
    rw [← term_eq_of_surj ag G ε f hlab hsurj (fun σ q'' => hr σ τ q'') q' hq' a]
    exact le_pmax_rmax (fun τ r' => cmax ownerInfo ag G T' q' fun q'' =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T' r' q'') -
        (pmin fun σ => likeAt ag G ε σ τ T' r' q'')) τ r'

include hlab hsurj in
theorem Rf_odqsuw_eq_of_full
    (H1 : ∀ r' : Res T', ∃ r : Res T, ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (H2 : ∀ r : Res T, ∃ r' : Res T', ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (f q''))
    (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odqsuw ownerInfo ag G ε T' q' = Rf_odqsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_odqsuw_eq_lmax ag G ε q' hz, Rf_odqsuw_eq_lmax ag G ε (f q') (hlab q' z hz)]
  exact lmax_congr _ fun a _ => rhoDec_odqsuw_eq_of_full ag G ε f hlab hsurj H1 H2 q' hz a

end v5

/-- the invariance of variant 5 from a full local specification -/
theorem FullSpec.odqsuw_inv {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop)
    (Good : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Prop)
    (Rel : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop)
    (hF : ∀ {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I)
      (ε : Event O) [DecidablePred ε], FullSpec ag G ε bk Good Rel)
    (hgood : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF → cond I O S ag G T T' h →
      ∀ x ∈ h.locals, Good x.2.2)
    (hsim : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (ε : Event O) [DecidablePred ε] {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      T.WF → cond I O S ag G T T' h → ∃ M M' : S.Y → Prop, SimSpecIM ag G ε (h.back bk) M M')
    (hsurj : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF → cond I O S ag G T T' h →
      ∀ (q : Path T) (y : S.Y), Occ y T' → q.subtree.label? = some y →
        ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y) :
    (odqsuw (ownerInfos K)).InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT _ h ε _ G hc q'
  obtain ⟨M, M', hs⟩ := hsim S ag G ε h hT hc
  have hg := hgood S ag G h hT hc
  have hs' := hsurj S ag G h hT hc
  have H1 : ∀ r' : Res T', ∃ r : Res T, ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (h.back bk q'') := fun r' => by
    obtain ⟨r, hr⟩ := (hF ag G ε).relRes_ex h hT hg r'
    exact ⟨r, fun σ τ q'' => (hF ag G ε).likeAt_rel h hT hg r r' hr σ τ q''⟩
  have H2 : ∀ r : Res T, ∃ r' : Res T', ∀ σ τ q'',
      likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (h.back bk q'') := fun r => by
    obtain ⟨r', hr⟩ := (hF ag G ε).relRes_ex' h hT hg r
    exact ⟨r', fun σ τ q'' => (hF ag G ε).likeAt_rel h hT hg r r' hr σ τ q''⟩
  exact ⟨fun _ => Rb_odqsuw_eq_of_full ag G ε (h.back bk) hs' hs H1 H2 q',
    fun hd => Rf_odqsuw_eq_of_full ag G ε (h.back bk) hs.lab hs' H1 H2 q' hd⟩

end Responsibility
