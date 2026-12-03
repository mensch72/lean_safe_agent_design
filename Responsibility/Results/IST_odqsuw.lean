import Responsibility.Results.IOA_odqsuw
import Responsibility.Results.Prop2_odrsuw
import Responsibility.Results.Closure

/-!
# Variant 5 satisfies (IST)

Removing nodes with a single successor (a one-branch ambiguity node, a sure-thing chance
node, a single-action complete-information decision node) leaves the profiles unchanged and
relates the resolutions of the two trees by the relation of `Results/Prop2_odrsuw.lean`
(`IST.Rel`: the removed node's only branch is resolved as the new tree).  Related resolutions
have the same likelihoods at *all* corresponding positions (`IST.likeAt_rel`), not only at the
reachable ones, and every resolution of either tree has a related one of the other.  So the
scenario maximum of variant 5, which sits outside the path sum, is matched scenario by scenario,
as for (IOAci) (`Results/IOA_odqsuw.lean`): the classes of the paper's information model correspond
under the back map (labels are kept, and the removed label does not occur in the new tree), the
per-scenario risk terms agree, and the removed nodes contribute nothing to the path sums.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section ist5
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- related resolutions of a local (IST) rewrite have the same likelihoods at all positions -/
theorem IST.likeAt_local {t t' : GTree S O K} (l : IST t t') {r : Res t} {r' : Res t'}
    (hrel : IST.Rel l r r') (σ τ : Profile S) (q' : Path t') :
    likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t r (IST.bk l q') := by
  cases l with
  | amb u =>
    obtain ⟨i, r⟩ := r
    replace hrel : r 0 = r' := hrel
    show likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t' (r 0) q'
    rw [hrel]
  | chn p u =>
    replace hrel : r 0 = r' := hrel
    show likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t' (r 0) q'
    rw [hrel]
  | dec y hy child =>
    replace hrel : r (S.act y).default = r' := hrel
    show likeAt ag G ε σ τ _ r' q' = likeAt ag G ε σ τ _ (r (S.act y).default) q'
    rw [hrel]

/-- related resolutions of an (IST) derivation have the same likelihoods at all positions -/
theorem IST.likeAt_rel (P : S.Y → Prop) : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IST T T'),
    T.WF → (∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ P y) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes IST.Rel h r r' → ∀ (σ τ : Profile S) (q' : Path T'),
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (h.back IST.bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here l, _, _, _, _, hrel, σ, τ, q' => IST.likeAt_local ag G ε l hrel σ τ q'
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ _ r').trans
        (((IST.reachSpec (K := K) ag G ε P).toReachSpecLe.like_rel (.decision y hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .cons (.dec b) q' =>
      IST.likeAt_rel P (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        σ τ q'
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ (.ambiguity κ _) (i', r')).trans
        (((IST.reachSpec (K := K) ag G ε P).toReachSpecLe.like_rel (.ambiguity κ hc) hwf hg (i, r) (i', r')
          hrel σ τ).trans (likeAt_here ag G ε σ τ (.ambiguity κ _) (i, r)).symm)
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .cons (.amb j) q' => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact IST.likeAt_rel P (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q'
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .here =>
      (likeAt_here ag G ε σ τ _ r').trans
        (((IST.reachSpec (K := K) ag G ε P).toReachSpecLe.like_rel (.chance κ p hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .cons (.chn j) q' =>
      IST.likeAt_rel P (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q'

variable {T T' : GTree S O K}

/-- the back map is onto the positions of the old tree carrying a label of the new tree -/
theorem IST.surj (h : Ctx (SigHom.id S) IST T T')
    (hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T') (q : Path T) (y : S.Y) (hy : Occ y T')
    (hq : q.subtree.label? = some y) :
    ∃ q' : Path T', h.back IST.bk q' = q ∧ q'.subtree.label? = some y := by
  refine Ctx.back_surj IST.bk (Occ · T') h (fun l hl q y hP hy => ?_) q y hy hq
  have hgood := hg _ hl
  cases l with
  | amb u =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | amb i =>
        obtain rfl := Fin.one_eq_zero' i
        exact ⟨q, rfl, hy⟩
  | chn p u =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn i =>
        obtain rfl := Fin.one_eq_zero' i
        exact ⟨q, rfl, hy⟩
  | dec y₀ hy₀ child =>
    cases q with
    | here =>
      exfalso
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hy
      subst hy
      exact hgood _ rfl hP
    | cons s q =>
      cases s with
      | dec a =>
        obtain rfl := hy₀ a (S.act y₀).default
        exact ⟨q, rfl, hy⟩

/-- the back map keeps labels -/
theorem IST.back_label (h : Ctx (SigHom.id S) IST T T') (q' : Path T') (y : S.Y)
    (hy : q'.subtree.label? = some y) : (h.back IST.bk q').subtree.label? = some y :=
  Ctx.back_label IST.bk h (fun l _ q'' y hy => by rw [IST.subtree_bk]; exact hy) q' y hy

/-- class maxima of corresponding position functions -/
theorem IST.cmax_eq (h : Ctx (SigHom.id S) IST T T')
    (hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T')
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) {f : Path T → K} {f' : Path T' → K}
    (hf : ∀ q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q', f' q'' = f (h.back IST.bk q'')) :
    cmax ownerInfo ag G T' q' f' = cmax ownerInfo ag G T (h.back IST.bk q') f := by
  have hb := IST.back_label h q' z hq'
  unfold cmax
  apply le_antisymm
  · refine lmax_le f' (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T' ag G q'))
      fun q'' hq'' => ?_
    rw [hf q'' hq'']
    exact le_lmax f ((ownerInfo_mem_cls ag G hb _).2
      (IST.back_label h q'' z ((ownerInfo_mem_cls ag G hq' q'').1 hq'')))
  · refine lmax_le f (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T ag G _))
      fun q hq => ?_
    obtain ⟨q'', hq''b, hq''l⟩ := IST.surj h hg q z ⟨q', hq'⟩
      ((ownerInfo_mem_cls ag G hb q).1 hq)
    have hm : q'' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G q' :=
      (ownerInfo_mem_cls ag G hq' q'').2 hq''l
    rw [← hq''b, ← hf q'' hm]
    exact le_lmax f' hm

variable {τ : Profile S} {r : Res T} {r' : Res T'}

/-- the risk terms of corresponding steps agree for related scenarios -/
theorem IST.term_eq (h : Ctx (SigHom.id S) IST T T')
    (hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T')
    (H : ∀ σ q'', likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (h.back IST.bk q''))
    (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    (cmax ownerInfo ag G T' q' fun q'' =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T' r' q'') -
          (pmin fun σ => likeAt ag G ε σ τ T' r' q'')) =
      cmax ownerInfo ag G T (h.back IST.bk q') fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) :=
  IST.cmax_eq ag G h hg q' hq' fun q'' _ => by
    congr 1 <;> exact pmin_congr fun σ => H _ q''

/-- the path sums of the per-scenario risks agree for related scenarios -/
theorem IST.pathSum_eq (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0)
    (H : ∀ σ q'', likeAt ag G ε σ τ T' r' q'' = likeAt ag G ε σ τ T r (h.back IST.bk q''))
    (q' : Path T') :
    pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IST.bk q') := by
  have hs := IST.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h hcond
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eq_zero_of_single ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  unfold riskZ
  rw [hs1, hs2]
  simp only
  exact (IST.term_eq ag G ε h hg H q' hy a).symm

end ist5

section main
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K}

theorem IST.Rb_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) (q' : Path T') :
    Rb_odqsuw ownerInfo ag G ε T' q' = Rb_odqsuw ownerInfo ag G ε T (h.back IST.bk q') := by
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  have hR := IST.reachSpec (K := K) ag G ε (Occ · T')
  unfold Rb_odqsuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hT hg r'
    rw [IST.pathSum_eq ag G ε hT h hcond
      (fun σ q'' => IST.likeAt_rel ag G ε _ h hT hg r r' hrel σ τ q'') q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (h.back IST.bk q'))
      τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := hR.relRes_ex' h hT hg r
    rw [← IST.pathSum_eq ag G ε hT h hcond
      (fun σ q'' => IST.likeAt_rel ag G ε _ h hT hg r r' hrel σ τ q'') q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q') τ r'

theorem IST.rhoDec_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) (q' : Path T')
    {z : S.Y} (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    rhoDec ownerInfo ag G ε T' q' z a = rhoDec ownerInfo ag G ε T (h.back IST.bk q') z a := by
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  have hR := IST.reachSpec (K := K) ag G ε (Occ · T')
  unfold rhoDec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hT hg r'
    rw [IST.term_eq ag G ε h hg (fun σ q'' => IST.likeAt_rel ag G ε _ h hT hg r r' hrel σ τ q'')
      q' hq' a]
    exact le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (h.back IST.bk q') fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := hR.relRes_ex' h hT hg r
    rw [← IST.term_eq ag G ε h hg (fun σ q'' => IST.likeAt_rel ag G ε _ h hT hg r r' hrel σ τ q'')
      q' hq' a]
    exact le_pmax_rmax (fun τ r' => cmax ownerInfo ag G T' q' fun q'' =>
      (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T' r' q'') -
        (pmin fun σ => likeAt ag G ε σ τ T' r' q'')) τ r'

theorem IST.Rf_odqsuw_eq (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_odqsuw ownerInfo ag G ε T' q' = Rf_odqsuw ownerInfo ag G ε T (h.back IST.bk q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_odqsuw_eq_lmax ag G ε q' hz, Rf_odqsuw_eq_lmax ag G ε (h.back IST.bk q') (IST.back_label h q' z hz)]
  exact lmax_congr _ fun a _ => IST.rhoDec_odqsuw_eq ag G ε hT h hcond q' hz a

end main

/-- variant 5 satisfies (IST) -/
theorem odqsuw_IST : (odqsuw (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  exact ⟨fun _ => IST.Rb_odqsuw_eq ag G ε hT h hcond q', fun hd => IST.Rf_odqsuw_eq ag G ε hT h hcond q' hd⟩

/-- the (GSM) closure of variant 5 satisfies (IST) -/
theorem odqsuw_g_IST : (odqsuw (ownerInfos K)).closure.IST := RF.closure_IST _ odqsuw_IST

end Responsibility
