import Responsibility.Results.Variant_odrspuw

/-!
# Variant 6h: the invariances that keep the signature

Variant 6h adds to variant 6's scenario a profile `π` of the group: a decision counts only if
its action is `π`'s, and the class maximum runs over the members that are reachable and that
`π` leads to.  Each rewrite that keeps the signature has a back map that preserves `follows`
at every position, not only at outcomes: the rewrites change only ambiguity and chance steps,
or insert a decision with a single action, or (for (IOAci)) a decision of a non-member.  With
this, the scenario correspondences built for variant 6 (`Results/ReachSim.lean`,
`Results/Prop2_odrsuw.lean`, `Results/IAT_odrsuw.lean`, `Results/IOA_odrsuw.lean`) carry over to 6h verbatim:
the filtered classes correspond, and the profile `π` is the same on both sides.

This gives (IST), (IZP′), (ICPs), (INA), (INP), both parts of (IAT) and (IOAci) for variant 6h
(`odrspuw_IST`, …, `odrspuw_IAT`, `odrspuw_IOAci`); forward responsibility is variant 6's, so its part is
the one already proved for variant 6.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### The risk of a decision step and its invariance across a correspondence -/

section corr
variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]

/-- 6h's per-scenario risk of a decision step, as a function of its label and action -/
def riskZ_odrspuw_Dec {T : GTree S O K} (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (y : S.Y) (a : S.Act y) : K :=
  if a = π y then
    lmax (fun q => (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q))
      (((ownerInfo : InfoModel I S O K).cls T ag G p).filter
        fun q => Path.reachable ag G τ r q && q.follows ag G π)
  else 0

theorem riskZ_odrspuw_eq_dec {T : GTree S O K} (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T)
    (s : Step p.subtree) {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    riskZ_odrspuw ownerInfo ag G ε T τ r π p s = riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π p y a := by
  unfold riskZ_odrspuw
  rw [hs]
  rfl

variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop} {M M' : S.Y → Prop}
  (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
  (hfol : ∀ (π : Profile S) (q' : Path T'), (f q').follows ag G π = q'.follows ag G π)
include hs hP hfol

theorem ScenCorr.riskZ_odrspuw_Dec_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (π : Profile S) (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ' r' π q' y a =
      riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π (f q') y a := by
  have hb := hs.lab q' z hq'
  unfold riskZ_odrspuw_Dec
  split_ifs with ha
  · refine lmax_eq_of_surj _ f (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
    · have hr := ((Bool.and_eq_true _ _).mp (List.mem_filter.1 hx').2).1
      congr 1 <;> exact pmin_congr fun σ => hc.pos _ x' hr
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
        (hs.lab x' z ((ownerInfo_mem_cls ag G hq' x').1 hm)), ?_⟩
      rw [hc.reach x' hre, hfol π x', hfo]
      rfl
    · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
      obtain ⟨hre, hfo⟩ := (Bool.and_eq_true _ _).mp hr
      obtain ⟨x', hx'b, hx'y, hx'r⟩ := hc.surj x z (hP z ⟨q', hq'⟩)
        ((ownerInfo_mem_cls ag G hb x).1 hm) hre
      refine ⟨x', List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hx'y, ?_⟩, hx'b⟩
      rw [hx'r, ← hfol π x', hx'b, hfo]
      rfl
  · rfl

theorem ScenCorr.pathSum_odrspuw_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (π : Profile S) (q' : Path T') :
    pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ' r' π) q' =
      pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_odrspuw_eq_zero_of_single ownerInfo ag G ε τ r π q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_odrspuw_eq_dec τ r π _ s hs1, riskZ_odrspuw_eq_dec τ' r' π q' s' hs2]
  exact (hc.riskZ_odrspuw_Dec_eq hs hP hfol π q' hy y a).symm

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorr ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorr ag G ε f P τ r τ r')
include H1 H2

/-- backward responsibility of variant 6h is invariant if every scenario of either tree has
a corresponding scenario of the other and the back map preserves `follows` -/
theorem Rb_odrspuw_eq_of_corr (q' : Path T') :
    Rb_odrspuw ownerInfo ag G ε T' q' = Rb_odrspuw ownerInfo ag G ε T (f q') := by
  unfold Rb_odrspuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun π => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_odrspuw_eq hs hP hfol π q']
    exact (le_pmax (fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) (f q')) π).trans
      (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π)
        (f q')) τ r)
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun π => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_odrspuw_eq hs hP hfol π q']
    exact (le_pmax (fun π => pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ r' π) q') π).trans
      (le_pmax_rmax (fun τ r' => pmax fun π => pathSum ag G T' (riskZ_odrspuw ownerInfo ag G ε T' τ r' π)
        q') τ r')

end corr

/-! ### Lifted along derivations -/

section lift
variable {L : GTree S O K → GTree S O K → Type} (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
  (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) (ag : OwnerMap S I) (G : Group I)

/-- if the local back maps preserve `follows`, so does the back map of a derivation -/
theorem Ctx.back_follows_eq
    (hl : ∀ {t t'} (l : L t t'), Good l → ∀ (π : Profile S) (q' : Path t'),
      (bk l q').follows ag G π = q'.follows ag G π) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), (∀ x ∈ h.locals, Good x.2.2) →
      ∀ (π : Profile S) (q' : Path T'), (h.back bk q').follows ag G π = q'.follows ag G π
  | _, _, .outcome _, _, _, .here => rfl
  | _, _, .here l, hg, π, q' => hl l (hg _ List.mem_cons_self) π q'
  | _, _, .decision _ _, _, _, .here => rfl
  | _, _, .decision _ hc, hg, π, .cons (.dec b) q' =>
      congrArg (and _) (Ctx.back_follows_eq hl (hc b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) π q')
  | _, _, .ambiguity _ _, _, _, .here => rfl
  | _, _, .ambiguity _ hc, hg, π, .cons (.amb i) q' =>
      Ctx.back_follows_eq hl (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) π q'
  | _, _, .chance _ _ _, _, _, .here => rfl
  | _, _, .chance _ _ hc, hg, π, .cons (.chn i) q' =>
      Ctx.back_follows_eq hl (hc i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) π q'

end lift

/-! ### The local back maps preserve `follows` -/

section localbk
variable (ag : OwnerMap S I) (G : Group I) (π : Profile S)

theorem IST.bk_follows {t t' : GTree S O K} (l : IST t t') (q' : Path t') :
    (IST.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | amb u => rfl
  | chn p u => rfl
  | dec y hy child =>
    show ((!decide (ag y ∈ G) || decide ((S.act y).default = π y)) && q'.follows ag G π) = _
    simp [hy (S.act y).default (π y)]

theorem IZP.bk_follows {t t' : GTree S O K} (l : IZP t t') (q' : Path t') :
    (IZP.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | zero ι p child h0 =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | chn i => rfl

theorem ICP.bk_follows {t t' : GTree S O K} (l : ICP t t') (q' : Path t') :
    (ICP.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | clone ι child i =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> rfl

theorem INA.bk_follows {t t' : GTree S O K} (l : INA t t') (q' : Path t') :
    (INA.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | flat ι κ inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j => cases j <;> rfl

theorem INP.bk_follows {t t' : GTree S O K} (l : INP t t') (q' : Path t') :
    (INP.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | flat ι κ p p' inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j => cases j <;> rfl

theorem IATchn.bk_follows {t t' : GTree S O K} (l : IATchn t t') (q' : Path t') :
    (IATchn.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | pull ι κ p inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | chn j => cases j <;> rfl

theorem IATdec.bk_follows {ι κ : Ix} (ag : (S.addLabel (.opt ι)).Y → I)
    (π : Profile (S.addLabel (.opt ι))) {t t' : GTree (S.addLabel (.opt ι)) O K}
    (l : IATdec ι κ t t') (q' : Path t') :
    (IATdec.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | pull inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | dec a => cases a <;> rfl

theorem IOA.bk_follows {t t' : GTree S O K} (l : IOA t t') (hl : ag l.label ∉ G) (q' : Path t') :
    (IOA.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | toAmb y child =>
    have hy : ag y ∉ G := hl
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb a =>
        show ((!decide (ag y ∈ G) || decide (a = π y)) && q.follows ag G π) = q.follows ag G π
        simp [hy]

end localbk

/-! ### The theorems -/

/-- variant 6h satisfies (IST) -/
theorem odrspuw_IST : (odrspuw (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h hcond
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  have hR := IST.reachSpec (K := K) ag G ε (Occ · T')
  have hfol := Ctx.back_follows_eq IST.bk (fun _ => True) ag G
    (fun l _ π q' => IST.bk_follows ag G π l q') h (fun _ _ => trivial)
  exact ⟨fun _ => Rb_odrspuw_eq_of_corr hs (fun _ h => h) hfol
      (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hT hg r'
        ⟨τ', r, hR.scenCorr h hT hg hrel τ'⟩)
      (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hT hg r
        ⟨r', hR.scenCorr h hT hg hrel τ⟩) q',
    fun hd => hR.Rf_odrsuw_eq h hT hg hs (fun _ h => h) q' hd⟩

/-- the conclusion shared by the rewrites whose reach specification has no side condition -/
theorem odrspuw_eq_of_reachSpec {L : GTree S O K → GTree S O K → Type}
    {bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop} {ag : OwnerMap S I} {G : Group I}
    {ε : Event O} [DecidablePred ε] {T T' : GTree S O K} {M M' : S.Y → Prop}
    (hR : ReachSpec ag G ε bk (fun _ => True) (fun _ => True) Rel)
    (hbk : ∀ {t t'} (l : L t t') (π : Profile S) (q' : Path t'),
      (bk l q').follows ag G π = q'.follows ag G π)
    (h : Ctx (SigHom.id S) L T T') (hT : T.WF) (hs : SimSpecIM ag G ε (h.back bk) M M')
    (q' : Path T') :
    Rb_odrspuw ownerInfo ag G ε T' q' = Rb_odrspuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_odrspuw_eq_of_corr hs (fun _ _ => trivial)
    (Ctx.back_follows_eq bk (fun _ => True) ag G (fun l _ => hbk l) h (fun _ _ => trivial))
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hT (fun _ _ => trivial) r'
      ⟨τ', r, hR.scenCorr h hT (fun _ _ => trivial) hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hT (fun _ _ => trivial) r
      ⟨r', hR.scenCorr h hT (fun _ _ => trivial) hrel τ⟩) q'

/-- variant 6h satisfies (IZP′) -/
theorem odrspuw_IZP' : (odrspuw (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (IZP.reachSpec (K := K) ag G ε) (fun l π q' => IZP.bk_follows ag G π l q') h hT hs q',
    fun hd => (IZP.reachSpec (K := K) ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6h satisfies (ICPs) -/
theorem odrspuw_ICPs : (odrspuw (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (ICP.reachSpec (K := K) ag G ε) (fun l π q' => ICP.bk_follows ag G π l q') h hT hs q',
    fun hd => (ICP.reachSpec (K := K) ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6h satisfies (INA) -/
theorem odrspuw_INA : (odrspuw (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (INA.reachSpec (K := K) ag G ε) (fun l π q' => INA.bk_follows ag G π l q') h hT hs q',
    fun hd => (INA.reachSpec (K := K) ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6h satisfies (INP) -/
theorem odrspuw_INP : (odrspuw (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (INP.reachSpec (K := K) ag G ε) (fun l π q' => INP.bk_follows ag G π l q') h hT hs q',
    fun hd => (INP.reachSpec (K := K) ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6h satisfies the chance case of (IAT) -/
theorem odrspuw_IATchn : (odrspuw (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (IATchn.reachSpec (K := K) ag G ε) (fun l π q' => IATchn.bk_follows ag G π l q') h hT
      hs q',
    fun hd => (IATchn.reachSpec (K := K) ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q'
      hd⟩

/-- variant 6h satisfies the decision case of (IAT) -/
theorem odrspuw_IATdec : (odrspuw (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  have hs := IATdec.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (IATdec.reachSpec (K := K) ag G ε)
      (fun l π q' => IATdec.bk_follows G ag π l q') h hT hs q',
    fun hd => IATdec.Rf_odrsuw_eq ag G ε hT h q' hd⟩

/-- variant 6h satisfies (IAT) -/
theorem odrspuw_IAT : (odrspuw (ownerInfos K)).IAT := ⟨odrspuw_IATchn, odrspuw_IATdec⟩

/-- variant 6h satisfies (IOAci) -/
theorem odrspuw_IOAci : (odrspuw (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h hcond
  have H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
      ScenCorr ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ' r' =>
    let ⟨τ, r, _, hc⟩ := IOA.gcorrM ag G ε hT h hcond τ' r'
    ⟨τ, r, hc⟩
  have hfol := Ctx.back_follows_eq IOA.bk (fun l => ag l.label ∉ G) ag G
    (fun l hl π q' => IOA.bk_follows ag G π l hl q') h (fun x hx => (hcond x hx).1)
  exact ⟨fun _ => Rb_odrspuw_eq_of_corr hs (fun _ hy => hy) hfol H1 (IOA.gcorr' ag G ε h hcond) q',
    fun hd => Rf_odrsuw_eq_of_corr hs (fun _ hy => hy) H1 (IOA.gcorr' ag G ε h hcond) q' hd⟩

end Responsibility
