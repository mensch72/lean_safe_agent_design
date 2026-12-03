import Responsibility.Results.Lemmas
import Responsibility.Examples.Climate
import Responsibility.Examples.Counterexamples

set_option linter.unusedSectionVars false

/-!
# General theorems for Table 1

* (Anon), (IGC) for all variants: all values depend on the agent assignment and the group
  only through which labels the group owns.
* (BIL) for all variants: backward responsibility only involves the decision prefixes.
* (GSM) for variants 0 and 1; counterexample for variants 2–4.
* (MBF) for variants 1, 2 and 4 (each `Δ` is nonnegative, and the maximising action can be
  followed to an outcome).
* (NUR) for variants 2 and 4 under the paper's information model, where the value of a
  decision depends only on its information set; counterexamples for variants 0, 1 and 3.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Congruence in the ownership of labels -/

section congr
variable {I' : Type} [DecidableEq I'] {IM : InfoModel I S O K} {IM' : InfoModel I' S O K}
  {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I} {G' : Group I'}
  (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem gammaT_congr_own (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (t : GTree S O K) :
    gammaT ag G ε t = gammaT ag' G' ε t :=
  pmin_congr fun σ => pmin_congr fun τ => rmin_congr fun r => like_congr_own h ε σ τ t r

theorem dgamma_congr_own (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) (s : Step p.subtree) :
    dgamma ag G ε T p s = dgamma ag' G' ε T p s := by
  unfold dgamma dgammaT
  rw [gammaT_congr_own ε h, gammaT_congr_own ε h p.subtree]

theorem lam_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (σ : Profile S) : lam IM ag G ε T p σ = lam IM' ag' G' ε T p σ := by
  unfold lam cmax
  rw [hcls p]
  exact pmax_congr fun τ => rmax_congr fun r =>
    lmax_congr _ fun q _ => likeAt_congr_own h ε σ τ T r q

theorem mu_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    mu IM ag G ε T p = mu IM' ag' G' ε T p :=
  pmin_congr fun σ => lam_congr_own ε hcls h p σ

theorem muActDec_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (y : S.Y) (a : S.Act y) : muActDec IM ag G ε T p y a = muActDec IM' ag' G' ε T p y a :=
  pmin_congr fun σ => lam_congr_own ε hcls h p _

theorem muAct_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (s : Step p.subtree) : muAct IM ag G ε T p s = muAct IM' ag' G' ε T p s := by
  unfold muAct
  split
  · exact muActDec_congr_own ε hcls h p _ _
  · exact mu_congr_own ε hcls h p

theorem dmu_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (s : Step p.subtree) : dmu IM ag G ε T p s = dmu IM' ag' G' ε T p s := by
  unfold dmu
  rw [muAct_congr_own ε hcls h p s, mu_congr_own ε hcls h p]

theorem rhoDec_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (y : S.Y) (a : S.Act y) : rhoDec IM ag G ε T p y a = rhoDec IM' ag' G' ε T p y a := by
  unfold rhoDec cmax
  rw [hcls p]
  refine pmax_congr fun τ => rmax_congr fun r => lmax_congr _ fun q _ => ?_
  rw [pmin_congr fun σ => likeAt_congr_own h ε _ τ T r q,
    pmin_congr fun σ => likeAt_congr_own h ε σ τ T r q]

theorem rho_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (s : Step p.subtree) : rho IM ag G ε T p s = rho IM' ag' G' ε T p s := by
  unfold rho
  split
  · exact rhoDec_congr_own ε hcls h p _ _
  · rfl

theorem rhoMin_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    rhoMin IM ag G ε T p = rhoMin IM' ag' G' ε T p :=
  lmin_congr _ fun s _ => rho_congr_own ε hcls h p s

theorem drho_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T)
    (s : Step p.subtree) : drho IM ag G ε T p s = drho IM' ag' G' ε T p s := by
  unfold drho
  rw [rho_congr_own ε hcls h p s, rhoMin_congr_own ε hcls h p]

theorem influence_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    influence IM ag G ε T p = influence IM' ag' G' ε T p := by
  unfold influence cmax
  rw [hcls p]
  refine pmax_congr fun τ => rmax_congr fun r => lmax_congr _ fun q _ => ?_
  rw [pmax_congr fun σ => likeAt_congr_own h ε σ τ T r q,
    pmin_congr fun σ => likeAt_congr_own h ε σ τ T r q]

theorem Rb_clbodm_congr_own (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rb_clbodm ag G ε T p = Rb_clbodm ag' G' ε T p := by
  unfold Rb_clbodm
  simp only [GTree.isGdec_congr_own h]

theorem Rb_lbods_congr_own (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rb_lbods ag G ε T p = Rb_lbods ag' G' ε T p := by
  unfold Rb_lbods
  rw [pathSum_congr_own ag G h]
  exact pathSum_congr ag' G' (fun q s _ => dgamma_congr_own ε h q s) p

theorem Rb_quwods_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rb_quwods IM ag G ε T p = Rb_quwods IM' ag' G' ε T p := by
  unfold Rb_quwods
  rw [pathSum_congr_own ag G h]
  exact pathSum_congr ag' G' (fun q s _ => dmu_congr_own ε hcls h q s) p

theorem Rb_odquws_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rb_odquws IM ag G ε T p = Rb_odquws IM' ag' G' ε T p := by
  unfold Rb_odquws
  rw [pathSum_congr_own ag G h]
  exact pathSum_congr ag' G' (fun q s _ => rho_congr_own ε hcls h q s) p

theorem Rb_odquwns_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rb_odquwns IM ag G ε T p = Rb_odquwns IM' ag' G' ε T p := by
  unfold Rb_odquwns
  rw [pathSum_congr_own ag G h]
  exact pathSum_congr ag' G' (fun q s _ => drho_congr_own ε hcls h q s) p

theorem Rf_lbods_congr_own (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rf_lbods ag G ε T p = Rf_lbods ag' G' ε T p :=
  lmax_congr _ fun s _ => dgamma_congr_own ε h p s

theorem Rf_quwods_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rf_quwods IM ag G ε T p = Rf_quwods IM' ag' G' ε T p :=
  lmax_congr _ fun s _ => dmu_congr_own ε hcls h p s

theorem Rf_odquws_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rf_odquws IM ag G ε T p = Rf_odquws IM' ag' G' ε T p :=
  influence_congr_own ε hcls h p

theorem Rf_odquwns_congr_own (hcls : ∀ p : Path T, IM.cls T ag G p = IM'.cls T ag' G' p) (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) :
    Rf_odquwns IM ag G ε T p = Rf_odquwns IM' ag' G' ε T p :=
  lmax_congr _ fun s _ => drho_congr_own ε hcls h p s

end congr

/-! ### (Anon) and (IGC) -/

theorem own_iff_image {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I) (f : I → I')
    (hf : Function.Injective f) (y : S.Y) : ag y ∈ G ↔ (f ∘ ag) y ∈ G.image f := by
  simp only [Function.comp, Finset.mem_image]
  exact ⟨fun h => ⟨ag y, h, rfl⟩, fun ⟨b, hb, hab⟩ => hf hab ▸ hb⟩

theorem own_iff_merge (ag : OwnerMap S I) (G : Group I) {i i' : I} (hi : i ∈ G) (hi' : i' ∈ G)
    (y : S.Y) : ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := by
  by_cases h : ag y = i'
  · simp [h, hi, hi']
  · simp [h]

theorem clbodm_Anon : (clbodm K).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_clbodm_congr_own ε (own_iff_image ag G f hf) p).symm, rfl⟩

theorem lbods_Anon : (lbods K).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  constructor
  · exact (Rb_lbods_congr_own ε (own_iff_image ag G f hf) p).symm
  · exact (Rf_lbods_congr_own ε (own_iff_image ag G f hf) p).symm

theorem quwods_Anon (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (quwods IM).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  constructor
  · exact (Rb_quwods_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm
  · exact (Rf_quwods_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm

theorem odquws_Anon (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (odquws IM).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  constructor
  · exact (Rb_odquws_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm
  · exact (Rf_odquws_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm

theorem odquwns_Anon (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (odquwns IM).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  constructor
  · exact (Rb_odquwns_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm
  · exact (Rf_odquwns_congr_own ε (hIM S O T ag (f ∘ ag) G (G.image f) (own_iff_image ag G f hf))
      (own_iff_image ag G f hf) p).symm

theorem clbodm_IGC : (clbodm K).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_clbodm_congr_own ε (own_iff_merge ag G hi hi') p).symm, rfl⟩

theorem lbods_IGC : (lbods K).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  constructor
  · exact (Rb_lbods_congr_own ε (own_iff_merge ag G hi hi') p).symm
  · exact (Rf_lbods_congr_own ε (own_iff_merge ag G hi hi') p).symm

theorem quwods_IGC (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (quwods IM).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  constructor
  · exact (Rb_quwods_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm
  · exact (Rf_quwods_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm

theorem odquws_IGC (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (odquws IM).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  constructor
  · exact (Rb_odquws_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm
  · exact (Rf_odquws_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm

theorem odquwns_IGC (IM : InfoModels K) (hIM : InfoModels.OwnOnly IM) : (odquwns IM).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  constructor
  · exact (Rb_odquwns_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm
  · exact (Rf_odquwns_congr_own ε (hIM S O T ag _ G G (own_iff_merge ag G hi hi'))
      (own_iff_merge ag G hi hi') p).symm

/-! ### (BIL) -/

theorem List.any_filter_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ a, q a = true → p a = true) : (l.filter p).any q = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · rw [if_pos ha, List.any_cons, List.any_cons, ih]
    · rw [if_neg ha, List.any_cons, ih]
      have : q a = false := by
        cases hq : q a
        · rfl
        · exact absurd (hpq a hq) ha
      rw [this, Bool.false_or]

theorem Rb_clbodm_eq_decPrefixes (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (p : Path T) :
    Rb_clbodm ag G ε T p = if p.decPrefixes.any (fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε) then 1 else 0 := by
  unfold Rb_clbodm Path.decPrefixes
  rw [List.any_filter_of_imp]
  intro x hx
  simp only [Bool.and_eq_true] at hx
  obtain ⟨y, child, hx', -⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hx.1.1
  rw [hx']
  rfl

theorem clbodm_BIL : (clbodm K).BIL := by
  intro I O _ S ag T _ ε _ G p q _ _ hpq
  show Rb_clbodm ag G ε T p = Rb_clbodm ag G ε T q
  rw [Rb_clbodm_eq_decPrefixes, Rb_clbodm_eq_decPrefixes, hpq]

theorem lbods_BIL : (lbods K).BIL := by
  intro I O _ S ag T _ ε _ G p q _ _ hpq
  show pathSum ag G T _ p = pathSum ag G T _ q
  rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, hpq]

theorem quwods_BIL (IM : InfoModels K) : (quwods IM).BIL := by
  intro I O _ S ag T _ ε _ G p q _ _ hpq
  show pathSum ag G T _ p = pathSum ag G T _ q
  rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, hpq]

theorem odquws_BIL (IM : InfoModels K) : (odquws IM).BIL := by
  intro I O _ S ag T _ ε _ G p q _ _ hpq
  show pathSum ag G T _ p = pathSum ag G T _ q
  rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, hpq]

theorem odquwns_BIL (IM : InfoModels K) : (odquwns IM).BIL := by
  intro I O _ S ag T _ ε _ G p q _ _ hpq
  show pathSum ag G T _ p = pathSum ag G T _ q
  rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, hpq]

/-! ### (GSM) -/

theorem GTree.isGdec_mono {ag : OwnerMap S I} {G G' : Group I} (hG : G ⊆ G') {t : GTree S O K}
    (h : t.isGdec ag G = true) : t.isGdec ag G' = true := by
  obtain ⟨y, child, rfl, hy⟩ := (GTree.isGdec_eq_true_iff ag G t).1 h
  exact (GTree.isGdec_eq_true_iff ag G' _).2 ⟨y, child, rfl, hG hy⟩

theorem Rb_clbodm_mono_group (ag : OwnerMap S I) {G G' : Group I} (hG : G ⊆ G') (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (p : Path T) : Rb_clbodm ag G ε T p ≤ Rb_clbodm ag G' ε T p := by
  unfold Rb_clbodm
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    apply h2
    obtain ⟨x, hx, hPx⟩ := List.any_eq_true.1 h1
    refine List.any_eq_true.2 ⟨x, hx, ?_⟩
    simp only [Bool.and_eq_true] at hPx ⊢
    exact ⟨⟨GTree.isGdec_mono hG hPx.1.1, hPx.1.2⟩, hPx.2⟩
  · norm_num
  · exact le_rfl

theorem clbodm_GSM : (clbodm K).GSM := fun _ ag T _ ε _ G G' hG p => ⟨Rb_clbodm_mono_group ag hG ε p, le_rfl⟩

theorem Rb_lbods_mono_group (ag : OwnerMap S I) {G G' : Group I} (hG : G ⊆ G') (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (p : Path T) :
    Rb_lbods ag G ε T p ≤ Rb_lbods ag G' ε T p := by
  unfold Rb_lbods
  calc pathSum ag G T (dgamma ag G ε T) p ≤ pathSum ag G' T (dgamma ag G ε T) p :=
        pathSum_mono_group ag G hG _ (fun q s hq =>
          dgammaT_nonneg ag G ε (hT.subtree q) s (Step.isDec_of_isGdec hq s)) p
    _ = pathSum ag G' T (dgamma ag G' ε T) p :=
        pathSum_congr ag G' (fun q s _ => dgammaT_group_indep ag G G' ε q.subtree s) p

theorem Rf_lbods_group_indep (ag : OwnerMap S I) (G G' : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (p : Path T) : Rf_lbods ag G ε T p = Rf_lbods ag G' ε T p :=
  lmax_congr _ fun s _ => dgammaT_group_indep ag G G' ε p.subtree s

theorem lbods_GSM : (lbods K).GSM := fun _ ag T hT ε _ G G' hG p =>
  ⟨Rb_lbods_mono_group ag hG ε hT p, (Rf_lbods_group_indep ag G G' ε p).le⟩

/-- variants 2, 3, 4 fail (GSM): the group `{i, j}` of `Examples.GSMfail` is not responsible
where `i` alone is -/
theorem quwods_not_GSM : ¬ (quwods (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [quwods, ownerInfos, Examples.GSMfail.Rb_quwods_i, Examples.GSMfail.Rb_quwods_ij] using this
  norm_num at h1

theorem odquws_not_GSM : ¬ (odquws (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odquws, ownerInfos, Examples.GSMfail.Rb_odquws_i, Examples.GSMfail.Rb_odquws_ij] using this
  norm_num at h1

theorem odquwns_not_GSM : ¬ (odquwns (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odquwns, ownerInfos, Examples.GSMfail.Rb_odquwns_i, Examples.GSMfail.Rb_odquwns_ij] using this
  norm_num at h1

/-! ### (MBF) -/

/-- the profile prescribing the action of a decision step in its information set -/
def Step.profile : {t : GTree S O K} → Step t → Profile S → Profile S
  | _, .dec (y := y) a, c => Function.update c y a
  | _, .amb _, c => c
  | _, .chn _, c => c

theorem Step.follows_cons_profile (ag : OwnerMap S I) (G : Group I) {t : GTree S O K} (s : Step t)
    (c : Profile S) :
    (Path.cons s (Path.followTo (s.profile c) s.target)).follows ag G (s.profile c) = true := by
  cases s with
  | dec a =>
    show ((!decide (ag _ ∈ G) || decide (a = Function.update c _ a _)) &&
      (Path.followTo (Function.update c _ a) _).follows ag G (Function.update c _ a)) = true
    simp [Path.followTo_follows]
  | amb i => exact Path.followTo_follows ag G _ _
  | chn i => exact Path.followTo_follows ag G _ _

theorem Step.all_ne_nil_of_isGdec {ag : OwnerMap S I} {G : Group I} {T : GTree S O K} (p : Path T)
    (hp : p.subtree.isGdec ag G = true) : Step.all p.subtree ≠ [] := by
  obtain ⟨y, child, hpt, -⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hp
  rw [hpt]
  exact List.ne_nil_of_mem (List.mem_map_of_mem (Ix.mem_elems _ (S.act y).default))

/-- (MBF) holds for any variant whose per-decision quantity is nonnegative -/
theorem mbf_of_nonneg (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → 0 ≤ Δ q s)
    (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ stepMax T Δ p ≤ pathSum ag G T Δ (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (Δ p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold stepMax
  rw [hmax]
  exact le_pathSum_of_mem ag G Δ hΔ _ (Path.mem_prefixes_append_cons p s _) hp

theorem lbods_MBF : (lbods K).MBF := fun _ ag T hT ε _ G p hp =>
  mbf_of_nonneg ag G (dgamma ag G ε T)
    (fun q s hq => dgammaT_nonneg ag G ε (hT.subtree q) s (Step.isDec_of_isGdec hq s)) p hp

theorem quwods_MBF (IM : InfoModels K) : (quwods IM).MBF := fun _ ag T _ ε _ G p hp =>
  mbf_of_nonneg ag G (dmu _ ag G ε T) (fun q s _ => dmu_nonneg _ ag G ε q s) p hp

theorem odquwns_MBF (IM : InfoModels K) : (odquwns IM).MBF := fun _ ag T _ ε _ G p hp =>
  mbf_of_nonneg ag G (drho _ ag G ε T) (fun q s _ => drho_nonneg _ ag G ε q s) p hp

/-! ### (NUR) for variants 2 and 4 under the paper's information model -/

/-- a path following `σ` takes `σ`'s action at every decision node of the group -/
theorem Path.follows_prefix (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = true →
      ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true →
        ∀ y (a : S.Act y), x.2.actAt = some ⟨y, a⟩ → a = σ y
  | _, .here, _, x, hx, _, _, _, _ => by simp [Path.prefixes] at hx
  | .decision y' child, .cons (.dec a') q, hf, x, hx, hG, y, a, hact => by
      simp only [Path.follows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq] at hf
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hact
        obtain ⟨rfl, hact⟩ := hact
        rw [← eq_of_heq hact]
        simp only [Path.subtree_here, GTree.isGdec, decide_eq_true_eq] at hG
        rcases hf.1 with h | h
        · exact absurd hG h
        · exact h
      · exact Path.follows_prefix ag G σ q hf.2 x' hx' hG y a hact
  | .ambiguity _ _, .cons (.amb _) q, hf, x, hx, hG, y, a, hact => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hact
      · exact Path.follows_prefix ag G σ q hf x' hx' hG y a hact
  | .chance _ _ _, .cons (.chn _) q, hf, x, hx, hG, y, a, hact => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hact
      · exact Path.follows_prefix ag G σ q hf x' hx' hG y a hact

section owner
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem lam_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (σ : Profile S) :
    lam ownerInfo ag G ε T p σ = lam ownerInfo ag G ε T q σ := by
  unfold lam
  exact pmax_congr fun τ => rmax_congr fun r => cmax_ownerInfo_congr ag G hp hq _

theorem mu_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) :
    mu ownerInfo ag G ε T p = mu ownerInfo ag G ε T q :=
  pmin_congr fun σ => lam_ownerInfo_congr ag G ε hp hq σ

theorem muActDec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    muActDec ownerInfo ag G ε T p y' a = muActDec ownerInfo ag G ε T q y' a :=
  pmin_congr fun σ => lam_ownerInfo_congr ag G ε hp hq _

theorem rhoDec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    rhoDec ownerInfo ag G ε T p y' a = rhoDec ownerInfo ag G ε T q y' a := by
  unfold rhoDec
  exact pmax_congr fun τ => rmax_congr fun r => cmax_ownerInfo_congr ag G hp hq _

/-- for every label there is an action that is minimax-optimal at every position with that
label -/
theorem exists_minimax_action (y : S.Y) : ∃ a : S.Act y, ∀ p : Path T,
    p.subtree.label? = some y → muActDec ownerInfo ag G ε T p y a = mu ownerInfo ag G ε T p := by
  by_cases hex : ∃ p : Path T, p.subtree.label? = some y
  · obtain ⟨p₀, hp₀⟩ := hex
    obtain ⟨σ₀, hσ₀⟩ := exists_pmin_eq (lam ownerInfo ag G ε T p₀)
    refine ⟨σ₀ y, fun p hp => le_antisymm ?_ (mu_le_muActDec _ _ _ _ _ _ _)⟩
    calc muActDec ownerInfo ag G ε T p y (σ₀ y)
        ≤ lam ownerInfo ag G ε T p (Function.update σ₀ y (σ₀ y)) := pmin_le _ σ₀
      _ = lam ownerInfo ag G ε T p₀ σ₀ := by
          rw [Function.update_eq_self]; exact lam_ownerInfo_congr ag G ε hp hp₀ σ₀
      _ = mu ownerInfo ag G ε T p₀ := hσ₀.symm
      _ = mu ownerInfo ag G ε T p := mu_ownerInfo_congr ag G ε hp₀ hp
  · exact ⟨(S.act y).default, fun p hp => absurd ⟨p, hp⟩ hex⟩

/-- for every label there is an action that is risk-minimising at every position with that
label -/
theorem exists_minrisk_action (y : S.Y) : ∃ a : S.Act y, ∀ p : Path T,
    p.subtree.label? = some y → ∀ b : S.Act y,
      rhoDec ownerInfo ag G ε T p y a ≤ rhoDec ownerInfo ag G ε T p y b := by
  by_cases hex : ∃ p : Path T, p.subtree.label? = some y
  · obtain ⟨p₀, hp₀⟩ := hex
    obtain ⟨a₀, -, ha₀⟩ := exists_lmin_eq (rhoDec ownerInfo ag G ε T p₀ y) (Ix.elems_ne_nil _)
    refine ⟨a₀, fun p hp b => ?_⟩
    rw [rhoDec_ownerInfo_congr ag G ε hp hp₀, rhoDec_ownerInfo_congr ag G ε hp hp₀, ← ha₀]
    exact lmin_le _ (Ix.mem_elems _ b)
  · exact ⟨(S.act y).default, fun p hp => absurd ⟨p, hp⟩ hex⟩

theorem dmu_eq_zero_of_opt (p : Path T) (s : Step p.subtree)
    (hopt : ∀ y (a : S.Act y), s.actAt = some ⟨y, a⟩ →
      muActDec ownerInfo ag G ε T p y a = mu ownerInfo ag G ε T p) :
    dmu ownerInfo ag G ε T p s = 0 := by
  unfold dmu muAct
  cases h : s.actAt with
  | none => simp
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    rw [hopt y a h]
    ring

theorem drho_eq_zero_of_opt (p : Path T) (s : Step p.subtree)
    (hopt : ∀ y (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y,
      rhoDec ownerInfo ag G ε T p y a ≤ rhoDec ownerInfo ag G ε T p y b) :
    drho ownerInfo ag G ε T p s = 0 := by
  unfold drho
  refine sub_eq_zero.2 (le_antisymm ?_ (rhoMin_le _ _ _ _ p s))
  unfold rhoMin
  refine le_lmin _ (List.ne_nil_of_mem (Step.mem_all s)) fun s' _ => ?_
  unfold rho
  cases h : s.actAt with
  | none =>
    simp only
    split
    · exact rhoDec_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    cases h' : s'.actAt with
    | none =>
      exfalso
      have h1 := Step.label_of_actAt s h
      rw [Step.label_of_actAt_none s' h'] at h1
      exact Option.some_ne_none y h1.symm
    | some yb =>
      obtain ⟨y', b⟩ := yb
      have hy : y = y' := by
        have h1 := Step.label_of_actAt s h
        have h2 := Step.label_of_actAt s' h'
        rw [h1] at h2
        exact Option.some.inj h2
      subst hy
      simp only
      exact hopt y a h b

end owner

theorem quwods_NUR : (quwods (ownerInfos K)).NUR := by
  intro I O _ S ag T _ ε _ G
  choose σ hσ using fun y => exists_minimax_action ag G ε (T := T) y
  refine ⟨σ, fun q _ hf => ?_⟩
  show pathSum ag G T (dmu ownerInfo ag G ε T) q = 0
  unfold pathSum
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  split_ifs with hG
  · refine dmu_eq_zero_of_opt ag G ε x.1 x.2 fun y a hact => ?_
    have hay := Path.follows_prefix ag G σ q hf x hx hG y a hact
    subst hay
    exact hσ y x.1 (Step.label_of_actAt x.2 hact)
  · rfl

theorem odquwns_NUR : (odquwns (ownerInfos K)).NUR := by
  intro I O _ S ag T _ ε _ G
  choose σ hσ using fun y => exists_minrisk_action ag G ε (T := T) y
  refine ⟨σ, fun q _ hf => ?_⟩
  show pathSum ag G T (drho ownerInfo ag G ε T) q = 0
  unfold pathSum
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  split_ifs with hG
  · refine drho_eq_zero_of_opt ag G ε x.1 x.2 fun y a hact => ?_
    have hay := Path.follows_prefix ag G σ q hf x hx hG y a hact
    subst hay
    exact hσ y x.1 (Step.label_of_actAt x.2 hact)
  · rfl

/-! ### (NUR) fails for variants 0, 1 and 3 (Fig. 2(a)) -/

section climate
open Examples.Climate

/-- in Fig. 2(a) every strategy of `i` has a possible outcome with responsibility `1` -/
theorem climate_no_avoiding (R : ∀ (q : Path (T (K := K))), K) (h10 : R v10 = 1) (h11 : R v11 = 1)
    (σ : Profile Sg) (hσ : ∀ q : Path (T (K := K)), q.subtree.isOutcome = true →
      q.follows ag G σ = true → R q = 0) : False := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, σ = fun _ => b := ⟨σ 0, funext fun y => by fin_cases y; rfl⟩
  subst hb
  fin_cases b
  · have := hσ v11 rfl rfl
    rw [h11] at this
    norm_num at this
  · have := hσ v10 rfl rfl
    rw [h10] at this
    norm_num at this

-- paper: ✓ for variants 0 and 1
theorem clbodm_not_NUR : ¬ (clbodm ℚ).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε G
  exact climate_no_avoiding (fun q => Rb_clbodm ag G ε T q) Rb_clbodm_v10 Rb_clbodm_v11 σ hσ

theorem lbods_not_NUR : ¬ (lbods ℚ).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε G
  exact climate_no_avoiding (fun q => Rb_lbods ag G ε T q) Rb_lbods_v10 Rb_lbods_v11 σ hσ

theorem odquws_not_NUR : ¬ (odquws (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε G
  exact climate_no_avoiding (fun q => Rb_odquws ownerInfo ag G ε T q) Rb_odquws_v10 Rb_odquws_v11 σ hσ

end climate


end Responsibility
