import Responsibility.Results.RecallPAMpgrT

/-!
# (PAMpgr) for eodpsuw and eodksuw: removal at a node the group does not own

The counterpart of `RF.PAMoutci` (`Results/RecallPAMt.lean`) under perfect group recall, needed
for the atom closures: a fictitious group owning a union of atoms need not own the rewritten
node.  `RF.PAMoutpgr` asks for perfect recall of a *supergroup* that owns the rewritten node
(in the closure: the group itself), which confines the group's labels of the removed branch to
it.

The proof is the transport of `Results/RecallPAMpgrT.lean`; since the group does not own the
rewritten node, its cell values do not depend on the action there, the restriction to
`σ(y) ≠ e.symm none` is void (`mR_eq_of_indep`) and the terms of the new tree are the terms of
the old tree, in the matched scenario.

Results: `eodpsuw_PAMoutpgr`, `eodksuw_PAMoutpgr`.
-/

set_option linter.deprecated false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

namespace RecallPAMpgr

/-! ### Likelihoods when the rewritten node belongs to another agent -/

section likeOut
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {y : S.Y} (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K)

theorem CAM.like_bk_out (hy : ag y ∉ G) (hc : ∀ a z, Occ z (child a) → z ≠ y)
    (r' : Res (GTree.decision (S := S.addLabel ι) none
      fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (σ' τ' : Profile (S.addLabel ι)) :
    like (CAM.ag' ag y) G ε σ' τ'
        (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) r' =
      like ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (GTree.decision y child) (CAM.res e child r') := by
  simp only [like]
  rw [if_neg (show CAM.ag' ag y none ∉ G from hy), if_neg hy, CAM.Φ_self, CAM.res_spec]
  rw [like_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' _ (r' (τ' none))]
  exact like_congr_labels ag G ε _
    (fun z hz => ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _

theorem CAM.likeAt_bk_out (hy : ag y ∉ G) (hc : ∀ a z, Occ z (child a) → z ≠ y)
    (r' : Res (GTree.decision (S := S.addLabel ι) none
      fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (σ' τ' : Profile (S.addLabel ι)) :
    ∀ q' : Path (GTree.decision (S := S.addLabel ι) none
        fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      likeAt (CAM.ag' ag y) G ε σ' τ' _ r' q' =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (GTree.decision y child) (CAM.res e child r')
          (CAM.bk (.remove y e child) q')
  | .here => CAM.like_bk_out ag G ε e child hy hc r' σ' τ'
  | .cons (.dec i) q₃ => by
      show likeAt (CAM.ag' ag y) G ε σ' τ' ((child (e.symm (some i))).relabel (S.addLabelHom ι))
          (r' i) q₃ =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (child (e.symm (some i)))
          (CAM.res e child r' (e.symm (some i))) (q₃.relabelBack (S.addLabelHom ι))
      rw [CAM.res_spec]
      exact (likeAt_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' (r' i) q₃).trans
        (likeAt_congr_labels ag G ε _ (fun z hz =>
          ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _ _)

end likeOut

section globalOut
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  {e : S.Act y ≃ (Ix.opt ι).T} {child : S.Act y → GTree S O K} {T : GTree S O K}
  {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
  (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
    (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
  (hT : T.WF) (hc1 : T.countLabel y = 1)
  {q : Path T'} (hq : q ∈ h.localPositions) (hqn : q.subtree.label? = some none)
  (hqb : (h.back CAM.bk q).subtree.label? = some y)

include hloc1 hT hc1 hq hqn hqb in
theorem likeAt_back_out (ε : Event O) [DecidablePred ε] (hy : ag y ∉ G) (r' : Res T')
    (σ' τ' : Profile (S.addLabel ι)) (x' : Path T') :
    likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x' =
      likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') T (h.resBk CAM.R r') (h.back CAM.bk x') :=
  Ctx.likeAt_resBk ag (CAM.ag' ag y) G ε CAM.bk CAM.R (· = y) (CAM.hag ag y) h
    (hΦ h hc1 hq hqn hqb)
    (fun l hl hwf _ r₁ σ₁ τ₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.like_bk_out ag G ε e child hy (fresh_of_wf hwf) r₁ σ₁ τ₁)
    (fun l hl hwf _ r₁ σ₁ τ₁ x₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.likeAt_bk_out ag G ε e child hy (fresh_of_wf hwf) r₁ σ₁ τ₁ x₁)
    hT (uniqY hc1) r' σ' τ' x'

end globalOut

/-! ### Independence of the action at the rewritten node -/

section indep
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem cellLike_indep_out {y : S.Y} (hy : ag y ∉ G) (τ h₀ : Profile S) (r : Res T) (x : Path T)
    (σ : Profile S) (c : S.Act y) :
    cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ y c) =
      cellLike ownerInfo ag G ε T τ h₀ r x σ := by
  unfold cellLike
  congr 2
  refine List.map_congr_left fun w _ => ?_
  congr 1
  unfold likeAt
  exact like_congr_mem ag G ε τ (fun z hz => Function.update_of_ne
    (fun h' => hy (by rw [← h']; exact hz)) _ _) _ _

end indep

/-! ### `Z*` when the rewritten node belongs to another agent -/

section zstarOut
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {G : Group I} {y : S.Y}
  {e : S.Act y ≃ (Ix.opt ι).T} {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
  (h : Ctx (S.addLabelHom ι) (CAM ι) T T')

theorem cellMass_le_update_out (hT : T.WF) {I₂ : Type} [DecidableEq I₂] {ag₂ : OwnerMap S I₂}
    {G₂ : Group I₂} (hpgr₂ : T.PerfectGroupRecall ag₂ G₂) (hy₂ : ag₂ y ∈ G₂) (hy : ag y ∉ G)
    {x : Path T} {zx : S.Y} (hxl : x.subtree.label? = some zx) (hzx₂ : ag₂ zx ∈ G₂) {b : S.Act y}
    (hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ x.gHist ag₂ G₂ → c = b)
    (τ hh : Profile S) (r : Res T) :
    cellMass ownerInfo ag G T τ hh r x ≤
      cellMass ownerInfo ag G T (Function.update τ y b) (Function.update hh y b) r x := by
  have hc : combine ag G (Function.update hh y b) (Function.update τ y b) =
      Function.update (combine ag G hh τ) y b := by
    funext u
    by_cases hu : u = y
    · subst hu; simp [combine, hy]
    · simp [combine, Function.update_of_ne hu]
  unfold cellMass cellE
  rw [hc]
  refine sum_filter_le _ _ _ _ (fun w => Path.prob_nonneg hT w) fun w hw hr => ?_
  have hwl : w.subtree.label? = some zx :=
    (ownerInfo_mem_cls ag G hxl w).1 (List.mem_dedup.1 hw)
  set π := combine ag G hh τ
  by_cases hb : π y = b
  · rw [← hb, Function.update_eq_self]
    exact hr
  · rw [← Path.reachP_congr_prefix π _ r w fun x' hx' z hz => ?_]
    · exact hr
    · have hzy : z ≠ y := by
        rintro rfl
        obtain ⟨e', he', he'1⟩ := Path.gHist_entry_of_prefix ag₂ G₂ w x' hx' hz hy₂
        obtain ⟨u, c⟩ := e'
        simp only at he'1
        subst he'1
        have hr' : Path.reachP (combine ag₂ G₂ π π) r w = true := by rw [combine_self]; exact hr
        have hπ := Path.hist_of_reachP ag₂ G₂ π π r w hr' ⟨u, c⟩ he'
        have hcb := hby c (by rw [← hpgr₂ w x zx hzx₂ hwl hxl]; exact he')
        exact hb (by rw [← hcb]; exact hπ)
      rw [Function.update_of_ne hzy]

theorem zStar_back_out (hT : T.WF) {I₂ : Type} [DecidableEq I₂] {ag₂ : OwnerMap S I₂}
    {G₂ : Group I₂} (hpgr₂ : T.PerfectGroupRecall ag₂ G₂) (hy₂ : ag₂ y ∈ G₂) (hy : ag y ∉ G)
    (x' : Path T') {zx : S.Y} (hxl : (h.back CAM.bk x').subtree.label? = some zx)
    (hzx₂ : ag₂ zx ∈ G₂)
    (hperm : ∀ (r : Res T) (r' : Res T'), Ctx.RelResA CAM.RelR h r r' → ∀ π' τ',
      ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
        (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') r (h.back CAM.bk x')))
    {b : S.Act y} (hb0 : b ≠ e.symm none)
    (hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ (h.back CAM.bk x').gHist ag₂ G₂ → c = b) :
    zStar ownerInfo (CAM.ag' ag y) G T' x' = zStar ownerInfo ag G T (h.back CAM.bk x') := by
  apply le_antisymm
  · show (pmax fun τ' => rmax T' fun r' => pmax fun h' =>
      cellMass ownerInfo (CAM.ag' ag y) G T' τ' h' r' x') ≤ _
    refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun h' => ?_
    rw [cellMass_of_perm h (hperm _ r' (Ctx.relResA_resBk CAM.R CAM.relR_bk h r') h' τ')]
    exact cellMass_le_zStar ownerInfo ag G _ _ _ _
  · show (pmax fun τ => rmax T fun r => pmax fun hh =>
      cellMass ownerInfo ag G T τ hh r (h.back CAM.bk x')) ≤ _
    refine pmax_le fun τ => rmax_le fun r => pmax_le fun hh => ?_
    refine (cellMass_le_update_out hT hpgr₂ hy₂ hy hxl hzx₂ hby τ hh r).trans ?_
    obtain ⟨τ'₁, hτ⟩ := CAM.exists_Φ_eq e (σ := Function.update τ y b)
      (by rw [Function.update_self]; exact hb0)
    obtain ⟨h'₁, hh'⟩ := CAM.exists_Φ_eq e (σ := Function.update hh y b)
      (by rw [Function.update_self]; exact hb0)
    have := cellMass_of_perm h
      (hperm r (h.resFwd CAM.R r) (Ctx.relResA_resFwd CAM.R CAM.relR_fwd h r) h'₁ τ'₁)
    rw [hτ, hh'] at this
    rw [← this]
    exact cellMass_le_zStar (ownerInfo : InfoModel I (S.addLabel ι) O K) (CAM.ag' ag y) G τ'₁ h'₁
      (h.resFwd CAM.R r) x'

end zstarOut

/-! ### The comparison when the rewritten node belongs to another agent -/

section outthm
variable {I : Type} [DecidableEq I] {ι : Ix} {y : S.Y} {e : S.Act y ≃ (Ix.opt ι).T}
  {child : S.Act y → GTree S O K} {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
  {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}

theorem actAt_of_label' {t : GTree S O K} {z : S.Y} (ht : t.label? = some z) (s : Step t) :
    ∃ a : S.Act z, s.actAt = some ⟨z, a⟩ := by
  cases s with
  | dec a =>
    simp only [GTree.label?, Option.some.injEq] at ht
    subst ht
    exact ⟨a, rfl⟩
  | amb _ => simp [GTree.label?] at ht
  | chn _ => simp [GTree.label?] at ht

theorem DlR_eq_Dl_out (hy : ag y ∉ G) (τ h₀ : Profile S)
    (r : Res T) (N : Path T → K) (x : Path T) (s : Step x.subtree) (hg : x.subtree.isGdec ag G = true) :
    DlR ag G ε T τ h₀ r e N x s = Dl ag G ε T τ h₀ r N x s := by
  obtain ⟨z, c, hs, -, hzG⟩ := actAt_of_isGdec ag G hg s
  have hzy : z ≠ y := fun hzy => hy (hzy ▸ hzG)
  rw [DlR_eq hs, Dl_eq hs, mR_eq_of_indep e (cellLike_indep_out hy τ h₀ r x),
    mR_eq_of_indep e (f := fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ z c))
      (fun σ c' => by
        rw [Function.update_comm hzy.symm, cellLike_indep_out hy τ h₀ r x])]

/-- the setup of the path through the rewritten node, for a node the group does not own -/
theorem setup_out (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∉ G)
    {I₂ : Type} [DecidableEq I₂] {ag₂ : OwnerMap S I₂} {G₂ : Group I₂} (hy₂ : ag₂ y ∈ G₂)
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
    (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
    {q : Path T'} (hqm : q ∈ h.localPositions) (hqn : q.subtree.label? = some none)
    (s' : Step q.subtree) (r₁ : Path s'.target) :
    ∃ (i : ι.T) (sb : Step (h.back CAM.bk q).subtree) (h₀ : Profile S),
      sb.actAt = some ⟨y, e.symm (some i)⟩ ∧
      (⟨h.back CAM.bk q, sb⟩ : Σ x : Path T, Step x.subtree) ∈
        (h.back CAM.bk (q.append (.cons s' r₁))).prefixes ∧
      (∀ e ∈ (h.back CAM.bk (q.append (.cons s' r₁))).gHist ag G, h₀ e.1 = e.2) ∧
      h₀ y ≠ e.symm none ∧
      (⟨y, e.symm (some i)⟩ : Σ y : S.Y, S.Act y) ∈
        (h.back CAM.bk (q.append (.cons s' r₁))).gHist ag₂ G₂ := by
  obtain ⟨i, hs'⟩ := actAt_of_label' hqn s'
  obtain ⟨sb, hsb', hmem⟩ := back_prefix_loc h hloc1 q hqm s' r₁
  have hsb : sb.actAt = some ⟨y, e.symm (some i)⟩ := by rw [hsb', hs']; rfl
  set p := h.back CAM.bk (q.append (.cons s' r₁))
  refine ⟨i, sb, Function.update (hist0 ag G T p) y (e.symm (some i)), hsb, hmem, fun e' he' => ?_,
    ?_, ?_⟩
  · obtain ⟨-, -, -, hG, -⟩ := Path.mem_gHist ag G p he'
    rw [Function.update_of_ne fun h' => hy (by rw [← h']; exact hG)]
    exact patch_hist hpgr p _ e' he'
  · rw [Function.update_self]
    exact fun he => Option.some_ne_none _ (e.symm.injective he)
  · exact (Path.gHist_of_mem_prefixes ag₂ G₂ p hmem).subset
      (List.mem_append_right _ (by rw [Step.gEntry_of_actAt ag₂ G₂ sb hsb, if_pos hy₂]; simp))

/-- **eodpsuw, a node of another agent: the comparison for one scenario of the new tree** -/
theorem pathSum_eodpsuw_out_le (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∉ G)
    {I₂ : Type} [DecidableEq I₂] {ag₂ : OwnerMap S I₂} {G₂ : Group I₂} (hy₂ : ag₂ y ∈ G₂)
    (hc1 : T.countLabel y = 1) (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
    (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
    {q : Path T'} (hloc : h.localPositions = [q])
    (hqs : q.subtree = .decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
    (hb : (h.back CAM.bk q).subtree = .decision y child)
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true)
    (τ' : Profile (S.addLabel ι)) (r' : Res T') :
    pathSum (CAM.ag' ag y) G T' (riskZ_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' τ' r') (q.append r) ≤
      Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r)) := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  have hqn : q.subtree.label? = some none := by rw [hqs]; rfl
  have hqb : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  cases r with
  | here => rw [Path.subtree_here, hqs] at hr; simp [GTree.isOutcome] at hr
  | cons s' r₁ =>
  obtain ⟨i, sb, h₀, hsb, hmem, hh₀, hh₀y, -⟩ :=
    setup_out (e := e) hpgr hy hy₂ h hloc1 hqm hqn s' r₁
  set p := h.back CAM.bk (q.append (.cons s' r₁)) with hp
  set τ := CAM.Φ y e τ'
  set ρ := h.resBk CAM.R r'
  have hrel : Ctx.RelResA CAM.RelR h ρ r' := Ctx.relResA_resBk CAM.R CAM.relR_bk h r'
  have hlike := likeAt_back_out ag G h hloc1 hT hc1 hqm hqn hqb ε hy r'
  have e1 : pathSum (CAM.ag' ag y) G T' (riskZ_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' τ' r')
      (q.append (.cons s' r₁)) =
      pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p := by
    refine pathSum_back_cam ag G e h hloc1 _ _ _ fun ⟨x1, x2⟩ hx hg s hs' hs => ?_
    obtain ⟨z', c', hx2, hxl', hz'G⟩ := actAt_of_isGdec (CAM.ag' ag y) G hg x2
    have hh₀x : ∀ e ∈ (h.back CAM.bk x1).gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hs').subset (List.mem_append_left _ he))
    rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hx2]
    rw [hx2] at hs
    cases z' with
    | none => exact absurd hz'G hy
    | some z =>
      have hz : z ≠ y := fun hzy => not_occ_some_y h hc1 hqm hqn hqb (hzy ▸ ⟨x1, hxl'⟩)
      have hxl := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) x1 z hxl'
      have hs2 : s.actAt = some ⟨z, c'⟩ := hs
      rw [DlR_eq hs2, riskZ_eodpsuw_Dec_back h hpgr τ' r' x1 hxl hz'G
        (fun π' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel x1 hxl' π' τ')
        (fun σ' x₁ => hlike σ' τ' x₁) h₀ hh₀x hh₀y c' c' (fun σ' => CAM.Φ_update_some e σ' hz c')]
      exact (div_self_mul fun hm => bracketR_nil (mass_zero_nil hm) _).symm
  have e2 : pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p =
      pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p :=
    pathSum_congr_prefixes ag G p fun x _ hg => DlR_eq_Dl_out hy τ h₀ ρ _ x.1 x.2 hg
  have e3 : pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p := by
    refine pathSum_congr_prefixes ag G p fun x hx hg => ?_
    obtain ⟨z, c, hs, hxl, hzG⟩ := actAt_of_isGdec ag G hg x.2
    have hh₀x : ∀ e ∈ x.1.gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hx).subset (List.mem_append_left _ he))
    rw [Dl_eq hs, riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hs, riskZ_eodpsuw_Dec_pgr hpgr hxl hzG τ h₀ ρ hh₀x c]
    exact div_self_mul fun hm => bracket_nil (mass_zero_nil hm) _
  rw [e1, e2, e3]
  exact (le_rmax (fun ρ => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p) ρ).trans
    (le_pmax (fun τ => rmax T fun ρ => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p) τ)

/-- **eodksuw, a node of another agent: the comparison for one scenario of the new tree** -/
theorem pathSum_eodksuw_out_le (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∉ G)
    {I₂ : Type} [DecidableEq I₂] {ag₂ : OwnerMap S I₂} {G₂ : Group I₂}
    (hpgr₂ : T.PerfectGroupRecall ag₂ G₂) (hy₂ : ag₂ y ∈ G₂) (hm : ∀ z, ag z ∈ G → ag₂ z ∈ G₂)
    (hc1 : T.countLabel y = 1) (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
    (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
    {q : Path T'} (hloc : h.localPositions = [q])
    (hqs : q.subtree = .decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
    (hb : (h.back CAM.bk q).subtree = .decision y child)
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true)
    (τ' : Profile (S.addLabel ι)) (r' : Res T') :
    pathSum (CAM.ag' ag y) G T' (riskZ_eodksuw ownerInfo (CAM.ag' ag y) G ε T' τ' r') (q.append r) ≤
      Rb_eodksuw ownerInfo ag G ε T (h.back CAM.bk (q.append r)) := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  have hqn : q.subtree.label? = some none := by rw [hqs]; rfl
  have hqb : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  cases r with
  | here => rw [Path.subtree_here, hqs] at hr; simp [GTree.isOutcome] at hr
  | cons s' r₁ =>
  obtain ⟨i, sb, h₀, hsb, hmem, hh₀, hh₀y, hentry⟩ :=
    setup_out (e := e) hpgr hy hy₂ h hloc1 hqm hqn s' r₁
  set p := h.back CAM.bk (q.append (.cons s' r₁)) with hp
  set τ := CAM.Φ y e τ'
  set ρ := h.resBk CAM.R r'
  have hrel : Ctx.RelResA CAM.RelR h ρ r' := Ctx.relResA_resBk CAM.R CAM.relR_bk h r'
  have hlike := likeAt_back_out ag G h hloc1 hT hc1 hqm hqn hqb ε hy r'
  have hb0 : e.symm (some i) ≠ e.symm none := fun he => Option.some_ne_none _ (e.symm.injective he)
  have e1 : pathSum (CAM.ag' ag y) G T' (riskZ_eodksuw ownerInfo (CAM.ag' ag y) G ε T' τ' r')
      (q.append (.cons s' r₁)) =
      pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => zStar ownerInfo ag G T x) p := by
    refine pathSum_back_cam ag G e h hloc1 _ _ _ fun ⟨x1, x2⟩ hx hg s hs' hs => ?_
    obtain ⟨z', c', hx2, hxl', hz'G⟩ := actAt_of_isGdec (CAM.ag' ag y) G hg x2
    have hh₀x : ∀ e ∈ (h.back CAM.bk x1).gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hs').subset (List.mem_append_left _ he))
    have hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ (h.back CAM.bk x1).gHist ag₂ G₂ →
        c = e.symm (some i) := fun c hc => by
      have := pgr_entry_unique hpgr₂ p
        ((Path.gHist_of_mem_prefixes ag₂ G₂ p hs').subset (List.mem_append_left _ hc)) hentry rfl
      exact eq_of_heq (Sigma.mk.inj this).2
    rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hx2]
    rw [hx2] at hs
    cases z' with
    | none => exact absurd hz'G hy
    | some z =>
      have hz : z ≠ y := fun hzy => not_occ_some_y h hc1 hqm hqn hqb (hzy ▸ ⟨x1, hxl'⟩)
      have hxl := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) x1 z hxl'
      have hs2 : s.actAt = some ⟨z, c'⟩ := hs
      rw [DlR_eq hs2, riskZ_eodksuw_Dec_back h hpgr τ' r' x1 hxl hz'G
        (fun π' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel x1 hxl' π' τ')
        (fun σ' x₁ => hlike σ' τ' x₁)
        (zStar_back_out h hT hpgr₂ hy₂ hy x1 hxl (hm z hz'G)
          (fun r₀ r₀' hrel₀ π' τ'' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel₀ x1 hxl' π' τ'')
          hb0 hby)
        h₀ hh₀x hh₀y c' c' (fun σ' => CAM.Φ_update_some e σ' hz c')]
      rfl
  have e2 : pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => zStar ownerInfo ag G T x) p =
      pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => zStar ownerInfo ag G T x) p :=
    pathSum_congr_prefixes ag G p fun x _ hg => DlR_eq_Dl_out hy τ h₀ ρ _ x.1 x.2 hg
  have e3 : pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => zStar ownerInfo ag G T x) p =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p := by
    refine pathSum_congr_prefixes ag G p fun x hx hg => ?_
    obtain ⟨z, c, hs, hxl, hzG⟩ := actAt_of_isGdec ag G hg x.2
    have hh₀x : ∀ e ∈ x.1.gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hx).subset (List.mem_append_left _ he))
    rw [Dl_eq hs, riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hs, riskZ_eodksuw_Dec_pgr hpgr hxl hzG τ h₀ ρ hh₀x c]
    rfl
  rw [e1, e2, e3]
  exact (le_rmax (fun ρ => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p) ρ).trans
    (le_pmax (fun τ => rmax T fun ρ => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p) τ)

end outthm

end RecallPAMpgr

open RecallPAMpgr

namespace RF

/-- (PAMpgr) for a removal at a node the group does not own, when a supergroup that owns the
node has perfect group recall -/
def PAMoutpgr (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∉ G →
    T.countLabel y = 1 →
    ∀ {I₂ : Type} [DecidableEq I₂] (ag₂ : OwnerMap S I₂) (G₂ : Group I₂),
    T.PerfectGroupRecall ag₂ G₂ → ag₂ y ∈ G₂ → (∀ z, ag z ∈ G → ag₂ z ∈ G₂) →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

end RF

/-- **eodpsuw has (PAMpgr) at nodes of other agents** -/
theorem eodpsuw_PAMoutpgr : (eodpsuw (ownerInfos K)).PAMoutpgr := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1 I₂ _ ag₂ G₂ hpgr₂ hy₂ hm r hr
  show Rb_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤
    Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  have hpgr : T.PerfectGroupRecall ag G := GTree.PerfectGroupRecall.mono hm hpgr₂
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hq, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
        (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ := fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
    exact pmax_le fun τ' => rmax_le fun r' =>
      pathSum_eodpsuw_out_le hT hpgr hy hy₂ hc1 h hloc1 hloc hq hb r hr τ' r'

/-- **eodksuw has (PAMpgr) at nodes of other agents** -/
theorem eodksuw_PAMoutpgr : (eodksuw (ownerInfos K)).PAMoutpgr := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1 I₂ _ ag₂ G₂ hpgr₂ hy₂ hm r hr
  show Rb_eodksuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤
    Rb_eodksuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  have hpgr : T.PerfectGroupRecall ag G := GTree.PerfectGroupRecall.mono hm hpgr₂
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hq, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
        (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ := fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
    exact pmax_le fun τ' => rmax_le fun r' =>
      pathSum_eodksuw_out_le hT hpgr hy hpgr₂ hy₂ hm hc1 h hloc1 hloc hq hb r hr τ' r'

end Responsibility
