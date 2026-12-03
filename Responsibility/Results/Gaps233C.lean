import Responsibility.Results.Gaps233B

/-!
# Round 4 (agent C): (SEQ) for the closures 2^c, 3^c, 4^c, 5^c

The hypotheses of `RF.closure_SEQ` for quwods, odquws, odquwns and variant 5:

* `RF.RbOcc`: the likelihoods, the group's decision nodes and the classes of `ownerInfo`
  depend on the group only through membership at the occurring labels (`like_congr_occG`).
* `RF.RbNonneg`: path sums of nonnegative terms.
* `RF.SEQout`: for a group without the hole's member `i`, a decision node of the group outside
  the hole has no label along the path to the hole (those are `i`'s), so no label of the hole
  occurs below it (`Graft.noL_of_hole`) and the likelihoods there are those of the old tree
  (`Graft.likeAt_back_of_noL`); hence every per-decision term is kept.  Inside the hole, at the
  lottery and in the hole alone the group has no decision node: the path sums vanish.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

/-! ### Membership at occurring labels -/

section occ
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem like_congr_occG (σ τ : Profile S) : ∀ (t : GTree S O K),
    (∀ y ∈ t.decLabels, ag y ∈ H ↔ ag y ∈ G) → ∀ r : Res t,
    like ag H ε σ τ t r = like ag G ε σ τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hy := h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      have hc : ∀ a, ∀ z ∈ (child a).decLabels, ag z ∈ H ↔ ag z ∈ G := fun a z hz =>
        h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz⟩))
      by_cases hyG : ag y ∈ G
      · simp only [like]
        rw [if_pos (hy.2 hyG), if_pos hyG]
        exact like_congr_occG σ τ _ (hc _) _
      · simp only [like]
        rw [if_neg (fun h' => hyG (hy.1 h')), if_neg hyG]
        exact like_congr_occG σ τ _ (hc _) _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_occG σ τ (child i)
        (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) (r i)
  | .chance _ _ child, h, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_congr_occG σ τ (child i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) (r i)]

variable {T : GTree S O K} (h : ∀ y ∈ T.decLabels, ag y ∈ H ↔ ag y ∈ G)
include h

theorem likeAt_congr_occG (σ τ : Profile S) (r : Res T) (q : Path T) :
    likeAt ag H ε σ τ T r q = likeAt ag G ε σ τ T r q :=
  like_congr_occG ag H G ε σ τ _ (fun z hz => h z (GTree.decLabels_subtree q hz)) _

theorem isGdec_congr_occG (q : Path T) : q.subtree.isGdec ag H = q.subtree.isGdec ag G := by
  rcases hq : q.subtree with _ | ⟨y, child⟩ | _ | _ <;> try rfl
  have hy := h y (GTree.mem_decLabels_of_label q (by rw [hq]; rfl))
  simp only [GTree.isGdec, hy]

theorem pathSum_congr_occG (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag H T Δ p = pathSum ag G T Δ p := by
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [isGdec_congr_occG ag H G h x.1]

theorem lam_congr_occG (p : Path T) (σ : Profile S) :
    lam ownerInfo ag H ε T p σ = lam ownerInfo ag G ε T p σ := by
  unfold lam cmax
  exact pmax_congr fun τ => rmax_congr fun r =>
    lmax_congr _ fun q _ => likeAt_congr_occG ag H G ε h σ τ r q

theorem dmu_congr_occG (p : Path T) (s : Step p.subtree) :
    dmu ownerInfo ag H ε T p s = dmu ownerInfo ag G ε T p s := by
  unfold dmu muAct mu
  split
  · unfold muActDec
    rw [pmin_congr fun σ => lam_congr_occG ag H G ε h p _,
      pmin_congr fun σ => lam_congr_occG ag H G ε h p σ]
  · rw [pmin_congr fun σ => lam_congr_occG ag H G ε h p σ]

theorem rho_congr_occG (p : Path T) (s : Step p.subtree) :
    rho ownerInfo ag H ε T p s = rho ownerInfo ag G ε T p s := by
  unfold rho
  split
  · unfold rhoDec cmax
    refine pmax_congr fun τ => rmax_congr fun r => lmax_congr _ fun q _ => ?_
    rw [pmin_congr fun σ => likeAt_congr_occG ag H G ε h _ τ r q,
      pmin_congr fun σ => likeAt_congr_occG ag H G ε h σ τ r q]
  · rfl

theorem drho_congr_occG (p : Path T) (s : Step p.subtree) :
    drho ownerInfo ag H ε T p s = drho ownerInfo ag G ε T p s := by
  unfold drho rhoMin
  rw [rho_congr_occG ag H G ε h p s,
    lmin_congr _ fun s' _ => rho_congr_occG ag H G ε h p s']

theorem riskZ_congr_occG (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ ownerInfo ag H ε T τ r p s = riskZ ownerInfo ag G ε T τ r p s := by
  unfold riskZ
  split
  · unfold cmax
    refine lmax_congr _ fun q _ => ?_
    rw [pmin_congr fun σ => likeAt_congr_occG ag H G ε h _ τ r q,
      pmin_congr fun σ => likeAt_congr_occG ag H G ε h σ τ r q]
  · rfl

end occ

theorem quwods_RbOcc : (quwods (ownerInfos K)).RbOcc := fun S ag t ε _ H G h p => by
  show Rb_quwods ownerInfo ag H ε t p = Rb_quwods ownerInfo ag G ε t p
  unfold Rb_quwods
  rw [pathSum_congr_occG ag H G h]
  exact pathSum_congr ag G (fun q s _ => dmu_congr_occG ag H G ε h q s) p

theorem odquws_RbOcc : (odquws (ownerInfos K)).RbOcc := fun S ag t ε _ H G h p => by
  show Rb_odquws ownerInfo ag H ε t p = Rb_odquws ownerInfo ag G ε t p
  unfold Rb_odquws
  rw [pathSum_congr_occG ag H G h]
  exact pathSum_congr ag G (fun q s _ => rho_congr_occG ag H G ε h q s) p

theorem odquwns_RbOcc : (odquwns (ownerInfos K)).RbOcc := fun S ag t ε _ H G h p => by
  show Rb_odquwns ownerInfo ag H ε t p = Rb_odquwns ownerInfo ag G ε t p
  unfold Rb_odquwns
  rw [pathSum_congr_occG ag H G h]
  exact pathSum_congr ag G (fun q s _ => drho_congr_occG ag H G ε h q s) p

theorem odqsuw_RbOcc : (odqsuw (ownerInfos K)).RbOcc := fun S ag t ε _ H G h p => by
  show Rb_odqsuw ownerInfo ag H ε t p = Rb_odqsuw ownerInfo ag G ε t p
  unfold Rb_odqsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rw [pathSum_congr_occG ag H G h]
  exact pathSum_congr ag G (fun q s _ => riskZ_congr_occG ag H G ε h τ r q s) p

/-! ### Nonnegativity -/

theorem quwods_RbNonneg : (quwods (ownerInfos K)).RbNonneg := fun _ ag _ ε _ G p =>
  pathSum_nonneg ag G _ (fun q s _ => dmu_nonneg ownerInfo ag G ε q s) p
theorem odquws_RbNonneg : (odquws (ownerInfos K)).RbNonneg := fun _ ag _ ε _ G p =>
  pathSum_nonneg ag G _ (fun q s _ => rho_nonneg ownerInfo ag G ε q s) p
theorem odquwns_RbNonneg : (odquwns (ownerInfos K)).RbNonneg := fun _ ag _ ε _ G p =>
  pathSum_nonneg ag G _ (fun q s _ => drho_nonneg ownerInfo ag G ε q s) p
theorem odqsuw_RbNonneg : (odqsuw (ownerInfos K)).RbNonneg := fun _ ag _ ε _ G p =>
  Rb_odqsuw_nonneg ownerInfo ag G ε p

/-! ### Groups without the hole's member -/

namespace Graft

section noi
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (i : I) (ε : Event O)
  [DecidablePred ε] {T T' u : GTree S O K} (σ₀ : Profile S) (g : Graft u (u.play σ₀) T T')
  {pw : Path T} {pw' : Path T'} (hp : g.IsHole pw pw') (hiG : i ∉ G)
  (hdec : u.isDecision = true) (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
  (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
  (hclean : Path.clean ag {i} pw = true)

include hp hiG hdec hctx hS2 hclean in
/-- at a decision position of a group without `i`, the likelihoods are those of the old tree -/
theorem likeAt_noi (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hzG : ag z ∈ G)
    (σ τ : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') :
    likeAt ag G ε σ τ T' r' x = likeAt ag G ε σ τ T r (g.back x) := by
  obtain ⟨y0, hy0⟩ := GTree.label?_of_isDecision hdec
  have huL : u.decLabels ≠ [] :=
    List.ne_nil_of_mem (GTree.mem_decLabels_of_label (Path.here : Path u) hy0)
  have hagA : ∀ b ∈ pw.decLabelsAlong, ag b = i := Path.ag_of_clean ag i pw hclean
  have hzA : z ∉ pw.decLabelsAlong := fun h => hiG (hagA z h ▸ hzG)
  exact likeAt_back_of_noL ag G ε huL σ τ g x r r'
    (out_of_label (GTree.decLabels_play σ₀ u) g x hx) hrel
    (noL_of_hole hp hy0 hctx hS2 x hx hzA)

include hp hiG hdec hctx hS2 hclean in
/-- for a group without `i` the optima correspond -/
theorem optCorr_noi : g.OptCorr ag G ε := by
  intro x z hx hzG τ r r' hrel a
  exact ⟨pmin_congr fun σ => likeAt_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean x hx hzG _ τ r r' hrel,
    pmin_congr fun σ => likeAt_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean x hx hzG σ τ r r' hrel⟩

include hp hiG hdec hctx hS2 hclean in
theorem lam_noi (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hzG : ag z ∈ G)
    (σ : Profile S) :
    lam ownerInfo ag G ε T (g.back x) σ = lam ownerInfo ag G ε T' x σ := by
  have hz : z ∉ u.decLabels := hctx z (GTree.mem_decLabels_of_label x hx)
  unfold lam
  refine pmax_congr fun τ => ?_
  refine rmax_rel g.RelRes _ _ (fun r r' hrel => ?_) g.relRes_fwd g.relRes_bwd
  rw [cmax_back ag G σ₀ g hx hz]
  exact cmax_congr ownerInfo ag G fun q hq =>
    (likeAt_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean q (ownerInfo_cls_label' ag G hq hx)
      hzG σ τ r r' hrel).symm

include hp hiG hdec hctx hS2 hclean in
theorem dmu_noi (x : Path T') (s : Step (g.back x).subtree) (s' : Step x.subtree)
    (hout : g.out x = true) (hs : s.actAt = s'.actAt)
    (hg : (g.back x).subtree.isGdec ag G = true) :
    dmu ownerInfo ag G ε T (g.back x) s = dmu ownerInfo ag G ε T' x s' := by
  obtain ⟨z, -, hlab, hzG, -⟩ := gdec_data ag G σ₀ g hctx hout hg
  have hl := lam_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean x hlab hzG
  unfold dmu muAct mu
  rw [hs]
  split
  · unfold muActDec
    rw [pmin_congr fun σ => hl _, pmin_congr fun σ => hl σ]
  · rw [pmin_congr fun σ => hl σ]

end noi

end Graft

section seqout
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (i : I)

/-- the path sums vanish inside the hole, at the lottery and in the hole alone -/
theorem pathSum_zeros_noi {T T' u : GTree S O K} {σ₀ : Profile S} {g : Graft u (u.play σ₀) T T'}
    {pw : Path T} {pw' : Path T'} (hp : g.IsHole pw pw') (hiG : i ∉ G)
    (hown : ∀ z ∈ u.decLabels, ag z = i) (hclean : Path.clean ag {i} pw = true)
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (Δu : (q : Path pw.subtree) → Step q.subtree → K) (q : Path pw.subtree)
    (q' : Path pw'.subtree) :
    pathSum ag G T Δ (pw.append q) = 0 ∧ pathSum ag G T' Δ' (pw'.append q') = 0 ∧
      pathSum ag G pw.subtree Δu q = 0 := by
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hagA : ∀ b ∈ pw.decLabelsAlong, ag b = i := Path.ag_of_clean ag i pw hclean
  have hA1 : ∀ b ∈ pw.decLabelsAlong, ag b ∉ G := fun b hb h => hiG (hagA b hb ▸ h)
  have hL1 : ∀ z ∈ pw.subtree.decLabels, ag z ∉ G := fun z hz h =>
    hiG (hown z (hs1 ▸ hz) ▸ h)
  refine ⟨pathSum_hole_zero ag G Δ pw q hA1 hL1, ?_, pathSum_eq_zero_of_noG ag G hL1 Δu q⟩
  refine pathSum_hole_zero ag G Δ' pw' q' (by rw [hp.decLabelsAlong]; exact hA1) ?_
  rw [hs2, GTree.decLabels_play]; intro z hz; cases hz

end seqout

theorem quwods_SEQout : (quwods (ownerInfos K)).SEQout := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hiG hdec hown hamb hopt hctx hS2 hclean
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => pathSum_zeros_noi ag G i hp hiG hown hclean _ _ _ q q'⟩
  exact (Graft.pathSum_back ag G g _ _ q' (Graft.out_outP g q' hq) fun x s s' hx hs hg =>
    Graft.dmu_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean x s s' hx hs hg).symm

theorem odquws_SEQout : (odquws (ownerInfos K)).SEQout := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hiG hdec hown hamb hopt hctx hS2 hclean
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => pathSum_zeros_noi ag G i hp hiG hown hclean _ _ _ q q'⟩
  have H := Graft.optCorr_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean
  exact (Graft.pathSum_back ag G g _ _ q' (Graft.out_outP g q' hq) fun x s s' hx hs hg =>
    Graft.rho_back ag G ε σ₀ g hctx H x s s' hx hs hg).symm

theorem odquwns_SEQout : (odquwns (ownerInfos K)).SEQout := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hiG hdec hown hamb hopt hctx hS2 hclean
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => pathSum_zeros_noi ag G i hp hiG hown hclean _ _ _ q q'⟩
  have H := Graft.optCorr_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean
  exact (Graft.pathSum_back ag G g _ _ q' (Graft.out_outP g q' hq) fun x s s' hx hs hg =>
    Graft.drho_back ag G ε σ₀ g hctx H x s s' hx hs hg).symm

theorem odqsuw_SEQout : (odqsuw (ownerInfos K)).SEQout := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hiG hdec hown hamb hopt hctx hS2 hclean
  have H := Graft.optCorr_noi ag G i ε σ₀ g hp hiG hdec hctx hS2 hclean
  have hz : ∀ {t : GTree S O K} (x : Path t),
      (∀ τ (r : Res t), pathSum ag G t (riskZ ownerInfo ag G ε t τ r) x = 0) →
      Rb_odqsuw ownerInfo ag G ε t x = 0 := fun x h => by
    unfold Rb_odqsuw
    rw [pmax_congr fun τ => rmax_congr fun r => h τ r, ForwardF.rmax_const, ForwardF.pmax_const]
  refine ⟨fun q' hq _ =>
    (Graft.Rb_odqsuw_back g (GTree.decLabels_play σ₀ u) hctx H q' (Graft.out_outP g q' hq)).symm,
    fun q q' _ _ => ⟨hz _ fun τ r => ?_, hz _ fun τ r => ?_, hz _ fun τ r => ?_⟩⟩
  · exact (pathSum_zeros_noi ag G i hp hiG hown hclean _ (fun _ _ => 0) (fun _ _ => 0) q q').1
  · exact (pathSum_zeros_noi ag G i hp hiG hown hclean (fun _ _ => 0) _ (fun _ _ => 0) q q').2.1
  · exact (pathSum_zeros_noi ag G i hp hiG hown hclean (fun _ _ => 0) (fun _ _ => 0) _ q q').2.2

/-! ### The closures -/

/-- **2^c satisfies (SEQ)** -/
theorem quwods_g_SEQ : (quwods (ownerInfos K)).closure.SEQ :=
  RF.closure_SEQ _ quwods_SEQ quwods_SEQout quwods_RbOcc quwods_RbNonneg
/-- **3^c satisfies (SEQ)** -/
theorem odquws_g_SEQ : (odquws (ownerInfos K)).closure.SEQ :=
  RF.closure_SEQ _ odquws_SEQ odquws_SEQout odquws_RbOcc odquws_RbNonneg
/-- **4^c satisfies (SEQ)** -/
theorem odquwns_g_SEQ : (odquwns (ownerInfos K)).closure.SEQ :=
  RF.closure_SEQ _ odquwns_SEQ odquwns_SEQout odquwns_RbOcc odquwns_RbNonneg
/-- **5^c satisfies (SEQ)** -/
theorem odqsuw_g_SEQ : (odqsuw (ownerInfos K)).closure.SEQ :=
  RF.closure_SEQ _ odqsuw_SEQ odqsuw_SEQout odqsuw_RbOcc odqsuw_RbNonneg

end Responsibility
