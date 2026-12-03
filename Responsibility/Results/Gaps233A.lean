import Responsibility.Results.SweepSEQ
import Responsibility.Results.ClosureInstances

/-!
# Round 4 (agent C): (SEQ) for variant 5

Variant 5 is variant 6 without the reachability filter: the per-scenario risk `riskZ` takes
the maximum over the whole information class.  The graft proof of `Graft.Rb_odrsuw_seq`
(`Results/CalbSeq.lean`) carries over and is simpler: inside the hole the class members stay
in the hole (hypothesis S2), so no cleanliness of the path to the hole is needed.

* `Graft.riskZ_back`: outside the holes the per-scenario risk is kept (the optima agree,
  `Graft.optCorr_play`, and the classes of `ownerInfo` correspond).
* `Graft.riskZ_hole`: inside the hole it is the risk of the subtree taken alone.
* `Rb_odqsuw_allG`: on a tree without ambiguity whose labels all belong to the group there is one
  scenario.
* `odqsuw_SEQ`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

section paths
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem riskZ_eq_dec {T : GTree S O K} (τ : Profile S) (r : Res T) (p : Path T)
    (s : Step p.subtree) {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    riskZ ownerInfo ag G ε T τ r p s = cmax ownerInfo ag G T p fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q) := by
  unfold riskZ
  rw [hs]

theorem riskZ_eq_zero_of_actAt_none {T : GTree S O K} (τ : Profile S) (r : Res T) (p : Path T)
    (s : Step p.subtree) (hs : s.actAt = none) : riskZ ownerInfo ag G ε T τ r p s = 0 := by
  unfold riskZ
  rw [hs]

theorem riskZ_allG_A {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) (r r' : Res t) (x : Path t) (s : Step x.subtree) :
    riskZ ownerInfo ag G ε t τ r x s = riskZ ownerInfo ag G ε t τ' r' x s := by
  unfold riskZ
  split
  · refine cmax_congr _ _ _ fun q _ => ?_
    simp only [likeAt_allG ag G ε hG hamb _ τ τ' q r r']
  · rfl

theorem Rb_odqsuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ : Profile S) (r : Res t) (x : Path t) :
    Rb_odqsuw ownerInfo ag G ε t x = pathSum ag G t (riskZ ownerInfo ag G ε t τ r) x := by
  unfold Rb_odqsuw
  have e : ∀ τ' (r' : Res t), pathSum ag G t (riskZ ownerInfo ag G ε t τ' r') x =
      pathSum ag G t (riskZ ownerInfo ag G ε t τ r) x := fun τ' r' =>
    pathSum_congr ag G (fun q s _ => riskZ_allG_A ag G ε hG hamb τ' τ r' r q s) x
  rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const,
    ForwardF.pmax_const]

end paths

namespace Graft

variable {u u' : GTree S O K}

section inv
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε]

/-- outside the holes the per-scenario risk of variant 5 is kept if the optima agree -/
theorem riskZ_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorr ag G ε) (τ : Profile S)
    (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (x : Path T')
    (s : Step (g.back x).subtree) (s' : Step x.subtree) (hx : g.out x = true)
    (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    riskZ ownerInfo ag G ε T τ r (g.back x) s = riskZ ownerInfo ag G ε T' τ r' x s' := by
  obtain ⟨z, child, he, hzG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.subtree.label? = some z := by rw [← label_back g x hx, he]; rfl
  cases h' : s'.actAt with
  | none =>
    rw [riskZ_eq_zero_of_actAt_none _ _ _ _ _ _ _ (hs.trans h'),
      riskZ_eq_zero_of_actAt_none _ _ _ _ _ _ _ h']
  | some ya =>
    obtain ⟨y, a⟩ := ya
    have hy : y = z := by
      have := Step.label_of_actAt s' h'
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy
    rw [riskZ_eq_dec _ _ _ _ _ _ _ (hs.trans h'), riskZ_eq_dec _ _ _ _ _ _ _ h']
    have hz := hctx y (GTree.mem_decLabels_of_label x hlab)
    have hx' : (g.back x).subtree.label? = some y := by
      rw [label_back g x (out_of_label hu' g x hlab), hlab]
    have hcls : (ownerInfo : InfoModel I S O K).cls T ag G (g.back x) =
        ((ownerInfo : InfoModel I S O K).cls T' ag G x).map g.back := by
      simp only [ownerInfo, hlab, hx', List.map_cons, positionsWithLabel_back hz hu' g]
    have hmem : ∀ x' ∈ (ownerInfo : InfoModel I S O K).cls T' ag G x, x'.subtree.label? = some y :=
      fun x' hm => ownerInfo_cls_label' ag G hm hlab
    unfold cmax
    rw [hcls, lmax_map]
    refine lmax_congr _ fun x' hm => ?_
    have hm' := hmem x' hm
    simp only [Function.comp]
    rw [(H x' y hm' hzG τ r r' hrel a).1, (H x' y hm' hzG τ r r' hrel a).2]

/-- **Invariance of variant 5 along a graft** -/
theorem Rb_odqsuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorr ag G ε) (q : Path T')
    (hq : g.outP q = true) :
    Rb_odqsuw ownerInfo ag G ε T (g.back q) = Rb_odqsuw ownerInfo ag G ε T' q := by
  unfold Rb_odqsuw
  refine pmax_congr fun τ => le_antisymm ?_ ?_
  · refine rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := g.relRes_fwd r
    rw [pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') q) r'
  · refine rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := g.relRes_bwd r'
    rw [← pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (g.back q)) r

end inv

section seq
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- inside the hole the per-scenario risk of variant 5 is that of the subtree taken alone -/
theorem riskZ_hole {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Σ q : Path pw.subtree, Step q.subtree) :
    riskZ ownerInfo ag G ε T τ r (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      riskZ ownerInfo ag G ε pw.subtree τ (r.restrict pw) x.1 x.2 := by
  cases h : x.2.actAt with
  | none =>
    rw [riskZ_eq_zero_of_actAt_none _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eq_zero_of_actAt_none _ _ _ _ _ _ _ h]
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_eq_dec _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eq_dec _ _ _ _ _ _ _ h, Path.extendPrefix_fst]
    have hx : x.1.subtree.label? = some y := Step.label_of_actAt x.2 h
    have hx' : (pw.append x.1).subtree.label? = some y := by rw [Path.subtree_append]; exact hx
    unfold cmax
    symm
    refine lmax_eq_of_surj _ (Path.append pw) (fun b _ => ?_) (fun b hb => ?_) (fun c hc => ?_)
    · simp only [likeAt_append]
    · have hb' := (ownerInfo_mem_cls ag G hx b).1 hb
      refine (ownerInfo_mem_cls ag G hx' _).2 ?_
      rw [Path.subtree_append]; exact hb'
    · have hc' := (ownerInfo_mem_cls ag G hx' c).1 hc
      obtain ⟨b, rfl⟩ := hS2 c y hc' (GTree.mem_decLabels_of_label x.1 hx)
      refine ⟨b, (ownerInfo_mem_cls ag G hx b).2 ?_, rfl⟩
      rw [← Path.subtree_append pw b]; exact hc'

theorem pathSum_odqsuw_hole {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (q : Path pw.subtree) :
    pathSum ag G T (riskZ ownerInfo ag G ε T τ r) (pw.append q) =
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) pw +
        pathSum ag G pw.subtree (riskZ ownerInfo ag G ε pw.subtree τ (r.restrict pw)) q :=
  pathSum_hole' ag G pw _ _ (fun x _ => riskZ_hole ag G ε pw hS2 τ r x) q

/-- **(SEQ) for variant 5** (no cleanliness of the path to the hole needed) -/
theorem Rb_odqsuw_seq {T T' : GTree S O K} (σ₀ : Profile S) (g : Graft u (u.play σ₀) T T') {pw : Path T}
    {pw' : Path T'} (hp : g.IsHole pw pw') (hwf : T.WF) (hamb : u.ambFree = true)
    (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q) :
    (∀ q' : Path T', g.out q' = true →
      Rb_odqsuw ownerInfo ag G ε T' q' = Rb_odqsuw ownerInfo ag G ε T (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      Rb_odqsuw ownerInfo ag G ε T (pw.append q) =
        Rb_odqsuw ownerInfo ag G ε T' (pw'.append q') + Rb_odqsuw ownerInfo ag G ε pw.subtree q) := by
  have H := optCorr_play ag G ε σ₀ hamb hG hopt g hwf hctx
  have hu' := GTree.decLabels_play σ₀ u
  refine ⟨fun q' hq => (Rb_odqsuw_back g hu' hctx H q' (out_outP g q' hq)).symm, fun q q' => ?_⟩
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hG1 : ∀ z ∈ pw.subtree.decLabels, ag z ∈ G := by rw [hs1]; exact hG
  have hamb1 : pw.subtree.ambFree = true := by rw [hs1]; exact hamb
  have hS2' : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := fun x z hx hz => hS2 x z hx (hs1 ▸ hz)
  have hA : ∀ τ (r : Res T) (r' : Res T'), g.RelRes r r' →
      pathSum ag G T (riskZ ownerInfo ag G ε T τ r) pw =
        pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') pw' := by
    intro τ r r' hrel
    have := pathSum_back ag G g _ _ pw' hp.outP fun x s s' hx hs hg =>
      riskZ_back g hu' hctx H τ r r' hrel x s s' hx hs hg
    rwa [hp.back_eq] at this
  have hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G := by
    rw [hs2, hu']; intro z hz; cases hz
  have L : Rb_odqsuw ownerInfo ag G ε T (pw.append q) =
      (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) pw) +
        Rb_odqsuw ownerInfo ag G ε pw.subtree q := by
    rw [Rb_odqsuw.eq_1 ownerInfo ag G ε T (pw.append q), ← pmax_add_const]
    refine pmax_congr fun τ => ?_
    rw [← rmax_add_const]
    refine rmax_congr fun r => ?_
    rw [pathSum_odqsuw_hole ag G ε pw hS2' τ r q,
      ← Rb_odqsuw_allG ag G ε hG1 hamb1 τ (r.restrict pw) q]
  have R' : Rb_odqsuw ownerInfo ag G ε T' (pw'.append q') =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') pw' := by
    rw [Rb_odqsuw.eq_1 ownerInfo ag G ε T' (pw'.append q')]
    exact pmax_congr fun τ => rmax_congr fun r' => pathSum_lottery ag G pw' hno _ q'
  have M : (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) pw) =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') pw' := by
    refine pmax_congr fun τ => le_antisymm ?_ ?_
    · refine rmax_le fun r => ?_
      obtain ⟨r', hrel⟩ := g.relRes_fwd r
      rw [hA τ r r' hrel]
      exact le_rmax (fun r' => pathSum ag G T' (riskZ ownerInfo ag G ε T' τ r') pw') r'
    · refine rmax_le fun r' => ?_
      obtain ⟨r, hrel⟩ := g.relRes_bwd r'
      rw [← hA τ r r' hrel]
      exact le_rmax (fun r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) pw) r
  rw [L, R', M]

end seq

end Graft

/-- **Variant 5 satisfies (SEQ)** -/
theorem odqsuw_SEQ : (odqsuw (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 _
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := Graft.Rb_odqsuw_seq ag G ε σ₀ g hp hwf hamb hG hopt hctx hS2
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

end Responsibility
