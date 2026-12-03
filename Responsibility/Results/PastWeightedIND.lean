import Responsibility.Results.PastWeightedInv
import Responsibility.Results.WeightedIND

/-!
# (IND) for PLW and PLW.t

As for eodpsuw (`Results/WeightedIND.lean`): the merged node and the two nodes it replaces have
complete information, where PLW is eodpsuw (crisp memberships, `riskZ_eodksuw_eq_riskZ_odrsuw_of_ci`), so the
local identities of variant 6 apply; at the ordinary positions the cells of corresponding
scenarios and own pasts correspond (`IND.Scen_eodpsuw.cellE_perm`), so cell masses agree, `Z*` agrees
(every scenario of either tree has a corresponding one, `IND.zStar_eq`), and the fuzzy maximum
over the own pasts of the new signature is the one over their images (`fuzzyMax_congr_mem`).

* `eodksuw_IND`, `eodksuw_t_IND` (with `eodksuw_occOnly`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- at a decision node whose label occurs at most once, PLW's term is variant 6's -/
theorem riskZ_eodksuw_eq_riskZ_odrsuw_of_ci (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (hT : T.WF) (τ : Profile S) (r : Res T) (p : Path T)
    (s : Step p.subtree) {y : S.Y} (hp : p.subtree.label? = some y) (h1 : T.countLabel y ≤ 1) :
    riskZ_eodksuw ownerInfo ag G ε T τ r p s = riskZ_odrsuw ownerInfo ag G ε T τ r p s :=
  (riskZ_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_ci ag G hp h1) τ r s).trans
    (riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r p s hp h1)

/-- PLW depends on the assignment only through membership at the labels occurring in the
tree -/
theorem eodksuw_occOnly : (eodksuw (ownerInfos K)).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have h := TIso.restrictTo T.decLabels T fun _ hz => hz
  have hf : Function.Injective (S.restrictHom T.decLabels).f := Subtype.val_injective
  have k := eodksuw_ownOnly (S.restrict T.decLabels) (ag ∘ Subtype.val) (ag' ∘ Subtype.val)
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' (fun y => hm y.1 y.2) (h.back p)
  refine ⟨?_, ?_⟩
  · show Rb_eodksuw ownerInfo ag G ε T p = Rb_eodksuw ownerInfo ag' G' ε T p
    rw [h.Rb_eodksuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rb_eodksuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.1
  · show Rf_eodksuw ownerInfo ag G ε T p = Rf_eodksuw ownerInfo ag' G' ε T p
    rw [h.Rf_eodksuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rf_eodksuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.2

theorem zStar_le_of {I : Type} [DecidableEq I] {S : Sig} {O : Type} {IM : InfoModel I S O K}
    {ag : OwnerMap S I} {G : Group I} {T : GTree S O K} {p : Path T} {x : K}
    (h : ∀ (τ π : Profile S) (r : Res T), cellMass IM ag G T τ π r p ≤ x) : zStar IM ag G T p ≤ x :=
  pmax_le fun τ => rmax_le fun r => pmax_le fun π => h τ π r

section facts
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
variable {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}
variable {τ : Profile (S.addLabel (Ix.opt ι))} {r : Res T}
  {τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))} {r' : Res T'}

theorem IND.Scen_eodpsuw.cellMass_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (π' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    cellMass ownerInfo (IND.ag' ag) G T' τ' π' r' q' =
      cellMass ownerInfo ag G T τ (IND.Φ y' ι π') r (h.back IND.bk q') := by
  unfold cellMass
  rw [← ((E.cellE_perm F q' hq' π').map _).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x' _ => (IND.back_prob h x').symm)

theorem IND.zStar_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z)) :
    zStar ownerInfo (IND.ag' ag) G T' q' = zStar ownerInfo ag G T (h.back IND.bk q') := by
  apply le_antisymm
  · refine zStar_le_of fun τ' π' r' => ?_
    have E := IND.scen_eodpsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    exact (E.cellMass_eq F q' hq' π').le.trans (cellMass_le_zStar _ _ _ _ _ _ _)
  · refine zStar_le_of fun τ π r => ?_
    have E := IND.scen_eodpsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := E.cellMass_eq F q' hq' (IND.Ψ y' ι π)
    rw [IND.Φ_Ψ] at e
    exact e.symm.le.trans (cellMass_le_zStar _ _ _ _ _ _ _)

/-- PLW's per-scenario term of an ordinary decision position -/
theorem IND.Scen_eodpsuw.term_eodksuw_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (q' : Path T') {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (hzs : zStar ownerInfo (IND.ag' ag) G T' q' = zStar ownerInfo ag G T (h.back IND.bk q'))
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    riskZ_eodksuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a =
      riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a := by
  have hz := F.fresh' z ⟨q', hq'⟩
  have e : ∀ π', (membW ownerInfo (IND.ag' ag) G T' τ' π' r' q',
      shortW ownerInfo (IND.ag' ag) G ε T' τ' π' r' q' (some z) a) =
      (membW ownerInfo ag G T τ (IND.Φ y' ι π') r (h.back IND.bk q'),
        shortW ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q') z a) := fun π' => by
    unfold membW shortW
    rw [E.cellMass_eq F q' hq' π', hzs]
    congr 2
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => cellLike ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q')
          (Function.update σ z a))]
      exact pmin_congr fun σ' => by
        rw [E.cellLike_eq F q' hq' π', IND.Φ_update σ' hz.1 hz.2 a]
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => cellLike ownerInfo ag G ε T τ (IND.Φ y' ι π') r (h.back IND.bk q') σ)]
      exact pmin_congr fun σ' => E.cellLike_eq F q' hq' π' σ'
  unfold riskZ_eodksuw_Dec
  refine fuzzyMax_congr_mem (fun x hx => ?_) (fun x hx => ?_) fun x => ?_
  · obtain ⟨π', -, rfl⟩ := List.mem_map.1 hx
    exact ⟨membW_nonneg _ _ _ _ _ _ _, membW_le_one _ _ _ _ _ _ _⟩
  · obtain ⟨π', -, rfl⟩ := List.mem_map.1 hx
    exact shortW_nonneg _ _ _ _ _ _ _ _ _ _
  · constructor
    · intro hx
      obtain ⟨π', -, rfl⟩ := List.mem_map.1 hx
      rw [e π']
      exact List.mem_map_of_mem (Sig.mem_allProfiles _ _)
    · intro hx
      obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx
      have e' := e (IND.Ψ y' ι π)
      rw [IND.Φ_Ψ] at e'
      rw [← e']
      exact List.mem_map_of_mem (Sig.mem_allProfiles _ _)

/-- the path sums of the weighted per-scenario risks agree along corresponding paths -/
theorem IND.Scen_eodpsuw.pathSum_eodksuw_eq (F : IND.Facts ag G ε h) (E : IND.Scen_eodpsuw ag G ε h τ r τ' r')
    (hT : T.WF) (hT' : T'.WF) (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1)
    (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1) (hc4 : T'.countLabel (some none) = 0)
    (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T') :
    pathSum (IND.ag' ag) G T' (riskZ_eodksuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (h.back IND.bk q') := by
  have hU : UniqM (IND.M y' ι) T := IND.uniqM hc1 hc2
  have hU' : UniqM (fun w => w = none) T' := UniqM.of_countLabel fun w hw => by
    subst hw
    exact hc3.le
  have D := E.base
  unfold pathSum
  refine ((F.corr q').sum_eq ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hact⟩
    simp only at h1 h2 hact
    subst h1
    simp only [h2]
    split_ifs with hg
    · rcases hact with hact | ⟨child', other, i, hF, h4, h5, h6, h7, h8, h9⟩
      · obtain ⟨z, a, ha⟩ := Step.exists_actAt_of_isGdec (h2.trans hg) x2
        rw [ha] at hact
        have hact' : x2'.actAt = some ⟨some z, a⟩ := hact
        have hq' := Step.label_of_actAt x2' hact'
        rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r _ x2 ha,
          riskZ_eodksuw_eq_dec ownerInfo (IND.ag' ag) G ε τ' r' x1' x2' hact']
        exact (E.term_eodksuw_eq F x1' hq' (IND.zStar_eq F hT hy hc1 hc2 hc4 hc5 x1' hq') a).symm
      · have hG : ag none ∈ G := by
          rw [h5] at hg
          exact of_decide_eq_true hg
        rw [riskZ_eodksuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x2 (y := none) (by rw [h4]; rfl) hc1.le,
          riskZ_eodksuw_eq_riskZ_odrsuw_of_ci (IND.ag' ag) G ε hT' τ' r' x1' x2' (y := none)
            (by rw [h5]; rfl) hc3.le]
        exact D.term_inr F hU hU' hF h4 h5 h6 h7 h8 hG
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    subst h2
    have e3 : ((h.back IND.bk x1').snoc x2).subtree = GTree.decision (some y') child' := by
      rw [Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : ((h.back IND.bk x1').snoc x2).subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [ite_eq_left hg1, ite_eq_left hg2, ite_eq_left hg3]
      rw [riskZ_eodksuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x2 (y := none) (by rw [h3]; rfl) hc1.le,
        riskZ_eodksuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r _ x4 (y := some y') (by rw [e3]; rfl) hc2.le,
        riskZ_eodksuw_eq_riskZ_odrsuw_of_ci (IND.ag' ag) G ε hT' τ' r' x1' x2' (y := none)
          (by rw [h4]; rfl) hc3.le]
      exact D.term_merge F hU hU' hy hF h3 h4 h5 h6 h7 h8 h9 hG
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

end facts

section main
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.Rb_eodksuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hT' : T'.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T') :
    Rb_eodksuw ownerInfo (IND.ag' ag) G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (h.back IND.bk q') := by
  unfold Rb_eodksuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have E := IND.scen_eodpsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := E.pathSum_eodksuw_eq F hT hT' hy hc1 hc2 hc3 hc4 hc5 q'
    calc pathSum (IND.ag' ag) G T' (riskZ_eodksuw ownerInfo (IND.ag' ag) G ε T' τ' r') q'
        = pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r'))
            (h.back IND.bk q') := e
      _ ≤ rmax T fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T (IND.Φ y' ι τ') r)
            (h.back IND.bk q') := le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r)
            (h.back IND.bk q') := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have E := IND.scen_eodpsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := E.pathSum_eodksuw_eq F hT hT' hy hc1 hc2 hc3 hc4 hc5 q'
    calc pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (h.back IND.bk q')
        = pathSum (IND.ag' ag) G T' (riskZ_eodksuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ)
            (h.resFwd IND.R r)) q' := e.symm
      _ ≤ rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_eodksuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r') q' := le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_eodksuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' := le_pmax _ _

theorem IND.Rf_eodksuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T')
    (hq' : q'.subtree.isDecision = true) (hloc : q' ∉ h.localPositions) :
    Rf_eodksuw ownerInfo (IND.ag' ag) G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  rw [Rf_eodksuw_eq_lmax ownerInfo (IND.ag' ag) G ε q' hw,
    Rf_eodksuw_eq_lmax ownerInfo ag G ε (h.back IND.bk q') (F.lab q' z hw)]
  refine lmax_congr _ fun a _ => ?_
  unfold rho_eodksuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have E := IND.scen_eodpsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := E.term_eodksuw_eq F q' hw (IND.zStar_eq F hT hy hc1 hc2 hc4 hc5 q' hw) a
    calc riskZ_eodksuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a
        = riskZ_eodksuw_Dec ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r') (h.back IND.bk q') z a := e
      _ ≤ rmax T fun r => riskZ_eodksuw_Dec ownerInfo ag G ε T (IND.Φ y' ι τ') r (h.back IND.bk q') z a :=
          le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a :=
          le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have E := IND.scen_eodpsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := E.term_eodksuw_eq F q' hw (IND.zStar_eq F hT hy hc1 hc2 hc4 hc5 q' hw) a
    calc riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (h.back IND.bk q') z a
        = riskZ_eodksuw_Dec ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) (h.resFwd IND.R r) q' (some z) a :=
          e.symm
      _ ≤ rmax T' fun r' => riskZ_eodksuw_Dec ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r' q' (some z) a :=
          le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => riskZ_eodksuw_Dec ownerInfo (IND.ag' ag) G ε T' τ' r' q' (some z) a :=
          le_pmax _ _

end main

/-- **PLW satisfies (IND)** -/
theorem eodksuw_IND : (eodksuw (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => IND.Rb_eodksuw_eq F hT hT' hy hc1 hc2 hc3 hc4 hc5 q',
    fun hd hloc => IND.Rf_eodksuw_eq F hT hy hc1 hc2 hc4 hc5 q' hd hloc⟩

/-- **PLW.t satisfies (IND)** -/
theorem eodksuw_t_IND : (eodksuw_t K).IND := RF.atomClosure_IND _ eodksuw_occOnly eodksuw_IND

end Responsibility
