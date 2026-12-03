import Responsibility.Results.OrbitA2
import Responsibility.Results.Variant_odrspuw_CI

/-!
# Orbit maxima: (MBF) for variant 10h

Variant 6h has the strong form of (MBF) as well (`odrspuw_MBFi`): for the maximising action `a`
of variant 6's forward value, the scenario of the maximum and the history `π` that leads to the
maximising class member and takes `a` there (`Path.histProfile`, as in `Rf_odrsuw_le_Rb_odrspuw`), the risk
of `a` is counted in 6h's path sum at every outcome whose history takes `a` at a node of the
information set.  Hence `odrspuw_h_MBF` by `RF.subself_MBF`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

theorem Rf_odrsuw_le_zero_of_not_mem (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) (hG : ag y ∉ G) :
    Rf_odrsuw ownerInfo ag G ε T p ≤ 0 := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp]
  refine lmax_le' _ le_rfl fun a _ => pmax_le fun τ => rmax_le fun r => ?_
  unfold riskZ_odrsuw_Dec
  refine lmax_le' _ le_rfl fun q _ => ?_
  have : (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) =
      pmin fun σ => likeAt ag G ε σ τ T r q :=
    pmin_congr fun σ => like_congr_mem ag G ε τ
      (fun z hz => Function.update_of_ne (by rintro rfl; exact hG hz) _ _) _ _
  rw [this, sub_self]

theorem riskZ_odrspuw_Dec_ownerInfo_congr (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (τ : Profile S) (r : Res T) (π : Profile S) (y' : S.Y)
    (a : S.Act y') :
    riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π p y' a =
      riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π q y' a := by
  unfold riskZ_odrspuw_Dec
  split_ifs
  · refine lmax_congr_mem _ fun x => ?_
    simp only [List.mem_filter]
    rw [ownerInfo_mem_cls ag G hp, ownerInfo_mem_cls ag G hq]
  · rfl

/-- variant 6h has the strong form of (MBF) -/
theorem odrspuw_MBFi : (odrspuw (ownerInfos K)).MBFi := by
  intro I O _ S ag T hT ε _ G p y hp
  show ∃ a : S.Act y, ∀ o : Path T, _ → _ → Rf_odrsuw ownerInfo ag G ε T p ≤ Rb_odrspuw ownerInfo ag G ε T o
  by_cases hG : ag y ∈ G
  · have hne : (S.act y).elems ≠ [] := List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)
    obtain ⟨a, -, ha⟩ := exists_lmax_eq (rho_odrsuw_Dec ownerInfo ag G ε p y) hne
    refine ⟨a, fun o _ hm => ?_⟩
    rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, ha]
    unfold rho_odrsuw_Dec
    obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a
    obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a
    rw [hτ, hr]
    obtain ⟨s, hs⟩ := exists_step_of_label_A2 hp a
    have key : ∃ π : Profile S, riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a ≤
        riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π p y a := by
      unfold riskZ_odrsuw_Dec
      by_cases hne' : ((ownerInfo : InfoModel I S O K).cls T ag G p).filter
          (fun q => Path.reachable ag G τ r q) = []
      · refine ⟨S.defaultProfile, ?_⟩
        rw [hne', ← riskZ_odrspuw_eq_dec τ r _ p s hs]
        exact riskZ_odrspuw_nonneg ownerInfo ag G ε τ r _ p s
      · obtain ⟨x, hx, hxv⟩ := exists_lmax_eq (fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q)) hne'
        obtain ⟨hxm, hxr⟩ := List.mem_filter.1 hx
        have hxl := (ownerInfo_mem_cls ag G hp x).1 hxm
        let π := x.histProfile (Function.update S.defaultProfile y a)
        have hπ : π y = a := by
          show x.histProfile _ y = a
          rw [Path.histProfile_of_not_label _ x (Path.prefix_label_ne hT x hxl)]
          exact Function.update_self _ _ _
        refine ⟨π, ?_⟩
        rw [hxv]
        unfold riskZ_odrspuw_Dec
        rw [ite_eq_left_of_eq_true _ _ (eq_true hπ.symm)]
        refine le_lmax _ (List.mem_filter.2 ⟨hxm, ?_⟩)
        rw [hxr, Path.follows_histProfile ag G _ hT x]
        rfl
    obtain ⟨π, hπ⟩ := key
    obtain ⟨z, hz, hza⟩ := Path.exists_prefix_of_mem_decHist o hm
    have hzl := Step.label_of_actAt z.2 hza
    have hgd : z.1.subtree.isGdec ag G = true := by
      revert hzl
      generalize z.1.subtree = t
      intro hzl
      cases t <;> simp_all [GTree.label?, GTree.isGdec]
    unfold Rb_odrspuw
    refine hπ.trans ((riskZ_odrspuw_Dec_ownerInfo_congr ag G ε hp hzl τ r π y a).trans_le ?_)
    refine le_trans ?_ ((le_pmax _ π).trans
      (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) o)
        τ r))
    rw [← riskZ_odrspuw_eq_dec τ r π z.1 z.2 hza]
    exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_odrspuw_nonneg ownerInfo ag G ε τ r π q s) o hz hgd
  · exact ⟨(S.act y).default, fun o _ _ =>
      (Rf_odrsuw_le_zero_of_not_mem ag G ε p hp hG).trans (Rb_odrspuw_nonneg ownerInfo ag G ε o)⟩

theorem odrspuw_h_MBF : (odrspuw_h K).MBF := RF.subself_MBF hasMax_odrspuw odrspuw_MBFi

end Responsibility
