import Responsibility.Results.GapsA3

/-!
# Sweep: (LocPos) for odrsuw, odrsuw.t and the three caps

(LocPos) (`RF.LocPos`, `Results/NoPContAMF.lean`): on a well-formed tree with positive
probabilities, forward responsibility at a complete-information decision node of the group
equals forward responsibility at the root of its subtree, taken as a tree of its own.

**odrsuw** (`odrsuw_LocPos`).  The proof of `Rf_eodpsuw_local` (`Results/GapsA3.lean`) with variant 6's
reachability in place of eodpsuw's cells: at a position `q` whose label `y` occurs once, the
reachable class members of `q` are `[q]` (if `q` is reachable in the scenario) or none, so the
risk of an action `a` is `K = min_σ ℓ(σ[y ↦ a]) − min_σ ℓ(σ) ≥ 0` (likelihoods in the subtree)
or `0` (`riskZ_odrsuw_Dec_single_of_reach`, `riskZ_odrsuw_Dec_single_of_not_reach`).  At the root of the
subtree `q` is always reachable, and every scenario of the subtree extends to one of the whole
tree reaching `q` (`exists_reach_extend`, with `Path.reachable_of_reachP`).

**odrsuw.t** (`odrsuw_t_LocPos`): the proof of `eodpsuw_t_LocPos` with `Rf_odrsuw_root_mono` in place of
`Rf_eodpsuw_root_mono`.

**The caps** (`odrsuw_tv_LocPos`, `eodpsuw_tv_LocPos`, `eodksuw_tv_LocPos`): (LocPos) is an equation
between forward values, kept by every pointwise map (`RF.map_LocPos`, `Results/Cap.lean`; the three
instances were not stated there).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section loc6
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- variant 6's risk term at a reachable complete-information position -/
theorem riskZ_odrsuw_Dec_single_of_reach {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) (τ : Profile S) (r : Res T)
    (hreach : Path.reachable ag G τ r q = true) (y' : S.Y) (a : S.Act y') :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ r q y' a =
      (pmin fun σ => likeAt ag G ε (Function.update σ y' a) τ T r q) -
        pmin fun σ => likeAt ag G ε σ τ T r q := by
  unfold riskZ_odrsuw_Dec
  have hmem : q ∈ ((ownerInfo : InfoModel I S O K).cls T ag G q).filter
      fun x => Path.reachable ag G τ r x :=
    List.mem_filter.2 ⟨(ownerInfo : InfoModel I S O K).self_mem T ag G q, hreach⟩
  apply le_antisymm
  · refine lmax_le _ (List.ne_nil_of_mem hmem) fun x hx => ?_
    have hx' := (ownerInfo_mem_cls ag G hq x).1 (List.mem_filter.1 hx).1
    rw [hu x hx']
  · exact le_lmax (fun x => (pmin fun σ => likeAt ag G ε (Function.update σ y' a) τ T r x) -
      pmin fun σ => likeAt ag G ε σ τ T r x) hmem

/-- and at an unreachable one -/
theorem riskZ_odrsuw_Dec_single_of_not_reach {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hu : ∀ x : Path T, x.subtree.label? = some y → x = q) (τ : Profile S) (r : Res T)
    (hreach : ¬ Path.reachable ag G τ r q = true) (y' : S.Y) (a : S.Act y') :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ r q y' a = 0 := by
  unfold riskZ_odrsuw_Dec
  have he : ((ownerInfo : InfoModel I S O K).cls T ag G q).filter
      (fun x => Path.reachable ag G τ r x) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hx' := (ownerInfo_mem_cls ag G hq x).1 hx1
    rw [hu x hx'] at hx2
    exact hreach hx2
  rw [he]
  rfl

/-- **odrsuw is local at complete-information nodes** (of any owner) on trees with positive
probabilities -/
theorem Rf_odrsuw_local (hwf : T.WF) (hpos : T.PosProb) (q : Path T) {y : S.Y}
    (hq : q.subtree.label? = some y) (hc : T.countLabel y = 1) :
    Rf_odrsuw ownerInfo ag G ε T q = Rf_odrsuw ownerInfo ag G ε q.subtree .here := by
  have hu := eq_of_count_one hc hq
  have hu' := eq_here_of_label (hwf.subtree q) hq
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε q hq, Rf_odrsuw_eq_lmax ownerInfo ag G ε (.here : Path q.subtree) hq]
  refine lmax_congr _ fun a _ => ?_
  have hsub : ∀ (τ : Profile S) (r' : Res q.subtree),
      riskZ_odrsuw_Dec ownerInfo ag G ε τ r' (.here : Path q.subtree) y a =
        (pmin fun σ => like ag G ε (Function.update σ y a) τ q.subtree r') -
          pmin fun σ => like ag G ε σ τ q.subtree r' := fun τ r' =>
    riskZ_odrsuw_Dec_single_of_reach (T := q.subtree) (q := .here) ag G ε hq hu' τ r' rfl y a
  unfold rho_odrsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r => ?_
    refine le_trans ?_ (le_pmax_rmax
      (fun τ r' => riskZ_odrsuw_Dec ownerInfo ag G ε τ r' (.here : Path q.subtree) y a) τ (r.restrict q))
    rw [hsub]
    by_cases hr : Path.reachable ag G τ r q = true
    · exact (riskZ_odrsuw_Dec_single_of_reach ag G ε hq hu τ r hr y a).le
    · rw [riskZ_odrsuw_Dec_single_of_not_reach ag G ε hq hu τ r hr y a]
      exact excess_nonneg (fun σ => like ag G ε σ τ q.subtree (r.restrict q)) y a
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨τ', h, r, hag, hres, hre⟩ := exists_reach_extend ag G q hwf hpos τ r'
    refine le_trans (le_of_eq ?_)
      (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r q y a) τ' r)
    rw [hsub, riskZ_odrsuw_Dec_single_of_reach ag G ε hq hu τ' r
      (Path.reachable_of_reachP ag G τ' h r q hre) y a]
    unfold likeAt
    rw [hres]
    have hl : ∀ σ, like ag G ε σ τ q.subtree r' = like ag G ε σ τ' q.subtree r' := fun σ =>
      like_congr_labels ag G ε q.subtree (fun z hz => ⟨rfl, (hag z hz).symm⟩) r'
    rw [pmin_congr fun σ => hl (Function.update σ y a), pmin_congr hl]

/-- at the root of a tree whose label occurs only there, odrsuw's forward responsibility of the
fictitious group `M` does not increase when the group grows on the labels below (and is `0`
when the root's label is outside the group) -/
theorem Rf_odrsuw_root_mono {t : GTree S O K} (hwf : t.WF) {y : S.Y} (ht : t.label? = some y)
    (M M' : Finset S.Y) (hMM : y ∈ M' → y ∈ M ∧ ∀ z ∈ t.decLabels, z ∈ M → z ∈ M') :
    Rf_odrsuw ownerInfo (agFict ag M') {none} ε t .here ≤ Rf_odrsuw ownerInfo (agFict ag M) {none} ε t .here := by
  have hu := eq_here_of_label hwf ht
  have hq : (Path.here : Path t).subtree.label? = some y := ht
  rw [Rf_odrsuw_eq_lmax ownerInfo _ _ ε (.here : Path t) hq, Rf_odrsuw_eq_lmax ownerInfo _ _ ε (.here : Path t) hq]
  refine lmax_mono _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)) fun a _ => ?_
  have hK : ∀ (N : Finset S.Y) (τ : Profile S) (r : Res t),
      riskZ_odrsuw_Dec ownerInfo (agFict ag N) {none} ε τ r (.here : Path t) y a =
        (pmin fun σ => like (agFict ag N) {none} ε (Function.update σ y a) τ t r) -
          pmin fun σ => like (agFict ag N) {none} ε σ τ t r := fun N τ r =>
    riskZ_odrsuw_Dec_single_of_reach (agFict ag N) {none} ε hq hu τ r rfl y a
  unfold rho_odrsuw_Dec
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [hK M' τ r]
  by_cases hy : y ∈ M'
  · obtain ⟨hyM, hsub⟩ := hMM hy
    obtain ⟨σ0, hσ0⟩ := exists_pmin_eq fun σ => like (agFict ag M') {none} ε σ τ t r
    let τ' : Profile S := fun z => if z ∈ M' then σ0 z else τ z
    refine le_trans ?_ (le_pmax_rmax
      (fun τ r => riskZ_odrsuw_Dec ownerInfo (agFict ag M) {none} ε τ r (.here : Path t) y a) τ' r)
    rw [hK M τ' r, hσ0]
    refine sub_le_sub ?_ ?_
    · refine le_pmin fun σ => ?_
      refine le_trans (pmin_le _ (fun z => if z ∈ M then σ z else σ0 z)) (le_of_eq ?_)
      refine like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z hz => ?_) r
      simp only [agFict_mem_iff]
      by_cases hzy : z = y
      · rw [hzy]
        simp [hy, hyM]
      · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
        by_cases hzM : z ∈ M
        · simp [hzM, hsub z hz hzM]
        · by_cases hzM' : z ∈ M' <;> simp [hzM, hzM', τ']
    · refine le_trans (pmin_le _ σ0) (le_of_eq ?_)
      refine like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z hz => ?_) r
      simp only [agFict_mem_iff]
      by_cases hzM : z ∈ M
      · simp [hzM, hsub z hz hzM]
      · by_cases hzM' : z ∈ M' <;> simp [hzM, hzM', τ']
  · have h0 : (pmin fun σ => like (agFict ag M') {none} ε (Function.update σ y a) τ t r) =
        pmin fun σ => like (agFict ag M') {none} ε σ τ t r :=
      pmin_congr fun σ => like_congr_comb ε _ _ _ _ _ _ _ _ t (fun z _ => by
        simp only [agFict_mem_iff]
        by_cases hzy : z = y
        · rw [hzy]
          simp [hy]
        · rw [Function.update_of_ne hzy]) r
    rw [h0, sub_self]
    refine le_trans ?_ (le_pmax_rmax
      (fun τ r => riskZ_odrsuw_Dec ownerInfo (agFict ag M) {none} ε τ r (.here : Path t) y a) τ r)
    rw [hK M τ r]
    exact excess_nonneg (fun σ => like (agFict ag M) {none} ε σ τ t r) y a

end loc6

/-- **odrsuw has (LocPos)** -/
theorem odrsuw_LocPos : (odrsuw (ownerInfos K)).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy _ hc
  exact Rf_odrsuw_local ag G ε hT hpos p hy hc

/-- **odrsuw.t has (LocPos)** -/
theorem odrsuw_t_LocPos : (odrsuw_t K).LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy hG hc
  have hwfs := hT.subtree p
  show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε T p) =
    (atomSets ag p.subtree G).sup' ⟨∅, empty_mem_atomSets ag p.subtree G⟩
      (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
  rw [Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ =>
    Rf_odrsuw_local (agFict ag M) {none} ε hT hpos p hy hc]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun M hM =>
      Finset.le_sup' (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here)
        (atomSets_subtree p hM)
  · refine Finset.sup'_le _ _ fun M' hM' => ?_
    have hM0 : labelsOf ag {ag y} ∈ atomSets ag T G := by
      refine mem_atomSets.2 ⟨fun z hz => ?_, fun pr _ he => ?_⟩
      · rw [mem_labelsOf, Finset.mem_singleton.1 (mem_labelsOf.1 hz)]
        exact hG
      · simp only [mem_labelsOf, Finset.mem_singleton, he]
    refine le_trans ?_ (Finset.le_sup' (fun M => Rf_odrsuw ownerInfo (agFict ag M) {none} ε p.subtree .here) hM0)
    refine Rf_odrsuw_root_mono ag ε hwfs hy _ _ fun hyM' => ⟨mem_labelsOf.2 (Finset.mem_singleton_self _),
      fun z hz hz0 => ?_⟩
    have hag : ag z = ag y := Finset.mem_singleton.1 (mem_labelsOf.1 hz0)
    by_cases hzy : z = y
    · rw [hzy]; exact hyM'
    · exact ((mem_atomSets.1 hM').2 (y, z) (nest_root hy hz hzy) hag.symm).1 hyM'

/-- **odrsuw.tv has (LocPos)** -/
theorem odrsuw_tv_LocPos : (odrsuw_tv K).LocPos := RF.map_LocPos (odrsuw_t K) (fun x => min x 1) odrsuw_t_LocPos

/-- **eodpsuw.tv has (LocPos)** -/
theorem eodpsuw_tv_LocPos : (eodpsuw_tv K).LocPos := RF.map_LocPos (eodpsuw_t K) (fun x => min x 1) eodpsuw_t_LocPos

/-- **PLW.tv has (LocPos)** -/
theorem eodksuw_tv_LocPos : (eodksuw_tv K).LocPos := RF.map_LocPos (eodksuw_t K) (fun x => min x 1) eodksuw_t_LocPos

end Responsibility
