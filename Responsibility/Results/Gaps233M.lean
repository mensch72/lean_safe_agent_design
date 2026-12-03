import Responsibility.Results.RecallGSA
import Responsibility.Results.ClosureInstances
import Responsibility.Results.Sweep12F

/-!
# Round 4 (agent C): (GSApgr) for variant 5 and 5^c

The argument of `odrsuw_GSApgr` (`Results/RecallGSA.lean`) without the reachability filter: for a
decision node of `G` on the path, the member of its information set with the largest shortfall
of the union is chosen among *all* members (`qStar_odqsuw`), a minimiser of the union's value there is
copied by `U \ G` in the branches below the other actions (`ρR_odqsuw`), and `bracket_le` bounds the
union's term by `G`'s term in one scenario of `G` for the whole path.  Perfect group recall of
the union keeps the copied branches disjoint from each other and from the path's history.
The closure inherits (GSApgr) (`RF.closure_GSApgr`).

The failure of (GSA) (`odqsuw_not_GSA`, `Results/Gaps233H.lean`) needs an information set of the
union straddling a move of the union.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

section v5
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (U : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O ℚ)

open Classical in
/-- a member of the information set `y` with the largest shortfall of the action of the path -/
noncomputable def qStar_odqsuw (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) : Path T :=
  if h : positionsWithLabel y T ≠ [] then
    (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) h).choose else .here

/-- at each label, a minimiser of the union's value at `qStar_odqsuw` -/
noncomputable def σfR_odqsuw (τ : Profile S) (r : Res T) (p : Path T) : S.Y → Profile S := fun y =>
  argminP fun σ => likeAt ag U ε σ τ T r (qStar_odqsuw ag U ε T τ r p y)

/-- the patched strategy of `U \ G` -/
noncomputable def ρR_odqsuw (τ : Profile S) (r : Res T) (p : Path T) : Profile S :=
  patch ag U T (p.gHist ag U) (σfR_odqsuw ag U ε T τ r p)

variable {ag U ε T} {G : Group I}

/-- **variant 5, node by node** -/
theorem riskZDec_le_patch_odqsuw (hGU : G ⊆ U) (hpgr : T.PerfectGroupRecall ag U) (τ : Profile S)
    (r : Res T) (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes) {y : S.Y}
    {a : S.Act y} (hs : x.2.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) :
    (cmax ownerInfo ag U T x.1 fun q =>
        (pmin fun σ => likeAt ag U ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag U ε σ τ T r q)) ≤
      cmax ownerInfo ag G T x.1 fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ y a) (combine ag U (ρR_odqsuw ag U ε T τ r p) τ)
          T r q) - (pmin fun σ => likeAt ag G ε σ (combine ag U (ρR_odqsuw ag U ε T τ r p) τ) T r q) := by
  have hyU := hGU hy
  have hxl : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  set ρ := ρR_odqsuw ag U ε T τ r p with hρdef
  have ha : hist0 ag U T p y = a :=
    patch_hist hpgr p _ ⟨y, a⟩ ((Path.key_prefix ag U p hx hs hyU).subset (by simp))
  set L := positionsWithLabel y T
  have hmemL : ∀ q, q ∈ (ownerInfo : InfoModel I S O ℚ).cls T ag U x.1 ↔ q ∈ L := fun q => by
    simp only [L, mem_ownerInfo_cls U hxl, mem_positionsWithLabel]
  unfold cmax
  rw [lmax_congr_mem _ hmemL]
  have hL : L ≠ [] := List.ne_nil_of_mem ((mem_positionsWithLabel y x.1).2 hxl)
  have hq := (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) hL).choose_spec
  have hqs : qStar_odqsuw ag U ε T τ r p y =
      (exists_lmax_eq (fR ag U ε T τ r y (hist0 ag U T p y)) hL).choose := by
    unfold qStar_odqsuw; exact dif_pos hL
  rw [← hqs, ha] at hq
  obtain ⟨hqL, hqmax⟩ := hq
  set q := qStar_odqsuw ag U ε T τ r p y
  have hql : q.subtree.label? = some y := (mem_positionsWithLabel y q).1 hqL
  have hqG : q ∈ (ownerInfo : InfoModel I S O ℚ).cls T ag G x.1 := (mem_ownerInfo_cls G hxl).2 hql
  show lmax (fR ag U ε T τ r y a) L ≤ _
  rw [hqmax]
  refine le_trans ?_ (le_lmax _ hqG)
  set F : Profile S → ℚ := fun σ => likeAt ag U ε σ τ T r q
  have hGF : ∀ σ, likeAt ag G ε σ (combine ag U ρ τ) T r q = F (combine ag G σ ρ) := fun σ => by
    simp only [F, likeAt]; rw [like_sub ag hGU]
  simp only [fR, hGF]
  refine bracket_le ag F hy a ρ (σfR_odqsuw ag U ε T τ r p y) (fun σ => argminP_le _ σ) fun hc => ?_
  simp only [F, likeAt]
  refine like_congr_branch ag ε hql hyU τ (by simp [combine, hy]) ?_ _
  intro st hst z hz hzU
  simp only [combine]
  split_ifs with hzG
  · rfl
  · have hc' : combine ag G (σfR_odqsuw ag U ε T τ r p y) ρ y = σfR_odqsuw ag U ε T τ r p y y := by
      simp [combine, hy]
    rw [hc'] at hst
    exact patch_br hpgr p _ hzU (inBr_of_branch hpgr p hx hs hyU hql hst hc hz)

end v5

section v5thm
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G G' : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O ℚ}

theorem riskZ_node_odqsuw (hpgr : T.PerfectGroupRecall ag (G ∪ G')) {H : Group I} (hH : H ⊆ G ∪ G')
    (τ : Profile S) (r : Res T) (p : Path T) (x : Σ q : Path T, Step q.subtree) (hx : x ∈ p.prefixes)
    (hg : x.1.subtree.isGdec ag H = true) :
    riskZ ownerInfo ag (G ∪ G') ε T τ r x.1 x.2 ≤
      riskZ ownerInfo ag H ε T (combine ag (G ∪ G') (ρR_odqsuw ag (G ∪ G') ε T τ r p) τ) r x.1 x.2 := by
  rcases hsa : x.2.actAt with _ | ⟨y, a⟩
  · unfold riskZ; rw [hsa]
  · have hy : ag y ∈ H := by
      rw [isGdec_eq_of_label ag H (Step.label_of_actAt x.2 hsa)] at hg
      simpa using hg
    unfold riskZ
    rw [hsa]
    exact riskZDec_le_patch_odqsuw hH hpgr τ r p hx hsa hy

theorem riskZ_zero_odqsuw {U : Group I} (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    (hq : q.subtree.isGdec ag U = false) : riskZ ownerInfo ag U ε T τ r q s = 0 := by
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · unfold riskZ; rw [hsa]
  · unfold riskZ
    rw [hsa]
    rw [isGdec_eq_of_label ag U (Step.label_of_actAt s hsa)] at hq
    have hy : ag y ∉ U := by simpa using hq
    have e : ∀ q', (pmin fun σ => likeAt ag U ε (Function.update σ y a) τ T r q') -
        (pmin fun σ => likeAt ag U ε σ τ T r q') = 0 := fun q' => by
      rw [sub_eq_zero]
      refine pmin_congr fun σ => ?_
      unfold likeAt
      rw [like_congr_mem ag U ε τ (σ' := σ) (fun z hz => Function.update_of_ne
        (fun h => hy (by rw [← h]; exact hz)) _ _)]
    unfold cmax
    exact le_antisymm (lmax_le' _ le_rfl fun q' _ => (e q').le)
      (lmax_nonneg' _ fun q' _ => (e q').ge)

/-- variant 5, backward (GSA-pgr) -/
theorem Rb_odqsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (p : Path T) :
    Rb_odqsuw ownerInfo ag (G ∪ G') ε T p ≤ Rb_odqsuw ownerInfo ag G ε T p + Rb_odqsuw ownerInfo ag G' ε T p :=
  back_GSApgr_of ag (fun H τ r => riskZ ownerInfo ag H ε T τ r) (ρR_odqsuw ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_node_odqsuw hpgr hH τ r p x hx hg) p

/-- variant 5, forward (GSA-pgr) -/
theorem Rf_odqsuw_GSApgr (hpgr : T.PerfectGroupRecall ag (G ∪ G')) (x : Path T) :
    Rf_odqsuw ownerInfo ag (G ∪ G') ε T x ≤ Rf_odqsuw ownerInfo ag G ε T x + Rf_odqsuw ownerInfo ag G' ε T x := by
  unfold Rf_odqsuw stepMax
  have e : ∀ H : Group I, rho ownerInfo ag H ε T x =
      fun s => pmax fun τ => rmax T fun r => riskZ ownerInfo ag H ε T τ r x s :=
    fun H => funext fun s => rho_eq_pmax_riskZ ownerInfo ag H ε x s
  rw [e, e, e]
  exact fwd_GSApgr_of ag (fun H τ r => riskZ ownerInfo ag H ε T τ r) (ρR_odqsuw ag (G ∪ G') ε T)
    (fun _ _ _ _ _ => riskZ_nonneg _ _ _ _ _ _ _ _)
    (fun hH τ r p x hx hg => riskZ_node_odqsuw hpgr hH τ r p x hx hg)
    (fun τ r q s hq => riskZ_zero_odqsuw τ r q s hq) x

end v5thm

/-- **variant 5 has (GSA-pgr)** -/
theorem odqsuw_GSApgr : (odqsuw (ownerInfos ℚ)).GSApgr := fun _ _ _ _ _ _ _ _ hpgr p =>
  ⟨Rb_odqsuw_GSApgr hpgr p, Rf_odqsuw_GSApgr hpgr p⟩

/-- **5^c has (GSA-pgr)** -/
theorem odqsuw_g_GSApgr : (odqsuw (ownerInfos ℚ)).closure.GSApgr := RF.closure_GSApgr _ odqsuw_GSApgr

end Responsibility
