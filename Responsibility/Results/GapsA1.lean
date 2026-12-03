import Responsibility.Results.Cap
import Responsibility.Results.Convention

/-!
# Gaps A1: the unrestricted (IZP) for odrsuw, eodpsuw and PLW

(IZP) removes a chance branch of probability `0`, also when an information set straddles the
removed branch (the side condition of (IZP′) is dropped).  The invariance proofs of
`Results/Prop2_odrsuw.lean`, `Results/Weighted.lean` and `Results/PastWeightedInv.lean` go through
`SimSpecIM`, whose class field needs every member of an information class of the old tree to
be hit by the back map, which fails for members in the removed branch.  For variant 6 (odrsuw),
eodpsuw and PLW that field is not used: the cells and the class maximum only see positions
reached in the scenario, and a position behind a branch of probability `0` is never reached
(`IZP.reachSpec`, `IZP.reachSpecE` hold with `P = True`).  `SimSpecLC` keeps the two fields
that are used (label transport and the prefix correspondence); the proofs of the scenario
correspondence lemmas are copied with `SimSpecLC` in place of `SimSpecIM` (suffix `LC`).

Results: `odrsuw_IZP`, `eodpsuw_IZP`, `eodksuw_IZP`; by the transfer lemmas `odrsuw_t_IZPn`,
`eodpsuw_t_IZPn`, `eodksuw_t_IZPn` (`RF.atomClosure_IZPn`), `odrsuw_tv_IZPn`, `eodpsuw_tv_IZPn`,
`eodksuw_tv_IZPn` (`RF.map_IZPn`), `odrsuw_o_IZP`, `odrsuw_l_IZP` (interiors), and the convention
forms `odrsuw_IZPc`, `eodpsuw_IZPc`, `eodksuw_IZPc`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} {S : Sig} {O : Type}

/-! ### The two fields of `SimSpecIM` that the reach-based variants use -/

section lc
variable [DecidableEq I]

/-- label transport and the prefix correspondence along a position map -/
structure SimSpecLC (ag : OwnerMap S I) (G : Group I) {T T' : GTree S O K} (f : Path T' → Path T) :
    Prop where
  lab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y
  corr : ∀ q' : Path T', Corr (PrefixCorr ag G f fun _ _ => True)
    (ZeroPrefix ag G) (ZeroPrefix' ag G) (f q').prefixes q'.prefixes

variable {ag : OwnerMap S I} {G : Group I} {T T' : GTree S O K} {f : Path T' → Path T}

theorem SimSpecIM.toLC {ε : Event O} [DecidablePred ε] {M M' : S.Y → Prop}
    (hs : SimSpecIM ag G ε f M M') : SimSpecLC ag G f := ⟨hs.lab, hs.corr⟩

theorem SimSpecLC.pathSum_eq (hs : SimSpecLC ag G f)
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (hΔ : ∀ (q' : Path T') (s : Step (f q').subtree) (s' : Step q'.subtree) (y : S.Y) (a : S.Act y),
      q'.subtree.isGdec ag G = true → s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
        Δ (f q') s = Δ' q' s')
    (hZ : ∀ (q : Path T) (s : Step q.subtree),
      (∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) → Δ q s = 0)
    (q' : Path T') : pathSum ag G T' Δ' q' = pathSum ag G T Δ (f q') := by
  unfold pathSum
  refine ((hs.corr q').sum_eq ?_ ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, h3, -⟩
    simp only at h1 h2 h3
    subst h1
    simp only [h2]
    split_ifs with hg
    · obtain ⟨y, a, ha⟩ := Step.exists_actAt_of_isGdec hg x2'
      exact hΔ x1' x2 x2' y a hg (h3.trans ha) ha
    · rfl
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · simp only
      split_ifs
      · exact hZ x1 x2 (single_of_zeroPrefix h)
      · rfl
  · rintro ⟨x1, x2⟩ h
    simp [ZeroPrefix'] at h
    simp [h]

/-- the two fields for a derivation of (IZP), without any side condition -/
theorem IZP.simSpecLC (hT : T.WF) (h : Ctx (SigHom.id S) IZP T T') :
    SimSpecLC (K := K) ag G (h.back IZP.bk) where
  lab := Ctx.back_label IZP.bk h fun l _ => IZP.lab l
  corr := Ctx.corr_prefixes ag G IZP.bk _ (fun _ => False) (fun _ => False) h
    (fun _ _ _ _ _ => trivial) (fun l _ _ _ _ => IZP.corr ag G l _ fun _ => trivial) hT
    (UniqM.false T) (UniqM.false T')

end lc

/-! ### eodpsuw -/

section wcorrE
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable (hs : SimSpecLC ag G f) (hP : ∀ y, Occ y T' → P y)
include hs hP

/-- the chance-weighted sums over corresponding cells agree -/
theorem ScenCorrE.cell_sum_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (g : Path T → K) :
    ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * g (f x')).sum =
      ((cellE ownerInfo ag G T τ h r (f q')).map fun x => x.prob * g x).sum := by
  have hPy : P y := hP y ⟨q', hq'⟩
  set π := combine ag G h τ
  rw [((cellE_perm_reachLab hq' τ h r').map _).sum_eq,
    ((cellE_perm_reachLab (hs.lab q' y hq') τ h r).map _).sum_eq]
  rw [sum_fiberwise_list _ f (reachLab_nodup π y r') (reachLab_nodup π y r) fun x' hx' => by
    obtain ⟨h1, h2⟩ := mem_reachLab.1 hx'
    exact mem_reachLab.2 ⟨hs.lab x' y h1, hc.reachP π x' h2⟩]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_reachLab.1 hx
  have e : ((reachLab π y r').filter fun x' => decide (f x' = x)).map (fun x' => x'.prob * g (f x')) =
      ((reachLab π y r').filter fun x' => decide (f x' = x)).map fun x' => x'.prob * g x :=
    List.map_congr_left fun x' hx' => by
      have e' : f x' = x := of_decide_eq_true (List.mem_filter.1 hx').2
      rw [e']
  rw [e, List.sum_map_mul_right]
  exact congrArg (· * g x) (hc.fiber π y x hPy h1 h2)

theorem ScenCorrE.cellE_eq_nil_iffLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) : cellE ownerInfo ag G T' τ h r' q' = [] ↔ cellE ownerInfo ag G T τ h r (f q') = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro H x hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hl := (ownerInfo_mem_cls ag G (hs.lab q' y hq') x).1 h1
    obtain ⟨x', -, hl', hr'⟩ := hc.surjP _ x y (hP y ⟨q', hq'⟩) hl h2
    exact H x' ((mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hl', hr'⟩)
  · intro H x' hx'
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hl := (ownerInfo_mem_cls ag G hq' x').1 h1
    exact H (f x') ((mem_cellE ownerInfo ag G).2
      ⟨(ownerInfo_mem_cls ag G (hs.lab q' y hq') _).2 (hs.lab x' y hl), hc.reachP _ x' h2⟩)

theorem ScenCorrE.cellLike_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ h r' q' σ = cellLike ownerInfo ag G ε T τ h r (f q') σ := by
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T' r' x').sum =
      ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T r (f x')).sum :=
    congrArg List.sum (List.map_congr_left fun x' hx' => by
      rw [hc.pos σ x' (Path.reachable_of_reachP ag G τ h r' x' ((mem_cellE ownerInfo ag G).1 hx').2)])
  have e3 := hc.cell_sum_eqLC hs hP q' hq' h (fun _ => 1)
  simp only [mul_one] at e3
  rw [e1, hc.cell_sum_eqLC hs hP q' hq' h, e3]

theorem ScenCorrE.pastsE_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y) :
    pastsE ownerInfo ag G T' τ r' q' = pastsE ownerInfo ag G T τ r (f q') := by
  unfold pastsE
  refine List.filter_congr fun h _ => ?_
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hc.cellE_eq_nil_iffLC hs hP q' hq' h]

/-- the weighted terms of corresponding decision positions agree in corresponding scenarios -/
theorem ScenCorrE.riskZ_eodpsuw_Dec_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodpsuw_Dec
  rw [hc.pastsE_eqLC hs hP q' hq']
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => hc.cellLike_eqLC hs hP q' hq' h _,
      pmin_congr fun σ => hc.cellLike_eqLC hs hP q' hq' h σ]

/-- the path sums of the weighted terms agree in corresponding scenarios -/
theorem ScenCorrE.pathSum_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodpsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodpsuw_Dec_eqLC hs hP q' hy y a).symm

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrE ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrE ag G ε f P τ r r')
include H1 H2

/-- backward responsibility of eodpsuw is invariant if every scenario of either tree has a
corresponding scenario of the other -/
theorem Rb_eodpsuw_eq_of_corrLC (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodpsuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eqLC hs hP q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eqLC hs hP q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodpsuw_Dec_eq_of_corrLC (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodpsuw_Dec ownerInfo ag G ε q' y a = rho_eodpsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodpsuw_Dec_eqLC hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodpsuw_Dec_eqLC hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

/-- forward responsibility of eodpsuw is invariant under the same conditions -/
theorem Rf_eodpsuw_eq_of_corrLC (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodpsuw_Dec_eq_of_corrLC hs hP H1 H2 q' hz z a

end wcorrE

/-! ### PLW -/

section wcorrW
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable (hs : SimSpecLC ag G f) (hP : ∀ y, Occ y T' → P y)
include hs hP

theorem ScenCorrE.cellMass_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) :
    cellMass ownerInfo ag G T' τ h r' q' = cellMass ownerInfo ag G T τ h r (f q') := by
  have e3 := hc.cell_sum_eqLC hs hP q' hq' h (fun _ => 1)
  simp only [mul_one] at e3
  exact e3

theorem ScenCorrE.riskZ_eodksuw_Dec_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z)
    (hz : zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q')) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [hc.cellMass_eqLC hs hP q' hq', hz, pmin_congr fun σ => hc.cellLike_eqLC hs hP q' hq' h _,
    pmin_congr fun σ => hc.cellLike_eqLC hs hP q' hq' h σ]

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrE ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrE ag G ε f P τ r r')
include H1 H2

theorem zStar_eq_of_corrLC (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) :
    zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q') := by
  unfold zStar
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => pmax_le fun h => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.cellMass_eqLC hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r (f q')
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.cellMass_eqLC hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r' q'

theorem ScenCorrE.pathSum_eodksuw_eqLC {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodksuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodksuw_Dec_eqLC hs hP q' hy (zStar_eq_of_corrLC hs hP H1 H2 q' hy) y a).symm

theorem Rb_eodksuw_eq_of_corrLC (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodksuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eodksuw_eqLC hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eodksuw_eqLC hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodksuw_Dec_eq_of_corrLC (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodksuw_Dec ownerInfo ag G ε q' y a = rho_eodksuw_Dec ownerInfo ag G ε (f q') y a := by
  have hz := zStar_eq_of_corrLC hs hP H1 H2 q' hq'
  unfold rho_eodksuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodksuw_Dec_eqLC hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodksuw_Dec_eqLC hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

theorem Rf_eodksuw_eq_of_corrLC (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodksuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodksuw_Dec_eq_of_corrLC hs hP H1 H2 q' hz z a

end wcorrW

/-! ### odrsuw (variant 6) -/

section corr6
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable (hs : SimSpecLC ag G f) (hP : ∀ y, Occ y T' → P y)
include hs hP

/-- the per-scenario risks of corresponding decision positions agree in corresponding
scenarios -/
theorem ScenCorr.riskZ_odrsuw_Dec_eqLC {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ' r' q' y a = riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a := by
  have hb := hs.lab q' z hq'
  unfold riskZ_odrsuw_Dec
  refine lmax_eq_of_surj _ f (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
  · have hr := (List.mem_filter.1 hx').2
    congr 1 <;> exact pmin_congr fun σ => hc.pos _ x' hr
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
    exact List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
      (hs.lab x' z ((ownerInfo_mem_cls ag G hq' x').1 hm)), hc.reach x' hr⟩
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
    obtain ⟨x', hx'b, hx'y, hx'r⟩ := hc.surj x z (hP z ⟨q', hq'⟩)
      ((ownerInfo_mem_cls ag G hb x).1 hm) hr
    exact ⟨x', List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hx'y, hx'r⟩, hx'b⟩

/-- the path sums of the per-scenario risks agree in corresponding scenarios -/
theorem ScenCorr.pathSum_eqLC {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (q' : Path T') :
    pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ' r') q' =
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_odrsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ' r' q' s' hs2]
  exact (hc.riskZ_odrsuw_Dec_eqLC hs hP q' hy y a).symm

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorr ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorr ag G ε f P τ r τ r')
include H1 H2

/-- backward responsibility of variant 6 is invariant if every scenario of either tree has
a corresponding scenario of the other -/
theorem Rb_odrsuw_eq_of_corrLC (q' : Path T') :
    Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_odrsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_eqLC hs hP q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eqLC hs hP q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_odrsuw_Dec_eq_of_corrLC (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_odrsuw_Dec ownerInfo ag G ε q' y a = rho_odrsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_odrsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.riskZ_odrsuw_Dec_eqLC hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_odrsuw_Dec_eqLC hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_odrsuw_Dec ownerInfo ag G ε τ r' q' y a) τ r'

/-- forward responsibility of variant 6 is invariant under the same conditions -/
theorem Rf_odrsuw_eq_of_corrLC (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_odrsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_odrsuw_Dec_eq_of_corrLC hs hP H1 H2 q' hz z a

end corr6

/-! ### Lifting along derivations -/

section lift
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type} {bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t}
  {Good : ∀ {t t' : GTree S O K}, L t t' → Prop} {P : S.Y → Prop}
  {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}
variable {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : SimSpecLC ag G (h.back bk))
  (hP : ∀ y, Occ y T' → P y)
include hwf hg hs hP

theorem ReachSpecE.Rb_eodpsuw_eqLC (hR : ReachSpecE ag G ε bk Good P Rel) (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodpsuw_eq_of_corrLC hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q'

theorem ReachSpecE.Rf_eodpsuw_eqLC (hR : ReachSpecE ag G ε bk Good P Rel) (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodpsuw_eq_of_corrLC hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q' hd

theorem ReachSpecE.Rb_eodksuw_eqLC (hR : ReachSpecE ag G ε bk Good P Rel) (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodksuw_eq_of_corrLC hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q'

theorem ReachSpecE.Rf_eodksuw_eqLC (hR : ReachSpecE ag G ε bk Good P Rel) (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodksuw_eq_of_corrLC hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q' hd

theorem ReachSpec.Rb_odrsuw_eqLC (hR : ReachSpec ag G ε bk Good P Rel) (q' : Path T') :
    Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_odrsuw_eq_of_corrLC hs hP
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hwf hg r'
      ⟨τ', r, hR.scenCorr h hwf hg hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorr h hwf hg hrel τ⟩) q'

theorem ReachSpec.Rf_odrsuw_eqLC (hR : ReachSpec ag G ε bk Good P Rel) (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_odrsuw_eq_of_corrLC hs hP
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hwf hg r'
      ⟨τ', r, hR.scenCorr h hwf hg hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorr h hwf hg hrel τ⟩) q' hd

end lift

/-! ### (IZP) -/

/-- **odrsuw (variant 6) satisfies the unrestricted (IZP)** -/
theorem odrsuw_IZP : (odrsuw (ownerInfos K)).IZP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := IZP.simSpecLC (ag := ag) (G := G) hT h
  exact ⟨fun _ => (IZP.reachSpec (K := K) ag G ε).Rb_odrsuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpec (K := K) ag G ε).Rf_odrsuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- **eodpsuw satisfies the unrestricted (IZP)** -/
theorem eodpsuw_IZP : (eodpsuw (ownerInfos K)).IZP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := IZP.simSpecLC (ag := ag) (G := G) hT h
  exact ⟨fun _ => (IZP.reachSpecE ag G ε).Rb_eodpsuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpecE ag G ε).Rf_eodpsuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- **PLW satisfies the unrestricted (IZP)** -/
theorem eodksuw_IZP : (eodksuw (ownerInfos K)).IZP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := IZP.simSpecLC (ag := ag) (G := G) hT h
  exact ⟨fun _ => (IZP.reachSpecE ag G ε).Rb_eodksuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpecE ag G ε).Rf_eodksuw_eqLC h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-! ### Transfers -/

/-- odrsuw.t has (IZPn) -/
theorem odrsuw_t_IZPn : (odrsuw_t K).IZPn := RF.atomClosure_IZPn _ odrsuw_IZP
/-- eodpsuw.t has (IZPn) -/
theorem eodpsuw_t_IZPn : (eodpsuw_t K).IZPn := RF.atomClosure_IZPn _ eodpsuw_IZP
/-- PLW.t has (IZPn) -/
theorem eodksuw_t_IZPn : (eodksuw_t K).IZPn := RF.atomClosure_IZPn _ eodksuw_IZP

/-- odrsuw.tv has (IZPn) -/
theorem odrsuw_tv_IZPn : (odrsuw_tv ℚ).IZPn := (odrsuw_t ℚ).map_IZPn _ odrsuw_t_IZPn
/-- eodpsuw.tv has (IZPn) -/
theorem eodpsuw_tv_IZPn : (eodpsuw_tv ℚ).IZPn := (eodpsuw_t ℚ).map_IZPn _ eodpsuw_t_IZPn
/-- PLW.tv has (IZPn) -/
theorem eodksuw_tv_IZPn : (eodksuw_tv ℚ).IZPn := (eodksuw_t ℚ).map_IZPn _ eodksuw_t_IZPn

/-- the interiors 6^o, 6^l of variant 6 have (IZP) -/
theorem odrsuw_o_IZP : (odrsuw_o (K := ℚ)).IZP := RF.interior_IZP _ odrsuw_IZP
theorem odrsuw_l_IZP : (odrsuw_l (K := ℚ)).IZP := RF.labelInterior_IZP _ odrsuw_IZP

/-- the convention forms (no zero-probability edges after the removal) -/
theorem odrsuw_IZPc : (odrsuw (ownerInfos K)).IZPc := RF.IZPc_of odrsuw_IZP odrsuw_IST
theorem eodpsuw_IZPc : (eodpsuw (ownerInfos K)).IZPc := RF.IZPc_of eodpsuw_IZP eodpsuw_IST
theorem eodksuw_IZPc : (eodksuw (ownerInfos K)).IZPc := RF.IZPc_of eodksuw_IZP eodksuw_IST

end Responsibility
