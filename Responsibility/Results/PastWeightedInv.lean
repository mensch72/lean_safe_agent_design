import Responsibility.Results.PastWeightedCont
import Responsibility.Results.ICT

/-!
# PLW and PLW.t: invariances, the chain, calibration

The invariance proofs of eodpsuw (`Results/Weighted.lean`) go through scenario correspondences
under which corresponding cells have the same members (up to the back map), probabilities and
likelihoods.  The same correspondences give equal cell masses, hence equal `Z*` (every scenario
of either tree has a corresponding one) and equal memberships, so PLW's terms agree in
corresponding scenarios.  Where the lists of own pasts differ (relabelling), the fuzzy maximum
only depends on the *set* of (membership, shortfall) pairs (`fuzzyMax_congr_mem`).

Results: (IAT) both parts, (IST), (IZP′), (ICPs), (INA), (INP) (`ReachSpecE`), (OCon), (Relabel),
(ULI) (`TIso`), (IOAci) (`ScenCorrE2`), so the chain; (CALb), (CALb⁰); for PLW.t through the
atom-closure transfer lemmas.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open MeasureTheory Set

variable {I : Type} {S : Sig} {O : Type}

/-! ### The fuzzy maximum only depends on the set of pairs -/

theorem step_le_fzStep {x : ℚ × ℚ} {l : List (ℚ × ℚ)} (hx : x ∈ l) (t : ℝ) :
    (if t ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) ≤ fzStep l t := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [fzStep_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-! ### Scenario correspondences with the same others' profile -/

section wcorr
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable {M M' : S.Y → Prop} (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
include hs hP

theorem ScenCorrE.cellMass_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) :
    cellMass ownerInfo ag G T' τ h r' q' = cellMass ownerInfo ag G T τ h r (f q') := by
  have e3 := hc.cell_sum_eq hs hP q' hq' h (fun _ => 1)
  simp only [mul_one] at e3
  exact e3

theorem ScenCorrE.riskZ_eodksuw_Dec_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z)
    (hz : zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q')) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [hc.cellMass_eq hs hP q' hq', hz, pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h _,
    pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h σ]

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrE ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrE ag G ε f P τ r r')
include H1 H2

theorem zStar_eq_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) :
    zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q') := by
  unfold zStar
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => pmax_le fun h => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.cellMass_eq hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r (f q')
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.cellMass_eq hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r' q'

theorem ScenCorrE.pathSum_eodksuw_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodksuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodksuw_Dec_eq hs hP q' hy (zStar_eq_of_corr hs hP H1 H2 q' hy) y a).symm

theorem Rb_eodksuw_eq_of_corr (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodksuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eodksuw_eq hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eodksuw_eq hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodksuw_Dec_eq_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodksuw_Dec ownerInfo ag G ε q' y a = rho_eodksuw_Dec ownerInfo ag G ε (f q') y a := by
  have hz := zStar_eq_of_corr hs hP H1 H2 q' hq'
  unfold rho_eodksuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodksuw_Dec_eq hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodksuw_Dec_eq hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

theorem Rf_eodksuw_eq_of_corr (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodksuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodksuw_Dec_eq_of_corr hs hP H1 H2 q' hz z a

end wcorr

namespace ReachSpecE

variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type} {bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t}
  {Good : ∀ {t t' : GTree S O K}, L t t' → Prop} {P : S.Y → Prop}
  {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}
  (hR : ReachSpecE ag G ε bk Good P Rel)
variable {T T' : GTree S O K} {M M' : S.Y → Prop} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : SimSpecIM ag G ε (h.back bk) M M')
  (hP : ∀ y, Occ y T' → P y)
include hR hwf hg hs hP

theorem Rb_eodksuw_eq (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodksuw_eq_of_corr hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q'

theorem Rf_eodksuw_eq (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodksuw_eq_of_corr hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q' hd

end ReachSpecE

/-! ### The local rewrites -/

theorem eodksuw_IATdec : (eodksuw (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (IATdec.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial)
      (IATdec.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h) (fun _ _ => trivial) q',
    fun hd => (IATdec.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial)
      (IATdec.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h) (fun _ _ => trivial) q' hd⟩

theorem eodksuw_IATchn : (eodksuw (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (IATchn.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IATchn.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

theorem eodksuw_IAT : (eodksuw (ownerInfos K)).IAT := ⟨eodksuw_IATchn, eodksuw_IATdec⟩

theorem eodksuw_IST : (eodksuw (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h hcond
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  exact ⟨fun _ => (IST.reachSpecE ag G ε (Occ · T')).Rb_eodksuw_eq h hT hg hs (fun _ h => h) q',
    fun hd => (IST.reachSpecE ag G ε (Occ · T')).Rf_eodksuw_eq h hT hg hs (fun _ h => h) q' hd⟩

theorem eodksuw_IZP' : (eodksuw (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => (IZP.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

theorem eodksuw_ICPs : (eodksuw (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (ICP.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (ICP.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

theorem eodksuw_INA : (eodksuw (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INA.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INA.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

theorem eodksuw_INP : (eodksuw (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INP.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INP.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

theorem eodksuw_t_IATdec : (eodksuw_t K).IATdec := RF.atomClosure_IATdec _ eodksuw_IATdec
theorem eodksuw_t_IATchn : (eodksuw_t K).IATchn := RF.atomClosure_IATchn _ eodksuw_IATchn
theorem eodksuw_t_IAT : (eodksuw_t K).IAT := ⟨eodksuw_t_IATchn, eodksuw_t_IATdec⟩

/-! ### Renaming invariance: (OCon), (Relabel), (ULI) -/

namespace TIso

variable {S' : Sig} {O' : Type} {φ : SigHom S S'} {g : O → O'}

section values6w
variable [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']
  (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y) (hε : ∀ o, ε' (g o) ↔ ε o)
  {T : GTree S O K} {T' : GTree S' O' K}

include hf hag in
theorem cellMass_eq (h : TIso φ g T T') (τ' h' : Profile S') (r : Res T) (p : Path T') :
    cellMass ownerInfo ag' G T' τ' h' (h.resFwd r) p =
      cellMass ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p) := by
  unfold cellMass
  have hp := h.cellE_back G hf hag τ' h' r p
  rw [← (hp.map _).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x' _ => (h.prob_back x').symm)

include hf hag in
theorem zStar_eq (h : TIso φ g T T') (p : Path T') :
    zStar ownerInfo ag' G T' p = zStar ownerInfo ag G T (h.back p) := by
  unfold zStar
  refine h.pmax_rmax_eq hf _ _ fun τ' r => ?_
  rw [← pmax_comp_surj (φ.pull_surj hf)]
  exact pmax_congr fun h' => h.cellMass_eq G hf hag τ' h' r p

include hf hag hε in
theorem shortW_eq (h : TIso φ g T T') (τ' h' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) :
    shortW ownerInfo ag' G ε' T' τ' h' (h.resFwd r) p (φ.f y) b =
      shortW ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p) y (φ.actBack b) := by
  unfold shortW
  rw [← pmin_comp_surj (φ.pull_surj hf), ← pmin_comp_surj (φ.pull_surj hf)]
  congr 1
  · exact pmin_congr fun σ' => by rw [h.cellLike_eq G hf hag hε, φ.pull_update hf]
  · exact pmin_congr fun σ' => h.cellLike_eq G hf hag hε τ' h' r p σ'

include hf hag hε in
theorem riskZ_eodksuw_Dec_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) :
    riskZ_eodksuw_Dec ownerInfo ag' G ε' T' τ' (h.resFwd r) p (φ.f y) b =
      riskZ_eodksuw_Dec ownerInfo ag G ε T (φ.pull τ') r (h.back p) y (φ.actBack b) := by
  unfold riskZ_eodksuw_Dec
  refine fuzzyMax_congr_mem (fun x hx => ?_) (fun x hx => ?_) fun x => ?_
  · obtain ⟨h', -, rfl⟩ := List.mem_map.1 hx
    exact ⟨membW_nonneg _ ag' G τ' h' _ p, membW_le_one _ ag' G τ' h' _ p⟩
  · obtain ⟨h', -, rfl⟩ := List.mem_map.1 hx
    exact shortW_nonneg _ ag' G ε' τ' h' _ p _ b
  · have e : ∀ h' : Profile S', (membW ownerInfo ag' G T' τ' h' (h.resFwd r) p,
        shortW ownerInfo ag' G ε' T' τ' h' (h.resFwd r) p (φ.f y) b) =
        (membW ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p),
          shortW ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p) y (φ.actBack b)) :=
      fun h' => by
        unfold membW
        rw [h.cellMass_eq G hf hag, h.zStar_eq G hf hag, h.shortW_eq G hf hag hε]
    simp only [List.mem_map, S.mem_allProfiles, S'.mem_allProfiles, true_and, e]
    constructor
    · rintro ⟨h', rfl⟩
      exact ⟨φ.pull h', rfl⟩
    · rintro ⟨h₀, rfl⟩
      obtain ⟨h', rfl⟩ := φ.pull_surj hf h₀
      exact ⟨h', rfl⟩

include hf hag hε in
theorem riskZ_eodksuw_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) :
    riskZ_eodksuw ownerInfo ag' G ε' T' τ' (h.resFwd r) p s =
      riskZ_eodksuw ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h1,
      riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h2]
  · rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ h1, riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ h2]
    exact h.riskZ_eodksuw_Dec_eq G hf hag hε τ' r p y b

include hf hag hε in
theorem Rb_eodksuw_eq (h : TIso φ g T T') (q : Path T') :
    Rb_eodksuw ownerInfo ag' G ε' T' q = Rb_eodksuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_eodksuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s _ => h.riskZ_eodksuw_eq G hf hag hε τ' r x s) q

include hf hag hε in
theorem rho_eodksuw_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    rho_eodksuw ownerInfo ag' G ε' T' p s = rho_eodksuw ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho_eodksuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r => h.riskZ_eodksuw_eq G hf hag hε τ' r p s

include hf hag hε in
theorem Rf_eodksuw_eq (h : TIso φ g T T') (q : Path T') :
    Rf_eodksuw ownerInfo ag' G ε' T' q = Rf_eodksuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.rho_eodksuw_eq G hf hag hε q s

end values6w

end TIso

/-- PLW is invariant under renaming labels, actions and outcomes -/
theorem eodksuw_IsoInv : (eodksuw (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_eodksuw_eq G hf hag hε q, h.Rf_eodksuw_eq G hf hag hε q⟩

theorem eodksuw_OCon : (eodksuw (ownerInfos K)).OCon := RF.IsoInv.OCon (eodksuw_IsoInv (K := K))
theorem eodksuw_Relabel : (eodksuw (ownerInfos K)).Relabel := RF.IsoInv.Relabel (eodksuw_IsoInv (K := K))
theorem eodksuw_ULI : (eodksuw (ownerInfos K)).ULI := RF.IsoInv.ULI (eodksuw_IsoInv (K := K))

theorem eodksuw_t_IsoInv : (eodksuw_t K).IsoInv := RF.atomClosure_IsoInv eodksuw_IsoInv
theorem eodksuw_t_OCon : (eodksuw_t K).OCon := RF.IsoInv.OCon (eodksuw_t_IsoInv (K := K))
theorem eodksuw_t_Relabel : (eodksuw_t K).Relabel := RF.IsoInv.Relabel (eodksuw_t_IsoInv (K := K))
theorem eodksuw_t_ULI : (eodksuw_t K).ULI := RF.IsoInv.ULI (eodksuw_t_IsoInv (K := K))

/-! ### (IOAci): scenario correspondences with a changed others' profile -/

section corr2
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable {M M' : S.Y → Prop} (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
  (hinj : ∀ q₁ q₂ : Path T', f q₁ = f q₂ → q₁ = q₂) (hprob : ∀ q', (f q').prob = q'.prob)
include hs hP hinj hprob

theorem ScenCorrE2.cellMass_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) (h : Profile S) :
    cellMass ownerInfo ag G T' τ' h r' q' = cellMass ownerInfo ag G T τ h r (f q') := by
  unfold cellMass
  rw [← ((hc.cellE_perm hs hP hinj q' hq' h).map _).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x' _ => (hprob x').symm)

theorem ScenCorrE2.riskZ_eodksuw_Dec_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z)
    (hz : zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q')) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T' τ' r' q' y a = riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [hc.cellMass_eq hs hP hinj hprob q' hq', hz,
    pmin_congr fun σ => hc.cellLike_eq hs hP hinj hprob q' hq' h _,
    pmin_congr fun σ => hc.cellLike_eq hs hP hinj hprob q' hq' h σ]

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorrE2 ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ (τ' : Profile S) (r' : Res T'),
    ScenCorrE2 ag G ε f P τ r τ' r')
include H1 H2

theorem zStar_eq_of_corr2 (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) :
    zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q') := by
  unfold zStar
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun h => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.cellMass_eq hs hP hinj hprob q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r (f q')
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    obtain ⟨τ', r', hc⟩ := H2 τ r
    rw [← hc.cellMass_eq hs hP hinj hprob q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ' h r' q'

theorem ScenCorrE2.pathSum_eodksuw_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ' r') q' =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodksuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodksuw_eq_dec ownerInfo ag G ε τ' r' q' s' hs2]
  exact (hc.riskZ_eodksuw_Dec_eq hs hP hinj hprob q' hy
    (zStar_eq_of_corr2 hs hP hinj hprob H1 H2 q' hy) y a).symm

theorem Rb_eodksuw_eq_of_corr2 (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodksuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_eodksuw_eq hs hP hinj hprob H1 H2 q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨τ', r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eodksuw_eq hs hP hinj hprob H1 H2 q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q') τ' r'

theorem rho_eodksuw_Dec_eq_of_corr2 (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (y : S.Y) (a : S.Act y) :
    rho_eodksuw_Dec ownerInfo ag G ε q' y a = rho_eodksuw_Dec ownerInfo ag G ε (f q') y a := by
  have hz := zStar_eq_of_corr2 hs hP hinj hprob H1 H2 q' hq'
  unfold rho_eodksuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.riskZ_eodksuw_Dec_eq hs hP hinj hprob q' hq' hz y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨τ', r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodksuw_Dec_eq hs hP hinj hprob q' hq' hz y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ' r'

theorem Rf_eodksuw_eq_of_corr2 (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodksuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodksuw_Dec_eq_of_corr2 hs hP hinj hprob H1 H2 q' hz z a

end corr2

/-- **PLW satisfies (IOAci)** -/
theorem eodksuw_IOAci : (eodksuw (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (K := K) (ag := ag) (G := G) (ε := ε) hT h hcond
  have hinj := Ctx.back_inj' IOA.bk (fun l => IOA.bk_inj' l) h
  have hprob := Ctx.back_prob IOA.bk (fun l => IOA.bk_prob' l) h
  have H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
      ScenCorrE2 ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ' r' =>
    let ⟨τ, r, _, hc⟩ := Ctx.gcorrME ag G ε IOA.bk IOA.bk_here _ _ h
      (fun l hl hwf _ => IOA.gcorrME_local ag G ε l _ _ ⟨_, hl, rfl⟩
        (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1 hwf)
      hT (IOA.uniq h fun x hx => (hcond x hx).2.1) τ' r'
    ⟨τ, r, hc⟩
  have H2 : ∀ (τ : Profile S) (r : Res T), ∃ (τ' : Profile S) (r' : Res T'),
      ScenCorrE2 ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ r =>
    let ⟨r', hc⟩ := Ctx.gcorrE' ag G ε IOA.bk IOA.bk_here _ h (fun l hl => IOA.gcorrE'_local ag G ε l _
      (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1) τ r
    ⟨τ, r', hc⟩
  exact ⟨fun _ => Rb_eodksuw_eq_of_corr2 hs (fun _ hy => hy) hinj hprob H1 H2 q',
    fun hd => Rf_eodksuw_eq_of_corr2 hs (fun _ hy => hy) hinj hprob H1 H2 q' hd⟩

/-- **PLW.t satisfies (IOAci)** -/
theorem eodksuw_t_IOAci : (eodksuw_t K).IOAci := RF.atomClosure_IOAci _ eodksuw_IOAci

/-- the load-and-shoot chain: (OCon), (Relabel), (IAT) decision part, (CFR), (Anon), (ULI),
(IOAci) -/
theorem eodksuw_chain : (eodksuw (ownerInfos ℚ)).Chain :=
  ⟨eodksuw_OCon, eodksuw_Relabel, eodksuw_IATdec, eodksuw_CFR, eodksuw_Anon, eodksuw_ULI, eodksuw_IOAci⟩

theorem eodksuw_t_chain : (eodksuw_t ℚ).Chain :=
  ⟨eodksuw_t_OCon, eodksuw_t_Relabel, eodksuw_t_IATdec, eodksuw_t_CFR, eodksuw_t_Anon, eodksuw_t_ULI, eodksuw_t_IOAci⟩

/-! ### (CALb), (CALb⁰) -/

theorem Rb_eodksuw_eq_zero_of_noG [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (h : ∀ z ∈ T.decLabels, ag z ∉ G)
    (q : Path T) : Rb_eodksuw ownerInfo ag G ε T q = 0 := by
  unfold Rb_eodksuw
  have e : ∀ τ (r : Res T), pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) q = 0 :=
    fun τ r => pathSum_eq_zero_of_noG ag G h _ q
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

/-- (CALb) for PLW: the group's only node is the root, complete information, eodpsuw's values -/
theorem eodksuw_CALb : (eodksuw (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  have hci : ∀ z, ag z ∈ G → (GTree.decision y child).countLabel z ≤ 1 := by
    intro z hz
    rw [ForwardF.countLabel_decision]
    have h0 : ((S.act y).elems.map fun c => (child c).countLabel z).sum = 0 :=
      List.sum_eq_zero fun n hn => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
        exact List.length_eq_zero_iff.2 (positionsWithLabel_eq_nil fun hz' => hno c z hz' hz)
    rw [h0]
    split_ifs <;> norm_num
  rw [eodksuw_eq_eodpsuw_of_ci S ag _ ε G hci _]
  exact eodpsuw_CALb S ag y child ε G hwf hy hno a q hq

theorem eodksuw_t_CALb : (eodksuw_t K).CALb :=
  RF.atomClosure_CALb _ eodksuw_CALb fun _ ag T ε _ G h q => Rb_eodksuw_eq_zero_of_noG ag T ε G h q

theorem eodksuw_CALb0 : (eodksuw (ownerInfos K)).CALb0 := RF.CALb_CALb0 _ eodksuw_CALb
theorem eodksuw_t_CALb0 : (eodksuw_t K).CALb0 := RF.CALb_CALb0 _ eodksuw_t_CALb

/-! ### (ICT) and (FIU) -/

section wcorrW
variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable (hs : PathSpec ag G f) (hP : ∀ y, Occ y T' → P y)
include hs hP

theorem ScenCorrW.cellMass_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) :
    cellMass ownerInfo ag G T' τ h r' q' = cellMass ownerInfo ag G T τ h r (f q') :=
  hc.cell_sum hs hP q' hq' h Path.prob Path.prob
    (fun x hx hr => hc.fiber _ y x (hP y ⟨q', hq'⟩) hx hr)

theorem ScenCorrW.riskZ_eodksuw_Dec_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z)
    (hz : zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q')) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [hc.cellMass_eq hs hP q' hq', hz, pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h _,
    pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h σ]

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrW ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrW ag G ε f P τ r r')
include H1 H2

theorem zStar_eq_of_corrW (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) :
    zStar ownerInfo ag G T' q' = zStar ownerInfo ag G T (f q') := by
  unfold zStar
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => pmax_le fun h => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.cellMass_eq hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r (f q')
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun h => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.cellMass_eq hs hP q' hq']
    exact cellMass_le_zStar ownerInfo ag G τ h r' q'

theorem ScenCorrW.pathSum_eodksuw_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodksuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodksuw_Dec_eq hs hP q' hy (zStar_eq_of_corrW hs hP H1 H2 q' hy) y a).symm

theorem Rb_eodksuw_eq_of_corrW (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodksuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eodksuw_eq hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eodksuw_eq hs hP H1 H2 q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodksuw_Dec_eq_of_corrW (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodksuw_Dec ownerInfo ag G ε q' y a = rho_eodksuw_Dec ownerInfo ag G ε (f q') y a := by
  have hz := zStar_eq_of_corrW hs hP H1 H2 q' hq'
  unfold rho_eodksuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodksuw_Dec_eq hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodksuw_Dec_eq hs hP q' hq' hz y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

theorem Rf_eodksuw_eq_of_corrW (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodksuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodksuw_Dec_eq_of_corrW hs hP H1 H2 q' hz z a

end wcorrW

namespace ReachSpecW

variable [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type} {bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t}
  {Good : ∀ {t t' : GTree S O K}, L t t' → Prop} {P : S.Y → Prop}
  {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}
  (hR : ReachSpecW ag G ε bk Good P Rel)
variable {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : PathSpec ag G (h.back bk))
  (hP : ∀ y, Occ y T' → P y)
include hR hwf hg hs hP

theorem Rb_eodksuw_eq (q' : Path T') :
    Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodksuw_eq_of_corrW hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrW h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrW h hwf hg hrel τ⟩) q'

theorem Rf_eodksuw_eq (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodksuw ownerInfo ag G ε T' q' = Rf_eodksuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodksuw_eq_of_corrW hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrW h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrW h hwf hg hrel τ⟩) q' hd

end ReachSpecW

/-- **PLW satisfies (ICT)** -/
theorem eodksuw_ICT : (eodksuw (ownerInfos K)).ICT := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ hadm q'
  have hs : PathSpec ag G (h.back ICTdec.bk) :=
    Ctx.pathSpec (bk := ICTdec.bk) h hT (fun l _ => ICTdec.lab_local l)
      (fun l _ _ => ICTdec.corr_local ag G l)
  exact ⟨fun _ => (ICTdec.reachSpecW ag G ε).Rb_eodksuw_eq h hT hadm hs (fun _ _ => trivial) q',
    fun hd => (ICTdec.reachSpecW ag G ε).Rf_eodksuw_eq h hT hadm hs (fun _ _ => trivial) q' hd⟩

/-- **PLW.t satisfies (ICT)** -/
theorem eodksuw_t_ICT : (eodksuw_t K).ICT := RF.atomClosure_ICT _ eodksuw_ICT

/-- **PLW.t satisfies (FIU)** -/
theorem eodksuw_t_FIU : (eodksuw_t K).FIU := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T {i}⟩ rfl fun M _ =>
    Rf_eodksuw_ownerInfo_congr (agFict ag M) {none} ε hp hq

end Responsibility
