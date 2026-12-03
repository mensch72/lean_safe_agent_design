import Responsibility.Results.SweepPCont
import Responsibility.Results.SweepHHfail
import Responsibility.Results.ClosureInstances
import Responsibility.Results.NSRweak

/-!
# Sweep, P2: the closures 2^c, 5^c, variant 5 and odrsuw.i

* **(PContJ)**: the subgroup closure keeps (PContJ) (`RF.closure_PContJ`, a finite maximum over
  the subgroups), so **2^c has (PContJ)** (`quwods_g_PContJ`).  Variant 5 (the class maximum of
  variant 3's risk without variant 6's reachability) is continuous by the argument of
  `Results/SweepPCont.lean` (`odqsuw_PContJ`), and so is **5^c** (`odqsuw_g_PContJ`).
* **(Loc), (LocPos)**: the locality lemmas of `Results/SweepLocHH.lean` hold for every group,
  so 2^c, variant 5 and 5^c are local (`quwods_g_Loc`, `odqsuw_Loc`, `odqsuw_g_Loc` and the (LocPos)
  instances).
* **(IZPn), (ICT) fail for 2^c** (`quwods_g_not_IZPn`, `quwods_g_not_ICT`): one-agent witnesses
  (`Examples.IZPfail_quwods`, `Examples.SweepICT`), on which the closure is variant 2.
* **(NSR) version (b) for 5^c** (`odqsuw_g_NSRdom`, hence (a′), (a)): variant 5 has `DomZero`
  (`odqsuw_DomZero`, the proof of `odrsuw_DomZero` without the reachability filter), and the subgroup
  closure turns `DomZero` into version (b) (`RF.closure_NSRdom`).
* **(OwnOnly) for odrsuw.i** (`odrsuw_i_OwnOnly`): its value depends on the group only through the
  set of the group's labels.
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Filter Topology

section topo
variable [TopologicalSpace K] [OrderTopology K]

theorem RF.tendsto_of_PContJ (R : RF K) (hR : R.PContJ) {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    Tendsto (fun x : NbrW T => R.Rb S ag x.1.1 ε G (x.1.2.transport p)) (nbhdW T)
        (𝓝 (R.Rb S ag T ε G p)) ∧
      Tendsto (fun x : NbrW T => R.Rf S ag x.1.1 ε G (x.1.2.transport p)) (nbhdW T)
        (𝓝 (R.Rf S ag T ε G p)) := by
  refine ⟨tendsto_nbhdW_iff.2 fun δ hδ => ?_, tendsto_nbhdW_iff.2 fun δ hδ => ?_⟩
  · obtain ⟨η, hη, H⟩ := hR S ag T hT ε G p δ hδ
    exact ⟨η, hη, fun x hx => (H x.1.1 x.1.2 x.2 hx).1⟩
  · obtain ⟨η, hη, H⟩ := hR S ag T hT ε G p δ hδ
    exact ⟨η, hη, fun x hx => (H x.1.1 x.1.2 x.2 hx).2⟩

end topo

/-- the subgroup closure keeps (PContJ) -/
theorem RF.closure_PContJ (R : RF K) (hR : R.PContJ) : R.closure.PContJ := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  refine @RF.PContJ_of_tendsto K _ _ _ _ _ R.closure ?_
  intro I O _ S ag T hT ε _ G p
  exact ⟨Filter.Tendsto.finset_sup'_nhds_apply ⟨∅, Finset.empty_mem_powerset G⟩ fun H _ =>
        (R.tendsto_of_PContJ hR S ag T hT ε H p).1,
      Filter.Tendsto.finset_sup'_nhds_apply ⟨∅, Finset.empty_mem_powerset G⟩ fun H _ =>
        (R.tendsto_of_PContJ hR S ag T hT ε H p).2⟩

theorem quwods_g_PContJ : (quwods (ownerInfos K)).closure.PContJ := RF.closure_PContJ _ quwods_PContJ

/-! ### Variant 5 -/

section topo
variable [TopologicalSpace K] [OrderTopology K]

section v5
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- variant 5's per-scenario risk as a function of a likelihood table -/
def riskZL (lk : Profile S → Profile S → Res T → Path T → K) (τ : Profile S) (r : Res T)
    (x : Path T) (o : Option (Σ y : S.Y, S.Act y)) : K :=
  match o with
  | some ⟨y, a⟩ => cmax ownerInfo ag G T x fun q =>
      (pmin fun σ => lk (Function.update σ y a) τ r q) - pmin fun σ => lk σ τ r q
  | none => 0

theorem riskZ_eq_L (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ ownerInfo ag G ε T τ r x s = riskZL ag G (lk0 ag G ε T) τ r x s.actAt := by
  unfold riskZ
  rcases s.actAt with _ | ⟨y, a⟩ <;> rfl

theorem riskZL_transport {T' : GTree S O K} (h : T.SameShape T') (τ : Profile S) (r : Res T)
    (x : Path T) (o : Option (Σ y : S.Y, S.Act y)) :
    riskZL ag G (lk0 ag G ε T') τ (h.resFwd r) (h.transport x) o = riskZL ag G (lkT ag G ε h) τ r x o := by
  rcases o with _ | ⟨y, a⟩
  · rfl
  · exact cmax_transport ag G h x _

theorem tendsto_riskZL {β : Type*} {L : Filter β} (lk : β → Profile S → Profile S → Res T → Path T → K)
    (lk0' : Profile S → Profile S → Res T → Path T → K)
    (H : ∀ σ τ r q, Tendsto (fun b => lk b σ τ r q) L (𝓝 (lk0' σ τ r q))) (τ : Profile S)
    (r : Res T) (x : Path T) (o : Option (Σ y : S.Y, S.Act y)) :
    Tendsto (fun b => riskZL ag G (lk b) τ r x o) L (𝓝 (riskZL ag G lk0' τ r x o)) := by
  rcases o with _ | ⟨y, a⟩
  · exact tendsto_const_nhds
  · exact tendsto_lmax (fun q b => (pmin fun σ => lk b (Function.update σ y a) τ r q) -
        pmin fun σ => lk b σ τ r q)
      (fun q => (pmin fun σ => lk0' (Function.update σ y a) τ r q) - pmin fun σ => lk0' σ τ r q)
      ((ownerInfo : InfoModel I S O K).cls T ag G x)
      fun q _ => (tendsto_pmin _ _ fun σ => H (Function.update σ y a) τ r q).sub
        (tendsto_pmin _ _ fun σ => H σ τ r q)

theorem tendsto_Rb_odqsuw (hT : T.WF) (p : Path T) :
    Tendsto (fun x : NbrW T => Rb_odqsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) (nbhdW T)
      (𝓝 (Rb_odqsuw ownerInfo ag G ε T p)) := by
  have e : (fun x : NbrW T => Rb_odqsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) = fun x =>
      pmax fun τ => rmax T fun r => pathSum ag G T (fun q s =>
        riskZL ag G (lkT ag G ε x.1.2) τ r q s.actAt) p := funext fun x => by
    unfold Rb_odqsuw
    refine pmax_congr fun τ => ?_
    rw [← rmax_comp_surj x.1.2.resFwd_surj]
    refine rmax_congr fun r => ?_
    rw [pathSum_transport]
    congr 1
    funext q s
    rw [riskZ_eq_L, (x.1.2.sub q).actAt_stepFwd, riskZL_transport]
  have e0 : Rb_odqsuw ownerInfo ag G ε T p = pmax fun τ => rmax T fun r => pathSum ag G T (fun q s =>
      riskZL ag G (lk0 ag G ε T) τ r q s.actAt) p := by
    unfold Rb_odqsuw
    exact pmax_congr fun τ => rmax_congr fun r =>
      congrArg (fun Δ => pathSum ag G T Δ p) (funext fun q => funext fun s => riskZ_eq_L ag G ε τ r q s)
  rw [e, e0]
  exact tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r => tendsto_pathSum ag G _ _
    (fun q s => tendsto_riskZL ag G _ _ (tendsto_lk ag G ε hT) τ r q _) p

theorem tendsto_Rf_odqsuw (hT : T.WF) (p : Path T) :
    Tendsto (fun x : NbrW T => Rf_odqsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) (nbhdW T)
      (𝓝 (Rf_odqsuw ownerInfo ag G ε T p)) := by
  have e : (fun x : NbrW T => Rf_odqsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) = fun x =>
      lmax (fun s => rhoL ag G (lkT ag G ε x.1.2) p s.actAt) (Step.all p.subtree) :=
    funext fun x => by
      show stepMax _ _ _ = _
      rw [stepMax_transport]
      exact lmax_congr _ fun s _ => rho_transport ag G ε x.1.2 p s
  have e0 : Rf_odqsuw ownerInfo ag G ε T p =
      lmax (fun s => rhoL ag G (lk0 ag G ε T) p s.actAt) (Step.all p.subtree) :=
    lmax_congr _ fun s _ => rho_eq_L ag G ε p s
  rw [e, e0]
  exact tendsto_lmax _ _ _ fun s _ => tendsto_rhoL ag G _ _ (tendsto_lk ag G ε hT) p _

end v5

end topo

theorem odqsuw_PContJ : (odqsuw (ownerInfos K)).PContJ := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  refine @RF.PContJ_of_tendsto K _ _ _ _ _ _ ?_
  intro I O _ S ag T hT ε _ G p
  exact ⟨tendsto_Rb_odqsuw ag G ε hT p, tendsto_Rf_odqsuw ag G ε hT p⟩

theorem odqsuw_g_PContJ : (odqsuw (ownerInfos K)).closure.PContJ := RF.closure_PContJ _ odqsuw_PContJ

theorem quwods_g_PContJ_real : (quwods (ownerInfos ℝ)).closure.PContJ := quwods_g_PContJ
theorem odqsuw_PContJ_real : (odqsuw (ownerInfos ℝ)).PContJ := odqsuw_PContJ
theorem odqsuw_g_PContJ_real : (odqsuw (ownerInfos ℝ)).closure.PContJ := odqsuw_g_PContJ

/-! ### Locality -/

theorem odqsuw_Loc : (odqsuw (ownerInfos ℚ)).Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  lmax_congr _ fun s _ => rho_loc ag G ε hT hp hc s

theorem quwods_g_Loc : (quwods (ownerInfos ℚ)).closure.Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  RF.closure_Rf_eq_closure_Rf (quwods (ownerInfos ℚ)) ag ag G ε ε fun H _ =>
    lmax_congr _ fun s _ => dmu_loc ag H ε hT hp hc s

theorem odqsuw_g_Loc : (odqsuw (ownerInfos ℚ)).closure.Loc := fun _ ag _ hT ε _ G _ _ hp _ hc =>
  RF.closure_Rf_eq_closure_Rf (odqsuw (ownerInfos ℚ)) ag ag G ε ε fun H _ =>
    lmax_congr _ fun s _ => rho_loc ag H ε hT hp hc s

theorem odqsuw_LocPos : (odqsuw (ownerInfos ℚ)).LocPos := RF.LocPos_of_Loc _ odqsuw_Loc
theorem quwods_g_LocPos : (quwods (ownerInfos ℚ)).closure.LocPos := RF.LocPos_of_Loc _ quwods_g_Loc
theorem odqsuw_g_LocPos : (odqsuw (ownerInfos ℚ)).closure.LocPos := RF.LocPos_of_Loc _ odqsuw_g_Loc

/-! ### Failures of 2^c -/

open Examples.IZPfail_quwods in
theorem quwods_g_not_IZPn : ¬ (quwods (ownerInfos ℚ)).closure.IZPn := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} (by decide +kernel) q).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T' q = Rf_quwods ownerInfo ag {()} ε T (h.back IZP.bk q) := this
  rw [Rf_quwods_T', Rf_quwods_T] at h1
  norm_num at h1

namespace Examples.SweepICT
open Examples.ICTfail (Sg ε)
theorem Rb_quwods_g_T' : (quwods (ownerInfos ℚ)).closure.Rb Sg ag T' ε {()} cB1 = 3/4 := by decide +kernel
theorem Rb_quwods_g_T : (quwods (ownerInfos ℚ)).closure.Rb Sg ag T ε {()} (h.back ICTdec.bk cB1) = 1/4 := by
  decide +kernel
end Examples.SweepICT

open Examples.SweepICT in
theorem quwods_g_not_ICT : ¬ (quwods (ownerInfos ℚ)).closure.ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl
  rw [Rb_quwods_g_T', Rb_quwods_g_T] at h1
  norm_num at h1

/-! ### odrsuw.i depends on the group only through its labels -/

theorem odrsuw_i_OwnOnly : (odrsuw_i ℚ).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  have hl : labelsOf ag G = labelsOf ag' G' := by
    ext y
    rw [mem_labelsOf, mem_labelsOf]
    exact h y
  exact ⟨RF.labelClosure_Rb_eq_of_labels _ odrsuw_ownOnly ag ag' T ε hl p,
    RF.labelClosure_Rf_eq_of_labels _ odrsuw_ownOnly ag ag' T ε hl p⟩

/-! ### `DomZero` for variant 5, (NSR) version (b) for 5^c -/

theorem Rb_odqsuw_eq_zero_of_dom {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O ℚ} (σ : Profile S) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) (hq : q.follows ag G σ = true) (hd : DomAt ag T ε G σ q) :
    Rb_odqsuw ownerInfo ag G ε T q = 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pathSum_nonpos ag G _ fun x hx hG => ?_) ?_
  · have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
    have hdec := Step.isDec_of_isGdec hG x.2
    obtain ⟨⟨y, a⟩, hs⟩ : ∃ ya, x.2.actAt = some ya := by
      cases hact : x.2.actAt with
      | none => rw [(Step.actAt_eq_none_iff x.2).1 hact] at hdec; cases hdec
      | some ya => exact ⟨ya, rfl⟩
    have hlab : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
    have hyG : ag y ∈ G := by
      obtain ⟨y', _, hpy, hy'⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hG
      rw [hpy] at hlab
      simp only [GTree.label?, Option.some.injEq] at hlab
      exact hlab ▸ hy'
    have ha : a = σ y := Path.follows_prefix ag G σ q hq x hx hG y a hs
    unfold riskZ
    rw [hs]
    refine cmax_le ownerInfo ag G fun p' hp' => ?_
    have hpp : p' = x.1 := hU y hyG p' x.1 ((ownerInfo_mem_cls ag G hlab p').1 hp') hlab
    subst hpp
    rw [ha, hd x hx y hlab hyG τ r, sub_self]
  · exact (pathSum_nonneg ag G _ (fun q s _ => riskZ_nonneg ownerInfo ag G ε _ _ q s) q).trans
      (le_pmax_rmax (fun τ r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) q) S.defaultProfile
        (Res.default T))

theorem odqsuw_DomZero : (odqsuw (ownerInfos ℚ)).DomZero := by
  intro I O _ S ag T _ ε _ G hci σ q _ hf hd
  exact Rb_odqsuw_eq_zero_of_dom ag G ε σ hci q hf hd

theorem odqsuw_g_NSRdom : (odqsuw (ownerInfos ℚ)).closure.NSRdom := (odqsuw (ownerInfos ℚ)).closure_NSRdom odqsuw_DomZero
theorem odqsuw_g_NSRrob' : (odqsuw (ownerInfos ℚ)).closure.NSRrob' :=
  (odqsuw (ownerInfos ℚ)).closure.NSRdom_NSRrob' odqsuw_g_NSRdom
theorem odqsuw_g_NSRrob : (odqsuw (ownerInfos ℚ)).closure.NSRrob :=
  (odqsuw (ownerInfos ℚ)).closure.NSRrob'_NSRrob odqsuw_g_NSRrob'

end Responsibility
