import Responsibility.Results.NRV
import Responsibility.Results.CAM
import Responsibility.Results.AMF
import Responsibility.Results.Family
import Responsibility.Results.GlobalSim

set_option linter.unusedSectionVars false

/-!
# Further axioms of variant 5

* (NRV): without uncertainty and for the group of all agents, the per-scenario risk of a
  step dominates `Δγ` (the best achievable likelihoods are `γ`), so `R_b^5 ≥ R_b^1 = 1` at
  every outcome in the event.
* (CAM): removing an action at the current complete-information node of the group removes
  strategies; in every scenario the best likelihood when committed to a remaining action is
  unchanged (the profiles of the new tree choosing it cover all old profiles choosing the
  corresponding old action), while the unconstrained best likelihood can only rise, so every
  remaining risk falls (`rhoDec_CAM_le`), and so does their maximum.
* (AMF): removing a possibility removes scenarios; every remaining scenario of the new tree
  is a scenario of the old one with the same likelihoods everywhere (the transport of
  `Results/GlobalSim.lean` over the identity morphism), and the classes of the new tree map
  into the classes of the old one, so every risk falls (`rhoDec_AMF_le`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- `Δγ ≤ riskZ` in every scenario when the group owns everything and there is no
uncertainty -/
theorem dgamma_le_riskZ {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    (hs : s.isDec = true) : dgamma ag G ε T q s ≤ riskZ ownerInfo ag G ε T τ r q s := by
  unfold riskZ
  cases h : s.actAt with
  | none => exact absurd ((Step.actAt_eq_none_iff s).1 h) (by simp [hs])
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    calc dgamma ag G ε T q s
        = (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q) := by
          rw [pmin_update_eq_gammaT ag G ε hT hnu hall _ _ q s h, pmin_eq_gammaT ag G ε hnu hall]
          rfl
      _ ≤ cmax ownerInfo ag G T q fun q' =>
            (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q') -
              (pmin fun σ => likeAt ag G ε σ τ T r q') := self_le_cmax _ _ _ _ _

theorem Rb_lbods_le_Rb_odqsuw {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (q : Path T) : Rb_lbods ag G ε T q ≤ Rb_odqsuw ownerInfo ag G ε T q := by
  unfold Rb_odqsuw
  refine le_trans ?_ (le_pmax_rmax (fun τ r => pathSum ag G T (riskZ ownerInfo ag G ε T τ r) q)
    S.defaultProfile (Res.default T))
  unfold Rb_lbods pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact dgamma_le_riskZ ag G ε hT hnu hall _ _ x.1 x.2 (Step.isDec_of_isGdec hx x.2)
  · exact le_rfl

end

/-! ### (CAM) -/

section CAM5
variable {ι : Ix} {y : S.Y} (e : S.Act y ≃ (Ix.opt ι).T) (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

/-- `Φ` turns an update at the new node into an update at the old node -/
theorem CAM.Φ_update (σ' : Profile (S.addLabel ι)) (i : ι.T) :
    CAM.Φ y e (Function.update σ' none i) = Function.update (CAM.Φ y e σ') y (e.symm (some i)) := by
  unfold CAM.Φ
  rw [Function.update_idem, Function.update_self]
  congr 1

theorem CAM.Φ_liftA (σ : Profile S) (j : ι.T) :
    CAM.Φ y e (Profile.liftA σ j) = Function.update σ y (e.symm (some j)) := rfl

/-- a minimum over the profiles choosing `a` at `y` can be taken over the image of `Φ` -/
theorem CAM.pmin_update_comp_Φ (f : Profile S → K) (a : S.Act y) :
    (pmin fun σ' => f (Function.update (CAM.Φ y e σ') y a)) =
      pmin fun σ => f (Function.update σ y a) := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ => f (Function.update σ y a)
    rw [hσ]
    calc (pmin fun σ' => f (Function.update (CAM.Φ y e σ') y a))
        ≤ f (Function.update (CAM.Φ y e (Profile.liftA σ ι.default)) y a) := pmin_le _ _
      _ = f (Function.update σ y a) := by rw [CAM.Φ_liftA, Function.update_idem]
  · exact le_pmin fun σ' => pmin_le (fun σ => f (Function.update σ y a)) (CAM.Φ y e σ')

variable {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}

/-- every risk at the rewritten node is bounded by the risk of the corresponding old action -/
theorem rhoDec_CAM_le (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (child : S.Act y → GTree S O K)
    (hq : q.subtree = .decision none (fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (hb : (h.back CAM.bk q).subtree = .decision y child) (hy : ag y ∈ G) (hc1 : T.countLabel y = 1)
    (hcls : ∀ q' ∈ (ownerInfo : InfoModel I (S.addLabel ι) O K).cls T' (CAM.ag' ag y) G q, q' = q)
    (hfresh : ∀ a z, Occ z (child a) → z ≠ y) (i : ι.T) :
    rhoDec ownerInfo (CAM.ag' ag y) G ε T' q none i ≤
      rhoDec ownerInfo ag G ε T (h.back CAM.bk q) y (e.symm (some i)) := by
  have hd := CAM.root e child ag G ε hy hfresh
  have hU : UniqM (fun z => z = y) T := UniqM.of_countLabel fun z hz => by
    subst hz
    exact hc1.le
  have hs : ∀ q' ∈ (ownerInfo : InfoModel I S O K).cls T ag G (h.back CAM.bk q),
      q' = h.back CAM.bk q :=
    ownerInfo_cls_singleton ag G hU (by rw [hb]; rfl) rfl
  unfold rhoDec
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  rw [cmax_singleton (CAM.ag' ag y) G ownerInfo hcls]
  obtain ⟨r₀, hr₀⟩ := hd τ' (Res.castT hq (r'.restrict q))
  have hlike : ∀ σ', likeAt (CAM.ag' ag y) G ε σ' τ' T' r' q =
      like ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (.decision y child) r₀ := fun σ' => by
    rw [← hr₀ σ']
    exact (like_castT ε σ' τ' hq _).symm
  set rF : Res T := (Res.default T).extend (h.back CAM.bk q) (Res.castT hb.symm r₀) with hrF
  have hlikeT : ∀ σ, likeAt ag G ε σ (CAM.Φ y e τ') T rF (h.back CAM.bk q) =
      like ag G ε σ (CAM.Φ y e τ') (.decision y child) r₀ := fun σ => by
    show like ag G ε σ _ (h.back CAM.bk q).subtree (rF.restrict (h.back CAM.bk q)) = _
    rw [hrF, Res.restrict_extend]
    exact like_castT ε σ _ hb.symm r₀
  refine le_trans ?_ (le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (h.back CAM.bk q) fun q'' =>
    (pmin fun σ => likeAt ag G ε (Function.update σ y (e.symm (some i))) τ T r q'') -
      (pmin fun σ => likeAt ag G ε σ τ T r q'')) (CAM.Φ y e τ') rF)
  rw [cmax_singleton ag G ownerInfo hs]
  apply sub_le_sub
  · apply le_of_eq
    calc (pmin fun σ' => likeAt (CAM.ag' ag y) G ε (Function.update σ' none i) τ' T' r' q)
        = pmin fun σ' => like ag G ε (Function.update (CAM.Φ y e σ') y (e.symm (some i)))
            (CAM.Φ y e τ') (.decision y child) r₀ :=
          pmin_congr fun σ' => by rw [hlike, CAM.Φ_update]
      _ = pmin fun σ => like ag G ε (Function.update σ y (e.symm (some i))) (CAM.Φ y e τ')
            (.decision y child) r₀ :=
          CAM.pmin_update_comp_Φ e (fun σ => like ag G ε σ (CAM.Φ y e τ') (.decision y child) r₀) _
      _ = pmin fun σ => likeAt ag G ε (Function.update σ y (e.symm (some i))) (CAM.Φ y e τ') T rF
            (h.back CAM.bk q) :=
          pmin_congr fun σ => (hlikeT _).symm
  · calc (pmin fun σ => likeAt ag G ε σ (CAM.Φ y e τ') T rF (h.back CAM.bk q))
        = pmin fun σ => like ag G ε σ (CAM.Φ y e τ') (.decision y child) r₀ :=
          pmin_congr fun σ => hlikeT σ
      _ ≤ pmin fun σ' => like ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (.decision y child) r₀ :=
          le_pmin fun σ' => pmin_le _ _
      _ = pmin fun σ' => likeAt (CAM.ag' ag y) G ε σ' τ' T' r' q :=
          pmin_congr fun σ' => (hlike σ').symm

theorem Rf_odqsuw_CAM_le (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (child : S.Act y → GTree S O K)
    (hq : q.subtree = .decision none (fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (hb : (h.back CAM.bk q).subtree = .decision y child) (hy : ag y ∈ G) (hc1 : T.countLabel y = 1)
    (hcls : ∀ q' ∈ (ownerInfo : InfoModel I (S.addLabel ι) O K).cls T' (CAM.ag' ag y) G q, q' = q)
    (hfresh : ∀ a z, Occ z (child a) → z ≠ y) :
    Rf_odqsuw ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_odqsuw ownerInfo ag G ε T (h.back CAM.bk q) := by
  unfold Rf_odqsuw stepMax
  have hne : Step.all q.subtree ≠ [] := by
    obtain ⟨s, -⟩ := GTree.exists_step_of_label (t := q.subtree) (by rw [hq]; rfl) ι.default
    exact List.ne_nil_of_mem (Step.mem_all s)
  refine lmax_le _ hne fun s' _ => ?_
  obtain ⟨z, i, hs'⟩ := Step.exists_actAt_of_isGdec (t := q.subtree)
    (by rw [hq]; exact decide_eq_true (show CAM.ag' ag y none ∈ G from hy)) s'
  have hz : z = none := by
    have := Step.label_of_actAt s' hs'
    rw [hq] at this
    exact (Option.some.inj this).symm
  subst hz
  obtain ⟨s, hs⟩ := GTree.exists_step_of_label (t := (h.back CAM.bk q).subtree) (by rw [hb]; rfl)
    (e.symm (some i))
  refine le_trans ?_ (le_lmax _ (Step.mem_all s))
  unfold rho
  rw [hs', hs]
  exact rhoDec_CAM_le e ag G ε h q child hq hb hy hc1 hcls hfresh i

end CAM5

/-- variant 5 satisfies (CAM) -/
theorem odqsuw_CAM : (odqsuw (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hfresh : ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy => by
    subst hzy
    have hwf := hT.subtree (h.back CAM.bk q)
    rw [hb] at hwf
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
  have hcls := CAM.cls_new (y := y) ag G h q hloc (by rw [hq]; rfl)
  exact Rf_odqsuw_CAM_le e ag G ε h q child hq hb hy hc1 hcls hfresh

/-! ### (AMF) -/

section AMF5

/-- the resolution of the old ambiguity node induced by one of the new node -/
def AMF.bkRes : {t t' : GTree S O K} → AMF t t' → Res t' → Res t
  | _, _, .remove _ child, (i, r') =>
      (some i, fun j => match j with
        | none => Res.default (child none)
        | some i' => r' i')

/-- the transport as a `ResTransId` -/
def AMF.R : ResTransId (@AMF S O K) := ⟨AMF.bkRes⟩

variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem AMF.likeAt_bk : ∀ {t t' : GTree S O K} (l : AMF t t') (r' : Res t') (σ τ : Profile S)
    (q' : Path t'), likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t (AMF.bkRes l r') (AMF.bk l q')
  | _, _, .remove _ _, (_, _), _, _, .here => rfl
  | _, _, .remove _ _, (_, _), _, _, .cons (.amb _) _ => rfl

variable {T T' : GTree S O K}

theorem AMF.likeAt_resBk (h : Ctx (SigHom.id S) AMF T T') (r' : Res T') (σ τ : Profile S)
    (q' : Path T') :
    likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T (h.resBkId AMF.R r') (h.back AMF.bk q') :=
  Ctx.likeAt_resBkId ag G ε AMF.bk AMF.R h
    (fun l r' σ τ => by
      cases l with
      | remove ι child =>
        obtain ⟨i, r'⟩ := r'
        rfl)
    (fun l r' σ τ q' => AMF.likeAt_bk ag G ε l r' σ τ q') r' σ τ q'

/-- every risk at a remaining decision node falls -/
theorem rhoDec_AMF_le (h : Ctx (SigHom.id S) AMF T T') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (a : S.Act z) :
    rhoDec ownerInfo ag G ε T' q' z a ≤ rhoDec ownerInfo ag G ε T (h.back AMF.bk q') z a := by
  have hlab := Ctx.back_label AMF.bk h fun l _ => AMF.lab l
  unfold rhoDec
  refine pmax_le fun τ => rmax_le fun r' => ?_
  refine le_trans ?_ (le_pmax_rmax (fun τ r => cmax ownerInfo ag G T (h.back AMF.bk q') fun q =>
    (pmin fun σ => likeAt ag G ε (Function.update σ z a) τ T r q) -
      (pmin fun σ => likeAt ag G ε σ τ T r q)) τ (h.resBkId AMF.R r'))
  unfold cmax
  refine lmax_le _ (List.ne_nil_of_mem ((ownerInfo : InfoModel I S O K).self_mem T' ag G q'))
    fun q'' hq'' => ?_
  have hl := (ownerInfo_mem_cls ag G hq' q'').1 hq''
  refine le_trans (le_of_eq ?_)
    (le_lmax _ ((ownerInfo_mem_cls ag G (hlab q' z hq') _).2 (hlab q'' z hl)))
  congr 1 <;> exact pmin_congr fun σ => AMF.likeAt_resBk ag G ε h r' _ τ q''

theorem Rf_odqsuw_AMF_le (h : Ctx (SigHom.id S) AMF T T') (q' : Path T')
    (hq : q'.subtree.isDecision = true) :
    Rf_odqsuw ownerInfo ag G ε T' q' ≤ Rf_odqsuw ownerInfo ag G ε T (h.back AMF.bk q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hq
  have hlab := Ctx.back_label AMF.bk h (fun l _ => AMF.lab l) q' z hz
  unfold Rf_odqsuw stepMax
  have hne : Step.all q'.subtree ≠ [] := by
    obtain ⟨s, -⟩ := GTree.exists_step_of_label hz (S.act z).default
    exact List.ne_nil_of_mem (Step.mem_all s)
  refine lmax_le _ hne fun s' _ => ?_
  cases hs' : s'.actAt with
  | none =>
    have := Step.label_of_actAt_none s' hs'
    rw [hz] at this
    cases this
  | some za =>
    obtain ⟨z', a⟩ := za
    have hzz : z' = z := by
      have := Step.label_of_actAt s' hs'
      rw [hz] at this
      exact (Option.some.inj this).symm
    subst hzz
    obtain ⟨s, hs⟩ := GTree.exists_step_of_label hlab a
    refine le_trans ?_ (le_lmax _ (Step.mem_all s))
    unfold rho
    rw [hs', hs]
    exact rhoDec_AMF_le ag G ε h q' hz a

end AMF5

/-- variant 5 satisfies (AMF) -/
theorem odqsuw_AMF : (odqsuw (ownerInfos K)).AMF := fun _ ag _ _ _ _ h _ _ G q hq =>
  Rf_odqsuw_AMF_le ag G _ h q hq

/-- variant 5 satisfies (NRV) -/
theorem odqsuw_NRV : (odqsuw (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, ?_⟩
  show 0 < Rb_odqsuw ownerInfo ag (allAgents ag S) ε T q
  calc (0 : K) < 1 := by norm_num
    _ = Rb_lbods ag (allAgents ag S) ε T q := (Rb_lbods_allAgents ag ε hT hnu hε q hq).symm
    _ ≤ Rb_odqsuw ownerInfo ag (allAgents ag S) ε T q :=
        Rb_lbods_le_Rb_odqsuw ag _ ε hT hnu (mem_allAgents ag) q

end Responsibility
