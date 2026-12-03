import Responsibility.Results.ReachSimA
import Responsibility.Results.Variant_odqsuw

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies (CAM)

Removing an action of the group's own complete-information node at the current position:
the class of the position is a singleton on both sides, so the per-scenario risk is the risk
term at the position itself when it is reachable, and `0` otherwise.  A scenario `(τ', r')`
of the new tree is matched by `(CAM.Φ τ', h.resBk CAM.R r')` of the old tree: likelihoods
agree everywhere (`Ctx.likeAt_resBk`), reachability is transported (`Ctx.reach_resBk`), and
at the position itself the variant 5 argument applies (fewer strategies in the new tree, the
same strategies after fixing the action).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section CAM_odrsuw
variable {ι : Ix}

/-- resolutions transported forward along a (CAM) step: the surviving actions keep theirs -/
def CAM.fwdRes : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' → Res t → Res t'
  | _, _, .remove _ e _, r => fun i => (r (e.symm (some i))).relabelA

/-- resolutions transported back: the removed branch gets the default resolution -/
def CAM.bkRes : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' → Res t' → Res t
  | _, _, .remove _ e child, r' => CAM.res e child r'

/-- the two transports as a `ResTrans` -/
def CAM.R : ResTrans (@CAM S O K ι) := ⟨CAM.fwdRes, CAM.bkRes⟩

section localstep
variable {y : S.Y} (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K)
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the likelihood at the root of the rewritten node -/
theorem CAM.like_bk (hy : ag y ∈ G) (hc : ∀ a z, Occ z (child a) → z ≠ y)
    (r' : Res (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (σ' τ' : Profile (S.addLabel ι)) :
    like (CAM.ag' ag y) G ε σ' τ'
        (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) r' =
      like ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (GTree.decision y child) (CAM.res e child r') := by
  simp only [like]
  rw [if_pos (show CAM.ag' ag y none ∈ G from hy), if_pos hy, CAM.Φ_self, CAM.res_spec]
  rw [like_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' _ (r' (σ' none))]
  exact like_congr_labels ag G ε _
    (fun z hz => ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _

/-- the likelihoods at all positions of the rewritten node -/
theorem CAM.likeAt_bk (hy : ag y ∈ G) (hc : ∀ a z, Occ z (child a) → z ≠ y)
    (r' : Res (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (σ' τ' : Profile (S.addLabel ι)) :
    ∀ q' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      likeAt (CAM.ag' ag y) G ε σ' τ' _ r' q' =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (GTree.decision y child) (CAM.res e child r')
          (CAM.bk (.remove y e child) q')
  | .here => CAM.like_bk e child ag G ε hy hc r' σ' τ'
  | .cons (.dec i) q₃ => by
      show likeAt (CAM.ag' ag y) G ε σ' τ' ((child (e.symm (some i))).relabel (S.addLabelHom ι))
          (r' i) q₃ =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') (child (e.symm (some i)))
          (CAM.res e child r' (e.symm (some i))) (q₃.relabelBack (S.addLabelHom ι))
      rw [CAM.res_spec]
      exact (likeAt_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' (r' i) q₃).trans
        (likeAt_congr_labels ag G ε _ (fun z hz =>
          ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _ _)

/-- reachability inside the rewritten node -/
theorem CAM.reach_bk (hy : ag y ∈ G) (hc : ∀ a z, Occ z (child a) → z ≠ y)
    (r' : Res (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (τ' : Profile (S.addLabel ι)) :
    ∀ q' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      Path.reachable (CAM.ag' ag y) G τ' r' q' = true →
      Path.reachable ag G (CAM.Φ y e τ') (CAM.res e child r') (CAM.bk (.remove y e child) q') = true
  | .here, _ => rfl
  | .cons (.dec i) q₃, hq => by
      obtain ⟨-, hq⟩ := (Bool.and_eq_true _ _).mp hq
      refine (Bool.and_eq_true _ _).mpr ⟨by simp [hy], ?_⟩
      show Path.reachable ag G (CAM.Φ y e τ') (CAM.res e child r' (e.symm (some i)))
        (q₃.relabelBack (S.addLabelHom ι)) = true
      rw [CAM.res_spec]
      exact (Path.reachable_congr_labels ag G
        (fun z hz => (CAM.Φ_of_ne τ' (hc _ z hz)).symm) _ _).symm.trans
        ((Path.reachable_relabelBack ag (CAM.ag' ag y) G (CAM.hag ag y) τ' (r' i) q₃).symm.trans hq)

/-- labels inside the rewritten node -/
theorem CAM.lab_bk :
    ∀ (q' : Path (GTree.decision none fun i =>
        (child (e.symm (some i))).relabel (S.addLabelHom ι))) (z : S.Y),
      q'.subtree.label? = some (some z) →
      (CAM.bk (.remove y e child) q').subtree.label? = some z
  | .here, _, hz => by simp [GTree.label?] at hz
  | .cons (.dec i) q₃, z, hz => by
      have hz' : Option.map some ((q₃.relabelBack (S.addLabelHom ι)).subtree).label? =
          some (some z) := (Path.label_relabelBack q₃).symm.trans hz
      show ((q₃.relabelBack (S.addLabelHom ι)).subtree).label? = some z
      simp only [Option.map_eq_some_iff, Option.some.injEq] at hz'
      obtain ⟨w, hw, rfl⟩ := hz'
      exact hw

/-- only the root is mapped to the root -/
theorem CAM.bk_here :
    ∀ q' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      CAM.bk (.remove y e child) q' = .here → q' = .here
  | .here, _ => rfl
  | .cons (.dec _) _, h => by cases h

end localstep

section main
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} {y : S.Y}

theorem Rf_odrsuw_CAM_le (hT : T.WF) (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hlab : h.locals.map (fun l => l.2.2.label) = [y]) (hloc : h.localPositions = [q])
    (hy : ag y ∈ G) (hc1 : T.countLabel y = 1) :
    Rf_odrsuw ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_odrsuw ownerInfo ag G ε T (h.back CAM.bk q) := by
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hq, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    have hfresh : ∀ a z, Occ z (child a) → z ≠ y₀ := fun a z hz hzy => by
      subst hzy
      have hwf := hT.subtree (h.back CAM.bk q)
      rw [hb] at hwf
      exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
    have hU : UniqM (· = y₀) T := UniqM.of_countLabel fun z hz => hz ▸ hc1.le
    have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
    have hblab : (h.back CAM.bk q).subtree.label? = some y₀ := by rw [hb]; rfl
    have hcls := CAM.cls_new (y := y₀) ag G h q hloc hqlab
    have hs : ∀ q'' ∈ (ownerInfo : InfoModel I S O K).cls T ag G (h.back CAM.bk q),
        q'' = h.back CAM.bk q := ownerInfo_cls_singleton ag G hU hblab rfl
    have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
        (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ := fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
    have hΦ : ∀ τ' z, Occ (some z) T' → CAM.Φ y₀ e τ' z = τ' (some z) := fun τ' z ⟨p', hp'⟩ => by
      refine CAM.Φ_of_ne τ' fun hzy => ?_
      subst hzy
      have hback := Ctx.back_labelΦ CAM.bk h (fun l₁ hl₁ => by
        have := hloc1 l₁ hl₁
        cases this
        exact CAM.lab_bk e child) p' z hp'
      have hpq : h.back CAM.bk p' = h.back CAM.bk q := hU z rfl _ _ hback hblab
      have := Ctx.eq_of_back_eq_local CAM.bk (fun l => by cases l; rfl) (fun l₁ => by
        cases l₁ with
        | remove _ e₁ child₁ => exact CAM.bk_here e₁ child₁) h q p' (hloc ▸ List.mem_singleton_self q) hpq
      subst this
      rw [hqlab] at hp'
      cases hp'
    have H : ∀ (r' : Res T') (σ' τ' : Profile (S.addLabel ι)),
        likeAt (CAM.ag' ag y₀) G ε σ' τ' T' r' q =
          likeAt ag G ε (CAM.Φ y₀ e σ') (CAM.Φ y₀ e τ') T (h.resBk CAM.R r') (h.back CAM.bk q) :=
      fun r' σ' τ' => Ctx.likeAt_resBk ag (CAM.ag' ag y₀) G ε CAM.bk CAM.R (· = y₀) (CAM.hag ag y₀) h hΦ
        (fun l₁ hl₁ _ _ r' σ' τ' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.like_bk e child ag G ε hy hfresh r' σ' τ')
        (fun l₁ hl₁ _ _ r' σ' τ' q' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.likeAt_bk e child ag G ε hy hfresh r' σ' τ' q')
        hT hU r' σ' τ' q
    have HR : ∀ (r' : Res T') (τ' : Profile (S.addLabel ι)),
        Path.reachable (CAM.ag' ag y₀) G τ' r' q = true →
          Path.reachable ag G (CAM.Φ y₀ e τ') (h.resBk CAM.R r') (h.back CAM.bk q) = true :=
      fun r' τ' hq' => Ctx.reach_resBk ag (CAM.ag' ag y₀) G CAM.bk CAM.R (· = y₀) (CAM.hag ag y₀) h hΦ
        (fun l₁ hl₁ _ _ r' τ' q' hq' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.reach_bk e child ag G hy hfresh r' τ' q' hq')
        hT hU r' τ' q hq'
    rw [Rf_odrsuw_eq_lmax ownerInfo (CAM.ag' ag y₀) G ε q hqlab,
      Rf_odrsuw_eq_lmax ownerInfo ag G ε (h.back CAM.bk q) hblab]
    refine lmax_le _ (List.ne_nil_of_mem (Ix.mem_elems _ ι.default)) fun i _ => ?_
    refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ (e.symm (some i))))
    unfold rho_odrsuw_Dec
    refine pmax_le fun τ' => rmax_le fun r' => ?_
    refine le_trans ?_ (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (h.back CAM.bk q) y₀
      (e.symm (some i))) (CAM.Φ y₀ e τ') (h.resBk CAM.R r'))
    unfold riskZ_odrsuw_Dec
    rw [lmax_filter_singleton _ _ hcls
        ((ownerInfo : InfoModel I (S.addLabel ι) O K).self_mem T' (CAM.ag' ag y₀) G q),
      lmax_filter_singleton _ _ hs ((ownerInfo : InfoModel I S O K).self_mem T ag G _)]
    split_ifs with h1 h2
    · calc (pmin fun σ' => likeAt (CAM.ag' ag y₀) G ε (Function.update σ' none i) τ' T' r' q) -
            (pmin fun σ' => likeAt (CAM.ag' ag y₀) G ε σ' τ' T' r' q)
          = (pmin fun σ' => likeAt ag G ε (Function.update (CAM.Φ y₀ e σ') y₀ (e.symm (some i)))
                (CAM.Φ y₀ e τ') T (h.resBk CAM.R r') (h.back CAM.bk q)) -
              (pmin fun σ' => likeAt ag G ε (CAM.Φ y₀ e σ') (CAM.Φ y₀ e τ') T (h.resBk CAM.R r')
                (h.back CAM.bk q)) := by
            congr 1
            · exact pmin_congr fun σ' => by rw [H r' (Function.update σ' none i) τ', CAM.Φ_update]
            · exact pmin_congr fun σ' => H r' σ' τ'
        _ = (pmin fun σ => likeAt ag G ε (Function.update σ y₀ (e.symm (some i))) (CAM.Φ y₀ e τ') T
                (h.resBk CAM.R r') (h.back CAM.bk q)) -
              (pmin fun σ' => likeAt ag G ε (CAM.Φ y₀ e σ') (CAM.Φ y₀ e τ') T (h.resBk CAM.R r')
                (h.back CAM.bk q)) := by
            rw [CAM.pmin_update_comp_Φ e
              (fun σ => likeAt ag G ε σ (CAM.Φ y₀ e τ') T (h.resBk CAM.R r') (h.back CAM.bk q))]
        _ ≤ _ := sub_le_sub_left (le_pmin fun σ' => pmin_le
            (fun σ => likeAt ag G ε σ (CAM.Φ y₀ e τ') T (h.resBk CAM.R r') (h.back CAM.bk q))
            (CAM.Φ y₀ e σ')) _
    · exact absurd (HR r' τ' h1) h2
    · exact sub_nonneg.2 (le_pmin fun σ => pmin_le _ _)
    · exact le_rfl

end main

end CAM_odrsuw

/-- variant 6 satisfies (CAM) -/
theorem odrsuw_CAM : (odrsuw (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT _ h ε _ G q hlab hloc hy hc1
  exact Rf_odrsuw_CAM_le ag G ε hT h q hlab hloc hy hc1

end Responsibility
