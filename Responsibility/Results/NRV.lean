import Responsibility.Results.General

set_option linter.unusedSectionVars false

/-!
# (NRV): no responsibility voids

Without uncertainty nodes and with some outcome outside the event, every outcome in the
event has a responsible group:

* variant 0: along the path to a bad outcome, certainty of the event flips from false to
  true directly after some decision — its agent is responsible;
* variant 1: for the group of *all* agents, `R_b^1` telescopes to `γ(leaf) − γ(root) = 1 − 0`;
* variant 3: `ρ ≥ Δγ` when the group owns every label and there is no uncertainty, so
  `R_b^3 ≥ R_b^1 = 1`.

Variants 2 (with the corrected `Δμ`) and 4 have a total void in Fig. 2(a) with the ambiguity
replaced by an agent.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Trees without uncertainty -/

theorem GTree.noUncertainty_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).noUncertainty = true) (a : S.Act y) :
    (child a).noUncertainty = true := by
  simp only [GTree.noUncertainty, List.all_eq_true] at h
  exact h a (Ix.mem_elems _ a)

/-- every proper prefix of a path in a tree without uncertainty is a decision node -/
theorem Path.prefixes_isDecision_of_noUncertainty :
    ∀ {t : GTree S O K}, t.noUncertainty = true → (q : Path t) →
      ∀ x ∈ q.prefixes, x.1.subtree.isDecision = true
  | _, _, .here, x, hx => by simp [Path.prefixes] at hx
  | .decision y child, h, .cons (.dec a) q, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · exact Path.prefixes_isDecision_of_noUncertainty (GTree.noUncertainty_decision h a) q x' hx'
  | .ambiguity _ _, h, .cons (.amb _) _, _, _ => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h, .cons (.chn _) _, _, _ => by simp [GTree.noUncertainty] at h

/-- subtrees of a tree without uncertainty have no uncertainty -/
theorem Path.subtree_noUncertainty : ∀ {t : GTree S O K}, t.noUncertainty = true → (q : Path t) →
      q.subtree.noUncertainty = true
  | _, h, .here => h
  | .decision _ _, h, .cons (.dec a) q =>
      Path.subtree_noUncertainty (GTree.noUncertainty_decision h a) q
  | .ambiguity _ _, h, .cons (.amb _) _ => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h, .cons (.chn _) _ => by simp [GTree.noUncertainty] at h

theorem Step.target_noUncertainty {t : GTree S O K} (h : t.noUncertainty = true) (s : Step t) :
    s.target.noUncertainty = true := by
  cases s with
  | dec a => exact GTree.noUncertainty_decision h a
  | amb _ => simp [GTree.noUncertainty] at h
  | chn _ => simp [GTree.noUncertainty] at h

theorem Step.actAt_eq_none_iff {t : GTree S O K} (s : Step t) : s.actAt = none ↔ s.isDec = false := by
  cases s <;> simp [Step.actAt, Step.isDec]

/-- without uncertainty the likelihood does not depend on the resolution -/
theorem like_res_indep (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    (σ τ : Profile S) : ∀ (t : GTree S O K), t.noUncertainty = true → ∀ r r' : Res t,
      like ag G ε σ τ t r = like ag G ε σ τ t r'
  | .outcome _, _, _, _ => rfl
  | .decision y child, h, r, r' => by
      simp only [like]
      exact like_res_indep ag G ε σ τ (child _) (GTree.noUncertainty_decision h _) (r _) (r' _)
  | .ambiguity _ _, h, _, _ => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h, _, _ => by simp [GTree.noUncertainty] at h

/-- if the group owns every label, the others' profile is irrelevant -/
theorem like_all_owned {ag : OwnerMap S I} {G : Group I} (hall : ∀ y, ag y ∈ G) (ε : Event O)
    [DecidablePred ε] (σ τ : Profile S) (t : GTree S O K) (r : Res t) :
    like ag G ε σ τ t r = like ag ∅ ε σ σ t r := by
  rw [like_combine]
  congr 1
  funext y
  simp [combine, hall y]

/-- the profile taking the actions along a path (and `c₀` elsewhere) -/
def Path.toProfile (c₀ : Profile S) : {t : GTree S O K} → Path t → Profile S
  | _, .here => c₀
  | .decision y _, .cons (.dec a) q => Function.update (q.toProfile c₀) y a
  | .ambiguity _ _, .cons (.amb _) q => q.toProfile c₀
  | .chance _ _ _, .cons (.chn _) q => q.toProfile c₀

/-- following the profile of an outcome path in a well-formed tree without uncertainty
reaches that outcome -/
theorem like_toProfile (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → t.noUncertainty = true → (q : Path t) → ∀ (o : O),
      q.outcome? = some o → ∀ r : Res t,
        like ag ∅ ε (q.toProfile c₀) (q.toProfile c₀) t r = if ε o then 1 else 0
  | .outcome o', _, _, .here, o, ho, _ => by
      simp only [Path.outcome?, Path.subtree_here, Option.some.injEq] at ho
      subst ho
      rfl
  | .decision y child, hwf, hnu, .cons (.dec a) q, o, ho, r => by
      have hq : q.outcome? = some o := ho
      have hp : (Path.cons (Step.dec a) q).toProfile c₀ = Function.update (q.toProfile c₀) y a :=
        rfl
      rw [hp]
      simp only [like]
      rw [ite_eq_right (Finset.notMem_empty _), Function.update_self,
        like_update_of_countLabel_eq_zero ag ∅ ε _ _ y a (child a) (hwf.countLabel_child a)]
      exact like_toProfile ag ε c₀ (hwf.decision a) (GTree.noUncertainty_decision hnu a) q o hq (r a)
  | .ambiguity _ _, _, hnu, .cons (.amb _) _, _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, _, hnu, .cons (.chn _) _, _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .decision _ _, _, _, .here, o, ho, _ => by simp [Path.outcome?] at ho
  | .ambiguity _ _, _, hnu, .here, _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, _, hnu, .here, _, _, _ => by simp [GTree.noUncertainty] at hnu

/-- if the event is not certain, some outcome position lies outside it -/
theorem exists_outcome_not_of_certain_eq_false (ε : Event O) [DecidablePred ε] :
    ∀ (t : GTree S O K), t.certain ε = false → ∃ (q : Path t) (o : O), q.outcome? = some o ∧ ¬ ε o
  | .outcome o, h => by
      refine ⟨.here, o, rfl, ?_⟩
      simpa [GTree.certain] using h
  | .decision y child, h => by
      simp only [GTree.certain, List.all_eq_false] at h
      obtain ⟨a, -, ha⟩ := h
      obtain ⟨q, o, hq, ho⟩ :=
        exists_outcome_not_of_certain_eq_false ε (child a) (by simpa using ha)
      exact ⟨.cons (.dec a) q, o, hq, ho⟩
  | .ambiguity ι child, h => by
      simp only [GTree.certain, List.all_eq_false] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨q, o, hq, ho⟩ :=
        exists_outcome_not_of_certain_eq_false ε (child i) (by simpa using hi)
      exact ⟨.cons (.amb i) q, o, hq, ho⟩
  | .chance ι p child, h => by
      simp only [GTree.certain, List.all_eq_false] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨q, o, hq, ho⟩ :=
        exists_outcome_not_of_certain_eq_false ε (child i) (by simpa using hi)
      exact ⟨.cons (.chn i) q, o, hq, ho⟩

section
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem gammaT_outcome (o : O) : gammaT ag G ε (.outcome o : GTree S O K) = if ε o then 1 else 0 := by
  unfold gammaT
  have h1 : ∀ σ τ : Profile S, rmin (GTree.outcome o : GTree S O K)
      (fun r => like ag G ε σ τ (.outcome o) r) = if ε o then 1 else 0 := by
    intro σ τ
    obtain ⟨r, hr⟩ := exists_rmin_eq (fun r => like ag G ε σ τ (GTree.outcome o : GTree S O K) r)
    rw [hr]; rfl
  have h2 : ∀ σ : Profile S, pmin (fun τ => rmin (GTree.outcome o : GTree S O K)
      (fun r => like ag G ε σ τ (.outcome o) r)) = if ε o then 1 else 0 := by
    intro σ
    obtain ⟨τ, hτ⟩ := exists_pmin_eq (fun τ => rmin (GTree.outcome o : GTree S O K)
      (fun r => like ag G ε σ τ (.outcome o) r))
    rw [hτ, h1]
  obtain ⟨σ, hσ⟩ := exists_pmin_eq (fun σ => pmin fun τ => rmin (GTree.outcome o : GTree S O K)
    (fun r => like ag G ε σ τ (.outcome o) r))
  rw [hσ, h2]

/-- in a well-formed tree without uncertainty that has an outcome outside the event, the
guaranteed likelihood at the root is zero -/
theorem gammaT_eq_zero {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hε : T.certain ε = false) : gammaT ag G ε T = 0 := by
  obtain ⟨q, o, hq, ho⟩ := exists_outcome_not_of_certain_eq_false ε T hε
  apply le_antisymm _ (gammaT_nonneg ag G ε hT)
  rw [gammaT_eq_full]
  calc pmin (fun c => rmin T fun r => like ag ∅ ε c c T r)
      ≤ rmin T fun r => like ag ∅ ε (q.toProfile S.defaultProfile) (q.toProfile S.defaultProfile)
          T r := pmin_le _ _
    _ ≤ like ag ∅ ε (q.toProfile S.defaultProfile) (q.toProfile S.defaultProfile) T
          (Res.default T) := rmin_le _ _
    _ = 0 := by rw [like_toProfile ag ε _ hT hnu q o hq, ite_eq_right ho]

/-- the group of all agents occurring in the tree -/
def allAgents (ag : OwnerMap S I) (_S : Sig) : Finset I := (S.ys.map ag).toFinset

theorem mem_allAgents (y : S.Y) : ag y ∈ allAgents ag S := by
  simp [allAgents, List.mem_toFinset, List.mem_map_of_mem (S.mem_ys y)]

theorem isGdec_allAgents_of_isDecision (t : GTree S O K) (h : t.isDecision = true) :
    t.isGdec ag (allAgents ag S) = true := by
  cases t <;> simp_all [GTree.isDecision, GTree.isGdec, mem_allAgents]

theorem Path.inEvent_gammaT {T : GTree S O K} (q : Path T) (hq : q.inEvent ε) :
    gammaT ag G ε q.subtree = 1 := by
  obtain ⟨o, ho, hεo⟩ := hq
  simp only [Path.outcome?] at ho
  split at ho
  · next o' h =>
    rw [h, gammaT_outcome, ite_eq_left (Option.some.inj ho ▸ hεo)]
  · exact absurd ho (by simp)

/-- variant 1 for the group of all agents: telescoping -/
theorem Rb_lbods_allAgents {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hε : T.certain ε = false) (q : Path T) (hq : q.inEvent ε) :
    Rb_lbods ag (allAgents ag S) ε T q = 1 := by
  unfold Rb_lbods
  have hall : ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag (allAgents ag S) = true := fun x hx =>
    isGdec_allAgents_of_isDecision ag _ (Path.prefixes_isDecision_of_noUncertainty hnu q x hx)
  have := pathSum_telescope ag (allAgents ag S) (gammaT ag (allAgents ag S) ε) q hall
  rw [Path.inEvent_gammaT ag _ ε q hq, gammaT_eq_zero ag _ ε hT hnu hε, sub_zero] at this
  exact this

/-- the root of a tree with a bad outcome position but an uncertain event is a decision node -/
theorem root_isDecision_of_noUncertainty {T : GTree S O K} (hnu : T.noUncertainty = true)
    (hε : T.certain ε = false) (q : Path T) (hq : q.inEvent ε) : T.isDecision = true := by
  cases T with
  | outcome o =>
    obtain ⟨o', ho, hεo⟩ := hq
    cases q with
    | here =>
      simp only [Path.outcome?, Path.subtree_here, Option.some.injEq] at ho
      subst ho
      simp [GTree.certain, hεo] at hε
    | cons s _ => cases s
  | decision _ _ => rfl
  | ambiguity _ _ => simp [GTree.noUncertainty] at hnu
  | chance _ _ _ => simp [GTree.noUncertainty] at hnu

theorem allAgents_nonempty {T : GTree S O K} (hnu : T.noUncertainty = true)
    (hε : T.certain ε = false) (q : Path T) (hq : q.inEvent ε) : (allAgents ag S).Nonempty := by
  have := root_isDecision_of_noUncertainty ε hnu hε q hq
  cases T with
  | decision y _ => exact ⟨ag y, mem_allAgents ag y⟩
  | outcome _ => simp [GTree.isDecision] at this
  | ambiguity _ _ => simp [GTree.isDecision] at this
  | chance _ _ _ => simp [GTree.isDecision] at this

end

theorem lbods_NRV : (lbods K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  exact ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, by
    show 0 < Rb_lbods ag (allAgents ag S) ε T q
    rw [Rb_lbods_allAgents ag ε hT hnu hε q hq]; norm_num⟩

/-! ### Variant 3 dominates variant 1 when the group owns everything -/

section
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem like_step_of_actAt {t : GTree S O K} (s : Step t) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (c : Profile S) (hc : c y = a) (r : Res t) :
    like ag ∅ ε c c t r = like ag ∅ ε c c s.target (Res.step r s) := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, hs⟩ := hs
    rw [← eq_of_heq hs] at hc
    simp only [like]
    rw [ite_eq_right (Finset.notMem_empty _), hc]
    rfl
  | amb _ => simp [Step.actAt] at hs
  | chn _ => simp [Step.actAt] at hs

theorem Step.countLabel_target_of_actAt {t : GTree S O K} (ht : t.WF) (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) : s.target.countLabel y = 0 := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ht.countLabel_child a'
  | amb _ => simp [Step.actAt] at hs
  | chn _ => simp [Step.actAt] at hs

/-- with no uncertainty and every label owned by the group, the best likelihood when
committing to an action at a position equals `γ` of the child -/
theorem pmin_update_eq_gammaT {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree)
    {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) = gammaT ag G ε s.target := by
  have hnu' : q.subtree.noUncertainty = true := Path.subtree_noUncertainty hnu q
  rw [gammaT_eq_full]
  apply le_antisymm
  · refine le_pmin fun c => le_rmin fun r' => ?_
    calc (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q)
        ≤ likeAt ag G ε (Function.update c y a) τ T r q := pmin_le _ c
      _ = like ag ∅ ε (Function.update c y a) (Function.update c y a) q.subtree (r.restrict q) :=
          like_all_owned hall ε _ τ _ _
      _ = like ag ∅ ε (Function.update c y a) (Function.update c y a) s.target
            (Res.step (r.restrict q) s) := like_step_of_actAt ag ε s hs _ (by simp) _
      _ = like ag ∅ ε c c s.target (Res.step (r.restrict q) s) :=
          like_update_of_countLabel_eq_zero ag ∅ ε c c y a _
            (Step.countLabel_target_of_actAt (hT.subtree q) s hs) _
      _ = like ag ∅ ε c c s.target r' :=
          like_res_indep ag ∅ ε c c s.target (Step.target_noUncertainty hnu' s) _ _
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ => likeAt ag G ε (Function.update σ y a) τ T r q
    rw [hσ]
    calc (pmin fun c => rmin s.target fun r => like ag ∅ ε c c s.target r)
        ≤ rmin s.target fun r' => like ag ∅ ε (Function.update σ y a) (Function.update σ y a)
            s.target r' := pmin_le _ _
      _ ≤ like ag ∅ ε (Function.update σ y a) (Function.update σ y a) s.target
            (Res.step (r.restrict q) s) := rmin_le _ _
      _ = like ag ∅ ε (Function.update σ y a) (Function.update σ y a) q.subtree (r.restrict q) :=
          (like_step_of_actAt ag ε s hs _ (by simp) _).symm
      _ = likeAt ag G ε (Function.update σ y a) τ T r q :=
          (like_all_owned hall ε _ τ _ _).symm

theorem pmin_eq_gammaT {T : GTree S O K} (hnu : T.noUncertainty = true) (hall : ∀ y, ag y ∈ G)
    (τ : Profile S) (r : Res T) (q : Path T) :
    (pmin fun σ => likeAt ag G ε σ τ T r q) = gammaT ag G ε q.subtree := by
  have hnu' : q.subtree.noUncertainty = true := Path.subtree_noUncertainty hnu q
  rw [gammaT_eq_full]
  apply le_antisymm
  · refine le_pmin fun c => le_rmin fun r' => ?_
    calc (pmin fun σ => likeAt ag G ε σ τ T r q) ≤ likeAt ag G ε c τ T r q := pmin_le _ c
      _ = like ag ∅ ε c c q.subtree (r.restrict q) := like_all_owned hall ε _ τ _ _
      _ = like ag ∅ ε c c q.subtree r' := like_res_indep ag ∅ ε c c _ hnu' _ _
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ => likeAt ag G ε σ τ T r q
    rw [hσ]
    calc (pmin fun c => rmin q.subtree fun r => like ag ∅ ε c c q.subtree r)
        ≤ rmin q.subtree fun r' => like ag ∅ ε σ σ q.subtree r' := pmin_le _ _
      _ ≤ like ag ∅ ε σ σ q.subtree (r.restrict q) := rmin_le _ _
      _ = likeAt ag G ε σ τ T r q := (like_all_owned hall ε _ τ _ _).symm

/-- `Δγ ≤ ρ` at decision steps when the group owns everything and there is no uncertainty -/
theorem dgamma_le_rho {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (q : Path T) (s : Step q.subtree) (hs : s.isDec = true) :
    dgamma ag G ε T q s ≤ rho ownerInfo ag G ε T q s := by
  unfold rho
  cases h : s.actAt with
  | none => exact absurd ((Step.actAt_eq_none_iff s).1 h) (by simp [hs])
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    unfold rhoDec
    calc dgamma ag G ε T q s
        = (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T (Res.default T) q)
            - (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) q) := by
          rw [pmin_update_eq_gammaT ag G ε hT hnu hall _ _ q s h,
            pmin_eq_gammaT ag G ε hnu hall]
          rfl
      _ ≤ cmax ownerInfo ag G T q fun q' =>
            (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T
              (Res.default T) q') -
              (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) q') :=
          self_le_cmax _ _ _ _ _
      _ ≤ rmax T fun r => cmax ownerInfo ag G T q fun q' =>
            (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T r q') -
              (pmin fun σ => likeAt ag G ε σ S.defaultProfile T r q') := le_rmax _ _
      _ ≤ _ := le_pmax _ _

theorem Rb_lbods_le_Rb_odquws {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (q : Path T) : Rb_lbods ag G ε T q ≤ Rb_odquws ownerInfo ag G ε T q := by
  unfold Rb_lbods Rb_odquws pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact dgamma_le_rho ag G ε hT hnu hall x.1 x.2 (Step.isDec_of_isGdec hx x.2)
  · exact le_rfl

end

theorem odquws_NRV : (odquws (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, ?_⟩
  show 0 < Rb_odquws ownerInfo ag (allAgents ag S) ε T q
  calc (0 : K) < 1 := by norm_num
    _ = Rb_lbods ag (allAgents ag S) ε T q := (Rb_lbods_allAgents ag ε hT hnu hε q hq).symm
    _ ≤ Rb_odquws ownerInfo ag (allAgents ag S) ε T q :=
        Rb_lbods_le_Rb_odquws ag _ ε hT hnu (mem_allAgents ag) q

/-! ### Variant 0 -/

section
variable (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]

theorem Rb_clbodm_cons_of_eq_one {t : GTree S O K} (G : Group I) (s : Step t) (q : Path s.target)
    (h : Rb_clbodm ag G ε s.target q = 1) : Rb_clbodm ag G ε t (.cons s q) = 1 := by
  unfold Rb_clbodm at h ⊢
  split_ifs at h with h1
  · rw [ite_eq_left]
    obtain ⟨x, hx, hPx⟩ := List.any_eq_true.1 h1
    refine List.any_eq_true.2 ⟨⟨.cons s x.1, x.2⟩, ?_, hPx⟩
    simp only [Path.prefixes, List.mem_cons, List.mem_map]
    exact Or.inr ⟨x, hx, rfl⟩
  · norm_num at h

/-- without uncertainty, some agent is strictly responsible for every bad outcome -/
theorem exists_Rb_clbodm_eq_one : ∀ {T : GTree S O K}, T.noUncertainty = true → T.certain ε = false →
    (q : Path T) → q.inEvent ε → ∃ y : S.Y, Rb_clbodm ag {ag y} ε T q = 1
  | T, hnu, hε, .here, hq => by
      exfalso
      obtain ⟨o, ho, hεo⟩ := hq
      simp only [Path.outcome?, Path.subtree_here] at ho
      cases T with
      | outcome o' =>
        simp only [Option.some.injEq] at ho
        subst ho
        simp [GTree.certain, hεo] at hε
      | decision _ _ => simp at ho
      | ambiguity _ _ => simp at ho
      | chance _ _ _ => simp at ho
  | .decision y child, hnu, hε, .cons (.dec a) q, hq => by
      by_cases hc : (child a).certain ε = true
      · refine ⟨y, ?_⟩
        unfold Rb_clbodm
        rw [ite_eq_left]
        refine List.any_eq_true.2 ⟨⟨.here, .dec a⟩, List.mem_cons_self, ?_⟩
        simp [GTree.isGdec, hc, hε, Step.target]
      · obtain ⟨y', hy'⟩ := exists_Rb_clbodm_eq_one (GTree.noUncertainty_decision hnu a)
          (Bool.eq_false_iff.2 hc) q hq
        exact ⟨y', Rb_clbodm_cons_of_eq_one ag ε _ (.dec a) q hy'⟩
  | .ambiguity _ _, hnu, _, .cons (.amb _) _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, hnu, _, .cons (.chn _) _, _ => by simp [GTree.noUncertainty] at hnu

end

theorem clbodm_NRV : (clbodm K).NRV := by
  intro I O _ S ag T _ ε _ hnu hε q hq
  obtain ⟨y, hy⟩ := exists_Rb_clbodm_eq_one ag ε hnu hε q hq
  exact ⟨{ag y}, Finset.singleton_nonempty _, by
    show 0 < Rb_clbodm ag {ag y} ε T q
    rw [hy]; norm_num⟩

/-! ### Variants 2 and 4 have voids -/

section climateAgent
open Examples.ClimateAgent

theorem Rb_quwods_all_zero : ∀ G : Finset (Fin 2), (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v10 = 0 := by
  decide +kernel

theorem Rb_odquwns_all_zero : ∀ G : Finset (Fin 2), (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v10 = 0 := by
  decide +kernel

-- paper: fails, but with the printed formula for `Δμ` it would hold (see the plan, F6)
theorem quwods_not_NRV : ¬ (quwods (ownerInfos ℚ)).NRV := by
  intro h
  obtain ⟨G, -, hpos⟩ := h Sg ag T wf ε (by decide) (by decide) v10 ⟨10, rfl, by decide⟩
  have : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v10 = 0 := Rb_quwods_all_zero G
  exact absurd (this ▸ hpos) (lt_irrefl _)

theorem odquwns_not_NRV : ¬ (odquwns (ownerInfos ℚ)).NRV := by
  intro h
  obtain ⟨G, -, hpos⟩ := h Sg ag T wf ε (by decide) (by decide) v10 ⟨10, rfl, by decide⟩
  have : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v10 = 0 := Rb_odquwns_all_zero G
  exact absurd (this ▸ hpos) (lt_irrefl _)

end climateAgent

end Responsibility
