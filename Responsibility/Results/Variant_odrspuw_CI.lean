import Responsibility.Results.Variant_odrspuw_Inv

/-!
# Variant 6h: complete information, (MBF) and (NRV)

The group's *history* along a path is the profile that prescribes, at the label of each
decision on the path, the action taken there (`Path.histProfile`, any base profile
elsewhere).  Without absent-mindedness (well-formedness) no label repeats along a path, so the
path follows its own history and the history prescribes the action of every decision on it.

* Under complete information for the group (each of its labels occurs at most once), the class
  of a decision node of the group is the node itself; with the history of the evaluated path
  as the profile `π` of variant 6h, every decision on the path counts, and variant 6h equals
  variant 6 (`Rb_odrspuw_eq_Rb_odrsuw_of_complete`).
* (MBF): the forward value of a node is variant 6's; it is attained by a class member, whose
  history together with the node's action is a profile under which the member counts in
  variant 6h (`Rf_odrsuw_le_Rb_odrspuw`, `odrspuw_MBF`).
* (NRV): without uncertainty and with the group of all agents, the actual history makes each
  decision on the path count with its own position, which dominates the caused increase in
  guaranteed likelihood, as for variant 6 (`Rb_lbods_le_Rb_odrspuw`, `odrspuw_NRV`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### The history of a path -/

/-- the actions taken at the decisions along a path, the base profile elsewhere -/
def Path.histProfile : {t : GTree S O K} → Path t → Profile S → Profile S
  | _, .here, π₀ => π₀
  | .decision y _, .cons (.dec a) q, π₀ => Function.update (q.histProfile π₀) y a
  | .ambiguity _ _, .cons (.amb _) q, π₀ => q.histProfile π₀
  | .chance _ _ _, .cons (.chn _) q, π₀ => q.histProfile π₀

/-- `follows` depends only on the labels occurring in the tree -/
theorem Path.follows_congr_occ (ag : OwnerMap S I) (G : Group I) {σ σ' : Profile S} :
    ∀ {t : GTree S O K}, (∀ z, Occ z t → σ z = σ' z) → ∀ q : Path t,
      q.follows ag G σ = q.follows ag G σ'
  | _, _, .here => rfl
  | .decision y child, h, .cons (.dec a) q => by
      show ((!decide (ag y ∈ G) || decide (a = σ y)) && q.follows ag G σ) =
        ((!decide (ag y ∈ G) || decide (a = σ' y)) && q.follows ag G σ')
      rw [h y Occ.decision_self, Path.follows_congr_occ ag G
        (fun z hz => h z (Occ.of_step (t := .decision y child) (.dec a) hz)) q]
  | .ambiguity _ _, h, .cons (.amb i) q =>
      Path.follows_congr_occ ag G (fun z hz => h z (Occ.of_step (.amb i) hz)) q
  | .chance _ _ _, h, .cons (.chn i) q =>
      Path.follows_congr_occ ag G (fun z hz => h z (Occ.of_step (.chn i) hz)) q

/-- the label of a decision node does not occur among the decisions above it -/
theorem Path.prefix_label_ne :
    ∀ {t : GTree S O K}, t.WF → ∀ (x : Path t) {y : S.Y}, x.subtree.label? = some y →
      ∀ w ∈ x.prefixes, w.1.subtree.label? ≠ some y
  | _, _, .here, _, _, w, hw => by simp [Path.prefixes] at hw
  | .decision y₀ child, hT, .cons (.dec a) x, y, hy, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · intro he
        have he' : y₀ = y := Option.some.inj he
        subst he'
        exact (occ_iff_countLabel_ne_zero _ _).1 ⟨x, hy⟩ (hT.countLabel_child a)
      · exact Path.prefix_label_ne (hT.decision a) x hy w' hw'
  | .ambiguity _ _, hT, .cons (.amb i) x, y, hy, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne (hT.ambiguity i) x hy w' hw'
  | .chance _ _ _, hT, .cons (.chn i) x, y, hy, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne (hT.chance.2.2 i) x hy w' hw'

/-- the history keeps the base profile at labels of no decision on the path -/
theorem Path.histProfile_of_not_label (π₀ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t) {y : S.Y}, (∀ w ∈ q.prefixes, w.1.subtree.label? ≠ some y) →
      q.histProfile π₀ y = π₀ y
  | _, .here, _, _ => rfl
  | .decision y₀ _, .cons (.dec a) q, y, h => by
      have hne : y ≠ y₀ := fun e => h ⟨.here, .dec a⟩ List.mem_cons_self (by rw [e]; rfl)
      show Function.update (q.histProfile π₀) y₀ a y = π₀ y
      rw [Function.update_of_ne hne]
      exact Path.histProfile_of_not_label π₀ q fun w hw =>
        h ⟨.cons (.dec a) w.1, w.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hw))
  | .ambiguity _ _, .cons (.amb i) q, y, h =>
      Path.histProfile_of_not_label π₀ q fun w hw =>
        h ⟨.cons (.amb i) w.1, w.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hw))
  | .chance _ _ _, .cons (.chn i) q, y, h =>
      Path.histProfile_of_not_label π₀ q fun w hw =>
        h ⟨.cons (.chn i) w.1, w.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hw))

/-- a path follows its own history -/
theorem Path.follows_histProfile (ag : OwnerMap S I) (G : Group I) (π₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ q : Path t, q.follows ag G (q.histProfile π₀) = true
  | _, _, .here => rfl
  | .decision y child, hT, .cons (.dec a) q => by
      show ((!decide (ag y ∈ G) || decide (a = Function.update (q.histProfile π₀) y a y)) &&
          q.follows ag G (Function.update (q.histProfile π₀) y a)) = true
      have ih : q.follows ag G (q.histProfile π₀) = true :=
        Path.follows_histProfile ag G π₀ (hT.decision a) q
      rw [Function.update_self, Path.follows_congr_occ ag G (σ' := q.histProfile π₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (hT.countLabel_child a)) _ _) q, ih]
      simp
  | .ambiguity _ _, hT, .cons (.amb i) q => Path.follows_histProfile ag G π₀ (hT.ambiguity i) q
  | .chance _ _ _, hT, .cons (.chn i) q => Path.follows_histProfile ag G π₀ (hT.chance.2.2 i) q

/-- the history prescribes the action of every decision on the path -/
theorem Path.histProfile_at (π₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ (q : Path t) (x : Σ u : Path t, Step u.subtree), x ∈ q.prefixes →
      ∀ {y : S.Y} {a : S.Act y}, x.2.actAt = some ⟨y, a⟩ → q.histProfile π₀ y = a
  | _, _, .here, _, hx, _, _, _ => by simp [Path.prefixes] at hx
  | .decision y₀ child, hT, .cons (.dec a₀) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · have e : (⟨y₀, a₀⟩ : Σ y : S.Y, S.Act y) = ⟨y, a⟩ := Option.some.inj hs
        cases e
        exact Function.update_self _ _ _
      · have hl := Step.label_of_actAt x'.2 hs
        have hne : y ≠ y₀ := fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 ⟨x'.1, hl⟩ (hT.countLabel_child a₀)
        show Function.update (q.histProfile π₀) y₀ a₀ y = a
        rw [Function.update_of_ne hne]
        exact Path.histProfile_at π₀ (hT.decision a₀) q x' hx' hs
  | .ambiguity _ _, hT, .cons (.amb i) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hs
      · exact Path.histProfile_at π₀ (hT.ambiguity i) q x' hx' hs
  | .chance _ _ _, hT, .cons (.chn i) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hs
      · exact Path.histProfile_at π₀ (hT.chance.2.2 i) q x' hx' hs

/-! ### Complete information -/

section complete
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- under complete information for the group, variant 6h equals variant 6 -/
theorem Rb_odrspuw_eq_Rb_odrsuw_of_complete (hT : T.WF) (hc : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) : Rb_odrspuw ownerInfo ag G ε T q = Rb_odrsuw ownerInfo ag G ε T q := by
  refine le_antisymm (Rb_odrspuw_le_Rb_odrsuw ownerInfo ag G ε q) ?_
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hc
  unfold Rb_odrsuw Rb_odrspuw
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine le_trans (le_of_eq ?_) ((le_pmax _ (q.histProfile τ)).trans
    (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) q)
      τ r))
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x hx => ?_
  split_ifs with hg
  · obtain ⟨y, a, hs⟩ := Step.exists_actAt_of_isGdec hg x.2
    have hy := Step.label_of_actAt x.2 hs
    obtain ⟨y', child, hxt, hy'G⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
    have hyy : y' = y := by
      have := hy
      rw [hxt] at this
      exact Option.some.inj this
    subst hyy
    rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ _ hs, riskZ_odrspuw_eq_dec τ r _ _ _ hs]
    unfold riskZ_odrsuw_Dec riskZ_odrspuw_Dec
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Path.histProfile_at τ hT q x hx hs).symm)]
    congr 1
    refine List.filter_congr fun w hw => ?_
    have hwl := (ownerInfo_mem_cls ag G hy w).1 hw
    have hwx : w = x.1 := hU y' hy'G w x.1 hwl hy
    subst hwx
    rw [Path.follows_of_mem_prefixes ag G _ q (Path.follows_histProfile ag G τ hT q) x hx]
    simp
  · rfl

end complete

/-! ### (MBF) and (NRV) -/

section mbf
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- (MBF) for variant 6h: the forward value is attained by a class member whose history,
with the node's action, is a profile under which the member counts -/
theorem Rf_odrsuw_le_Rb_odrspuw (hT : T.WF) (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ Rf_odrsuw ownerInfo ag G ε T p ≤ Rb_odrspuw ownerInfo ag G ε T (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_odrsuw ownerInfo ag G ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold Rf_odrsuw stepMax
  rw [hmax]
  unfold rho_odrsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw ownerInfo ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw ownerInfo ag G ε T τ r p s
  rw [hτ, hr]
  obtain ⟨y, a, hs⟩ := Step.exists_actAt_of_isGdec hp s
  have hy := Step.label_of_actAt s hs
  -- a profile under which the maximising class member counts
  have key : ∃ π : Profile S, riskZ_odrsuw ownerInfo ag G ε T τ r p s ≤
      riskZ_odrspuw ownerInfo ag G ε T τ r π p s := by
    rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    by_cases hne : ((ownerInfo : InfoModel I S O K).cls T ag G p).filter
        (fun q => Path.reachable ag G τ r q) = []
    · refine ⟨S.defaultProfile, ?_⟩
      rw [hne]
      exact riskZ_odrspuw_nonneg ownerInfo ag G ε τ r _ p s
    · obtain ⟨x, hx, hxv⟩ := exists_lmax_eq (fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q)) hne
      obtain ⟨hxm, hxr⟩ := List.mem_filter.1 hx
      have hxl := (ownerInfo_mem_cls ag G hy x).1 hxm
      let π := x.histProfile (Function.update S.defaultProfile y a)
      have hπ : π y = a := by
        show x.histProfile _ y = a
        rw [Path.histProfile_of_not_label _ x (Path.prefix_label_ne hT x hxl)]
        exact Function.update_self _ _ _
      refine ⟨π, ?_⟩
      rw [riskZ_odrspuw_eq_dec τ r π p s hs, hxv]
      unfold riskZ_odrspuw_Dec
      rw [ite_eq_left_of_eq_true _ _ (eq_true hπ.symm)]
      refine le_lmax _ (List.mem_filter.2 ⟨hxm, ?_⟩)
      rw [hxr, Path.follows_histProfile ag G _ hT x]
      rfl
  obtain ⟨π, hπ⟩ := key
  unfold Rb_odrspuw
  refine hπ.trans (le_trans ?_ ((le_pmax _ π).trans
    (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π)
      (p.append (.cons s (Path.followTo (s.profile S.defaultProfile) s.target)))) τ r)))
  exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_odrspuw_nonneg ownerInfo ag G ε τ r π q s) _
    (Path.mem_prefixes_append_cons p s _) hp

/-- without uncertainty and with the full group, the risk of variant 6h at a decision on the
path, under the path's history, dominates the caused increase in guaranteed likelihood -/
theorem dgamma_le_riskZ_odrspuw (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (τ : Profile S) (r : Res T) (π : Profile S) (q : Path T)
    (s : Step q.subtree) (hs : s.isDec = true)
    (hπ : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → π y = a)
    (hf : q.follows ag G π = true) :
    dgamma ag G ε T q s ≤ riskZ_odrspuw ownerInfo ag G ε T τ r π q s := by
  cases h : s.actAt with
  | none => exact absurd ((Step.actAt_eq_none_iff s).1 h) (by simp [hs])
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_odrspuw_eq_dec τ r π q s h]
    unfold riskZ_odrspuw_Dec
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hπ y a h).symm)]
    calc dgamma ag G ε T q s
        = (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q) := by
          rw [pmin_update_eq_gammaT ag G ε hT hnu hall _ _ q s h, pmin_eq_gammaT ag G ε hnu hall]
          rfl
      _ ≤ _ := by
          refine le_lmax _ (List.mem_filter.2 ⟨(ownerInfo : InfoModel I S O K).self_mem T ag G q, ?_⟩)
          rw [Path.reachable_of_noUncertainty ag G hall τ hnu r q, hf]
          rfl

theorem Rb_lbods_le_Rb_odrspuw (hT : T.WF) (hnu : T.noUncertainty = true)
    (hall : ∀ y, ag y ∈ G) (q : Path T) : Rb_lbods ag G ε T q ≤ Rb_odrspuw ownerInfo ag G ε T q := by
  unfold Rb_odrspuw
  refine le_trans ?_ ((le_pmax _ (q.histProfile S.defaultProfile)).trans
    (le_pmax_rmax (fun τ r => pmax fun π => pathSum ag G T (riskZ_odrspuw ownerInfo ag G ε T τ r π) q)
      S.defaultProfile (Res.default T)))
  unfold Rb_lbods pathSum
  refine List.sum_le_sum fun x hxm => ?_
  split_ifs with hg
  · exact dgamma_le_riskZ_odrspuw ag G ε hT hnu hall _ _ _ x.1 x.2 (Step.isDec_of_isGdec hg x.2)
      (fun y a hs => Path.histProfile_at _ hT q x hxm hs)
      (Path.follows_of_mem_prefixes ag G _ q (Path.follows_histProfile ag G _ hT q) x hxm)
  · exact le_rfl

end mbf

/-- variant 6h satisfies (MBF) -/
theorem odrspuw_MBF : (odrspuw (ownerInfos K)).MBF := fun _ ag _ hT ε _ G p hp =>
  Rf_odrsuw_le_Rb_odrspuw ag G ε hT p hp

/-- variant 6h satisfies (NRV) -/
theorem odrspuw_NRV : (odrspuw (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, ?_⟩
  show 0 < Rb_odrspuw ownerInfo ag (allAgents ag S) ε T q
  calc (0 : K) < 1 := by norm_num
    _ = Rb_lbods ag (allAgents ag S) ε T q := (Rb_lbods_allAgents ag ε hT hnu hε q hq).symm
    _ ≤ Rb_odrspuw ownerInfo ag (allAgents ag S) ε T q :=
        Rb_lbods_le_Rb_odrspuw ag _ ε hT hnu (mem_allAgents ag) q

end Responsibility
