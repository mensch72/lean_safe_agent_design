import Responsibility.Results.Variant_odrsuw_g

set_option linter.unusedSectionVars false

/-!
# (NSR) and (Anon) for variants 6 and 7

(NSR) "no responsibility for a safe strategy under complete information" holds for variant
6: at an outcome allowed by a safe strategy `σ` of the group, every group decision on the
path took the action `σ` prescribes, and under complete information the per-scenario risk
of that step compares the guaranteed likelihood after the step (at most the likelihood under
`σ`, which is `0`) with the guaranteed likelihood before it (at least `0`).  Variant 7 fails
(NSR) in the (GSM) counterexample.  Both variants satisfy (Anon).

Also here: an enumeration `Path.all` of the positions of a tree, which makes universally
quantified statements about positions of concrete trees decidable.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### All positions of a tree -/

/-- all positions of a tree -/
def Path.all : (t : GTree S O K) → List (Path t)
  | .outcome _ => [.here]
  | .decision y child =>
      .here :: (S.act y).elems.flatMap fun a => (Path.all (child a)).map (.cons (.dec a))
  | .ambiguity ι child => .here :: ι.elems.flatMap fun i => (Path.all (child i)).map (.cons (.amb i))
  | .chance ι _ child => .here :: ι.elems.flatMap fun i => (Path.all (child i)).map (.cons (.chn i))

theorem Path.mem_all : ∀ {t : GTree S O K} (q : Path t), q ∈ Path.all t
  | .outcome _, .here => List.mem_singleton_self _
  | .decision _ _, .here => List.mem_cons_self
  | .ambiguity _ _, .here => List.mem_cons_self
  | .chance _ _ _, .here => List.mem_cons_self
  | .decision _ child, .cons (.dec a) q => List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, List.mem_map.2 ⟨q, Path.mem_all q, rfl⟩⟩)
  | .ambiguity _ child, .cons (.amb i) q => List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, Path.mem_all q, rfl⟩⟩)
  | .chance _ _ child, .cons (.chn i) q => List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, Path.mem_all q, rfl⟩⟩)

/-- a statement about all positions reduces to one about the enumerated positions -/
theorem Path.forall_of_all {t : GTree S O K} {P : Path t → Prop} (h : ∀ q ∈ Path.all t, P q) :
    ∀ q, P q := fun q => h q (Path.mem_all q)

instance Path.inEvent.decidable {t : GTree S O K} (ε : Event O) [DecidablePred ε] (p : Path t) :
    Decidable (p.inEvent ε) :=
  match h : p.outcome? with
  | some o => decidable_of_iff (ε o) (by simp [Path.inEvent, h])
  | none => isFalse (by simp [Path.inEvent, h])

/-! ### Paths following a strategy -/

theorem Path.follows_append (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree),
      (p.append q).follows ag G σ = (p.follows ag G σ && q.follows ag G σ)
  | _, .here, q => by
      show q.follows ag G σ = (true && q.follows ag G σ)
      simp
  | .decision y _, .cons (.dec a) p, q => by
      show ((!decide (ag y ∈ G) || decide (a = σ y)) && (p.append q).follows ag G σ) =
        (((!decide (ag y ∈ G) || decide (a = σ y)) && p.follows ag G σ) && q.follows ag G σ)
      rw [Path.follows_append ag G σ p q, Bool.and_assoc]
      rfl
  | .ambiguity _ _, .cons (.amb _) p, q => Path.follows_append ag G σ p q
  | .chance _ _ _, .cons (.chn _) p, q => Path.follows_append ag G σ p q

theorem Path.inEvent_append (ε : Event O) [DecidablePred ε] {t : GTree S O K} (p : Path t)
    (q : Path p.subtree) : (p.append q).inEvent ε ↔ q.inEvent ε := by
  unfold Path.inEvent Path.outcome?
  rw [Path.subtree_append]

/-- the prefixes of a path following a strategy follow it -/
theorem Path.follows_of_mem_prefixes (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = true →
      ∀ x ∈ q.prefixes, x.1.follows ag G σ = true
  | _, .here, _, x, hx => by simp [Path.prefixes] at hx
  | .decision _ _, .cons (.dec _) q, hf, x, hx => by
      have hf' := (Bool.and_eq_true _ _).mp hf
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · exact (Bool.and_eq_true _ _).mpr
          ⟨hf'.1, Path.follows_of_mem_prefixes ag G σ q hf'.2 x' hx'⟩
  | .ambiguity _ _, .cons (.amb _) q, hf, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · exact Path.follows_of_mem_prefixes ag G σ q hf x' hx'
  | .chance _ _ _, .cons (.chn _) q, hf, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rfl
      · exact Path.follows_of_mem_prefixes ag G σ q hf x' hx'

/-! ### Safe strategies have likelihood zero -/

section safe
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ τ : Profile S)

/-- if no outcome allowed by `σ` lies in the event, the likelihood under `σ` is zero -/
theorem like_eq_zero_of_safe : ∀ (t : GTree S O K) (r : Res t),
    (∀ q : Path t, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε) →
    like ag G ε σ τ t r = 0
  | .outcome o, _, h => by
      have h0 := h .here rfl rfl
      simp only [like]
      rw [if_neg fun ho => h0 ⟨o, rfl, ho⟩]
  | .decision y child, r, h => by
      simp only [like]
      by_cases hy : ag y ∈ G
      · rw [if_pos hy]
        exact like_eq_zero_of_safe (child (σ y)) (r (σ y)) fun q hq hf =>
          h (.cons (.dec (σ y)) q) hq ((Bool.and_eq_true _ _).mpr ⟨by simp, hf⟩)
      · rw [if_neg hy]
        exact like_eq_zero_of_safe (child (τ y)) (r (τ y)) fun q hq hf =>
          h (.cons (.dec (τ y)) q) hq ((Bool.and_eq_true _ _).mpr ⟨by simp [hy], hf⟩)
  | .ambiguity _ child, (i, r), h => by
      simp only [like]
      exact like_eq_zero_of_safe (child i) (r i) fun q hq hf =>
        h (.cons (.amb i) q) hq hf
  | .chance _ _ child, r, h => by
      simp only [like]
      refine List.sum_eq_zero ?_
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ i - rfl
      rw [like_eq_zero_of_safe (child i) (r i) fun q hq hf =>
        h (.cons (.chn i) q) hq hf, mul_zero]

theorem likeAt_eq_zero_of_safe {T : GTree S O K}
    (hsafe : ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε)
    (p : Path T) (hp : p.follows ag G σ = true) (r : Res T) : likeAt ag G ε σ τ T r p = 0 :=
  like_eq_zero_of_safe ag G ε σ τ p.subtree (r.restrict p) fun q hq hf hev =>
    hsafe (p.append q) (by rw [Path.subtree_append]; exact hq)
      (by simp [Path.follows_append, hp, hf]) ((Path.inEvent_append ε p q).2 hev)

end safe

/-! ### (NSR) for variant 6 -/

section nsr
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem List.sum_nonpos' {l : List K} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonpos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem pathSum_nonpos (Δ : (q : Path T) → Step q.subtree → K) {p : Path T}
    (hΔ : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true → Δ x.1 x.2 ≤ 0) :
    pathSum ag G T Δ p ≤ 0 := by
  unfold pathSum
  refine List.sum_nonpos' ?_
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ x hx rfl
  split_ifs with h
  · exact hΔ x hx h
  · exact le_rfl

/-- (NSR) for variant 6 under the paper's information model -/
theorem Rb_odrsuw_eq_zero_of_safe (σ : Profile S) (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε)
    (q : Path T) (hq : q.follows ag G σ = true) : Rb_odrsuw ownerInfo ag G ε T q = 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pathSum_nonpos ag G _ fun x hx hG => ?_)
    (Rb_odrsuw_nonneg ownerInfo ag G ε q)
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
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
  have hpf : x.1.follows ag G σ = true := Path.follows_of_mem_prefixes ag G σ q hq x hx
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r x.1 x.2 hs]
  unfold riskZ_odrsuw_Dec
  refine lmax_le' _ le_rfl fun p' hp' => ?_
  have hp'lab := (ownerInfo_mem_cls ag G hlab p').1 (List.mem_filter.1 hp').1
  have hpp : p' = x.1 := hU y hyG p' x.1 hp'lab hlab
  subst hpp
  refine sub_nonpos.mpr ((pmin_le _ σ).trans ?_)
  rw [ha, Function.update_eq_self, likeAt_eq_zero_of_safe ag G ε σ τ hsafe x.1 hpf r]
  exact le_pmin fun σ' => like_nonneg ag G ε σ' τ _ (hT.subtree x.1) _

end nsr

theorem odrsuw_NSR : (odrsuw (ownerInfos K)).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q _ hq
  exact Rb_odrsuw_eq_zero_of_safe ag G ε σ hT hci hsafe q hq

namespace Examples.GSMfail

/-- the safe strategy of the pair: `i` hands over, `j` chooses well -/
def σsafe : Profile Sg := ![1, 0]

theorem σsafe_safe : ∀ q : Path (T (K := ℚ)), q.subtree.isOutcome = true → q.follows ag Gij σsafe = true →
    ¬ q.inEvent ε :=
  Path.forall_of_all (by decide +kernel)

theorem complete : ∀ y, ag y ∈ Gij → (T (K := ℚ)).countLabel y ≤ 1 := by decide +kernel

end Examples.GSMfail

/-- variant 7 fails (NSR): in the (GSM) counterexample the pair has a safe strategy allowing
`o1`, but is held responsible there for the risk `i` took -/
theorem odrsuw_g_not_NSR : ¬ (odrsuw_g (ownerInfos ℚ)).NSR := by
  intro h
  have hz := h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gij Examples.GSMfail.complete Examples.GSMfail.σsafe
    Examples.GSMfail.σsafe_safe Examples.GSMfail.o1 rfl (by decide +kernel)
  have h1 := GSMfail_Rb_odrsuw_g_ij
  change 1 ≤ (odrsuw_g (ownerInfos ℚ)).Rb _ _ _ _ _ _ at h1
  rw [hz] at h1
  norm_num at h1

/-! ### (Anon) for variants 6 and 7 -/

section anon
variable {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
  {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (ε : Event O) [DecidablePred ε]
include h

theorem Path.reachable_congr_own (τ : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path t),
      Path.reachable ag G τ r q = Path.reachable ag' G' τ r q
  | _, _, .here => rfl
  | .decision y _, r, .cons (.dec a) q => by
      show ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q) =
        ((decide (ag' y ∈ G') || decide (τ y = a)) && Path.reachable ag' G' τ (r a) q)
      rw [Path.reachable_congr_own τ (r a) q, decide_eq_decide.mpr (h y)]
  | .ambiguity _ _, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachable ag G τ (r j) q) =
        (decide (i = j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_own τ (r j) q]
  | .chance _ p _, r, .cons (.chn j) q => by
      show (decide (0 < p j) && Path.reachable ag G τ (r j) q) =
        (decide (0 < p j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_own τ (r j) q]

variable {T : GTree S O K}

theorem riskZ_odrsuw_congr_own (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ_odrsuw ownerInfo ag G ε T τ r p s = riskZ_odrsuw ownerInfo ag' G' ε T τ r p s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag' G' ε τ r p s hs]
  · rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_odrsuw_eq_dec ownerInfo ag' G' ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    have hcls : (ownerInfo : InfoModel I S O K).cls T ag G p =
      (ownerInfo : InfoModel I' S O K).cls T ag' G' p := rfl
    rw [hcls, List.filter_congr fun q _ => Path.reachable_congr_own h τ r q]
    exact lmax_congr _ fun q _ => by
      rw [pmin_congr fun σ => likeAt_congr_own h ε _ τ T r q,
        pmin_congr fun σ => likeAt_congr_own h ε σ τ T r q]

theorem rho_odrsuw_congr_own (p : Path T) (s : Step p.subtree) :
    rho_odrsuw ownerInfo ag G ε T p s = rho_odrsuw ownerInfo ag' G' ε T p s :=
  pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_congr_own h ε τ r p s

theorem Rb_odrsuw_congr_own (p : Path T) : Rb_odrsuw ownerInfo ag G ε T p = Rb_odrsuw ownerInfo ag' G' ε T p := by
  unfold Rb_odrsuw
  exact pmax_congr fun τ => rmax_congr fun r =>
    (pathSum_congr ag G (fun q s _ => riskZ_odrsuw_congr_own h ε τ r q s) p).trans
      (pathSum_congr_own ag G h _ p)

theorem Rf_odrsuw_congr_own (p : Path T) : Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p :=
  lmax_congr _ fun s _ => rho_odrsuw_congr_own h ε p s

end anon

theorem odrsuw_Anon : (odrsuw (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_odrsuw_congr_own (own_iff_image ag G f hf) ε p).symm,
    (Rf_odrsuw_congr_own (own_iff_image ag G f hf) ε p).symm⟩

/-- the subgroups of the image of a group are the images of its subgroups -/
theorem Finset.exists_image_eq_of_subset_image {I I' : Type} [DecidableEq I'] {f : I → I'}
    {G : Group I} {H' : Group I'} (hH' : H' ⊆ G.image f) : ∃ H ⊆ G, H.image f = H' := by
  classical
  refine ⟨G.filter fun i => f i ∈ H', Finset.filter_subset _ _, Finset.ext fun b => ⟨?_, ?_⟩⟩
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact (Finset.mem_filter.1 ha).2
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hH' hb)
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hb⟩, rfl⟩

theorem odrsuw_g_Anon : (odrsuw_g (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  have kb : ∀ H : Group I, Rb_odrsuw ownerInfo (f ∘ ag) (H.image f) ε T p = Rb_odrsuw ownerInfo ag H ε T p :=
    fun H => (Rb_odrsuw_congr_own (own_iff_image ag H f hf) ε p).symm
  have kf : ∀ H : Group I, Rf_odrsuw ownerInfo (f ∘ ag) (H.image f) ε T p = Rf_odrsuw ownerInfo ag H ε T p :=
    fun H => (Rf_odrsuw_congr_own (own_iff_image ag H f hf) ε p).symm
  constructor
  · show Rb_odrsuw_g ownerInfo (f ∘ ag) (G.image f) ε T p = Rb_odrsuw_g ownerInfo ag G ε T p
    refine le_antisymm (Rb_odrsuw_g_le _ _ _ _ fun H' hH' => ?_) (Rb_odrsuw_g_le _ _ _ _ fun H hH => ?_)
    · obtain ⟨H, hH, rfl⟩ := Finset.exists_image_eq_of_subset_image hH'
      rw [kb H]
      exact Rb_odrsuw_le_Rb_odrsuw_g _ _ _ _ hH p
    · rw [← kb H]
      exact Rb_odrsuw_le_Rb_odrsuw_g _ _ _ _ (Finset.image_subset_image hH) p
  · show Rf_odrsuw_g ownerInfo (f ∘ ag) (G.image f) ε T p = Rf_odrsuw_g ownerInfo ag G ε T p
    refine le_antisymm (Rf_odrsuw_g_le _ _ _ _ fun H' hH' => ?_) (Rf_odrsuw_g_le _ _ _ _ fun H hH => ?_)
    · obtain ⟨H, hH, rfl⟩ := Finset.exists_image_eq_of_subset_image hH'
      rw [kf H]
      exact Rf_odrsuw_le_Rf_odrsuw_g _ _ _ _ hH p
    · rw [← kf H]
      exact Rf_odrsuw_le_Rf_odrsuw_g _ _ _ _ (Finset.image_subset_image hH) p

end Responsibility
