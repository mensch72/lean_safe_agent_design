import Responsibility.Results.Cap

/-!
# odrsuw.t satisfies (AMF) and (AMFf); so does odrsuw.tv

eodpsuw.t fails (AMF) by atom splitting (`eodpsuw_t_not_AMF`): removing a possibility can split an
atom, and the atom closure gains a union whose value is larger.  For odrsuw.t the gain cannot
happen.  At a node `q` of label `y`, forward responsibility of variant 6 is antitone in the
fictitious group (`Rf_odrsuw_le_sub`, the argument of `Rf_odrsuw_le_single` in `Results/FCS.lean`, which
the library does not import, for a subgroup instead of a single label), so among the unions of atoms containing `y` the atom of
`y` itself gives the maximum.  A removal (AMF) only removes nested pairs
(`AMF_nestPairs_sub`), so the new atom `A'` of `y` lies in the old atom `A`.  A label of
`A \ A'` has the owner of `y` and is not nested with `y` in the new tree, i.e. it occurs neither
above nor below any node of label `y`; variant 6's value at `q` only reads the membership of
the labels above and below the nodes of `y`'s information set (`Rf_odrsuw_congr_near`), so the value
for `A'` equals the value for `A` in the new tree, and variant 6's own (AMF) (`odrsuw_AMF`)
compares it with the old value for `A`:

  `R7a_f(T', q) = R6_f(A', T', q) = R6_f(A, T', q) ≤ R6_f(A, T, q) ≤ R7a_f(T, q)`.

Results: `odrsuw_t_AMF`, `odrsuw_t_AMFf`, `odrsuw_tv_AMF`, `odrsuw_tv_AMFf` (prototype p✓ before).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### (AMF) removals keep labels and nested pairs -/

theorem AMF_decLabels_sub : ∀ {T T' : GTree S O K}, Ctx (SigHom.id S) Responsibility.AMF T T' →
    ∀ z ∈ T'.decLabels, z ∈ T.decLabels
  | _, _, .outcome _, _, hz => hz
  | _, _, .here l, z, hz => by
      cases l with
      | remove ι child =>
        obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
        exact GTree.mem_decLabels_ambiguity.2 ⟨some i, hi⟩
  | _, _, .decision y h, z, hz => by
      rcases GTree.mem_decLabels_decision.1 hz with e | ⟨a, ha⟩
      · exact GTree.mem_decLabels_decision.2 (Or.inl e)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, AMF_decLabels_sub (h a) z ha⟩)
  | _, _, .ambiguity ι h, z, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
      exact GTree.mem_decLabels_ambiguity.2 ⟨i, AMF_decLabels_sub (h i) z hi⟩
  | _, _, .chance ι p h, z, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
      exact GTree.mem_decLabels_chance.2 ⟨i, AMF_decLabels_sub (h i) z hi⟩

theorem AMF_nestPairs_sub : ∀ {T T' : GTree S O K}, Ctx (SigHom.id S) Responsibility.AMF T T' →
    ∀ u v : S.Y, (u, v) ∈ T'.nestPairs → (u, v) ∈ T.nestPairs
  | _, _, .outcome _, _, _, hz => hz
  | _, _, .here l, u, v, hz => by
      cases l with
      | remove ι child =>
        obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
        exact GTree.mem_nestPairs_ambiguity.2 ⟨some i, hi⟩
  | _, _, .decision y h, u, v, hz => by
      obtain ⟨a, ha⟩ := GTree.mem_nestPairs_decision.1 hz
      rcases ha with ⟨e, hv⟩ | hp
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨e, AMF_decLabels_sub (h a) v hv⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inr (AMF_nestPairs_sub (h a) u v hp)⟩
  | _, _, .ambiguity ι h, u, v, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, AMF_nestPairs_sub (h i) u v hi⟩
  | _, _, .chance ι p h, u, v, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
      exact GTree.mem_nestPairs_chance.2 ⟨i, AMF_nestPairs_sub (h i) u v hi⟩

theorem GTree.exists_decision_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) :
    ∃ child : S.Act y → GTree S O K, t = .decision y child := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨child, rfl⟩
  | _ => simp [GTree.label?] at h

/-! ### Helpers copied from `Results/FCS.lean` (not imported by the library), namespace
`GapsB` -/

namespace GapsB

section helpers
variable {I : Type} [DecidableEq I]

/-- no label occurring below a position is the label of a decision above it -/
theorem Path.prefix_label_ne_occ :
    ∀ {t : GTree S O K}, t.WF → ∀ (x : Path t) {z : S.Y}, Occ z x.subtree →
      ∀ w ∈ x.prefixes, w.1.subtree.label? ≠ some z
  | _, _, .here, _, _, w, hw => by simp [Path.prefixes] at hw
  | .decision y₀ child, hT, .cons (.dec a) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · intro he
        have he' : y₀ = z := Option.some.inj he
        subst he'
        exact (occ_iff_countLabel_ne_zero _ _).1 (Occ.of_path x hz) (hT.countLabel_child a)
      · exact Path.prefix_label_ne_occ (hT.decision a) x hz w' hw'
  | .ambiguity _ _, hT, .cons (.amb i) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne_occ (hT.ambiguity i) x hz w' hw'
  | .chance _ _ _, hT, .cons (.chn i) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne_occ (hT.chance.2.2 i) x hz w' hw'

/-- a position reachable for some group stays reachable, for any group, when the others play
its history -/
theorem Path.reachable_histProfile {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag' : OwnerMap S I') (G' : Group I') (τ π₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (q : Path t), Path.reachable ag G τ r q = true →
      Path.reachable ag' G' (q.histProfile π₀) r q = true
  | _, _, _, .here, _ => rfl
  | .decision y child, hT, r, .cons (.dec a) q, h => by
      have h2 : Path.reachable ag G τ (r a) q = true := by
        simp only [Path.reachable, Bool.and_eq_true] at h
        exact h.2
      have ih := Path.reachable_histProfile ag G ag' G' τ π₀ (hT.decision a) (r a) q h2
      show ((decide (ag' y ∈ G') || decide (Function.update (q.histProfile π₀) y a y = a)) &&
          Path.reachable ag' G' (Function.update (q.histProfile π₀) y a) (r a) q) = true
      rw [Function.update_self, Path.reachable_congr_labels ag' G' (τ' := q.histProfile π₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (hT.countLabel_child a)) _ _) (r a) q]
      simp only [decide_true, Bool.or_true, Bool.true_and]
      exact ih
  | .ambiguity _ _, hT, (i, r), .cons (.amb j) q, h => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_histProfile ag G ag' G' τ π₀ (hT.ambiguity j) (r j) q h.2⟩
  | .chance _ _ _, hT, r, .cons (.chn j) q, h => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_histProfile ag G ag' G' τ π₀ (hT.chance.2.2 j) (r j) q h.2⟩

theorem combine_of_mem (ag : OwnerMap S I) (G : Group I) (σ τ : Profile S) {z : S.Y} (h : ag z ∈ G) :
    combine ag G σ τ z = σ z := by simp [combine, h]

theorem combine_of_not_mem (ag : OwnerMap S I) (G : Group I) (σ τ : Profile S) {z : S.Y}
    (h : ag z ∉ G) : combine ag G σ τ z = τ z := by simp [combine, h]

/-- likelihoods agree when the combined profiles agree on the labels of the subtree -/
theorem like_congr_combine {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag' : OwnerMap S I') (G' : Group I') (ε : Event O) [DecidablePred ε] {σ τ σ' τ' : Profile S}
    (t : GTree S O K) (h : ∀ z, Occ z t → combine ag G σ τ z = combine ag' G' σ' τ' z)
    (r : Res t) : like ag G ε σ τ t r = like ag' G' ε σ' τ' t r := by
  rw [like_combine ag G ε σ τ t r, like_combine ag' G' ε σ' τ' t r,
    like_congr_own (ag := ag) (ag' := ag') (G := ∅) (G' := ∅) (fun _ => by simp) ε σ _ t r,
    like_empty_group ag' ε σ σ' _ t r]
  exact like_congr_labels ag' ∅ ε t (fun z hz => ⟨rfl, h z hz⟩) r

theorem rho_odrsuw_Dec_nonneg (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (p : Path T) (y : S.Y) (a : S.Act y) :
    0 ≤ rho_odrsuw_Dec IM ag G ε p y a :=
  (lmax_nonneg' _ fun q _ =>
      shortfall_nonneg ag G ε y a S.defaultProfile (Res.default T) q).trans
    (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec IM ag G ε τ r p y a) S.defaultProfile (Res.default T))

end helpers

end GapsB

/-! ### Variant 6 only sees the membership of labels near the information set -/

section near
variable {I I' : Type} [DecidableEq I] [DecidableEq I'] {ag : OwnerMap S I} {G : Group I}
  {ag' : OwnerMap S I'} {G' : Group I'}

/-- reachability only reads the membership of the labels along the path -/
theorem Path.reachable_congr_along (τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    (∀ z ∈ q.decLabelsAlong, (ag z ∈ G ↔ ag' z ∈ G')) →
      Path.reachable ag G τ r q = Path.reachable ag' G' τ r q
  | _, _, .here, _ => rfl
  | .decision y _, r, .cons (.dec a) q, h => by
      show ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q) =
        ((decide (ag' y ∈ G') || decide (τ y = a)) && Path.reachable ag' G' τ (r a) q)
      rw [Path.reachable_congr_along τ (r a) q (fun z hz => h z (List.mem_cons_of_mem _ hz)),
        decide_eq_decide.mpr (h y List.mem_cons_self)]
  | .ambiguity _ _, (i, r), .cons (.amb j) q, h => by
      show (decide (i = j) && Path.reachable ag G τ (r j) q) =
        (decide (i = j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_along τ (r j) q h]
  | .chance _ p _, r, .cons (.chn j) q, h => by
      show (decide (0 < p j) && Path.reachable ag G τ (r j) q) =
        (decide (0 < p j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_along τ (r j) q h]

/-- **locality**: variant 6's forward responsibility at a node of label `y` only reads the
membership of the labels above and below the nodes of label `y` -/
theorem Rf_odrsuw_congr_near (ε : Event O) [DecidablePred ε] {T : GTree S O K} {p : Path T} {y : S.Y}
    (hp : p.subtree.label? = some y)
    (h : ∀ q : Path T, q.subtree.label? = some y →
      ∀ z, (z ∈ q.decLabelsAlong ∨ z ∈ q.subtree.decLabels) → (ag z ∈ G ↔ ag' z ∈ G')) :
    Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, Rf_odrsuw_eq_lmax ownerInfo ag' G' ε p hp]
  refine lmax_congr _ fun a _ => ?_
  unfold rho_odrsuw_Dec riskZ_odrsuw_Dec
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  have hcls : (ownerInfo : InfoModel I S O K).cls T ag G p =
      (ownerInfo : InfoModel I' S O K).cls T ag' G' p := rfl
  have hq : ∀ q ∈ (ownerInfo : InfoModel I' S O K).cls T ag' G' p, q.subtree.label? = some y := by
    intro q hq
    rcases (mem_ownerInfo_cls_iff ag' G' p q).1 hq with rfl | ⟨z, hz1, hz2⟩
    · exact hp
    · rw [hp] at hz1
      cases hz1
      exact hz2
  rw [hcls, List.filter_congr fun q hq' =>
    Path.reachable_congr_along τ r q fun z hz => h q (hq q hq') z (Or.inl hz)]
  refine lmax_congr _ fun q hq' => ?_
  have hq2 := hq q (List.mem_of_mem_filter hq')
  have hl : ∀ σ : Profile S, likeAt ag G ε σ τ T r q = likeAt ag' G' ε σ τ T r q := fun σ =>
    GapsB.like_congr_combine ag G ag' G' ε q.subtree (fun z ⟨x, hx⟩ => by
      have hm := h q hq2 z (Or.inr (GTree.mem_decLabels_of_label x hx))
      by_cases hz : ag z ∈ G
      · rw [GapsB.combine_of_mem ag G _ _ hz, GapsB.combine_of_mem ag' G' _ _ (hm.1 hz)]
      · rw [GapsB.combine_of_not_mem ag G _ _ hz,
          GapsB.combine_of_not_mem ag' G' _ _ (fun h' => hz (hm.2 h'))]) (r.restrict q)
  rw [pmin_congr fun σ => hl (Function.update σ y a), pmin_congr hl]

end near

/-! ### Variant 6 is antitone in the group at a node of the group -/

section anti
variable {I : Type} [DecidableEq I]

open GapsB

/-- the shortfall of committing to `a` at `y` for a group never exceeds that for a subgroup
owning `y`, in a scenario that keeps the position reachable (the generalisation of
`FCS.shortfall_le_single`, `Results/FCS.lean`) -/
theorem shortfall_le_sub {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag₁ : OwnerMap S I') (G₁ : Group I') (ε : Event O) [DecidablePred ε] {T : GTree S O K}
    (hT : T.WF) {y : S.Y} (hy₁ : ag₁ y ∈ G₁) (hsub : ∀ z, ag₁ z ∈ G₁ → ag z ∈ G) (a : S.Act y)
    (τ : Profile S) (r : Res T) (q : Path T) :
    ∃ τ₁ : Profile S, (Path.reachable ag G τ r q = true → Path.reachable ag₁ G₁ τ₁ r q = true) ∧
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) ≤
        (pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a) τ₁ T r q) -
          (pmin fun σ => likeAt ag₁ G₁ ε σ τ₁ T r q) := by
  have hy : ag y ∈ G := hsub y hy₁
  obtain ⟨σ₀, hσ₀⟩ := exists_pmin_eq fun σ => likeAt ag G ε σ τ T r q
  refine ⟨q.histProfile (combine ag G σ₀ τ),
    fun h => Path.reachable_histProfile ag G ag₁ G₁ τ _ hT r q h, ?_⟩
  have hocc : ∀ z, Occ z q.subtree →
      q.histProfile (combine ag G σ₀ τ) z = combine ag G σ₀ τ z := fun z hz =>
    Path.histProfile_of_not_label _ q (Path.prefix_label_ne_occ hT q hz)
  have h1 : (pmin fun σ => likeAt ag₁ G₁ ε σ (q.histProfile (combine ag G σ₀ τ)) T r q) ≤
      likeAt ag G ε σ₀ τ T r q := by
    refine (pmin_le _ (combine ag G σ₀ τ)).trans (le_of_eq ?_)
    refine like_congr_combine ag₁ G₁ ag G ε _ (fun z hz => ?_) _
    by_cases hz1 : ag₁ z ∈ G₁
    · rw [combine_of_mem ag₁ G₁ _ _ hz1]
    · rw [combine_of_not_mem ag₁ G₁ _ _ hz1, hocc z hz]
  have h2 : (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) ≤
      pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a)
        (q.histProfile (combine ag G σ₀ τ)) T r q := by
    refine le_pmin fun σ => (pmin_le _ (fun z => if ag₁ z ∈ G₁ then σ z else σ₀ z)).trans
      (le_of_eq ?_)
    refine like_congr_combine ag G ag₁ G₁ ε _ (fun z hz => ?_) _
    by_cases hzy : z = y
    · subst hzy
      rw [combine_of_mem ag G _ _ hy, combine_of_mem ag₁ G₁ _ _ hy₁,
        Function.update_self, Function.update_self]
    · by_cases hz1 : ag₁ z ∈ G₁
      · rw [combine_of_mem ag G _ _ (hsub z hz1), combine_of_mem ag₁ G₁ _ _ hz1,
          Function.update_of_ne hzy, Function.update_of_ne hzy, ite_eq_left_of_eq_true _ _ (eq_true hz1)]
      · rw [combine_of_not_mem ag₁ G₁ _ _ hz1, hocc z hz]
        by_cases hz : ag z ∈ G
        · rw [combine_of_mem ag G _ _ hz, combine_of_mem ag G _ _ hz, Function.update_of_ne hzy,
            ite_eq_right_of_eq_false _ _ (eq_false hz1)]
        · rw [combine_of_not_mem ag G _ _ hz, combine_of_not_mem ag G _ _ hz]
  rw [hσ₀]
  linarith

/-- **antitonicity**: variant 6 at a node of a subgroup is at least its value for the group -/
theorem Rf_odrsuw_le_sub {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag₁ : OwnerMap S I') (G₁ : Group I') (ε : Event O) [DecidablePred ε] {T : GTree S O K}
    (hT : T.WF) {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y) (hy₁ : ag₁ y ∈ G₁)
    (hsub : ∀ z, ag₁ z ∈ G₁ → ag z ∈ G) :
    Rf_odrsuw ownerInfo ag G ε T p ≤ Rf_odrsuw ownerInfo ag₁ G₁ ε T p := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, Rf_odrsuw_eq_lmax ownerInfo ag₁ G₁ ε p hp]
  refine lmax_mono _ (Ix.elems_ne_nil _) fun a _ => ?_
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine lmax_le' _ (rho_odrsuw_Dec_nonneg ownerInfo ag₁ G₁ ε p y a) fun q hq => ?_
  rw [List.mem_filter] at hq
  obtain ⟨τ₁, hreach, hle⟩ := shortfall_le_sub ag G ag₁ G₁ ε hT hy₁ hsub a τ r q
  refine hle.trans ?_
  refine le_trans ?_ (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag₁ G₁ ε τ r p y a) τ₁ r)
  exact le_lmax (fun q => (pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a) τ₁ T r q) -
      (pmin fun σ => likeAt ag₁ G₁ ε σ τ₁ T r q)) (List.mem_filter.2 ⟨hq.1, hreach hq.2⟩)

end anti

/-! ### Atoms belong to one agent -/

section atoms
variable {I : Type} [DecidableEq I]

theorem atomOf_same_agent (ag : OwnerMap S I) (T : GTree S O K) (G : Group I) {y z : S.Y}
    (hy : y ∈ labelsOf ag G) (hz : z ∈ atomOf ag T G y) : ag z = ag y := by
  have hM : (labelsOf ag G).filter (fun w => ag w = ag y) ∈ atomSets ag T G := by
    refine mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr _ he => ?_⟩
    simp only [Finset.mem_filter, mem_labelsOf, he]
  have := atomOf_subset hM (Finset.mem_filter.2 ⟨hy, rfl⟩) hz
  exact (Finset.mem_filter.1 this).2

end atoms

/-! ### (AMF) for odrsuw.t -/

/-- **odrsuw.t satisfies (AMF)** -/
theorem odrsuw_t_AMF : (odrsuw_t K).AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  obtain ⟨y, hy⟩ : ∃ y, q.subtree.label? = some y := by
    cases e : q.subtree with
    | decision y _ => exact ⟨y, rfl⟩
    | _ => rw [e] at hq; simp [GTree.isDecision] at hq
  have h0 : 0 ≤ (odrsuw_t K).Rf S ag T ε G (h.back AMF.bk q) :=
    (Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      ((odrsuw (ownerInfos K)).le_atomClosure_Rf ag T ε (empty_mem_atomSets ag T G) _)
  refine (odrsuw (ownerInfos K)).atomClosure_Rf_le ag T' ε fun M hM => ?_
  show Rf_odrsuw ownerInfo (agFict ag M) {none} ε T' q ≤ (odrsuw_t K).Rf S ag T ε G (h.back AMF.bk q)
  by_cases hyM : y ∈ M
  swap
  · rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo (agFict ag M) {none} ε q fun z hz hzM => by
      rw [hy, Option.some.injEq] at hz
      subst hz
      exact hyM ((agFict_mem_iff ag M _).1 hzM)]
    exact h0
  have hyL : y ∈ labelsOf ag G := (mem_atomSets.1 hM).1 hyM
  -- the old atom of `y` is a union of atoms of the new tree
  have hA_T' : atomOf ag T G y ∈ atomSets ag T' G :=
    mem_atomSets.2 ⟨atomOf_subset_labelsOf y, fun pr hpr he =>
      (mem_atomSets.1 (atomOf_mem_atomSets (ag := ag) (T := T) (G := G) y)).2 pr
        (AMF_nestPairs_sub h pr.1 pr.2 hpr) he⟩
  have hA'A : atomOf ag T' G y ⊆ atomOf ag T G y := atomOf_subset hA_T' (self_mem_atomOf hyL)
  have hA'M : atomOf ag T' G y ⊆ M := atomOf_subset hM hyM
  have hyA' : y ∈ atomOf ag T' G y := self_mem_atomOf hyL
  -- step 1: antitonicity
  have s1 : Rf_odrsuw ownerInfo (agFict ag M) {none} ε T' q ≤
      Rf_odrsuw ownerInfo (agFict ag (atomOf ag T' G y)) {none} ε T' q :=
    Rf_odrsuw_le_sub (agFict ag M) {none} (agFict ag (atomOf ag T' G y)) {none} ε hT' hy
      ((agFict_mem_iff ag _ y).2 hyA')
      fun z hz => (agFict_mem_iff ag M z).2 (hA'M ((agFict_mem_iff ag _ z).1 hz))
  -- step 2: locality
  have hcl' := (mem_atomSets.1 (atomOf_mem_atomSets (ag := ag) (T := T') (G := G) y)).2
  have s2 : Rf_odrsuw ownerInfo (agFict ag (atomOf ag T' G y)) {none} ε T' q =
      Rf_odrsuw ownerInfo (agFict ag (atomOf ag T G y)) {none} ε T' q := by
    refine Rf_odrsuw_congr_near ε hy fun x hx z hz => ?_
    rw [agFict_mem_iff, agFict_mem_iff]
    refine ⟨fun h' => hA'A h', fun hzA => ?_⟩
    by_cases hzy : z = y
    · rw [hzy]; exact hyA'
    have hag : ag z = ag y := atomOf_same_agent ag T G hyL hzA
    obtain ⟨child, hxc⟩ := GTree.exists_decision_of_label hx
    rcases hz with hz | hz
    · -- `z` above a node of label `y`
      have hyx : y ∈ x.subtree.decLabels := by
        rw [hxc]; exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
      have hpr := Path.decLabelsAlong_nested x hz hyx
      exact (hcl' (z, y) hpr hag).2 hyA'
    · -- `z` below a node of label `y`
      rw [hxc] at hz
      rcases GTree.mem_decLabels_decision.1 hz with e | ⟨a, ha⟩
      · exact absurd e hzy
      have hpr : (y, z) ∈ x.subtree.nestPairs := by
        rw [hxc]; exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨rfl, ha⟩⟩
      exact (hcl' (y, z) (GTree.nestPairs_subtree x hpr) hag.symm).1 hyA'
  -- step 3: variant 6's (AMF)
  have s3 := odrsuw_AMF S (agFict ag (atomOf ag T G y)) hT hT' h ε {none} q hq
  -- step 4: the old atom is a union of atoms of the old tree
  have s4 := (odrsuw (ownerInfos K)).le_atomClosure_Rf ag T ε
    (atomOf_mem_atomSets (ag := ag) (T := T) (G := G) y) (h.back AMF.bk q)
  exact s1.trans (s2.le.trans (s3.trans s4))

theorem odrsuw_t_AMFf : (odrsuw_t K).AMFf := (odrsuw_t K).AMFf_of_AMF odrsuw_t_AMF

/-- **odrsuw.tv satisfies (AMF)** -/
theorem odrsuw_tv_AMF : (odrsuw_tv K).AMF := (odrsuw_t K).map_AMF _ RF.cap_mono odrsuw_t_AMF
theorem odrsuw_tv_AMFf : (odrsuw_tv K).AMFf := (odrsuw_tv K).AMFf_of_AMF odrsuw_tv_AMF

end Responsibility
