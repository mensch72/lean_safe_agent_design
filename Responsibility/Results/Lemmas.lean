import Responsibility.Axioms.Paradigmatic

set_option linter.unusedSectionVars false

/-!
# General lemmas about likelihoods, values and path sums

Infrastructure for the general theorems of Table 1 and Proposition 2:

* `like_congr_own`: likelihoods depend on the agent assignment and the group only through
  which labels are owned by the group (used for (Anon), (IGC));
* `like_combine`: the group and the others' profiles can be combined into a single one, so
  `γ` does not depend on the group at all (`gammaT_eq_full`, `gammaT_group_indep`);
* `like_update_of_countLabel_eq_zero`: updating a profile at a label absent from a subtree
  does not change the likelihood there (no absent-mindedness);
* `dgammaT_nonneg`: `Δγ ≥ 0` at decision steps of well-formed trees;
* algebra of `pathSum`: nonnegativity, monotonicity in the group, restriction to decision
  prefixes (for (BIL)), concatenation, telescoping;
* `Path.followTo`: an outcome position below any node that follows a given profile.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Ownership -/

theorem like_congr_own {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'}
    {G : Group I} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
    (ε : Event O) [DecidablePred ε] (σ τ : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), like ag G ε σ τ t r = like ag' G' ε σ τ t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      by_cases hy : ag y ∈ G
      · have hy' : ag' y ∈ G' := (h y).1 hy
        simp only [like]
        rw [if_pos hy, if_pos hy']
        exact like_congr_own h ε σ τ (child (σ y)) (r (σ y))
      · have hy' : ag' y ∉ G' := fun hy' => hy ((h y).2 hy')
        simp only [like]
        rw [if_neg hy, if_neg hy']
        exact like_congr_own h ε σ τ (child (τ y)) (r (τ y))
  | .ambiguity ι child, (i, r) => by
      simp only [like]
      exact like_congr_own h ε σ τ (child i) (r i)
  | .chance ι p child, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_congr_own h ε σ τ (child i) (r i)]

theorem likeAt_congr_own {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'}
    {G : Group I} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
    (ε : Event O) [DecidablePred ε] (σ τ : Profile S) (T : GTree S O K) (r : Res T) (q : Path T) :
    likeAt ag G ε σ τ T r q = likeAt ag' G' ε σ τ T r q :=
  like_congr_own h ε σ τ _ _

theorem GTree.isGdec_congr_own {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'}
    {G : Group I} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (t : GTree S O K) :
    t.isGdec ag G = t.isGdec ag' G' := by
  cases t <;> simp [GTree.isGdec, h]

/-- a family of information models that depends on the agent assignment and the group only
through which labels belong to the group -/
def InfoModels.OwnOnly (IM : InfoModels K) : Prop :=
  ∀ {I I' : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (O : Type) (T : GTree S O K)
    (ag : OwnerMap S I) (ag' : OwnerMap S I') (G : Group I) (G' : Group I'),
    (∀ y, ag y ∈ G ↔ ag' y ∈ G') → ∀ p, (IM S O).cls T ag G p = (IM S O).cls T ag' G' p

theorem ownerInfos_ownOnly : InfoModels.OwnOnly (ownerInfos K) := fun _ _ _ _ _ _ _ _ _ => rfl

theorem Path.gHist_congr_own {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'}
    {G : Group I} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') :
    ∀ {t : GTree S O K} (p : Path t), p.gHist ag G = p.gHist ag' G'
  | _, .here => rfl
  | .decision y _, .cons (.dec a) p => by
      simp only [Path.gHist]
      rw [Path.gHist_congr_own h p]
      by_cases hy : ag y ∈ G
      · rw [if_pos hy, if_pos ((h y).1 hy)]
      · rw [if_neg hy, if_neg (fun hy' => hy ((h y).2 hy'))]
  | .ambiguity _ _, .cons (.amb _) p => Path.gHist_congr_own h p
  | .chance _ _ _, .cons (.chn _) p => Path.gHist_congr_own h p

theorem groupRecalls_ownOnly : InfoModels.OwnOnly (groupRecalls K) := by
  intro I I' _ _ S O T ag ag' G G' h p
  simp only [groupRecalls, groupRecall]
  congr 1
  apply List.filter_congr
  intro q _
  rw [Path.gHist_congr_own h q, Path.gHist_congr_own h p]

/-! ### Combining the two profiles -/

/-- the profile that plays `σ` in the group's information sets and `τ` elsewhere -/
def combine (ag : OwnerMap S I) (G : Group I) (σ τ : Profile S) : Profile S :=
  fun y => if ag y ∈ G then σ y else τ y

/-- the likelihood only depends on the combined profile -/
theorem like_combine (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    (σ τ : Profile S) : ∀ (t : GTree S O K) (r : Res t),
    like ag G ε σ τ t r = like ag ∅ ε σ (combine ag G σ τ) t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      simp only [like, combine]
      exact like_combine ag G ε σ τ (child _) (r _)
  | .ambiguity ι child, (i, r) => by
      simp only [like]
      exact like_combine ag G ε σ τ (child i) (r i)
  | .chance ι p child, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_combine ag G ε σ τ (child i) (r i)]

@[simp] theorem combine_self (ag : OwnerMap S I) (G : Group I) (c : Profile S) :
    combine ag G c c = c := by
  funext y; simp [combine]

/-- with an empty group the first profile is irrelevant -/
theorem like_empty_group (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] (σ σ' τ : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), like ag ∅ ε σ τ t r = like ag ∅ ε σ' τ t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      simp only [like, Finset.notMem_empty, if_false]
      exact like_empty_group ag ε σ σ' τ (child _) (r _)
  | .ambiguity ι child, (i, r) => by
      simp only [like]
      exact like_empty_group ag ε σ σ' τ (child i) (r i)
  | .chance ι p child, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_empty_group ag ε σ σ' τ (child i) (r i)]

/-- `γ` as a minimum over single (combined) profiles -/
theorem gammaT_eq_full (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    (t : GTree S O K) :
    gammaT ag G ε t = pmin fun c => rmin t fun r => like ag ∅ ε c c t r := by
  apply le_antisymm
  · refine le_pmin fun c => le_rmin fun r => ?_
    calc gammaT ag G ε t ≤ pmin fun τ => rmin t fun r => like ag G ε c τ t r := pmin_le _ c
      _ ≤ rmin t fun r => like ag G ε c c t r := pmin_le _ c
      _ ≤ like ag G ε c c t r := rmin_le _ r
      _ = like ag ∅ ε c c t r := by rw [like_combine, combine_self]
  · obtain ⟨σ, h1⟩ := exists_pmin_eq (fun σ => pmin fun τ => rmin t fun r => like ag G ε σ τ t r)
    obtain ⟨τ, h2⟩ := exists_pmin_eq (fun τ => rmin t fun r => like ag G ε σ τ t r)
    obtain ⟨r, h3⟩ := exists_rmin_eq (fun r => like ag G ε σ τ t r)
    unfold gammaT
    rw [h1, h2, h3, like_combine, like_empty_group ag ε σ (combine ag G σ τ)]
    exact (pmin_le _ (combine ag G σ τ)).trans (rmin_le _ r)

/-- `γ` does not depend on the group -/
theorem gammaT_group_indep (ag : OwnerMap S I) (G G' : Group I) (ε : Event O) [DecidablePred ε]
    (t : GTree S O K) : gammaT ag G ε t = gammaT ag G' ε t := by
  rw [gammaT_eq_full, gammaT_eq_full]

theorem dgammaT_group_indep (ag : OwnerMap S I) (G G' : Group I) (ε : Event O) [DecidablePred ε]
    (t : GTree S O K) (s : Step t) : dgammaT ag G ε t s = dgammaT ag G' ε t s := by
  unfold dgammaT; rw [gammaT_group_indep ag G G', gammaT_group_indep ag G G' ε t]

/-! ### Labels absent from a subtree -/

theorem positionsWithLabel_decision_eq_nil {y y' : S.Y} {child : S.Act y' → GTree S O K} :
    positionsWithLabel y (.decision y' child) = [] ↔
      y' ≠ y ∧ ∀ a, positionsWithLabel y (child a) = [] := by
  simp only [positionsWithLabel, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => by simp [h] at h1, fun a => List.map_eq_nil_iff.1 (h2 a (Ix.mem_elems _ a))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h1], fun a _ => List.map_eq_nil_iff.2 (h2 a)⟩

theorem countLabel_eq_zero_iff {y : S.Y} {t : GTree S O K} :
    t.countLabel y = 0 ↔ positionsWithLabel y t = [] :=
  List.length_eq_zero_iff

theorem like_update_of_countLabel_eq_zero (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] (σ τ : Profile S) (y : S.Y) (a : S.Act y) :
    ∀ (t : GTree S O K), t.countLabel y = 0 → ∀ r : Res t,
      like ag G ε (Function.update σ y a) (Function.update τ y a) t r = like ag G ε σ τ t r
  | .outcome _, _, _ => rfl
  | .decision y' child, h, r => by
      rw [countLabel_eq_zero_iff, positionsWithLabel_decision_eq_nil] at h
      obtain ⟨hne, hchild⟩ := h
      simp only [like]
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact like_update_of_countLabel_eq_zero ag G ε σ τ y a (child _)
        (countLabel_eq_zero_iff.2 (hchild _)) (r _)
  | .ambiguity ι child, h, (i, r) => by
      simp only [like]
      refine like_update_of_countLabel_eq_zero ag G ε σ τ y a (child i) ?_ (r i)
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))
  | .chance ι p child, h, r => by
      simp only [like]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [like_update_of_countLabel_eq_zero ag G ε σ τ y a (child i) ?_ (r i)]
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))

/-! ### `Δγ ≥ 0` at decision steps -/

/-- a resolution of a decision node whose component at `a` is `r` -/
def Res.extendDec {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y) (r : Res (child a)) :
    Res (.decision y child) :=
  fun b => if h : b = a then h ▸ r else Res.default (child b)

@[simp] theorem Res.extendDec_self {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y)
    (r : Res (child a)) : (Res.extendDec a r : Res (.decision y child)) a = r := by
  simp [Res.extendDec]

theorem gammaT_decision_le (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {y : S.Y} {child : S.Act y → GTree S O K} (h : (GTree.decision y child).WF) (a : S.Act y) :
    gammaT ag G ε (.decision y child) ≤ gammaT ag G ε (child a) := by
  refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
  calc gammaT ag G ε (.decision y child)
      ≤ pmin fun τ' => rmin (GTree.decision y child) fun r' =>
          like ag G ε (Function.update σ y a) τ' (.decision y child) r' := pmin_le _ _
    _ ≤ rmin (GTree.decision y child) fun r' =>
          like ag G ε (Function.update σ y a) (Function.update τ y a) (.decision y child) r' :=
        pmin_le _ _
    _ ≤ like ag G ε (Function.update σ y a) (Function.update τ y a) (.decision y child)
          (Res.extendDec a r) := rmin_le _ _
    _ = like ag G ε (Function.update σ y a) (Function.update τ y a) (child a) r := by
        simp only [like]
        rw [Function.update_self, Function.update_self, ite_self, Res.extendDec_self]
    _ = like ag G ε σ τ (child a) r :=
        like_update_of_countLabel_eq_zero ag G ε σ τ y a (child a) (h.countLabel_child a) r

/-- `true` for decision steps -/
def Step.isDec : {t : GTree S O K} → Step t → Bool
  | _, .dec _ => true
  | _, .amb _ => false
  | _, .chn _ => false

theorem dgammaT_nonneg (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {t : GTree S O K} (ht : t.WF) (s : Step t) (hs : s.isDec = true) : 0 ≤ dgammaT ag G ε t s := by
  cases s with
  | dec a => exact sub_nonneg.2 (gammaT_decision_le ag G ε ht a)
  | amb _ => simp [Step.isDec] at hs
  | chn _ => simp [Step.isDec] at hs

theorem GTree.isGdec_eq_true_iff (ag : OwnerMap S I) (G : Group I) (t : GTree S O K) :
    t.isGdec ag G = true ↔ ∃ y child, t = .decision y child ∧ ag y ∈ G := by
  cases t <;> simp [GTree.isGdec]

theorem Step.isDec_of_isGdec {ag : OwnerMap S I} {G : Group I} {t : GTree S O K}
    (h : t.isGdec ag G = true) (s : Step t) : s.isDec = true := by
  cases s <;> simp_all [GTree.isGdec, Step.isDec]

/-! ### Path sums -/

section pathSum
variable (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}

theorem pathSum_nonneg (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → 0 ≤ Δ q s)
    (p : Path T) : 0 ≤ pathSum ag G T Δ p := by
  unfold pathSum
  refine List.sum_nonneg ?_
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ x - rfl
  split_ifs with h
  · exact hΔ _ _ h
  · exact le_rfl

theorem pathSum_mono_group {G' : Group I} (hG : G ⊆ G')
    (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G' = true → 0 ≤ Δ q s)
    (p : Path T) : pathSum ag G T Δ p ≤ pathSum ag G' T Δ p := by
  unfold pathSum
  refine List.sum_le_sum fun x _ => ?_
  by_cases h : x.1.subtree.isGdec ag G = true
  · have h' : x.1.subtree.isGdec ag G' = true := by
      obtain ⟨y, child, hx, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 h
      exact (GTree.isGdec_eq_true_iff ag G' _).2 ⟨y, child, hx, hG hy⟩
    rw [if_pos h, if_pos h']
  · rw [if_neg h]
    split_ifs with h'
    · exact hΔ _ _ h'
    · exact le_rfl

theorem pathSum_congr {Δ Δ' : (q : Path T) → Step q.subtree → K}
    (h : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → Δ q s = Δ' q s)
    (p : Path T) : pathSum ag G T Δ p = pathSum ag G T Δ' p := by
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  split_ifs with hx
  · exact h _ _ hx
  · rfl

theorem pathSum_congr_own {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {G' : Group I'}
    (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag G T Δ p = pathSum ag' G' T Δ p := by
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [GTree.isGdec_congr_own h]

/-- a path sum only involves the decision prefixes -/
theorem pathSum_eq_decPrefixes (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag G T Δ p =
      (p.decPrefixes.map fun x => if x.1.subtree.isGdec ag G then Δ x.1 x.2 else 0).sum := by
  unfold pathSum Path.decPrefixes
  induction p.prefixes with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons]
    by_cases hx : x.1.subtree.isDecision = true
    · rw [if_pos hx, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    · have hg : x.1.subtree.isGdec ag G = false := by
        revert hx; cases x.1.subtree <;> simp [GTree.isDecision, GTree.isGdec]
      rw [if_neg hx, List.map_cons, List.sum_cons, ih, hg]
      simp

/-- the path sum of `cons s p` -/
theorem pathSum_cons (Δ : (q : Path T) → Step q.subtree → K) (s : Step T) (p : Path s.target) :
    pathSum ag G T Δ (.cons s p) =
      (if T.isGdec ag G then Δ .here s else 0) +
        pathSum ag G s.target (fun q s' => Δ (.cons s q) s') p := by
  unfold pathSum
  simp only [Path.prefixes, List.map_cons, List.sum_cons, List.map_map, Path.subtree_here]
  rfl

/-- a prefix of a path in the subtree at `p`, seen as a prefix in the whole tree -/
def Path.extendPrefix : {t : GTree S O K} → (p : Path t) →
    (Σ x : Path p.subtree, Step x.subtree) → Σ y : Path t, Step y.subtree
  | _, .here, x => x
  | _, .cons s p, x => ⟨.cons s (p.extendPrefix x).1, (p.extendPrefix x).2⟩

theorem Path.prefixes_append : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree),
    (p.append q).prefixes = p.prefixes ++ q.prefixes.map p.extendPrefix
  | _, .here, q => by simp [Path.append, Path.prefixes, Path.extendPrefix]
  | _, .cons s p, q => by
      simp only [Path.append, Path.prefixes, Path.prefixes_append p q, List.map_append,
        List.map_map, List.cons_append]
      rfl

theorem pathSum_append (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) (q : Path p.subtree) :
    pathSum ag G T Δ (p.append q) =
      pathSum ag G T Δ p +
        (q.prefixes.map fun x => if (p.extendPrefix x).1.subtree.isGdec ag G then
          Δ (p.extendPrefix x).1 (p.extendPrefix x).2 else 0).sum := by
  unfold pathSum
  rw [Path.prefixes_append, List.map_append, List.sum_append, List.map_map]
  rfl

/-- the step `s` taken at `p` is a prefix of `p.append (.cons s q)` -/
theorem Path.mem_prefixes_append_cons : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree)
    (q : Path s.target), (⟨p, s⟩ : Σ y : Path t, Step y.subtree) ∈ (p.append (.cons s q)).prefixes
  | _, .here, s, q => List.mem_cons_self
  | _, .cons s₀ p, s, q =>
      List.mem_cons_of_mem _ (List.mem_map_of_mem (Path.mem_prefixes_append_cons p s q))

/-- each term of a nonnegative path sum is bounded by the sum -/
theorem le_pathSum_of_mem (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → 0 ≤ Δ q s)
    (p : Path T) {x : Σ q : Path T, Step q.subtree} (hx : x ∈ p.prefixes)
    (hG : x.1.subtree.isGdec ag G = true) : Δ x.1 x.2 ≤ pathSum ag G T Δ p := by
  unfold pathSum
  have := List.single_le_sum (l := p.prefixes.map fun x =>
      if x.1.subtree.isGdec ag G then Δ x.1 x.2 else 0) ?_ _ (List.mem_map_of_mem hx)
  · simpa [hG] using this
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    split_ifs with h
    · exact hΔ _ _ h
    · exact le_rfl

/-- telescoping: if all prefixes are decision nodes of the group -/
theorem pathSum_telescope (f : GTree S O K → K) :
    ∀ {t : GTree S O K} (p : Path t), (∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true) →
      pathSum ag G t (fun q s => f s.target - f q.subtree) p = f p.subtree - f t
  | _, .here, _ => by simp [pathSum, Path.prefixes]
  | _, .cons s p, h => by
      have h1 : (Path.here : Path _).subtree.isGdec ag G = true :=
        h ⟨.here, s⟩ List.mem_cons_self
      have ih := pathSum_telescope f p fun x hx => by
        have := h ⟨.cons s x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
        simpa using this
      rw [pathSum_cons]
      simp only [Path.subtree_here] at h1
      simp only [h1, if_true, Path.subtree_cons, Path.subtree_here, ih]
      ring

end pathSum

/-! ### Following a profile to an outcome -/

/-- follow the combined profile at decision nodes and the canonical successor elsewhere,
down to an outcome -/
def Path.followTo (c : Profile S) : (t : GTree S O K) → Path t
  | .outcome _ => .here
  | .decision y child => .cons (.dec (c y)) (Path.followTo c (child (c y)))
  | .ambiguity ι child => .cons (.amb ι.default) (Path.followTo c (child ι.default))
  | .chance ι _ child => .cons (.chn ι.default) (Path.followTo c (child ι.default))

theorem Path.followTo_isOutcome (c : Profile S) :
    ∀ t : GTree S O K, (Path.followTo c t).subtree.isOutcome = true
  | .outcome _ => rfl
  | .decision y child => Path.followTo_isOutcome c (child (c y))
  | .ambiguity ι child => Path.followTo_isOutcome c (child ι.default)
  | .chance ι _ child => Path.followTo_isOutcome c (child ι.default)

theorem Path.followTo_follows (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ t : GTree S O K, (Path.followTo σ t).follows ag G σ = true
  | .outcome _ => rfl
  | .decision y child => by
      have ih := Path.followTo_follows ag G σ (child (σ y))
      show ((!decide (ag y ∈ G) || decide (σ y = σ y)) &&
        (Path.followTo σ (child (σ y))).follows ag G σ) = true
      simp [ih]
  | .ambiguity ι child => Path.followTo_follows ag G σ (child ι.default)
  | .chance ι _ child => Path.followTo_follows ag G σ (child ι.default)

/-! ### Positions with a given label -/

theorem mem_positionsWithLabel (y : S.Y) :
    ∀ {t : GTree S O K} (q : Path t), q ∈ positionsWithLabel y t ↔ q.subtree.label? = some y
  | .outcome _, .here => by simp [positionsWithLabel, GTree.label?]
  | .decision y' child, .here => by
      simp only [positionsWithLabel, Path.subtree_here, GTree.label?, Option.some.injEq]
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · split_ifs at h with hy
          · exact hy
          · simp at h
        · obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨x, -, hx⟩ := List.mem_map.1 h
          simp at hx
      · intro h
        exact List.mem_append.2 (Or.inl (by simp [h]))
  | .ambiguity _ _, .here => by
      simp only [positionsWithLabel, Path.subtree_here, GTree.label?]
      constructor
      · intro h
        obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
        obtain ⟨x, -, hx⟩ := List.mem_map.1 h
        simp at hx
      · intro h
        cases h
  | .chance _ _ _, .here => by
      simp only [positionsWithLabel, Path.subtree_here, GTree.label?]
      constructor
      · intro h
        obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
        obtain ⟨x, -, hx⟩ := List.mem_map.1 h
        simp at hx
      · intro h
        cases h
  | .decision y' child, .cons (.dec a) q => by
      rw [Path.subtree_cons, ← mem_positionsWithLabel y q]
      simp only [positionsWithLabel]
      constructor
      · intro h
        rcases List.mem_append.1 h with h | h
        · split_ifs at h <;> simp at h
        · obtain ⟨a', -, h⟩ := List.mem_flatMap.1 h
          obtain ⟨x, hx, hx'⟩ := List.mem_map.1 h
          obtain ⟨hs, hxq⟩ := Path.cons.inj hx'
          cases Step.dec.inj hs
          rw [eq_of_heq hxq] at hx
          exact hx
      · intro h
        exact List.mem_append.2 (Or.inr (List.mem_flatMap.2
          ⟨a, Ix.mem_elems _ a, List.mem_map.2 ⟨q, h, rfl⟩⟩))
  | .ambiguity _ _, .cons (.amb i) q => by
      rw [Path.subtree_cons, ← mem_positionsWithLabel y q]
      simp only [positionsWithLabel]
      constructor
      · intro h
        obtain ⟨i', -, h⟩ := List.mem_flatMap.1 h
        obtain ⟨x, hx, hx'⟩ := List.mem_map.1 h
        obtain ⟨hs, hxq⟩ := Path.cons.inj hx'
        cases Step.amb.inj hs
        rw [eq_of_heq hxq] at hx
        exact hx
      · intro h
        exact List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, h, rfl⟩⟩
  | .chance _ _ _, .cons (.chn i) q => by
      rw [Path.subtree_cons, ← mem_positionsWithLabel y q]
      simp only [positionsWithLabel]
      constructor
      · intro h
        obtain ⟨i', -, h⟩ := List.mem_flatMap.1 h
        obtain ⟨x, hx, hx'⟩ := List.mem_map.1 h
        obtain ⟨hs, hxq⟩ := Path.cons.inj hx'
        cases Step.chn.inj hs
        rw [eq_of_heq hxq] at hx
        exact hx
      · intro h
        exact List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, h, rfl⟩⟩

/-- under the paper's information model, the information class of a decision position is,
as a set, the set of all positions with the same label -/
theorem ownerInfo_mem_cls {T : GTree S O K} (ag : OwnerMap S I) (G : Group I) {p : Path T} {y : S.Y}
    (hp : p.subtree.label? = some y) (q : Path T) :
    q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p ↔ q.subtree.label? = some y := by
  simp only [ownerInfo, hp, List.mem_cons]
  constructor
  · rintro (rfl | h)
    · exact hp
    · exact (mem_positionsWithLabel y q).1 h
  · intro h
    exact Or.inr ((mem_positionsWithLabel y q).2 h)

theorem cmax_ownerInfo_congr {T : GTree S O K} (ag : OwnerMap S I) (G : Group I) {p q : Path T}
    {y : S.Y} (hp : p.subtree.label? = some y) (hq : q.subtree.label? = some y)
    (f : Path T → K) : cmax ownerInfo ag G T p f = cmax ownerInfo ag G T q f := by
  unfold cmax
  apply le_antisymm
  · exact lmax_le f (InfoModel.cls_ne_nil _ _ _ _ _) fun x hx =>
      le_lmax f ((ownerInfo_mem_cls ag G hq x).2 ((ownerInfo_mem_cls ag G hp x).1 hx))
  · exact lmax_le f (InfoModel.cls_ne_nil _ _ _ _ _) fun x hx =>
      le_lmax f ((ownerInfo_mem_cls ag G hp x).2 ((ownerInfo_mem_cls ag G hq x).1 hx))

end Responsibility
