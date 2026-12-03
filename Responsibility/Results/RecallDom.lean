import Responsibility.Results.RecallJFR

/-!
# Perfect group recall: (DomZero-pgr) for eodpsuw, eodpsuw.t, PLW, PLW.t

`paper_v2/WEAK_FORMS.md` §3.  **(DomZero-pgr)** (`RF.DomZeroPGR`): under perfect group recall, a
plan `σ` whose part of every nonempty subgroup `H` minimises the probability of the event at the
root in every scenario of `H` (`RootDom`: the others' strategies, the members of `G \ H`
included, and the resolutions of ambiguity) gives `R_b = 0` at every outcome that `σ` allows.

The argument: at a decision node `v` of the group with label `y` on such an outcome, and an own
past `h` with a nonempty cell, perfect group recall makes `h` agree with `σ` on the labels on
the paths to the members of the information set, so the cell is the set of members reached
under `σ`.  The likelihood at the root splits into the members' contributions, weighted by
their path probabilities, and a rest that does not depend on what is played below the members
(`likeSplit_eq`); under perfect group recall the labels below the members occur nowhere else
(`inLabels_outLabels_disjoint`), so playing `ρ` below the members and `σ` elsewhere is a
profile (`like_eq_likeSplit`).  Root dominance of `σ` therefore makes `σ` minimise the cell's
weighted likelihood, and committing to `σ`'s action at `v` costs nothing: every term of eodpsuw
vanishes.  For the atom closure, the fictitious group owning a union of atoms is handled through
the singleton subgroups `{i}`: below a node of `i` in the union all of `i`'s labels lie in the
union, and the other labels of the fictitious group are an adversary of `i` (as in
`domAt_fict`).  PLW lies below eodpsuw (`Rb_eodksuw_le_Rb_eodpsuw`).

odrsuw fails (DomZero-pgr) (`odrsuw_not_DomZeroPGR`, the 7-node tree of `WEAK_FORMS.md` §3.4):
its maximum over the members ignores the chance weights.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Labels inside and outside the subtrees of an information set -/

namespace GTree

/-- the labels of the decision nodes in the subtrees of the nodes of label `y` -/
def inLabels (y : S.Y) : GTree S O K → List S.Y
  | .outcome _ => []
  | .decision y' child =>
      if y' = y then (GTree.decision y' child).decLabels
      else (S.act y').elems.flatMap fun a => inLabels y (child a)
  | .ambiguity ι child => ι.elems.flatMap fun i => inLabels y (child i)
  | .chance ι _ child => ι.elems.flatMap fun i => inLabels y (child i)

/-- the labels of the decision nodes outside the subtrees of the nodes of label `y` -/
def outLabels (y : S.Y) : GTree S O K → List S.Y
  | .outcome _ => []
  | .decision y' child =>
      if y' = y then [] else y' :: (S.act y').elems.flatMap fun a => outLabels y (child a)
  | .ambiguity ι child => ι.elems.flatMap fun i => outLabels y (child i)
  | .chance ι _ child => ι.elems.flatMap fun i => outLabels y (child i)

end GTree

section labels
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H : Group I)

/-- a label inside the subtree of a node of label `y` (other than `y`) carries `y` in its
history -/
theorem exists_path_of_mem_inLabels {y : S.Y} (hy : ag y ∈ H) : ∀ {t : GTree S O K} {z : S.Y},
    z ∈ t.inLabels y → z ≠ y →
      ∃ u : Path t, u.subtree.label? = some z ∧ ∃ b, (⟨y, b⟩ : Σ y : S.Y, S.Act y) ∈ u.gHist ag H
  | .outcome _, _, h, _ => by simp [GTree.inLabels] at h
  | .decision y' child, z, h, hz => by
      by_cases hy' : y' = y
      · subst hy'
        simp only [GTree.inLabels, if_true] at h
        rcases GTree.mem_decLabels_decision.1 h with rfl | ⟨a, ha⟩
        · exact absurd rfl hz
        · obtain ⟨u, hu⟩ := GTree.exists_path_of_mem_decLabels ha
          refine ⟨.cons (.dec a) u, hu, a, ?_⟩
          show _ ∈ (if ag y' ∈ H then [⟨y', a⟩] else []) ++ u.gHist ag H
          simp [hy]
      · simp only [GTree.inLabels, if_neg hy', List.mem_flatMap] at h
        obtain ⟨a, -, ha⟩ := h
        obtain ⟨u, hu, b, hb⟩ := exists_path_of_mem_inLabels hy ha hz
        exact ⟨.cons (.dec a) u, hu, b, List.mem_append_right _ hb⟩
  | .ambiguity _ _, z, h, hz => by
      simp only [GTree.inLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨u, hu, b, hb⟩ := exists_path_of_mem_inLabels hy hi hz
      exact ⟨.cons (.amb i) u, hu, b, hb⟩
  | .chance _ _ _, z, h, hz => by
      simp only [GTree.inLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨u, hu, b, hb⟩ := exists_path_of_mem_inLabels hy hi hz
      exact ⟨.cons (.chn i) u, hu, b, hb⟩

/-- a label outside the subtrees of the nodes of label `y` is not `y` and has a node without
`y` in its history -/
theorem exists_path_of_mem_outLabels {y : S.Y} : ∀ {t : GTree S O K} {z : S.Y},
    z ∈ t.outLabels y → z ≠ y ∧
      ∃ u : Path t, u.subtree.label? = some z ∧ ∀ e ∈ u.gHist ag H, e.1 ≠ y
  | .outcome _, _, h => by simp [GTree.outLabels] at h
  | .decision y' child, z, h => by
      by_cases hy' : y' = y
      · simp [GTree.outLabels, hy'] at h
      · simp only [GTree.outLabels, if_neg hy', List.mem_cons, List.mem_flatMap] at h
        rcases h with rfl | ⟨a, -, ha⟩
        · exact ⟨hy', .here, rfl, by simp [Path.gHist]⟩
        · obtain ⟨hz, u, hu, he⟩ := exists_path_of_mem_outLabels ha
          refine ⟨hz, .cons (.dec a) u, hu, fun e he' => ?_⟩
          change e ∈ (if ag y' ∈ H then [⟨y', a⟩] else []) ++ u.gHist ag H at he'
          rw [List.mem_append] at he'
          rcases he' with he' | he'
          · split_ifs at he' with hG
            · rw [List.mem_singleton] at he'; subst he'; exact hy'
            · cases he'
          · exact he e he'
  | .ambiguity _ _, z, h => by
      simp only [GTree.outLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨hz, u, hu, he⟩ := exists_path_of_mem_outLabels hi
      exact ⟨hz, .cons (.amb i) u, hu, he⟩
  | .chance _ _ _, z, h => by
      simp only [GTree.outLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨hz, u, hu, he⟩ := exists_path_of_mem_outLabels hi
      exact ⟨hz, .cons (.chn i) u, hu, he⟩

/-- **under perfect group recall, the group's labels below the members of an information set
occur nowhere else** -/
theorem inLabels_outLabels_disjoint {T : GTree S O K} (hpgr : T.PerfectGroupRecall ag H) {y : S.Y}
    (hy : ag y ∈ H) {z : S.Y} (hzo : z ∈ T.outLabels y) (hz : ag z ∈ H) : z ∉ T.inLabels y := by
  intro hzi
  obtain ⟨hzy, u', hu', he'⟩ := exists_path_of_mem_outLabels ag H hzo
  obtain ⟨u, hu, b, hb⟩ := exists_path_of_mem_inLabels ag H hy hzi hzy
  rw [hpgr u u' z hz hu hu'] at hb
  exact he' _ hb rfl

end labels

/-! ### Sums over lists -/

section sums

theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → K) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_map_map' {α β : Type} (l : List α) (g : α → β) (F : β → K) :
    ((l.map g).map F).sum = (l.map fun x => F (g x)).sum := by
  rw [List.map_map]; rfl

theorem sum_ite_eq_of_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α}
    (ha : a ∈ l) (f : α → K) : (l.map fun x => if a = x then f x else 0).sum = f a := by
  have : (l.map fun x => if a = x then f x else 0) = l.map fun x => if x = a then f x else 0 :=
    List.map_congr_left fun x _ => by
      by_cases h : x = a
      · subst h; rfl
      · rw [if_neg (Ne.symm h), if_neg h]
  rw [this, List.sum_map_ite_eq]
  simp [List.count_eq_one_of_mem hl ha]

theorem sum_filter_eq_ite {α : Type} (l : List α) (P : α → Bool) (g : α → K) :
    ((l.filter P).map g).sum = (l.map fun q => if P q then g q else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

end sums

/-! ### Splitting the likelihood at an information set -/

section split
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H : Group I) (ε : Event O) [DecidablePred ε]
  (y : S.Y)

/-- the likelihood when the group plays `σ` outside and `ρ` inside the subtrees of the nodes of
label `y` -/
def likeSplit (σ ρ τ : Profile S) : (t : GTree S O K) → Res t → K
  | .outcome o, _ => if ε o then 1 else 0
  | .decision y' child, r =>
      if y' = y then like ag H ε ρ τ (.decision y' child) r
      else
        let a := if ag y' ∈ H then σ y' else τ y'
        likeSplit σ ρ τ (child a) (r a)
  | .ambiguity _ child, (i, r) => likeSplit σ ρ τ (child i) (r i)
  | .chance ι p child, r => (ι.elems.map fun i => p i * likeSplit σ ρ τ (child i) (r i)).sum

/-- the likelihood outside the subtrees of the nodes of label `y` -/
def likeRest (σ τ : Profile S) : (t : GTree S O K) → Res t → K
  | .outcome o, _ => if ε o then 1 else 0
  | .decision y' child, r =>
      if y' = y then 0
      else
        let a := if ag y' ∈ H then σ y' else τ y'
        likeRest σ τ (child a) (r a)
  | .ambiguity _ child, (i, r) => likeRest σ τ (child i) (r i)
  | .chance ι p child, r => (ι.elems.map fun i => p i * likeRest σ τ (child i) (r i)).sum

/-- the weight of a position: its path probability if it is reached -/
def wtR (π : Profile S) {t : GTree S O K} (r : Res t) (q : Path t) : K :=
  if Path.reachP π r q then q.prob else 0

theorem likeSplit_self (σ τ : Profile S) : ∀ (t : GTree S O K) (r : Res t),
    likeSplit ag H ε y σ σ τ t r = like ag H ε σ τ t r
  | .outcome _, _ => rfl
  | .decision y' child, r => by
      by_cases hy : y' = y
      · simp only [likeSplit, if_pos hy]
      · simp only [likeSplit, if_neg hy]
        rw [likeSplit_self σ τ]
        rfl
  | .ambiguity _ child, (i, r) => likeSplit_self σ τ (child i) (r i)
  | .chance ι p child, r => by
      simp only [likeSplit, like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [likeSplit_self σ τ]

/-- **the decomposition**: the split likelihood is the weighted sum of the likelihoods at the
nodes of label `y` plus the rest -/
theorem likeSplit_eq (σ ρ τ : Profile S) : ∀ (t : GTree S O K), t.WF → ∀ r : Res t,
    likeSplit ag H ε y σ ρ τ t r =
      ((positionsWithLabel y t).map fun q =>
        wtR (combine ag H σ τ) r q * likeAt ag H ε ρ τ t r q).sum + likeRest ag H ε y σ τ t r
  | .outcome _, _, _ => by simp [likeSplit, likeRest, positionsWithLabel]
  | .decision y' child, ht, r => by
      by_cases hy : y' = y
      · subst hy
        have hnil : ∀ a, positionsWithLabel y' (child a) = [] := fun a =>
          countLabel_eq_zero_iff.1 (ht.countLabel_child a)
        have hflat : ((S.act y').elems.flatMap fun a => (positionsWithLabel y' (child a)).map
            fun q => Path.cons (t := .decision y' child) (.dec a) q) = [] :=
          List.flatMap_eq_nil_iff.2 fun a _ => by rw [hnil a]; rfl
        simp only [likeSplit, likeRest, positionsWithLabel, if_true, hflat, List.append_nil]
        simp [wtR, Path.reachP, Path.prob, likeAt, Res.restrict]
      · have ih := fun a => likeSplit_eq σ ρ τ (child a) (ht.decision a)
        simp only [likeSplit, likeRest, if_neg hy, positionsWithLabel, List.nil_append,
          sum_map_flatMap]
        set a0 := if ag y' ∈ H then σ y' else τ y' with ha0
        have e : ∀ a, (((positionsWithLabel y (child a)).map fun q =>
            Path.cons (t := .decision y' child) (.dec a) q).map fun q =>
              wtR (combine ag H σ τ) r q * likeAt ag H ε ρ τ (.decision y' child) r q).sum =
            if a0 = a then ((positionsWithLabel y (child a)).map fun q =>
              wtR (combine ag H σ τ) (r a) q * likeAt ag H ε ρ τ (child a) (r a) q).sum else 0 := by
          intro a
          refine (sum_map_map' _ _ _).trans ?_
          split_ifs with h
          · subst h
            congr 1
            refine List.map_congr_left fun q _ => ?_
            simp only [wtR, Path.reachP, Path.prob]
            have : combine ag H σ τ y' = a0 := by simp [combine, ha0]
            simp [this]
            rfl
          · refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
            simp only [wtR, Path.reachP]
            have : combine ag H σ τ y' ≠ a := by simpa [combine, ha0] using h
            simp [this]
        rw [List.map_congr_left fun a _ => e a,
          sum_ite_eq_of_nodup (Ix.elems_nodup _) (Ix.mem_elems _ a0), ih a0]
  | .ambiguity ι child, ht, (i, r) => by
      have ih := likeSplit_eq σ ρ τ (child i) (ht.ambiguity i) (r i)
      simp only [likeSplit, likeRest, positionsWithLabel, sum_map_flatMap]
      have e : ∀ j, (((positionsWithLabel y (child j)).map fun q =>
          Path.cons (t := .ambiguity ι child) (.amb j) q).map fun q =>
            wtR (combine ag H σ τ) (t := .ambiguity ι child) (i, r) q *
              likeAt ag H ε ρ τ (.ambiguity ι child) (i, r) q).sum =
          if i = j then ((positionsWithLabel y (child j)).map fun q =>
            wtR (combine ag H σ τ) (r j) q * likeAt ag H ε ρ τ (child j) (r j) q).sum else 0 := by
        intro j
        refine (sum_map_map' _ _ _).trans ?_
        split_ifs with h
        · subst h
          congr 1
          refine List.map_congr_left fun q _ => ?_
          simp [wtR, Path.reachP, Path.prob]
          rfl
        · refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
          simp [wtR, Path.reachP, h]
      rw [List.map_congr_left fun j _ => e j,
        sum_ite_eq_of_nodup (Ix.elems_nodup _) (Ix.mem_elems _ i), ih]
  | .chance ι p child, ht, r => by
      obtain ⟨hp, -, hc⟩ := ht.chance
      have ih := fun j => likeSplit_eq σ ρ τ (child j) (hc j) (r j)
      simp only [likeSplit, likeRest, positionsWithLabel, sum_map_flatMap]
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [ih j, mul_add]
      congr 1
      rw [← List.sum_map_mul_left]
      refine Eq.trans ?_ (sum_map_map' _ _ _).symm
      congr 1
      refine List.map_congr_left fun q _ => ?_
      show p j * (wtR (combine ag H σ τ) (r j) q * likeAt ag H ε ρ τ (child j) (r j) q) =
        (if (decide (0 < p j) && Path.reachP (combine ag H σ τ) (r j) q) = true then
          p j * q.prob else 0) * likeAt ag H ε ρ τ (child j) (r j) q
      unfold wtR
      by_cases hpj : 0 < p j
      · by_cases hq : Path.reachP (combine ag H σ τ) (r j) q = true
        · simp [hpj, hq, mul_assoc]
        · simp [hq]
      · have : p j = 0 := le_antisymm (not_lt.1 hpj) (hp j)
        simp [this]

/-- **playing `ρ` inside and `σ` outside is a profile** when the group's labels inside occur
nowhere outside -/
theorem like_eq_likeSplit (σ ρ τ : Profile S) (L : List S.Y) : ∀ (t : GTree S O K),
    (∀ z ∈ t.inLabels y, z ∈ L) → (∀ z ∈ t.outLabels y, ag z ∈ H → z ∉ L) → ∀ r : Res t,
    like ag H ε (fun z => if z ∈ L then ρ z else σ z) τ t r = likeSplit ag H ε y σ ρ τ t r
  | .outcome _, _, _, _ => rfl
  | .decision y' child, hin, hout, r => by
      by_cases hy : y' = y
      · simp only [likeSplit, if_pos hy]
        refine like_congr_occ H τ _ (fun x z hx _ => ?_) r
        have hz : z ∈ (GTree.decision y' child).inLabels y := by
          simp only [GTree.inLabels, if_pos hy]
          exact GTree.mem_decLabels_of_label x hx
        simp [hin z hz]
      · have hin' : ∀ a, ∀ z ∈ (child a).inLabels y, z ∈ L := fun a z hz =>
          hin z (by simp only [GTree.inLabels, if_neg hy, List.mem_flatMap]; exact ⟨a, Ix.mem_elems _ a, hz⟩)
        have hout' : ∀ a, ∀ z ∈ (child a).outLabels y, ag z ∈ H → z ∉ L := fun a z hz =>
          hout z (by
            simp only [GTree.outLabels, if_neg hy, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨a, Ix.mem_elems _ a, hz⟩)
        have hy' : ag y' ∈ H → y' ∉ L := hout y' (by simp [GTree.outLabels, hy])
        simp only [likeSplit, if_neg hy, like]
        by_cases hG : ag y' ∈ H
        · rw [if_pos hG, if_pos hG, if_neg (hy' hG)]
          exact like_eq_likeSplit σ ρ τ L (child _) (hin' _) (hout' _) _
        · rw [if_neg hG, if_neg hG]
          exact like_eq_likeSplit σ ρ τ L (child _) (hin' _) (hout' _) _
  | .ambiguity _ child, hin, hout, (i, r) =>
      like_eq_likeSplit σ ρ τ L (child i)
        (fun z hz => hin z (by simp only [GTree.inLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩))
        (fun z hz => hout z (by simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩))
        (r i)
  | .chance _ _ child, hin, hout, r => by
      simp only [like, likeSplit]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [like_eq_likeSplit σ ρ τ L (child i)
        (fun z hz => hin z (by simp only [GTree.inLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩))
        (fun z hz => hout z (by simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩))]

end split

/-! ### Cells as weighted sums over the information set -/

section cells
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H : Group I)

theorem positionsWithLabel_nodup (y : S.Y) : ∀ t : GTree S O K, (positionsWithLabel y t).Nodup
  | .outcome _ => List.nodup_nil
  | .decision y' child => by
      unfold positionsWithLabel
      refine List.Nodup.append ?_ ?_ ?_
      · split_ifs <;> simp
      · refine List.nodup_flatMap.2 ⟨fun a _ => (positionsWithLabel_nodup y (child a)).map
          fun p p' h => eq_of_heq (Path.cons.inj h).2, ?_⟩
        refine (Ix.elems_nodup _).pairwise_of_forall_ne fun a _ b _ hab => ?_
        refine List.disjoint_left.2 fun x hxa hxb => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxa
        obtain ⟨p', -, he⟩ := List.mem_map.1 hxb
        exact hab (by cases he; rfl)
      · refine List.disjoint_left.2 fun x hx hx' => ?_
        split_ifs at hx
        · rw [List.mem_singleton] at hx
          subst hx
          obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hx'
          obtain ⟨p, -, he⟩ := List.mem_map.1 ha
          cases he
        · cases hx
  | .ambiguity ι child => by
      unfold positionsWithLabel
      refine List.nodup_flatMap.2 ⟨fun i _ => (positionsWithLabel_nodup y (child i)).map
        fun p p' h => eq_of_heq (Path.cons.inj h).2, ?_⟩
      refine (Ix.elems_nodup _).pairwise_of_forall_ne fun a _ b _ hab => ?_
      refine List.disjoint_left.2 fun x hxa hxb => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxa
      obtain ⟨p', -, he⟩ := List.mem_map.1 hxb
      exact hab (by cases he; rfl)
  | .chance ι _ child => by
      unfold positionsWithLabel
      refine List.nodup_flatMap.2 ⟨fun i _ => (positionsWithLabel_nodup y (child i)).map
        fun p p' h => eq_of_heq (Path.cons.inj h).2, ?_⟩
      refine (Ix.elems_nodup _).pairwise_of_forall_ne fun a _ b _ hab => ?_
      refine List.disjoint_left.2 fun x hxa hxb => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxa
      obtain ⟨p', -, he⟩ := List.mem_map.1 hxb
      exact hab (by cases he; rfl)

/-- a weighted sum over a cell is a weighted sum over the information set -/
theorem cellSum_eq {T : GTree S O K} {v : Path T} {y : S.Y} (hv : v.subtree.label? = some y)
    (τ h : Profile S) (r : Res T) (f : Path T → K) :
    ((cellE ownerInfo ag H T τ h r v).map fun q => q.prob * f q).sum =
      ((positionsWithLabel y T).map fun q => wtR (combine ag H h τ) r q * f q).sum := by
  have hperm : (cellE ownerInfo ag H T τ h r v).Perm
      ((positionsWithLabel y T).filter fun q => Path.reachP (combine ag H h τ) r q) := by
    refine (List.perm_ext_iff_of_nodup (cellE_nodup ownerInfo ag H τ h r v)
      ((positionsWithLabel_nodup y T).filter _)).2 fun q => ?_
    rw [mem_cellE, List.mem_filter, ownerInfo_mem_cls ag H hv, mem_positionsWithLabel]
  rw [(hperm.map _).sum_eq, sum_filter_eq_ite]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  unfold wtR
  split_ifs <;> simp

/-- the cell mass as a sum over the information set -/
theorem cellMass_eq_sum {T : GTree S O K} {v : Path T} {y : S.Y} (hv : v.subtree.label? = some y)
    (τ h : Profile S) (r : Res T) :
    cellMass ownerInfo ag H T τ h r v =
      ((positionsWithLabel y T).map fun q => wtR (combine ag H h τ) r q * 1).sum := by
  rw [← cellSum_eq ag H hv τ h r fun _ => 1]
  unfold cellMass
  simp

/-- a position reached under a combined profile is consistent with its history -/
theorem Path.hist_of_reachP (h τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    Path.reachP (combine ag H h τ) r q = true → ∀ e ∈ q.gHist ag H, h e.1 = e.2
  | _, _, .here, _, e, he => by simp [Path.gHist] at he
  | .decision y _, r, .cons (.dec a) q, hq, e, he => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq
      simp only [Path.gHist, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he with hy
        · rw [List.mem_singleton] at he
          subst he
          have := hq.1
          simp only [combine, if_pos hy] at this
          exact this
        · cases he
      · exact Path.hist_of_reachP h τ (r a) q hq.2 e he
  | .ambiguity _ _, (i, r), .cons (.amb j) q, hq, e, he => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact Path.hist_of_reachP h τ (r j) q hq.2 e he
  | .chance _ _ _, r, .cons (.chn j) q, hq, e, he => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact Path.hist_of_reachP h τ (r j) q hq.2 e he

/-- a position following a plan is consistent with its history -/
theorem Path.hist_of_follows (σ : Profile S) : ∀ {t : GTree S O K} (q : Path t),
    q.follows ag H σ = true → ∀ e ∈ q.gHist ag H, σ e.1 = e.2
  | _, .here, _, e, he => by simp [Path.gHist] at he
  | .decision y _, .cons (.dec a) q, hq, e, he => by
      simp only [Path.follows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hq
      simp only [Path.gHist, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he with hy
        · rw [List.mem_singleton] at he
          subst he
          exact (hq.1.resolve_left (not_not.2 hy)).symm
        · cases he
      · exact Path.hist_of_follows σ q hq.2 e he
  | .ambiguity _ _, .cons (.amb _) q, hq, e, he => Path.hist_of_follows σ (t := _) q hq e he
  | .chance _ _ _, .cons (.chn _) q, hq, e, he => Path.hist_of_follows σ (t := _) q hq e he

/-- reachability under two combined profiles that agree on the history -/
theorem Path.reachP_combine_congr (h h' τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    (∀ e ∈ q.gHist ag H, h e.1 = h' e.1) →
      Path.reachP (combine ag H h τ) r q = Path.reachP (combine ag H h' τ) r q
  | _, _, .here, _ => rfl
  | .decision y _, r, .cons (.dec a) q, he => by
      have ih := Path.reachP_combine_congr h h' τ (r a) q fun e he' =>
        he e (List.mem_append_right _ he')
      simp only [Path.reachP, ih]
      by_cases hy : ag y ∈ H
      · have := he ⟨y, a⟩ (List.mem_append_left _ (by simp [hy]))
        simp only [combine, if_pos hy]
        rw [this]
      · simp only [combine, if_neg hy]
  | .ambiguity _ _, (i, r), .cons (.amb j) q, he => by
      simp only [Path.reachP, Path.reachP_combine_congr h h' τ (r j) q he]
  | .chance _ _ _, r, .cons (.chn j) q, he => by
      simp only [Path.reachP, Path.reachP_combine_congr h h' τ (r j) q he]

end cells

/-! ### Root dominance makes the plan optimal in every cell -/

section main
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H : Group I) (ε : Event O) [DecidablePred ε]

/-- `σ`'s part of `H` minimises the probability of the event at the root in every scenario of
`H` -/
def RootDom {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (T : GTree S O K) (H : Group I) (σ : Profile S) : Prop :=
  ∀ (τ : Profile S) (r : Res T), like ag H ε σ τ T r = pmin fun σ' => like ag H ε σ' τ T r

/-- **the key inequality**: if `σ` is optimal at the root against `τ`, then under perfect group
recall it minimises the weighted likelihood over the nodes of every information set of the
group -/
theorem wsum_le_of_root {T : GTree S O K} (hT : T.WF) (hpgr : T.PerfectGroupRecall ag H) {y : S.Y}
    (hy : ag y ∈ H) (σ τ : Profile S) (r : Res T)
    (hdom : ∀ σ' : Profile S, like ag H ε σ τ T r ≤ like ag H ε σ' τ T r) (ρ : Profile S) :
    ((positionsWithLabel y T).map fun q => wtR (combine ag H σ τ) r q * likeAt ag H ε σ τ T r q).sum ≤
      ((positionsWithLabel y T).map fun q => wtR (combine ag H σ τ) r q * likeAt ag H ε ρ τ T r q).sum := by
  have h1 := likeSplit_eq ag H ε y σ σ τ T hT r
  rw [likeSplit_self] at h1
  have h2 := likeSplit_eq ag H ε y σ ρ τ T hT r
  rw [← like_eq_likeSplit ag H ε y σ ρ τ (T.inLabels y) T (fun z hz => hz)
    (fun z hz hzH => inLabels_outLabels_disjoint ag H hpgr hy hz hzH) r] at h2
  have := hdom (fun z => if z ∈ T.inLabels y then ρ z else σ z)
  linarith

end main

/-! ### eodpsuw -/

section eodpsuw
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {T : GTree S O K}

/-- the weighted likelihood over a cell is the information-set sum over the plan's reach,
divided by the mass, when the past agrees with the plan on the history -/
theorem cellLike_eq_of_hist (hpgr : T.PerfectGroupRecall ag G) (σ : Profile S)
    (v : Path T) (hv : v.follows ag G σ = true) {y : S.Y} (hvy : v.subtree.label? = some y)
    (hyG : ag y ∈ G) (τ h : Profile S) (r : Res T) (hne : cellE ownerInfo ag G T τ h r v ≠ [])
    (π : Profile S) :
    cellLike ownerInfo ag G ε T τ h r v π =
      ((positionsWithLabel y T).map fun q => wtR (combine ag G σ τ) r q * likeAt ag G ε π τ T r q).sum /
        cellMass ownerInfo ag G T τ h r v := by
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hq0
  have hq0y := (ownerInfo_mem_cls ag G hvy q0).1 h1
  have hagree : ∀ q : Path T, q.subtree.label? = some y → ∀ e ∈ q.gHist ag G, h e.1 = σ e.1 := by
    intro q hq e he
    rw [hpgr q q0 y hyG hq hq0y] at he
    have e1 := Path.hist_of_reachP ag G h τ r q0 h2 e he
    rw [hpgr q0 v y hyG hq0y hvy] at he
    exact e1.trans (Path.hist_of_follows ag G σ v hv e he).symm
  unfold cellLike
  rw [cellSum_eq ag G hvy τ h r]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  unfold wtR
  rw [Path.reachP_combine_congr ag G h σ τ r q (hagree q ((mem_positionsWithLabel y q).1 hq))]

/-- **every shortfall vanishes**: under root dominance and perfect group recall, committing to
the plan's action costs nothing in any cell -/
theorem shortfall_eq_zero_of_root (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (σ : Profile S)
    (v : Path T) (hv : v.follows ag G σ = true) {y : S.Y} (hvy : v.subtree.label? = some y)
    (hyG : ag y ∈ G) (τ : Profile S) (r : Res T)
    (hdom : ∀ σ' : Profile S, like ag G ε σ τ T r ≤ like ag G ε σ' τ T r) (h : Profile S)
    (hne : cellE ownerInfo ag G T τ h r v ≠ []) :
    (pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v (Function.update ρ y (σ y))) -
      (pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v ρ) = 0 := by
  have hm := cellMass_pos ownerInfo ag G hne
  have hle : ∀ ρ, cellLike ownerInfo ag G ε T τ h r v σ ≤ cellLike ownerInfo ag G ε T τ h r v ρ := by
    intro ρ
    rw [cellLike_eq_of_hist ag G ε hpgr σ v hv hvy hyG τ h r hne σ,
      cellLike_eq_of_hist ag G ε hpgr σ v hv hvy hyG τ h r hne ρ]
    exact div_le_div_of_nonneg_right (wsum_le_of_root ag G ε hT hpgr hyG σ τ r hdom ρ) hm.le
  have e1 : (pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v ρ) =
      cellLike ownerInfo ag G ε T τ h r v σ :=
    le_antisymm (pmin_le _ σ) (le_pmin hle)
  have e2 : (pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v (Function.update ρ y (σ y))) ≤
      cellLike ownerInfo ag G ε T τ h r v σ := by
    refine (pmin_le _ σ).trans (le_of_eq ?_)
    rw [Function.update_eq_self]
  have e3 : (pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v ρ) ≤
      pmin fun ρ => cellLike ownerInfo ag G ε T τ h r v (Function.update ρ y (σ y)) :=
    le_pmin fun ρ => pmin_le _ _
  linarith

theorem riskZ_eodpsuw_Dec_eq_zero_of_root (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (σ : Profile S)
    (v : Path T) (hv : v.follows ag G σ = true) {y : S.Y} (hvy : v.subtree.label? = some y)
    (hyG : ag y ∈ G) (τ : Profile S) (r : Res T)
    (hdom : ∀ σ' : Profile S, like ag G ε σ τ T r ≤ like ag G ε σ' τ T r) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r v y (σ y) = 0 := by
  refine le_antisymm (lmax_le' _ le_rfl fun h hh => ?_) (riskZ_eodpsuw_Dec_nonneg ownerInfo ag G ε τ r v y _)
  have hne : cellE ownerInfo ag G T τ h r v ≠ [] := by
    have := (List.mem_filter.1 hh).2
    simpa [List.isEmpty_iff] using this
  exact (shortfall_eq_zero_of_root ag G ε hT hpgr σ v hv hvy hyG τ r hdom h hne).le

/-- **eodpsuw vanishes on the outcomes of a root-dominant plan** under perfect group recall -/
theorem Rb_eodpsuw_eq_zero_of_root (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (σ : Profile S)
    (hdom : RootDom ag ε T G σ) (o : Path T) (ho : o.follows ag G σ = true) :
    Rb_eodpsuw ownerInfo ag G ε T o = 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pathSum_nonpos ag G _ fun x hx hg => ?_)
    (Rb_eodpsuw_nonneg ownerInfo ag G ε o)
  obtain ⟨y, child, hxy, hyG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.1.subtree.label? = some y := by rw [hxy]; rfl
  obtain ⟨⟨y', a⟩, hsa⟩ : ∃ ya, x.2.actAt = some ya := by
    cases hact : x.2.actAt with
    | none =>
      have := Step.isDec_of_isGdec hg x.2
      rw [(Step.actAt_eq_none_iff x.2).1 hact] at this; cases this
    | some ya => exact ⟨ya, rfl⟩
  have hy' : y' = y := by
    have := Step.label_of_actAt x.2 hsa
    rw [hlab] at this
    exact (Option.some.inj this).symm
  subst hy'
  have ha : a = σ y' := Path.follows_prefix ag G σ o ho x hx hg y' a hsa
  subst ha
  rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r x.1 x.2 hsa]
  refine (riskZ_eodpsuw_Dec_eq_zero_of_root ag G ε hT hpgr σ x.1
    (Path.follows_of_mem_prefixes ag G σ o ho x hx) hlab hyG τ r fun σ' => ?_).le
  rw [hdom τ r]
  exact pmin_le _ σ'

end eodpsuw

/-! ### The axiom -/

namespace RF

variable (R : RF K)

/-- (DomZero-pgr): under perfect group recall, a plan whose part of every nonempty subgroup is
root-dominant for that subgroup (in every scenario of the subgroup) gives backward
responsibility `0` at every outcome it allows -/
def DomZeroPGR {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), T.PerfectGroupRecall ag G →
      ∀ σ : Profile S, (∀ H ⊆ G, H.Nonempty → RootDom ag ε T H σ) →
        ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-- (DomZero-ci): the same under complete information of the group -/
def DomZeroCI {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
      ∀ σ : Profile S, (∀ H ⊆ G, H.Nonempty → RootDom ag ε T H σ) →
        ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

theorem DomZeroPGR_DomZeroCI (h : R.DomZeroPGR) : R.DomZeroCI :=
  fun S ag T hT ε _ G hci σ hσ q hq hf =>
    h S ag T hT ε G (GTree.perfectGroupRecall_of_ci ag G hci) σ hσ q hq hf

/-- (DomZero-pgr) passes to functions in between `0` and a function with it -/
theorem DomZeroPGR_of_le {R' : RF K} (h : R'.DomZeroPGR)
    (hle : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
        0 ≤ R.Rb S ag T ε G p ∧ R.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p) :
    R.DomZeroPGR := fun S ag T hT ε _ G hpgr σ hσ q hq hf =>
  le_antisymm ((hle S ag T ε G q).2.trans (h S ag T hT ε G hpgr σ hσ q hq hf).le) (hle S ag T ε G q).1

end RF

/-- **eodpsuw has (DomZero-pgr)** -/
theorem eodpsuw_DomZeroPGR : (eodpsuw (ownerInfos K)).DomZeroPGR := by
  intro I O _ S ag T hT ε _ G hpgr σ hσ q _ hf
  show Rb_eodpsuw ownerInfo ag G ε T q = 0
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact Rb_eodpsuw_empty ownerInfo ag ε q
  · exact Rb_eodpsuw_eq_zero_of_root ag G ε hT hpgr σ (hσ G subset_rfl hne) q hf

/-- **PLW has (DomZero-pgr)**: it lies between `0` and eodpsuw -/
theorem eodksuw_DomZeroPGR : (eodksuw (ownerInfos K)).DomZeroPGR :=
  RF.DomZeroPGR_of_le _ eodpsuw_DomZeroPGR fun S ag T ε _ G p =>
    ⟨Rb_eodksuw_nonneg ownerInfo ag G ε p, (eodksuw_le_eodpsuw S ag T ε G p).1⟩

/-! ### Path lemmas for the atom closure -/

section pathlemmas
variable {I : Type} [DecidableEq I]

/-- the labels in the subtree of a node of label `y` lie inside -/
theorem mem_inLabels_of_subtree {y : S.Y} : ∀ {t : GTree S O K} (q : Path t),
    q.subtree.label? = some y → ∀ {z : S.Y}, z ∈ q.subtree.decLabels → z ∈ t.inLabels y
  | .decision y' child, .here, hq, z, hz => by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hq
      simp only [GTree.inLabels, if_pos hq]
      exact hz
  | .outcome _, .here, hq, _, _ => by cases hq
  | .ambiguity _ _, .here, hq, _, _ => by cases hq
  | .chance _ _ _, .here, hq, _, _ => by cases hq
  | .decision y' child, .cons (.dec a) q, hq, z, hz => by
      by_cases hy : y' = y
      · simp only [GTree.inLabels, if_pos hy]
        exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, GTree.decLabels_subtree q hz⟩)
      · simp only [GTree.inLabels, if_neg hy, List.mem_flatMap]
        exact ⟨a, Ix.mem_elems _ a, mem_inLabels_of_subtree q hq hz⟩
  | .ambiguity _ _, .cons (.amb i) q, hq, z, hz => by
      simp only [GTree.inLabels, List.mem_flatMap]
      exact ⟨i, Ix.mem_elems _ i, mem_inLabels_of_subtree q hq hz⟩
  | .chance _ _ _, .cons (.chn i) q, hq, z, hz => by
      simp only [GTree.inLabels, List.mem_flatMap]
      exact ⟨i, Ix.mem_elems _ i, mem_inLabels_of_subtree q hq hz⟩

/-- the labels on the path to a node of label `y` lie outside (no node lies below a node of its
own label) -/
theorem mem_outLabels_of_prefix {y : S.Y} : ∀ {t : GTree S O K}, t.WF → ∀ (q : Path t),
    q.subtree.label? = some y → ∀ x ∈ q.prefixes, ∀ {z : S.Y}, x.1.subtree.label? = some z →
      z ∈ t.outLabels y
  | _, _, .here, _, x, hx, _, _ => by simp [Path.prefixes] at hx
  | .decision y' child, ht, .cons (.dec a) q, hq, x, hx, z, hz => by
      have hy : y' ≠ y := by
        rintro rfl
        exact (occ_iff_countLabel_ne_zero y' (child a)).1 ⟨q, hq⟩ (ht.countLabel_child a)
      simp only [GTree.outLabels, if_neg hy, List.mem_cons, List.mem_flatMap]
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · left
        simpa [GTree.label?] using hz.symm
      · exact Or.inr ⟨a, Ix.mem_elems _ a, mem_outLabels_of_prefix (ht.decision a) q hq x' hx' hz⟩
  | .ambiguity _ _, ht, .cons (.amb i) q, hq, x, hx, z, hz => by
      simp only [GTree.outLabels, List.mem_flatMap]
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact ⟨i, Ix.mem_elems _ i, mem_outLabels_of_prefix (ht.ambiguity i) q hq x' hx' hz⟩
  | .chance _ _ _, ht, .cons (.chn i) q, hq, x, hx, z, hz => by
      simp only [GTree.outLabels, List.mem_flatMap]
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact ⟨i, Ix.mem_elems _ i, mem_outLabels_of_prefix (ht.chance.2.2 i) q hq x' hx' hz⟩

/-- a node on the path to a node of label `y` is nested with it -/
theorem nestPairs_of_prefix {y : S.Y} : ∀ {t : GTree S O K} (q : Path t),
    q.subtree.label? = some y → ∀ x ∈ q.prefixes, ∀ {z : S.Y}, x.1.subtree.label? = some z →
      (z, y) ∈ t.nestPairs
  | _, .here, _, x, hx, _, _ => by simp [Path.prefixes] at hx
  | .decision y' child, .cons (.dec a) q, hq, x, hx, z, hz => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · have : z = y' := by simpa [GTree.label?] using hz.symm
        subst this
        exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨rfl, GTree.mem_decLabels_of_label q hq⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inr (nestPairs_of_prefix q hq x' hx' hz)⟩
  | .ambiguity _ _, .cons (.amb i) q, hq, x, hx, z, hz => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nestPairs_of_prefix q hq x' hx' hz⟩
  | .chance _ _ _, .cons (.chn i) q, hq, x, hx, z, hz => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact GTree.mem_nestPairs_chance.2 ⟨i, nestPairs_of_prefix q hq x' hx' hz⟩

/-- a decision prefix of the group contributes an entry to the history -/
theorem Path.gHist_entry_of_prefix (ag : OwnerMap S I) (H : Group I) : ∀ {t : GTree S O K} (q : Path t),
    ∀ x ∈ q.prefixes, ∀ {z : S.Y}, x.1.subtree.label? = some z → ag z ∈ H →
      ∃ e ∈ q.gHist ag H, e.1 = z
  | _, .here, x, hx, _, _, _ => by simp [Path.prefixes] at hx
  | .decision y' child, .cons (.dec a) q, x, hx, z, hz, hzH => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · have : z = y' := by simpa [GTree.label?] using hz.symm
        subst this
        exact ⟨⟨z, a⟩, List.mem_append_left _ (by simp [hzH]), rfl⟩
      · obtain ⟨e, he, rfl⟩ := Path.gHist_entry_of_prefix ag H q x' hx' hz hzH
        exact ⟨e, List.mem_append_right _ he, rfl⟩
  | .ambiguity _ _, .cons (.amb _) q, x, hx, z, hz, hzH => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact Path.gHist_entry_of_prefix ag H q x' hx' hz hzH
  | .chance _ _ _, .cons (.chn _) q, x, hx, z, hz, hzH => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [GTree.label?] at hz
      · exact Path.gHist_entry_of_prefix ag H q x' hx' hz hzH

/-- reachability depends only on the profile at the labels on the path -/
theorem Path.reachP_congr_prefix (π π' : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    (∀ x ∈ q.prefixes, ∀ z, x.1.subtree.label? = some z → π z = π' z) →
      Path.reachP π r q = Path.reachP π' r q
  | _, _, .here, _ => rfl
  | .decision y' _, r, .cons (.dec a) q, h => by
      have h0 := h ⟨.here, .dec a⟩ List.mem_cons_self y' rfl
      have ih := Path.reachP_congr_prefix π π' (r a) q fun x hx z hz =>
        h ⟨.cons (.dec a) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) z hz
      simp only [Path.reachP, h0, ih]
  | .ambiguity _ _, (i, r), .cons (.amb j) q, h => by
      have ih := Path.reachP_congr_prefix π π' (r j) q fun x hx z hz =>
        h ⟨.cons (.amb j) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) z hz
      simp only [Path.reachP, ih]
  | .chance _ _ _, r, .cons (.chn j) q, h => by
      have ih := Path.reachP_congr_prefix π π' (r j) q fun x hx z hz =>
        h ⟨.cons (.chn j) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) z hz
      simp only [Path.reachP, ih]

end pathlemmas

/-! ### The atom closure: fictitious groups through the singleton subgroups -/

section fict
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {T : GTree S O K}

/-- in the cell of a fictitious group owning a union of atoms, the plan's action costs nothing
when the plan is root-dominant for the owner of the information set -/
theorem shortfall_fict_eq_zero (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) {M : Finset S.Y}
    (hM : M ∈ atomSets ag T G) (σ : Profile S) (v : Path T)
    (hv : v.follows (agFict ag M) {none} σ = true) {y : S.Y} (hvy : v.subtree.label? = some y)
    (hyM : y ∈ M) (τ' : Profile S) (r : Res T)
    (hdom : ∀ (τ : Profile S) (σ' : Profile S), like ag {ag y} ε σ τ T r ≤ like ag {ag y} ε σ' τ T r)
    (h : Profile S) (hne : cellE ownerInfo (agFict ag M) {none} T τ' h r v ≠ []) :
    (pmin fun ρ => cellLike ownerInfo (agFict ag M) {none} ε T τ' h r v (Function.update ρ y (σ y))) -
      (pmin fun ρ => cellLike ownerInfo (agFict ag M) {none} ε T τ' h r v ρ) = 0 := by
  set F := agFict ag M with hF
  have hmF := agFict_mem_of_atomSets hM
  have hFm : ∀ z, F z ∈ ({none} : Finset (Option I)) ↔ z ∈ M := agFict_mem_iff ag M
  have hyG : ag y ∈ G := hmF y ((hFm y).2 hyM)
  have hpgrF : T.PerfectGroupRecall F {none} := hpgr.mono hmF
  have hpgri : T.PerfectGroupRecall ag {ag y} := hpgr.mono fun z hz => by
    rw [Finset.mem_singleton] at hz; rw [hz]; exact hyG
  have hatom := (mem_atomSets.1 hM).2
  -- the own past agrees with the plan on the history of the fictitious group
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo F {none}).1 hq0
  have hq0y := (ownerInfo_mem_cls F {none} hvy q0).1 h1
  have hyF : F y ∈ ({none} : Finset (Option I)) := (hFm y).2 hyM
  have hagree : ∀ q : Path T, q.subtree.label? = some y → ∀ e ∈ q.gHist F {none}, h e.1 = σ e.1 := by
    intro q hq e he
    rw [hpgrF q q0 y hyF hq hq0y] at he
    have e1 := Path.hist_of_reachP F {none} h τ' r q0 h2 e he
    rw [hpgrF q0 v y hyF hq0y hvy] at he
    exact e1.trans (Path.hist_of_follows F {none} σ v hv e he).symm
  have hm := cellMass_pos ownerInfo F {none} hne
  -- the comparison with an arbitrary `ρ`
  have key : ∀ ρ : Profile S,
      cellLike ownerInfo F {none} ε T τ' h r v (fun z => if ag z = ag y then σ z else ρ z) ≤
        cellLike ownerInfo F {none} ε T τ' h r v ρ := by
    intro ρ
    let τh : Profile S := fun z => if z ∈ M then (if z ∈ T.inLabels y then ρ z else h z) else τ' z
    have hsum := wsum_le_of_root ag {ag y} ε hT hpgri (Finset.mem_singleton_self _) σ τh r
      (hdom τh) ρ
    -- the weights agree
    have hw : ∀ q ∈ positionsWithLabel y T,
        wtR (combine F {none} h τ') r q = wtR (combine ag {ag y} σ τh) r q := by
      intro q hq
      have hql := (mem_positionsWithLabel y q).1 hq
      unfold wtR
      rw [Path.reachP_congr_prefix _ _ r q fun x hx z hz => ?_]
      have hnest := nestPairs_of_prefix q hql x hx hz
      have hout := mem_outLabels_of_prefix hT q hql x hx hz
      show (if F z ∈ ({none} : Finset (Option I)) then h z else τ' z) =
        (if ag z ∈ ({ag y} : Finset I) then σ z else τh z)
      by_cases hzi : ag z = ag y
      · have hzM : z ∈ M := (hatom _ hnest hzi).2 hyM
        rw [if_pos ((hFm z).2 hzM), if_pos (Finset.mem_singleton.2 hzi)]
        obtain ⟨e, he, rfl⟩ := Path.gHist_entry_of_prefix F {none} q x hx hz ((hFm _).2 hzM)
        exact hagree q hql e he
      · rw [if_neg (fun h' => hzi (Finset.mem_singleton.1 h'))]
        by_cases hzM : z ∈ M
        · have hzin : z ∉ T.inLabels y :=
            inLabels_outLabels_disjoint F {none} hpgrF hyF hout ((hFm z).2 hzM)
          rw [if_pos ((hFm z).2 hzM)]
          simp only [τh, if_pos hzM, if_neg hzin]
        · rw [if_neg (fun h' => hzM ((hFm z).1 h'))]
          simp only [τh, if_neg hzM]
    -- the likelihoods below the members agree
    have hown : ∀ q : Path T, q.subtree.label? = some y → ∀ z ∈ q.subtree.decLabels,
        ag z = ag y → z ∈ M := by
      intro q hql z hz hzi
      rcases GTree.mem_decLabels_label hql hz with rfl | hn
      · exact hyM
      · exact (hatom _ (GTree.nestPairs_subtree q hn) hzi.symm).1 hyM
    have hl1 : ∀ q ∈ positionsWithLabel y T,
        likeAt F {none} ε ρ τ' T r q = likeAt ag {ag y} ε ρ τh T r q := by
      intro q hq
      have hql := (mem_positionsWithLabel y q).1 hq
      refine like_congr_comb ε F {none} ag {ag y} ρ τ' ρ τh q.subtree (fun z hz => ?_) _
      have hzin := mem_inLabels_of_subtree q hql hz
      by_cases hzM : z ∈ M
      · rw [if_pos ((hFm z).2 hzM)]
        by_cases hzi : ag z = ag y
        · rw [if_pos (Finset.mem_singleton.2 hzi)]
        · rw [if_neg (fun h' => hzi (Finset.mem_singleton.1 h'))]
          simp only [τh, if_pos hzM, if_pos hzin]
      · have hzi : ag z ≠ ag y := fun e => hzM (hown q hql z hz e)
        rw [if_neg (fun h' => hzM ((hFm z).1 h')), if_neg (fun h' => hzi (Finset.mem_singleton.1 h'))]
        simp only [τh, if_neg hzM]
    have hl2 : ∀ q ∈ positionsWithLabel y T,
        likeAt F {none} ε (fun z => if ag z = ag y then σ z else ρ z) τ' T r q =
          likeAt ag {ag y} ε σ τh T r q := by
      intro q hq
      have hql := (mem_positionsWithLabel y q).1 hq
      refine like_congr_comb ε F {none} ag {ag y} _ τ' σ τh q.subtree (fun z hz => ?_) _
      have hzin := mem_inLabels_of_subtree q hql hz
      by_cases hzM : z ∈ M
      · rw [if_pos ((hFm z).2 hzM)]
        by_cases hzi : ag z = ag y
        · rw [if_pos (Finset.mem_singleton.2 hzi)]
          simp only [if_pos hzi]
        · rw [if_neg (fun h' => hzi (Finset.mem_singleton.1 h'))]
          simp only [τh, if_pos hzM, if_pos hzin, if_neg hzi]
      · have hzi : ag z ≠ ag y := fun e => hzM (hown q hql z hz e)
        rw [if_neg (fun h' => hzM ((hFm z).1 h')), if_neg (fun h' => hzi (Finset.mem_singleton.1 h'))]
        simp only [τh, if_neg hzM]
    unfold cellLike
    rw [cellSum_eq F {none} hvy τ' h r, cellSum_eq F {none} hvy τ' h r]
    refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (hsum.trans (le_of_eq ?_))) hm.le
    · exact congrArg List.sum (List.map_congr_left fun q hq => by rw [hw q hq, hl2 q hq])
    · exact congrArg List.sum (List.map_congr_left fun q hq => by rw [hw q hq, hl1 q hq])
  have hupd : ∀ ρ : Profile S, Function.update (fun z => if ag z = ag y then σ z else ρ z) y (σ y) =
      fun z => if ag z = ag y then σ z else ρ z := fun ρ =>
    Function.update_eq_self_iff.2 (by simp)
  have e1 : (pmin fun ρ => cellLike ownerInfo F {none} ε T τ' h r v (Function.update ρ y (σ y))) ≤
      pmin fun ρ => cellLike ownerInfo F {none} ε T τ' h r v ρ :=
    le_pmin fun ρ => (pmin_le _ (fun z => if ag z = ag y then σ z else ρ z)).trans
      (by rw [hupd ρ]; exact key ρ)
  have e2 : (pmin fun ρ => cellLike ownerInfo F {none} ε T τ' h r v ρ) ≤
      pmin fun ρ => cellLike ownerInfo F {none} ε T τ' h r v (Function.update ρ y (σ y)) :=
    le_pmin fun ρ => pmin_le _ _
  linarith

/-- every fictitious group owning a union of atoms gets `0` under eodpsuw -/
theorem Rb_eodpsuw_fict_eq_zero (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) {M : Finset S.Y}
    (hM : M ∈ atomSets ag T G) (σ : Profile S) (hσ : ∀ i ∈ G, RootDom ag ε T {i} σ) (o : Path T)
    (ho : o.follows ag G σ = true) : Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T o = 0 := by
  have hmF := agFict_mem_of_atomSets hM
  have hoF := Path.follows_mono_mem ag (agFict ag M) hmF σ o ho
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pathSum_nonpos _ _ _ fun x hx hg => ?_)
    (Rb_eodpsuw_nonneg ownerInfo (agFict ag M) {none} ε o)
  obtain ⟨y, child, hxy, hyF⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hg
  have hyM : y ∈ M := (agFict_mem_iff ag M y).1 hyF
  have hlab : x.1.subtree.label? = some y := by rw [hxy]; rfl
  obtain ⟨⟨y', a⟩, hsa⟩ : ∃ ya, x.2.actAt = some ya := by
    cases hact : x.2.actAt with
    | none =>
      have := Step.isDec_of_isGdec hg x.2
      rw [(Step.actAt_eq_none_iff x.2).1 hact] at this; cases this
    | some ya => exact ⟨ya, rfl⟩
  have hy' : y' = y := by
    have := Step.label_of_actAt x.2 hsa
    rw [hlab] at this
    exact (Option.some.inj this).symm
  subst hy'
  have ha : a = σ y' := Path.follows_prefix _ _ σ o hoF x hx hg y' a hsa
  subst ha
  rw [riskZ_eodpsuw_eq_dec ownerInfo _ _ ε τ r x.1 x.2 hsa]
  refine lmax_le' _ le_rfl fun h hh => ?_
  have hne : cellE ownerInfo (agFict ag M) {none} T τ h r x.1 ≠ [] := by
    have := (List.mem_filter.1 hh).2
    simpa [List.isEmpty_iff] using this
  have hyG : ag y' ∈ G := hmF y' hyF
  refine (shortfall_fict_eq_zero ag G ε hT hpgr hM σ x.1
    (Path.follows_of_mem_prefixes _ _ σ o hoF x hx) hlab hyM τ r (fun τ' σ' => ?_) h hne).le
  rw [hσ (ag y') hyG τ' r]
  exact pmin_le _ σ'

end fict

/-- **eodpsuw.t has (DomZero-pgr)** -/
theorem eodpsuw_t_DomZeroPGR : (eodpsuw_t K).DomZeroPGR := by
  intro I O _ S ag T hT ε _ G hpgr σ hσ q _ hf
  have hσ1 : ∀ i ∈ G, RootDom ag ε T {i} σ := fun i hi =>
    hσ {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  have hz : ∀ M ∈ atomSets ag T G, (eodpsuw (ownerInfos K)).Rb S (agFict ag M) T ε {none} q = 0 :=
    fun M hM => Rb_eodpsuw_fict_eq_zero ag G ε hT hpgr hM σ hσ1 q hf
  exact le_antisymm ((eodpsuw (ownerInfos K)).atomClosure_Rb_le ag T ε fun M hM => (hz M hM).le)
    ((hz ∅ (empty_mem_atomSets ag T G)).symm.le.trans
      ((eodpsuw (ownerInfos K)).le_atomClosure_Rb ag T ε (empty_mem_atomSets ag T G) q))

/-- **PLW.t has (DomZero-pgr)**: it lies between `0` and eodpsuw.t -/
theorem eodksuw_t_DomZeroPGR : (eodksuw_t K).DomZeroPGR :=
  RF.DomZeroPGR_of_le _ eodpsuw_t_DomZeroPGR fun S ag T ε _ G p =>
    ⟨(Rb_eodksuw_nonneg ownerInfo (agFict ag ∅) {none} ε p).trans
        ((eodksuw (ownerInfos K)).le_atomClosure_Rb ag T ε (empty_mem_atomSets ag T G) p),
      (eodksuw_t_le_eodpsuw_t S ag T ε G p).1⟩

/-- the four candidates have (DomZero-pgr), hence (DomZero-ci) -/
theorem candidates_DomZeroPGR :
    (eodpsuw (ownerInfos K)).DomZeroPGR ∧ (eodpsuw_t K).DomZeroPGR ∧ (eodksuw (ownerInfos K)).DomZeroPGR ∧
      (eodksuw_t K).DomZeroPGR :=
  ⟨eodpsuw_DomZeroPGR, eodpsuw_t_DomZeroPGR, eodksuw_DomZeroPGR, eodksuw_t_DomZeroPGR⟩

/-- and (DomZero-ci) -/
theorem candidates_DomZeroCI :
    (eodpsuw (ownerInfos K)).DomZeroCI ∧ (eodpsuw_t K).DomZeroCI ∧ (eodksuw (ownerInfos K)).DomZeroCI ∧ (eodksuw_t K).DomZeroCI :=
  ⟨RF.DomZeroPGR_DomZeroCI _ eodpsuw_DomZeroPGR, RF.DomZeroPGR_DomZeroCI _ eodpsuw_t_DomZeroPGR,
    RF.DomZeroPGR_DomZeroCI _ eodksuw_DomZeroPGR, RF.DomZeroPGR_DomZeroCI _ eodksuw_t_DomZeroPGR⟩

/-! ### odrsuw fails (DomZero-pgr)

`WEAK_FORMS.md` §3.4: chance `2/3` leads to `d2`, `1/3` to `d5`, one information set of `i`; at
`d2` `x` is harmless and `y` harmful, at `d5` the reverse.  `x` has probability `1/3` against
`2/3` and is root-dominant; odrsuw charges `1` at "`d5`, `x`" (its maximum over the members
ignores the chance weights), eodpsuw `0`. -/

/-- a decidable test of root dominance -/
theorem rootDom_of_check {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ε : Event O} [DecidablePred ε]
    {T : GTree S O K} {H : Group I} {σ : Profile S}
    (h : (S.allProfiles.all fun τ => T.allRes.all fun r =>
      decide (like ag H ε σ τ T r = pmin fun σ' => like ag H ε σ' τ T r)) = true) :
    RootDom ag ε T H σ := by
  intro τ r
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h τ (S.mem_allProfiles τ) r (T.mem_allRes r)

namespace Examples.DomCoin

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `d2`: `x` harmless, `y` harmful -/
def d2 : GTree Sg Bool ℚ := .decision 0 ![.outcome false, .outcome true]
/-- `d5`: `x` harmful, `y` harmless -/
def d5 : GTree Sg Bool ℚ := .decision 0 ![.outcome true, .outcome false]
/-- chance `2/3` to `d2`, `1/3` to `d5`; the two nodes form one information set -/
def T : GTree Sg Bool ℚ := .chance (.fin 1) ![2 / 3, 1 / 3] ![d2, d5]

/-- the plan `x` -/
def σ : Profile Sg := fun _ => 0

/-- "`d5`, `x`" -/
def o : Path T := .cons (.chn 1) (.cons (.dec 0) .here)

theorem wf : T.WF := by decide +kernel
theorem pgr : T.PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)
theorem dom : RootDom ag ε T G σ := rootDom_of_check (by decide +kernel)
theorem o_outcome : o.subtree.isOutcome = true := rfl
theorem o_follows : o.follows ag G σ = true := by decide +kernel

theorem Rb_odrsuw_o : Rb_odrsuw ownerInfo ag G ε T o = 1 := by decide +kernel
theorem Rb_eodpsuw_o : Rb_eodpsuw ownerInfo ag G ε T o = 0 := by decide +kernel

end Examples.DomCoin

open Examples.DomCoin in
/-- **odrsuw fails (DomZero-pgr)** -/
theorem odrsuw_not_DomZeroPGR : ¬ (odrsuw (ownerInfos ℚ)).DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  have e : Rb_odrsuw ownerInfo ag G ε T o = 0 := this
  rw [Rb_odrsuw_o] at e
  norm_num at e

open Examples.DomCoin in
/-- odrsuw.t fails it too (it lies above odrsuw) -/
theorem odrsuw_t_not_DomZeroPGR : ¬ (odrsuw_t ℚ).DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  have hle : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G o ≤ (odrsuw_t ℚ).Rb Sg ag T ε G o :=
    RF.le_atomClosure_Rb_self (odrsuw (ownerInfos ℚ)) ag T ε odrsuw_ownOnly o
  have e : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G o = 1 := Rb_odrsuw_o
  have : (1 : ℚ) ≤ 0 := by rw [← e, ← this]; exact hle
  norm_num at this

end Responsibility
