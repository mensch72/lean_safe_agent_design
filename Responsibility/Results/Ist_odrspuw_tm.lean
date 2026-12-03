import Responsibility.Results.INDclosureChain
import Responsibility.Results.NoPContAMF
import Responsibility.Results.WeightedInv

/-!
# odrspuw.tm (7hi) fails (ISTna), hence (ISTout)

The (IND) orbit of odrspuw.tm merges two complete-information nodes of one owner only when one
lies *directly* below the other.  A sure-thing chance node between them blocks the merge, and
the orbit has no (IST) move that could remove it.

**The invariant** `DInv ag T`: every complete-information label has at most two actions, and of
two complete-information labels of one owner with a node of the second *directly* below a node
of the first (`dirPairs`) the second has a single action.  (`LowInv` of
`Results/INDclosureChain.lean` asks this for every nesting, `dirPairs ⊆ nestPairs`.)  Every
(IND) move then merges a single-action inner node, so odrspuw.t does not change (`odrspuw_t_INDb1`),
and the invariant is kept: a merge of an outer node with a single-action inner one makes the
merged node the parent of the inner node's children (`IND.dir_fwd`, `IND.dir_bwd`; renamings and
absent owners do not matter).  So on such a tree odrspuw.tm is odrspuw.t
(`odrspuw_tm_val_eq_of_dir`).

**The witness.**  The re-split `TR` of `Results/INDclosureChain.lean` (`r`: `c`, or go on to `m`:
`stop`, `c'`; below `c`, `c'` fair coins between harm and `j`'s information set), both nodes owned
by `i`: odrspuw.tm is at least `3/2` there (merge, permute the actions, split the other way:
`odrspuw_tm_TR_after`).  With a sure-thing chance node between `r` and `m` (`TRt`) nothing can be
merged, `DInv` holds (no two decision nodes of `i` are adjacent), and odrspuw.tm is odrspuw.t,
`1` (kernel).  Removing the sure-thing node is an (ISTna) step: **7hi ISTna ✗** `odrspuw_tm_not_ISTna`,
and since (ISTout) contains the sure-thing chance nodes, **7hi ISTout ✗** `odrspuw_tm_not_ISTout`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Ist_odrspuw_tm

variable {S S' : Sig} {O O' : Type}

/-! ### Directly nested pairs -/

/-- the pairs (label of a decision node, label of a decision node directly below it) -/
def dirPairs : GTree S O ℚ → List (S.Y × S.Y)
  | .outcome _ => []
  | .decision y child => (S.act y).elems.flatMap fun a =>
      ((child a).label?.toList.map fun v => (y, v)) ++ dirPairs (child a)
  | .ambiguity ι child => ι.elems.flatMap fun i => dirPairs (child i)
  | .chance ι _ child => ι.elems.flatMap fun i => dirPairs (child i)

theorem mem_dir_decision {y u v : S.Y} {child : S.Act y → GTree S O ℚ} :
    (u, v) ∈ dirPairs (.decision y child) ↔
      ∃ a, (u = y ∧ (child a).label? = some v) ∨ (u, v) ∈ dirPairs (child a) := by
  simp only [dirPairs, List.mem_flatMap, List.mem_append, List.mem_map, Option.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, ⟨w, hw, rfl, rfl⟩ | h⟩
    · exact ⟨a, Or.inl ⟨rfl, hw⟩⟩
    · exact ⟨a, Or.inr h⟩
  · rintro ⟨a, ⟨rfl, hv⟩ | h⟩
    · exact ⟨a, Ix.mem_elems _ a, Or.inl ⟨v, hv, rfl, rfl⟩⟩
    · exact ⟨a, Ix.mem_elems _ a, Or.inr h⟩

theorem mem_dir_ambiguity {ι : Ix} {u v : S.Y} {child : ι.T → GTree S O ℚ} :
    (u, v) ∈ dirPairs (.ambiguity ι child) ↔ ∃ i, (u, v) ∈ dirPairs (child i) := by
  simp only [dirPairs, List.mem_flatMap]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Ix.mem_elems _ i, h⟩⟩

theorem mem_dir_chance {ι : Ix} {p : ι.T → ℚ} {u v : S.Y} {child : ι.T → GTree S O ℚ} :
    (u, v) ∈ dirPairs (.chance ι p child) ↔ ∃ i, (u, v) ∈ dirPairs (child i) := by
  simp only [dirPairs, List.mem_flatMap]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Ix.mem_elems _ i, h⟩⟩

theorem mem_decLabels_of_label {t : GTree S O K} {v : S.Y} (h : t.label? = some v) :
    v ∈ t.decLabels := by
  cases t with
  | decision y child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
  | _ => simp [GTree.label?] at h

/-- direct pairs are nested pairs -/
theorem nest_of_dir : ∀ {t : GTree S O ℚ} {u v : S.Y}, (u, v) ∈ dirPairs t → (u, v) ∈ t.nestPairs
  | .outcome _, _, _, h => by simp [dirPairs] at h
  | .decision _ _, _, _, h => by
      rcases mem_dir_decision.1 h with ⟨a, ⟨rfl, hv⟩ | h'⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨rfl, mem_decLabels_of_label hv⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inr (nest_of_dir h')⟩
  | .ambiguity _ _, _, _, h => by
      obtain ⟨i, hi⟩ := mem_dir_ambiguity.1 h
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nest_of_dir hi⟩
  | .chance _ _ _, _, _, h => by
      obtain ⟨i, hi⟩ := mem_dir_chance.1 h
      exact GTree.mem_nestPairs_chance.2 ⟨i, nest_of_dir hi⟩

/-! ### Along renamings -/

section tiso
variable {φ : SigHom S S'} {g : O → O'}

theorem _root_.Responsibility.TIso.root_label : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.label? = t.label?.map φ.f
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem _root_.Responsibility.TIso.dir_map : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t') {u v : S.Y},
    (u, v) ∈ dirPairs t → (φ.f u, φ.f v) ∈ dirPairs t'
  | _, _, .outcome _, _, _, hp => by simp [dirPairs] at hp
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, u, v, hp => by
      rcases mem_dir_decision.1 hp with ⟨a, ⟨rfl, hv⟩ | hp'⟩
      · have hh := h (φ.act a)
        rw [φ.actBack_act] at hh
        refine mem_dir_decision.2 ⟨φ.act a, Or.inl ⟨rfl, ?_⟩⟩
        rw [hh.root_label, hv]; rfl
      · have hh := h (φ.act a)
        rw [φ.actBack_act] at hh
        exact mem_dir_decision.2 ⟨φ.act a, Or.inr (TIso.dir_map hh hp')⟩
  | _, _, .ambiguity _ h, u, v, hp => by
      obtain ⟨i, hi⟩ := mem_dir_ambiguity.1 hp
      exact mem_dir_ambiguity.2 ⟨i, TIso.dir_map (h i) hi⟩
  | _, _, .chance _ _ h, u, v, hp => by
      obtain ⟨i, hi⟩ := mem_dir_chance.1 hp
      exact mem_dir_chance.2 ⟨i, TIso.dir_map (h i) hi⟩

theorem _root_.Responsibility.TIso.dir_of : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t') {u' v' : S'.Y},
    (u', v') ∈ dirPairs t' → ∃ u v, (u, v) ∈ dirPairs t ∧ φ.f u = u' ∧ φ.f v = v'
  | _, _, .outcome _, _, _, hp => by simp [dirPairs] at hp
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, u', v', hp => by
      rcases mem_dir_decision.1 hp with ⟨b, ⟨rfl, hv⟩ | hp'⟩
      · rw [(h b).root_label] at hv
        cases hl : (child (φ.actBack b)).label? with
        | none => rw [hl] at hv; cases hv
        | some v =>
          rw [hl] at hv
          exact ⟨y, v, mem_dir_decision.2 ⟨φ.actBack b, Or.inl ⟨rfl, hl⟩⟩, rfl,
            Option.some.inj hv⟩
      · obtain ⟨u, v, huv, e1, e2⟩ := TIso.dir_of (h b) hp'
        exact ⟨u, v, mem_dir_decision.2 ⟨φ.actBack b, Or.inr huv⟩, e1, e2⟩
  | _, _, .ambiguity _ h, u', v', hp => by
      obtain ⟨i, hi⟩ := mem_dir_ambiguity.1 hp
      obtain ⟨u, v, huv, e1, e2⟩ := TIso.dir_of (h i) hi
      exact ⟨u, v, mem_dir_ambiguity.2 ⟨i, huv⟩, e1, e2⟩
  | _, _, .chance _ _ h, u', v', hp => by
      obtain ⟨i, hi⟩ := mem_dir_chance.1 hp
      obtain ⟨u, v, huv, e1, e2⟩ := TIso.dir_of (h i) hi
      exact ⟨u, v, mem_dir_chance.2 ⟨i, huv⟩, e1, e2⟩

end tiso

/-! ### Along an (IND) merge -/

open INDnest

section ind
variable {y' : S.Y} {ι : Ix}

theorem relabel_dir {κ : Ix} (t : GTree (S.addLabel (.opt ι)) O ℚ) (u v : Option (Option S.Y)) :
    (u, v) ∈ dirPairs (t.relabel ((S.addLabel (.opt ι)).addLabelHom κ)) ↔
      ∃ a b, (a, b) ∈ dirPairs t ∧ u = some a ∧ v = some b := by
  constructor
  · intro h
    obtain ⟨a, b, hab, e1, e2⟩ := (TIso.ofRelabel ((S.addLabel (.opt ι)).addLabelHom κ) t).dir_of h
    exact ⟨a, b, hab, e1.symm, e2.symm⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact (TIso.ofRelabel ((S.addLabel (.opt ι)).addLabelHom κ) t).dir_map hab

theorem relabel_label {κ : Ix} (t : GTree (S.addLabel (.opt ι)) O K) :
    (t.relabel ((S.addLabel (.opt ι)).addLabelHom κ)).label? = t.label?.map some :=
  (TIso.ofRelabel ((S.addLabel (.opt ι)).addLabelHom κ) t).root_label

/-- the root label of the merged tree comes from the old one -/
theorem IND.label_fwd : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T') {z},
    T'.label? = some z → T.label? = some (gB z)
  | _, _, .outcome _, _, h => by cases h
  | _, _, .here l, _, h => by
      cases l with
      | merge child' other =>
        simp only [GTree.label?, Option.some.injEq] at h
        subst h; rfl
  | _, _, .decision _ _, _, h => by
      simp only [GTree.label?, Option.some.injEq] at h
      subst h; rfl
  | _, _, .ambiguity _ _, _, h => by cases h
  | _, _, .chance _ _ _, _, h => by cases h

/-- the root label of the old tree goes to the merged tree -/
theorem IND.label_bwd : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T'),
    some none ∉ T'.decLabels → some (some y') ∉ T'.decLabels → ∀ {z},
    T.label? = some z → T'.label? = some (hF y' z)
  | _, _, .outcome _, _, _, _, h => by cases h
  | _, _, .here l, _, _, _, h => by
      cases l with
      | merge child' other =>
        simp only [GTree.label?, Option.some.injEq] at h
        subst h; rw [hF_none]; rfl
  | _, _, .decision y _, H4, H5, _, h => by
      simp only [GTree.label?, Option.some.injEq] at h
      subst h
      rw [hF_of_ne (by rintro rfl; exact H4 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))
        (by rintro rfl; exact H5 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))]
      rfl
  | _, _, .ambiguity _ _, _, _, _, h => by cases h
  | _, _, .chance _ _ _, _, _, _, h => by cases h

/-- direct pairs of the merged tree come from the old tree: the merged node is the outer node,
or the inner node for its pairs with the inner node's children -/
theorem IND.dir_fwd : ∀ {T : GTree (S.addLabel (.opt ι)) O ℚ}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O ℚ}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T'),
    (none ∈ T'.decLabels → (none, some y') ∈ dirPairs T) ∧
      ∀ u v, (u, v) ∈ dirPairs T' →
        (gB u, gB v) ∈ dirPairs T ∨ (u = none ∧ (some y', gB v) ∈ dirPairs T)
  | _, _, .outcome _ => by simp [dirPairs, GTree.decLabels]
  | _, _, .here l => by
      cases l with
      | merge child' other =>
        have hpair : ((none : Option S.Y), some y') ∈ dirPairs (Tl child' other) :=
          mem_dir_decision.2 ⟨none, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨fun _ => hpair, fun u v huv => ?_⟩
        rcases mem_dir_decision.1 huv with ⟨j, ⟨rfl, hv⟩ | hj⟩
        · cases j with
          | inl c =>
            refine Or.inr ⟨rfl, ?_⟩
            simp only [Sum.elim_inl] at hv
            rw [relabel_label] at hv
            cases hl : (child' c).label? with
            | none => rw [hl] at hv; cases hv
            | some w =>
              rw [hl] at hv
              cases hv
              exact mem_dir_decision.2 ⟨none, Or.inr (mem_dir_decision.2 ⟨c, Or.inl ⟨rfl, hl⟩⟩)⟩
          | inr i =>
            refine Or.inl ?_
            simp only [Sum.elim_inr] at hv
            rw [relabel_label] at hv
            cases hl : (other i).label? with
            | none => rw [hl] at hv; cases hv
            | some w =>
              rw [hl] at hv
              cases hv
              exact mem_dir_decision.2 ⟨some i, Or.inl ⟨rfl, hl⟩⟩
        · refine Or.inl ?_
          cases j with
          | inl c =>
            obtain ⟨a, b, hab, rfl, rfl⟩ := (relabel_dir (child' c) u v).1 hj
            exact mem_dir_decision.2 ⟨none, Or.inr (mem_dir_decision.2 ⟨c, Or.inr hab⟩)⟩
          | inr i =>
            obtain ⟨a, b, hab, rfl, rfl⟩ := (relabel_dir (other i) u v).1 hj
            exact mem_dir_decision.2 ⟨some i, Or.inr hab⟩
  | .decision y child, _, .decision _ hc => by
      have ih := fun b => IND.dir_fwd (hc b)
      refine ⟨fun hz => ?_, fun u v huv => ?_⟩
      · rcases GTree.mem_decLabels_decision.1 hz with h | ⟨b, hb⟩
        · cases h
        · exact mem_dir_decision.2 ⟨_, Or.inr ((ih b).1 hb)⟩
      · rcases mem_dir_decision.1 huv with ⟨b, ⟨rfl, hv⟩ | h⟩
        · exact Or.inl (mem_dir_decision.2 ⟨_, Or.inl ⟨rfl, IND.label_fwd (hc b) hv⟩⟩)
        · rcases (ih b).2 u v h with h' | ⟨hu, h'⟩
          · exact Or.inl (mem_dir_decision.2 ⟨_, Or.inr h'⟩)
          · exact Or.inr ⟨hu, mem_dir_decision.2 ⟨_, Or.inr h'⟩⟩
  | .ambiguity κ child, _, .ambiguity _ hc => by
      have ih := fun i => IND.dir_fwd (hc i)
      refine ⟨fun hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
        exact mem_dir_ambiguity.2 ⟨i, (ih i).1 hi⟩
      · obtain ⟨i, hi⟩ := mem_dir_ambiguity.1 huv
        rcases (ih i).2 u v hi with h' | ⟨hu, h'⟩
        · exact Or.inl (mem_dir_ambiguity.2 ⟨i, h'⟩)
        · exact Or.inr ⟨hu, mem_dir_ambiguity.2 ⟨i, h'⟩⟩
  | .chance κ p child, _, .chance _ _ hc => by
      have ih := fun i => IND.dir_fwd (hc i)
      refine ⟨fun hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
        exact mem_dir_chance.2 ⟨i, (ih i).1 hi⟩
      · obtain ⟨i, hi⟩ := mem_dir_chance.1 huv
        rcases (ih i).2 u v hi with h' | ⟨hu, h'⟩
        · exact Or.inl (mem_dir_chance.2 ⟨i, h'⟩)
        · exact Or.inr ⟨hu, mem_dir_chance.2 ⟨i, h'⟩⟩

/-- direct pairs of the old tree go to the merged tree, except the merged pair -/
theorem IND.dir_bwd : ∀ {T : GTree (S.addLabel (.opt ι)) O ℚ}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O ℚ}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T'),
    some none ∉ T'.decLabels → some (some y') ∉ T'.decLabels →
    ∀ u v, (u, v) ∈ dirPairs T → (u = none ∧ v = some y') ∨ (hF y' u, hF y' v) ∈ dirPairs T'
  | _, _, .outcome _, _, _ => by simp [dirPairs]
  | _, _, .here l, H4, H5 => by
      cases l with
      | merge child' other =>
        have occ : ∀ w, some w ∈ (Tl' child' other).decLabels → hF y' w = some w := by
          intro w hw
          refine hF_of_ne ?_ ?_
          · rintro rfl; exact H4 hw
          · rintro rfl; exact H5 hw
        have dc : ∀ c, ∀ w ∈ (child' c).decLabels, some w ∈ (Tl' child' other).decLabels :=
          fun c w hw => (Tl'_dec child' other).2 (Or.inr (Or.inl ⟨c, w, hw, rfl⟩))
        have do' : ∀ i, ∀ w ∈ (other i).decLabels, some w ∈ (Tl' child' other).decLabels :=
          fun i w hw => (Tl'_dec child' other).2 (Or.inr (Or.inr ⟨i, w, hw, rfl⟩))
        intro u v huv
        rcases mem_dir_decision.1 huv with ⟨a, ⟨rfl, hv⟩ | ha⟩
        · cases a with
          | none =>
            simp only [Option.elim, GTree.label?, Option.some.injEq] at hv
            exact Or.inl ⟨rfl, hv.symm⟩
          | some i =>
            refine Or.inr ?_
            simp only [Option.elim] at hv
            rw [hF_none, occ v (do' i v (mem_decLabels_of_label hv))]
            refine mem_dir_decision.2 ⟨.inr i, Or.inl ⟨rfl, ?_⟩⟩
            simp only [Sum.elim_inr]
            rw [relabel_label, hv]; rfl
        · refine Or.inr ?_
          cases a with
          | none =>
            simp only [Option.elim] at ha
            rcases mem_dir_decision.1 ha with ⟨c, ⟨rfl, hv⟩ | hc⟩
            · rw [hF_inner, occ v (dc c v (mem_decLabels_of_label hv))]
              refine mem_dir_decision.2 ⟨.inl c, Or.inl ⟨rfl, ?_⟩⟩
              simp only [Sum.elim_inl]
              rw [relabel_label, hv]; rfl
            · obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs (nest_of_dir hc)
              rw [occ u (dc c u h1), occ v (dc c v h2)]
              exact mem_dir_decision.2 ⟨.inl c, Or.inr ((relabel_dir (child' c) _ _).2
                ⟨u, v, hc, rfl, rfl⟩)⟩
          | some i =>
            simp only [Option.elim] at ha
            obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs (nest_of_dir ha)
            rw [occ u (do' i u h1), occ v (do' i v h2)]
            exact mem_dir_decision.2 ⟨.inr i, Or.inr ((relabel_dir (other i) _ _).2
              ⟨u, v, ha, rfl, rfl⟩)⟩
  | .decision y child, _, .decision _ hc, H4, H5 => by
      have ih := fun b => IND.dir_bwd (hc b)
        (fun h => H4 (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, h⟩)))
        (fun h => H5 (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, h⟩)))
      have hy : hF y' y = some y := hF_of_ne
        (by rintro rfl; exact H4 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))
        (by rintro rfl; exact H5 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))
      intro u v huv
      rcases mem_dir_decision.1 huv with ⟨a, ⟨rfl, hv⟩ | h⟩
      · refine Or.inr ?_
        have hc' := hc (((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)).act a)
        rw [SigHom.actBack_act] at hc'
        rw [hy]
        exact mem_dir_decision.2 ⟨_, Or.inl ⟨rfl, IND.label_bwd hc'
          (fun h => H4 (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, h⟩)))
          (fun h => H5 (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, h⟩))) hv⟩⟩
      · have ih' := ih (((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)).act a)
        rw [SigHom.actBack_act] at ih'
        rcases ih' u v h with e | h'
        · exact Or.inl e
        · exact Or.inr (mem_dir_decision.2 ⟨_, Or.inr h'⟩)
  | .ambiguity κ child, _, .ambiguity _ hc, H4, H5 => by
      have ih := fun i => IND.dir_bwd (hc i)
        (fun h => H4 (GTree.mem_decLabels_ambiguity.2 ⟨i, h⟩))
        (fun h => H5 (GTree.mem_decLabels_ambiguity.2 ⟨i, h⟩))
      intro u v huv
      obtain ⟨i, hi⟩ := mem_dir_ambiguity.1 huv
      rcases ih i u v hi with e | h'
      · exact Or.inl e
      · exact Or.inr (mem_dir_ambiguity.2 ⟨i, h'⟩)
  | .chance κ p child, _, .chance _ _ hc, H4, H5 => by
      have ih := fun i => IND.dir_bwd (hc i)
        (fun h => H4 (GTree.mem_decLabels_chance.2 ⟨i, h⟩))
        (fun h => H5 (GTree.mem_decLabels_chance.2 ⟨i, h⟩))
      intro u v huv
      obtain ⟨i, hi⟩ := mem_dir_chance.1 huv
      rcases ih i u v hi with e | h'
      · exact Or.inl e
      · exact Or.inr (mem_dir_chance.2 ⟨i, h'⟩)

end ind


/-! ### The invariant -/

/-- every complete-information label has at most two actions, and of two complete-information
labels of one owner, a node of the second directly below a node of the first, the second has a
single action -/
def DInv {I : Type} {S : Sig} {O : Type} (ag : OwnerMap S I) (T : GTree S O ℚ) : Prop :=
  (∀ y, T.countLabel y = 1 → (S.act y).elems.length ≤ 2) ∧
    ∀ u v, T.countLabel u = 1 → T.countLabel v = 1 → (u, v) ∈ dirPairs T → ag u = ag v →
      (S.act v).elems.length ≤ 1

namespace DInv

variable {I : Type} {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}
  {T : GTree (S.addLabel (.opt ι)) O ℚ}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O ℚ}

theorem pair_mem (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (c3 : T'.countLabel none = 1) : (none, some y') ∈ dirPairs T :=
  (IND.dir_fwd h).1 (RF.occ_iff_mem_decLabels.1 (occ_of_count c3))

/-- the inner node of a merge has a single action -/
theorem len1 {ag : Option S.Y → I} (hI : DInv ag T)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) : (S.act y').elems.length = 1 := by
  have h1 := hI.2 none (some y') c1 c2 (pair_mem h c3) hag
  have h2 := Ix.one_le_length (S.act y')
  change (S.act y').elems.length ≤ 1 at h1
  omega

/-- the inner node of a split has a single action -/
theorem len1' {ag' : Option (Option S.Y) → I} (hI : DInv ag' T') (c3 : T'.countLabel none = 1) :
    (S.act y').elems.length = 1 := by
  have h := hI.1 none c3
  rw [LowInv.len_none] at h
  have := Ix.one_le_length (S.act y')
  have := Ix.one_le_length ι
  omega

theorem fwd (ag : Option S.Y → I)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0) (hI : DInv ag T) :
    DInv (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' := by
  have hl := hI.len1 h hag c1 c2 c3
  have key : ∀ z, T'.countLabel z = 1 → z = none ∨ ∃ x, z = some (some x) ∧ x ≠ y' ∧
      T.countLabel (some x) = 1 := by
    intro z hz
    rcases z with _ | _ | x
    · exact Or.inl rfl
    · rw [c4] at hz; exact absurd hz (by decide)
    · by_cases hx : x = y'
      · subst hx; rw [c5] at hz; exact absurd hz (by decide)
      · refine Or.inr ⟨x, rfl, hx, ?_⟩
        rw [← IND1.cnt_other (some x) (by simp) (by simpa using hx) h]
        exact hz
  have cnt : ∀ z, T'.countLabel z = 1 → T.countLabel (gB z) = 1 := by
    intro z hz
    rcases key z hz with rfl | ⟨x, rfl, -, hx⟩
    · exact c1
    · exact hx
  have hg : ∀ z : Option (Option S.Y), z.elim (ag none) ag = ag (gB z) := fun z => by
    cases z <;> rfl
  have outer : ¬ ((S.addLabel (.opt ι)).act none).elems.length ≤ 1 := by
    change ¬ (Ix.opt ι).elems.length ≤ 1
    rw [IND1.len_opt]
    have := Ix.one_le_length ι
    omega
  refine ⟨fun z hz => ?_, fun u v hu hv huv he => ?_⟩
  · rcases key z hz with rfl | ⟨x, rfl, -, hx⟩
    · rw [LowInv.len_none, hl]
      have := hI.1 none c1
      rw [LowInv.len_outer] at this
      omega
    · exact hI.1 (some x) hx
  · have he' : ag (gB u) = ag (gB v) := by rw [← hg u, ← hg v]; exact he
    rcases (IND.dir_fwd h).2 u v huv with hp | ⟨rfl, hp⟩
    · have hv' := hI.2 _ _ (cnt u hu) (cnt v hv) hp he'
      rcases key v hv with rfl | ⟨x, rfl, -, -⟩
      · exact absurd hv' outer
      · exact hv'
    · have he'' : ag (some y') = ag (gB v) := by rw [← hag]; exact he'
      have hv' := hI.2 _ _ c2 (cnt v hv) hp he''
      rcases key v hv with rfl | ⟨x, rfl, -, -⟩
      · exact absurd hv' outer
      · exact hv'

theorem bwd (ag : Option S.Y → I)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (_c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0)
    (hI : DInv (fun z : Option (Option S.Y) => z.elim (ag none) ag) T') : DInv ag T := by
  have hl := hI.len1' c3
  have hsum := hI.1 none c3
  rw [LowInv.len_none, hl] at hsum
  have H4 : some none ∉ T'.decLabels := fun hz => GTree.countLabel_ne_zero_of_mem_decLabels hz c4
  have H5 : some (some y') ∉ T'.decLabels := fun hz =>
    GTree.countLabel_ne_zero_of_mem_decLabels hz c5
  have hh : ∀ x, (fun z : Option (Option S.Y) => z.elim (ag none) ag) (hF y' x) = ag x := by
    intro x
    by_cases h1 : x = none
    · subst x; rw [hF_none]; rfl
    · by_cases h2 : x = some y'
      · subst x; rw [hF_inner]; exact hag
      · rw [hF_of_ne h1 h2]; rfl
  have hcnt : ∀ x, T.countLabel x = 1 → T'.countLabel (hF y' x) = 1 := by
    intro x hx
    by_cases h1 : x = none
    · subst x; rw [hF_none]; exact c3
    · by_cases h2 : x = some y'
      · subst x; rw [hF_inner]; exact c3
      · rw [hF_of_ne h1 h2, IND1.cnt_other x h1 h2 h]; exact hx
  refine ⟨fun x hx => ?_, fun u v hu hv huv he => ?_⟩
  · rcases x with _ | v
    · rw [LowInv.len_outer]; omega
    · by_cases hv : v = y'
      · subst hv; change (S.act v).elems.length ≤ 2; omega
      · exact hI.1 (some (some v))
          (by rw [IND1.cnt_other (some v) (by simp) (by simpa using hv) h]; exact hx)
  · rcases IND.dir_bwd h H4 H5 u v huv with ⟨-, rfl⟩ | hp
    · change (S.act y').elems.length ≤ 1; omega
    · have hv' := hI.2 _ _ (hcnt u hu) (hcnt v hv) hp (by rw [hh u, hh v]; exact he)
      by_cases hv1 : v = none
      · subst hv1
        exfalso
        rw [hF_none] at hv'
        change (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none).elems.length ≤ 1
          at hv'
        rw [LowInv.len_none, hl] at hv'
        have := Ix.one_le_length ι
        omega
      · by_cases hv2 : v = some y'
        · subst hv2; change (S.act y').elems.length ≤ 1; omega
        · rw [hF_of_ne hv1 hv2] at hv'; exact hv'

/-- the invariant depends on the owners of occurring labels only -/
theorem junk {I : Type} {S : Sig} {O : Type} {ag ag' : OwnerMap S I} {T : GTree S O ℚ}
    (hag : ∀ y, Occ y T → ag y = ag' y) (hI : DInv ag T) : DInv ag' T := by
  refine ⟨hI.1, fun u v hu hv huv he => hI.2 u v hu hv huv ?_⟩
  have h := GTree.mem_decLabels_of_nestPairs (nest_of_dir huv)
  rw [hag u (RF.occ_iff_mem_decLabels.2 h.1), hag v (RF.occ_iff_mem_decLabels.2 h.2)]
  exact he

theorem tiso_fwd {I : Type} {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}
    {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) {t : GTree S O ℚ}
    {t' : GTree S' O' ℚ} (h : TIso φ g t t') (hf : Function.Injective φ.f) (hI : DInv ag t) :
    DInv ag' t' := by
  have key : ∀ z, t'.countLabel z = 1 → ∃ y, φ.f y = z ∧ t.countLabel y = 1 ∧
      (S'.act z).elems.length = (S.act y).elems.length := by
    intro z hz
    obtain ⟨y, rfl, -⟩ := h.occ_of (occ_of_count hz)
    exact ⟨y, rfl, (TIso.countLabel_eq hf y h).symm.trans hz, Ix.length_elems_equiv (φ.e y).symm⟩
  refine ⟨fun z hz => ?_, fun u' v' hu hv huv he => ?_⟩
  · obtain ⟨y, rfl, hy, hl⟩ := key z hz
    rw [hl]; exact hI.1 y hy
  · obtain ⟨u, v, huv', rfl, rfl⟩ := h.dir_of huv
    rw [Ix.length_elems_equiv (φ.e v).symm]
    refine hI.2 u v ?_ ?_ huv' ?_
    · rw [← TIso.countLabel_eq hf u h]; exact hu
    · rw [← TIso.countLabel_eq hf v h]; exact hv
    · rw [← hag u, ← hag v]; exact he

theorem tiso_bwd {I : Type} {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}
    {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) {t : GTree S O ℚ}
    {t' : GTree S' O' ℚ} (h : TIso φ g t t') (hf : Function.Injective φ.f) (hI : DInv ag' t') :
    DInv ag t := by
  refine ⟨fun y hy => ?_, fun u v hu hv huv he => ?_⟩
  · rw [← Ix.length_elems_equiv (φ.e y).symm]
    exact hI.1 _ ((TIso.countLabel_eq hf y h).trans hy)
  · rw [← Ix.length_elems_equiv (φ.e v).symm]
    refine hI.2 _ _ ((TIso.countLabel_eq hf u h).trans hu) ((TIso.countLabel_eq hf v h).trans hv)
      (h.dir_map huv) ?_
    rw [hag u, hag v]; exact he

end DInv

/-! ### odrspuw.t is constant on such orbits -/

theorem odrspuw_t_orbit_const_dir {I : Type} [DecidableEq I] (G : Group I) (c : NConf ℚ I) (hc : c.T.WF)
    (hI : DInv c.ag c.T) :
    ∀ d, NDeriv c d → d.T.WF ∧ DInv d.ag d.T ∧ d.val (odrspuw_t ℚ) G = c.val (odrspuw_t ℚ) G := by
  intro d hd
  induction hd with
  | refl => exact ⟨hc, hI, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hw, hi, hv⟩ := ih
    rcases hs with hs | hs
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (DInv.len1 hi h hag c1 c2 c3)
        refine ⟨hT', DInv.fwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT', DInv.fwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact (odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, DInv.junk hag hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1.symm
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2.symm
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨h.wf_fwd hf hT, DInv.tiso_fwd hag h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (DInv.len1' hi c3)
        refine ⟨hT, DInv.bwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact (odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq).symm
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT, DInv.bwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact ((odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql).symm
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, DInv.junk (fun y hy => (hag y hy).symm) hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨hT, DInv.tiso_bwd hag h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1.symm
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2.symm

/-- on such a tree odrspuw.tm is odrspuw.t -/
theorem odrspuw_tm_val_eq_of_dir {I : Type} [DecidableEq I] (G : Group I) (c : NConf ℚ I) (hc : c.T.WF)
    (hI : DInv c.ag c.T) : c.val (odrspuw_tm ℚ) G = c.val (odrspuw_t ℚ) G :=
  le_antisymm (RF.indClosure_le_of odrspuw_t_indHasMax G c fun d hd =>
      (odrspuw_t_orbit_const_dir G c hc hI d hd).2.2.le)
    (RF.le_indClosure_val odrspuw_t_indHasMax G c)

/-! ### The witness -/

namespace Ex

open Examples.ReSplit

/-- the re-split with a sure-thing chance node between `r` and `m` -/
abbrev TRt : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.chance (.fin 0) (fun _ => 1) fun _ => .decision (some 0) childR)
    otherR

/-- the inner node `m` -/
abbrev MR : GTree Sg₁ (Fin 2) ℚ := .decision (some 0) childR

def hIST : Ctx (SigHom.id Sg₁) Responsibility.IST TRt TR :=
  Ctx.decision (φ := SigHom.id Sg₁) (L := Responsibility.IST) (none : Sg₁.Y) fun b =>
    match (b : Option (Fin 1)) with
    | none => Ctx.here (IST.chn (S := Sg₁) (O := Fin 2) (fun _ => 1) MR)
    | some i => Ctx.refl Responsibility.IST (otherR i)

theorem wfRt : TRt.WF := by decide +kernel

theorem locals_hIST : hIST.locals = [⟨_, _, IST.chn (S := Sg₁) (O := Fin 2) (fun _ => 1) MR⟩] := by
  rfl

theorem condna : ∀ l ∈ hIST.locals, l.2.2.label? = none := by
  intro l hl
  rw [locals_hIST, List.mem_singleton] at hl
  subst hl; rfl

theorem condout : ∀ l ∈ hIST.locals, ∀ y ∈ l.2.2.label?, TR.countLabel y = 0 ∧ agM y ∉ G := by
  intro l hl y hy
  rw [condna l hl] at hy
  cases hy

/-- `c`, coin to `w`, `j` takes the first action, in the tree with the sure-thing node -/
def pRt : Path TRt := .cons (.dec (some 0)) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))

theorem back_pR : hIST.back IST.bk pR = pRt := rfl

theorem dinvRt : DInv agM TRt := by unfold DInv; decide +kernel

theorem odrspuw_t_TRt : (odrspuw_t ℚ).Rb Sg₁ agM TRt ε G pRt = 1 := by decide +kernel

theorem odrspuw_tm_TRt : (odrspuw_tm ℚ).Rb Sg₁ agM TRt ε G pRt = 1 :=
  (odrspuw_tm_val_eq_of_dir G (NConf.mk Sg₁ agM TRt ε pRt false) wfRt dinvRt).trans odrspuw_t_TRt

end Ex

end Ist_odrspuw_tm

open Ist_odrspuw_tm.Ex Examples.ReSplit in
/-- **odrspuw.tm fails (ISTna)**: a sure-thing chance node between two nodes of one owner blocks
their (IND) merge -/
theorem odrspuw_tm_not_ISTna : ¬ (odrspuw_tm ℚ).ISTna := by
  intro hR
  have e := (hR Sg₁ agM wfRt wfR hIST ε G condna pR).1 rfl
  have h1 := odrspuw_tm_TR_after
  rw [e, back_pR, odrspuw_tm_TRt] at h1
  norm_num at h1

open Ist_odrspuw_tm.Ex Examples.ReSplit in
/-- **odrspuw.tm fails (ISTout)** -/
theorem odrspuw_tm_not_ISTout : ¬ (odrspuw_tm ℚ).ISTout := by
  intro hR
  have e := (hR Sg₁ agM wfRt wfR hIST ε G condout pR).1 rfl
  have h1 := odrspuw_tm_TR_after
  rw [e, back_pR, odrspuw_tm_TRt] at h1
  norm_num at h1

end Responsibility
