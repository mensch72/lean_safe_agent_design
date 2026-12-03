import Responsibility.Results.NSRweak
import Responsibility.Results.IGCminus

/-!
# The atom closure of variant 6: the chain, (GSM), (IGC⁻) and (NSR) version (b)

`odrsuw_t` (`Results/IGCminus.lean`) is the atom closure of variant 6: the maximum of variant 6
over the fictitious groups owning a union of *atoms* (the classes of a member's information
sets under nesting).  It has (GSM), (IGC⁻) and (Anon) by construction.  This file adds

* `RF.atomClosure_NSRdom`: the atom closure of a function with `RF.DomZero` satisfies
  (NSRdom), version (b) of the weakened (NSR).  The hypothesis of (b) for the singleton
  subgroups `{i}` already gives the domination condition of every fictitious group owning a
  union of atoms (`domAt_fict`): below a node of `i` in the union, all of `i`'s information
  sets lie in the node's atom, hence in the union, so a minimisation by the fictitious group
  is a minimisation by `i` against an adversary who plays the fictitious group's other labels.
* the chain (`odrsuw_t_chain`): (OCon), (Relabel), (ULI) through invariance under tree
  isomorphisms (`RF.atomClosure_IsoInv`; the nested pairs correspond along the label map),
  (IATdec) and (IOAci) through local rewrites that keep the nested pairs of the group's labels
  (`Ctx.nest_iff`), (CFR) and (Anon) as for variant 8.
* the example axioms (Norm), (NWT), (NUT), (NFT), (NUD), (UFR), (MFR), (CFR): on groups with
  at most one information set the atom closure agrees with the function
  (`RF.atomClosure_Rb_card`).

Main result: `odrsuw_t_chain_GSM_IGCminus_NSRdom`, a consistent combination of the chain, (GSM),
(IGC⁻) and (NSRdom): the answer to the question left open by `no_chain_GSM_IGC_NSRdom`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Membership in the label and nesting lists -/

namespace GTree

theorem mem_decLabels_decision {y z : S.Y} {child : S.Act y → GTree S O K} :
    z ∈ (GTree.decision y child).decLabels ↔ z = y ∨ ∃ a, z ∈ (child a).decLabels := by
  simp [decLabels, List.mem_flatMap, Ix.mem_elems]

theorem mem_decLabels_ambiguity {ι : Ix} {z : S.Y} {child : ι.T → GTree S O K} :
    z ∈ (GTree.ambiguity ι child).decLabels ↔ ∃ i, z ∈ (child i).decLabels := by
  simp [decLabels, List.mem_flatMap, Ix.mem_elems]

theorem mem_decLabels_chance {ι : Ix} {p : ι.T → K} {z : S.Y} {child : ι.T → GTree S O K} :
    z ∈ (GTree.chance ι p child).decLabels ↔ ∃ i, z ∈ (child i).decLabels := by
  simp [decLabels, List.mem_flatMap, Ix.mem_elems]

theorem mem_nestPairs_decision {y u v : S.Y} {child : S.Act y → GTree S O K} :
    (u, v) ∈ (GTree.decision y child).nestPairs ↔
      ∃ a, (u = y ∧ v ∈ (child a).decLabels) ∨ (u, v) ∈ (child a).nestPairs := by
  simp only [nestPairs, List.mem_flatMap, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, ⟨w, hw, rfl, rfl⟩ | h⟩
    · exact ⟨a, Or.inl ⟨rfl, hw⟩⟩
    · exact ⟨a, Or.inr h⟩
  · rintro ⟨a, ⟨rfl, hv⟩ | h⟩
    · exact ⟨a, Ix.mem_elems _ a, Or.inl ⟨v, hv, rfl, rfl⟩⟩
    · exact ⟨a, Ix.mem_elems _ a, Or.inr h⟩

theorem mem_nestPairs_ambiguity {ι : Ix} {u v : S.Y} {child : ι.T → GTree S O K} :
    (u, v) ∈ (GTree.ambiguity ι child).nestPairs ↔ ∃ i, (u, v) ∈ (child i).nestPairs := by
  simp [nestPairs, List.mem_flatMap, Ix.mem_elems]

theorem mem_nestPairs_chance {ι : Ix} {p : ι.T → K} {u v : S.Y} {child : ι.T → GTree S O K} :
    (u, v) ∈ (GTree.chance ι p child).nestPairs ↔ ∃ i, (u, v) ∈ (child i).nestPairs := by
  simp [nestPairs, List.mem_flatMap, Ix.mem_elems]

/-- the nested pairs of a subtree are nested pairs of the tree -/
theorem nestPairs_step {t : GTree S O K} (s : Step t) {u v : S.Y}
    (h : (u, v) ∈ s.target.nestPairs) : (u, v) ∈ t.nestPairs := by
  cases s with
  | dec a => exact mem_nestPairs_decision.2 ⟨a, Or.inr h⟩
  | amb i => exact mem_nestPairs_ambiguity.2 ⟨i, h⟩
  | chn i => exact mem_nestPairs_chance.2 ⟨i, h⟩

theorem nestPairs_subtree {t : GTree S O K} (x : Path t) {u v : S.Y}
    (h : (u, v) ∈ x.subtree.nestPairs) : (u, v) ∈ t.nestPairs := by
  induction x with
  | here => exact h
  | cons s p ih => exact nestPairs_step s (ih h)

/-- a label occurring in the subtree of a decision node with label `y` is `y` or nested
below `y` -/
theorem mem_decLabels_label {t : GTree S O K} {y z : S.Y} (hl : t.label? = some y)
    (hz : z ∈ t.decLabels) : z = y ∨ (y, z) ∈ t.nestPairs := by
  cases t with
  | decision y' child =>
    simp only [label?, Option.some.injEq] at hl
    subst hl
    rcases mem_decLabels_decision.1 hz with h | ⟨a, ha⟩
    · exact Or.inl h
    · exact Or.inr (mem_nestPairs_decision.2 ⟨a, Or.inl ⟨rfl, ha⟩⟩)
  | outcome _ => cases hl
  | ambiguity _ _ => cases hl
  | chance _ _ _ => cases hl

end GTree

/-! ### Likelihoods depend only on the action played at each occurring label -/

section like
variable {I I' : Type} [DecidableEq I] [DecidableEq I'] (ε : Event O) [DecidablePred ε]

theorem like_congr_comb (ag : OwnerMap S I) (H : Group I) (ag' : OwnerMap S I') (H' : Group I')
    (σ τ σ' τ' : Profile S) : ∀ (t : GTree S O K),
      (∀ z ∈ t.decLabels, (if ag z ∈ H then σ z else τ z) = (if ag' z ∈ H' then σ' z else τ' z)) →
      ∀ r : Res t, like ag H ε σ τ t r = like ag' H' ε σ' τ' t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      simp only [like]
      rw [h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))]
      generalize (if ag' y ∈ H' then σ' y else τ' y) = a
      exact like_congr_comb ag H ag' H' σ τ σ' τ' (child a)
        (fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz⟩))) (r a)
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_comb ag H ag' H' σ τ σ' τ' (child i)
        (fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) (r i)
  | .chance _ _ child, h, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_congr_comb ag H ag' H' σ τ σ' τ' (child i)
          (fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) (r i)]

end like

/-! ### (NSRdom) for the atom closure -/

section dom
variable {I : Type} [DecidableEq I]

/-- following a plan depends on the group only through membership, monotonically -/
theorem Path.follows_mono_mem {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (ag' : OwnerMap S I')
    {G : Group I} {H : Group I'} (hm : ∀ y, ag' y ∈ H → ag y ∈ G) (σ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = true → q.follows ag' H σ = true
  | _, .here, _ => rfl
  | .decision y _, .cons (.dec a) q, h => by
      have h' := (Bool.and_eq_true _ _).mp h
      refine (Bool.and_eq_true _ _).mpr ⟨?_, Path.follows_mono_mem ag ag' hm σ q h'.2⟩
      have h1 := h'.1
      by_cases hy : ag' y ∈ H
      · have hyG : ag y ∈ G := hm y hy
        simp [hyG] at h1
        simp [h1]
      · simp [hy]
  | .ambiguity _ _, .cons (.amb _) q, h => Path.follows_mono_mem ag ag' hm σ q h
  | .chance _ _ _, .cons (.chn _) q, h => Path.follows_mono_mem ag ag' hm σ q h

/-- the domination condition of every singleton subgroup gives that of every fictitious group
owning a union of atoms of the group -/
theorem domAt_fict {ag : OwnerMap S I} {T : GTree S O K} {ε : Event O} [DecidablePred ε]
    {G : Group I} {σ : Profile S} {q : Path T} {M : Finset S.Y} (hM : M ∈ atomSets ag T G)
    (hd : ∀ i ∈ G, DomAt ag T ε {i} σ q) : DomAt (agFict ag M) T ε {none} σ q := by
  intro x hx y hlab hyM τ r
  rw [agFict_mem_iff] at hyM
  have hyG : ag y ∈ G := mem_labelsOf.1 ((mem_atomSets.1 hM).1 hyM)
  -- below `x`, every information set of `ag y` lies in the atom of `y`, hence in `M`
  have hsub : ∀ z ∈ x.1.subtree.decLabels, ag z = ag y → z ∈ M := by
    intro z hz hzi
    rcases GTree.mem_decLabels_label hlab hz with rfl | hn
    · exact hyM
    · exact ((mem_atomSets.1 hM).2 _ (GTree.nestPairs_subtree x.1 hn) hzi.symm).1 hyM
  apply le_antisymm
  · refine le_pmin fun σ'' => ?_
    let τ' : Profile S := fun z => if z ∈ M then σ'' z else τ z
    let comb : Profile S → Profile S := fun ρ z => if ag z = ag y then ρ z else σ'' z
    have h1 : ∀ ρ, likeAt (agFict ag M) {none} ε (Function.update (comb ρ) y (σ y)) τ T r x.1 =
        likeAt ag {ag y} ε (Function.update ρ y (σ y)) τ' T r x.1 := by
      intro ρ
      refine like_congr_comb ε _ _ _ _ _ _ _ _ _ (fun z hz => ?_) _
      simp only [agFict_mem_iff]; simp only [Finset.mem_singleton]
      by_cases hzi : ag z = ag y
      · rw [ite_eq_left (hsub z hz hzi), ite_eq_left hzi]
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
          simp only [comb, ite_eq_left hzi]
      · rw [ite_eq_right hzi]
        by_cases hzM : z ∈ M
        · have hzy : z ≠ y := fun e => hzi (e ▸ rfl)
          rw [ite_eq_left hzM, Function.update_of_ne hzy]
          simp only [comb, τ', ite_eq_right hzi, ite_eq_left hzM]
        · rw [ite_eq_right hzM]
          simp only [τ', ite_eq_right hzM]
    have h2 : likeAt (agFict ag M) {none} ε σ'' τ T r x.1 = likeAt ag {ag y} ε σ'' τ' T r x.1 := by
      refine like_congr_comb ε _ _ _ _ _ _ _ _ _ (fun z hz => ?_) _
      simp only [agFict_mem_iff]; simp only [Finset.mem_singleton]
      by_cases hzi : ag z = ag y
      · rw [ite_eq_left (hsub z hz hzi), ite_eq_left hzi]
      · rw [ite_eq_right hzi]
    calc (pmin fun σ' => likeAt (agFict ag M) {none} ε (Function.update σ' y (σ y)) τ T r x.1)
        ≤ pmin fun ρ => likeAt (agFict ag M) {none} ε (Function.update (comb ρ) y (σ y)) τ T r x.1 :=
          le_pmin fun ρ => pmin_le _ (comb ρ)
      _ = pmin fun ρ => likeAt ag {ag y} ε (Function.update ρ y (σ y)) τ' T r x.1 := pmin_congr h1
      _ = pmin fun ρ => likeAt ag {ag y} ε ρ τ' T r x.1 :=
          hd (ag y) hyG x hx y hlab (Finset.mem_singleton_self _) τ' r
      _ ≤ likeAt ag {ag y} ε σ'' τ' T r x.1 := pmin_le _ σ''
      _ = _ := h2.symm
  · exact le_pmin fun σ' => pmin_le (fun σ' => likeAt (agFict ag M) {none} ε σ' τ T r x.1)
      (Function.update σ' y (σ y))

end dom

namespace RF

variable (R : RF K)

/-- the atom closure of a function with `DomZero` satisfies (NSRdom): every fictitious group
owning a union of atoms meets its own domination condition (`domAt_fict`), so all the values
in the maximum vanish -/
theorem atomClosure_NSRdom (h : R.DomZero) : R.atomClosure.NSRdom := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hσ
  have hd : ∀ i ∈ G, DomAt ag T ε {i} σ q := fun i hi =>
    hσ.2 {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  have hz : ∀ M ∈ atomSets ag T G, R.Rb S (agFict ag M) T ε {none} q = 0 := by
    intro M hM
    have hMG : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) → ag y ∈ G := fun y hy =>
      mem_labelsOf.1 ((mem_atomSets.1 hM).1 ((agFict_mem_iff ag M y).1 hy))
    exact h S (agFict ag M) T hT ε {none} (fun y hy => hci y (hMG y hy)) σ q hq
      (Path.follows_mono_mem ag (agFict ag M) hMG σ q hf) (domAt_fict hM hd)
  exact le_antisymm (R.atomClosure_Rb_le ag T ε fun M hM => (hz M hM).le)
    ((hz ∅ (empty_mem_atomSets ag T G)).symm.le.trans
      (R.le_atomClosure_Rb ag T ε (empty_mem_atomSets ag T G) q))

end RF

/-- `odrsuw_t` satisfies (NSR) version (b) -/
theorem odrsuw_t_NSRdom : (odrsuw_t K).NSRdom := RF.atomClosure_NSRdom _ odrsuw_DomZero

/-! ### Nesting along tree isomorphisms: (OCon), (Relabel), (ULI) -/

namespace TIso

variable {S' : Sig} {O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem mem_decLabels : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') (z' : S'.Y),
    z' ∈ t'.decLabels ↔ ∃ z ∈ t.decLabels, z' = φ.f z
  | _, _, .outcome _, _ => by simp [GTree.decLabels]
  | _, _, .decision y h, z' => by
      rw [GTree.mem_decLabels_decision]
      simp only [fun b => mem_decLabels (h b) z', GTree.mem_decLabels_decision]
      constructor
      · rintro (rfl | ⟨b, z, hz, rfl⟩)
        · exact ⟨y, Or.inl rfl, rfl⟩
        · exact ⟨z, Or.inr ⟨_, hz⟩, rfl⟩
      · rintro ⟨z, rfl | ⟨a, ha⟩, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨φ.act a, z, ?_, rfl⟩
          rw [SigHom.actBack_act]
          exact ha
  | _, _, .ambiguity ι h, z' => by
      rw [GTree.mem_decLabels_ambiguity]
      simp only [fun i => mem_decLabels (h i) z', GTree.mem_decLabels_ambiguity]
      constructor
      · rintro ⟨i, z, hz, rfl⟩
        exact ⟨z, ⟨i, hz⟩, rfl⟩
      · rintro ⟨z, ⟨i, hz⟩, rfl⟩
        exact ⟨i, z, hz, rfl⟩
  | _, _, .chance ι p h, z' => by
      rw [GTree.mem_decLabels_chance]
      simp only [fun i => mem_decLabels (h i) z', GTree.mem_decLabels_chance]
      constructor
      · rintro ⟨i, z, hz, rfl⟩
        exact ⟨z, ⟨i, hz⟩, rfl⟩
      · rintro ⟨z, ⟨i, hz⟩, rfl⟩
        exact ⟨i, z, hz, rfl⟩

theorem mem_nestPairs : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') (u' v' : S'.Y),
    (u', v') ∈ t'.nestPairs ↔ ∃ u v, (u, v) ∈ t.nestPairs ∧ u' = φ.f u ∧ v' = φ.f v
  | _, _, .outcome _, _, _ => by simp [GTree.nestPairs]
  | _, _, .decision y h, u', v' => by
      rw [GTree.mem_nestPairs_decision]
      simp only [fun b => mem_nestPairs (h b) u' v', fun b => mem_decLabels (h b) v',
        GTree.mem_nestPairs_decision]
      constructor
      · rintro ⟨b, ⟨rfl, z, hz, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩⟩
        · exact ⟨y, z, ⟨_, Or.inl ⟨rfl, hz⟩⟩, rfl, rfl⟩
        · exact ⟨u, v, ⟨_, Or.inr huv⟩, rfl, rfl⟩
      · rintro ⟨u, v, ⟨a, ⟨rfl, hv⟩ | huv⟩, rfl, rfl⟩
        · refine ⟨φ.act a, Or.inl ⟨rfl, v, ?_, rfl⟩⟩
          rw [SigHom.actBack_act]
          exact hv
        · refine ⟨φ.act a, Or.inr ⟨u, v, ?_, rfl, rfl⟩⟩
          rw [SigHom.actBack_act]
          exact huv
  | _, _, .ambiguity ι h, u', v' => by
      rw [GTree.mem_nestPairs_ambiguity]
      simp only [fun i => mem_nestPairs (h i) u' v', GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro ⟨i, u, v, huv, rfl, rfl⟩
        exact ⟨u, v, ⟨i, huv⟩, rfl, rfl⟩
      · rintro ⟨u, v, ⟨i, huv⟩, rfl, rfl⟩
        exact ⟨i, u, v, huv, rfl, rfl⟩
  | _, _, .chance ι p h, u', v' => by
      rw [GTree.mem_nestPairs_chance]
      simp only [fun i => mem_nestPairs (h i) u' v', GTree.mem_nestPairs_chance]
      constructor
      · rintro ⟨i, u, v, huv, rfl, rfl⟩
        exact ⟨u, v, ⟨i, huv⟩, rfl, rfl⟩
      · rintro ⟨u, v, ⟨i, huv⟩, rfl, rfl⟩
        exact ⟨i, u, v, huv, rfl, rfl⟩

/-- unions of atoms correspond along a tree isomorphism -/
theorem atomClosed_iff {I : Type} [DecidableEq I] {t : GTree S O K} {t' : GTree S' O' K}
    (h : TIso φ g t t') {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {M : Finset S.Y} {M' : Finset S'.Y} (hM : ∀ y, φ.f y ∈ M' ↔ y ∈ M) :
    t.AtomClosed ag M ↔ t'.AtomClosed ag' M' := by
  constructor
  · rintro hA ⟨u', v'⟩ huv he
    obtain ⟨u, v, huv0, rfl, rfl⟩ := (h.mem_nestPairs u' v').1 huv
    simp only [hag] at he
    simp only [hM]
    exact hA (u, v) huv0 he
  · rintro hA ⟨u, v⟩ huv he
    have := hA (φ.f u, φ.f v) ((h.mem_nestPairs _ _).2 ⟨u, v, huv, rfl, rfl⟩)
      (by simp only [hag]; exact he)
    simpa only [hM] using this

end TIso

namespace RF

variable {R : RF K}

/-- the atom closure of a renaming-invariant function, given the invariance for all
corresponding fictitious groups and the correspondence of the unions of atoms -/
theorem atomClosure_eq_of_compat {I O O' : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) {T : GTree S O K} {T' : GTree S' O' K} (ε : Event O)
    [DecidablePred ε] (ε' : Event O') [DecidablePred ε'] (G : Group I) (q : Path T')
    (q₀ : Path T)
    (hA : ∀ (M : Finset S.Y) (M' : Finset S'.Y), (∀ y, φ.f y ∈ M' ↔ y ∈ M) →
      (T.AtomClosed ag M ↔ T'.AtomClosed ag' M'))
    (hk : ∀ (M : Finset S.Y) (M' : Finset S'.Y), (∀ y, φ.f y ∈ M' ↔ y ∈ M) →
      R.Rb S' (agFict ag' M') T' ε' {none} q = R.Rb S (agFict ag M) T ε {none} q₀ ∧
        R.Rf S' (agFict ag' M') T' ε' {none} q = R.Rf S (agFict ag M) T ε {none} q₀) :
    R.atomClosure.Rb S' ag' T' ε' G q = R.atomClosure.Rb S ag T ε G q₀ ∧
      R.atomClosure.Rf S' ag' T' ε' G q = R.atomClosure.Rf S ag T ε G q₀ := by
  have hpre : ∀ M' : Finset S'.Y, ∀ y, φ.f y ∈ M' ↔ y ∈ M'.preimage φ.f hf.injOn :=
    fun M' y => Finset.mem_preimage.symm
  have himg : ∀ M : Finset S.Y, ∀ y, φ.f y ∈ M.image φ.f ↔ y ∈ M :=
    fun M y => hf.mem_finset_image
  have sub1 : ∀ M' ∈ atomSets ag' T' G, M'.preimage φ.f hf.injOn ∈ atomSets ag T G := by
    intro M' hM'
    refine mem_atomSets.2 ⟨fun y hy => ?_, (hA _ M' (hpre M')).2 (mem_atomSets.1 hM').2⟩
    exact mem_labelsOf.2 ((hag y) ▸ mem_labelsOf.1 ((mem_atomSets.1 hM').1 (Finset.mem_preimage.1 hy)))
  have sub2 : ∀ M ∈ atomSets ag T G, M.image φ.f ∈ atomSets ag' T' G := by
    intro M hM
    refine mem_atomSets.2 ⟨fun y' hy' => ?_, (hA M _ (himg M)).1 (mem_atomSets.1 hM).2⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact mem_labelsOf.2 ((hag y).symm ▸ mem_labelsOf.1 ((mem_atomSets.1 hM).1 hy))
  constructor
  · apply le_antisymm
    · refine R.atomClosure_Rb_le ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).1]
      exact R.le_atomClosure_Rb ag T ε (sub1 M' hM') q₀
    · refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M)).1]
      exact R.le_atomClosure_Rb ag' T' ε' (sub2 M hM) q
  · apply le_antisymm
    · refine R.atomClosure_Rf_le ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).2]
      exact R.le_atomClosure_Rf ag T ε (sub1 M' hM') q₀
    · refine R.atomClosure_Rf_le ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M)).2]
      exact R.le_atomClosure_Rf ag' T' ε' (sub2 M hM) q

theorem atomClosure_IsoInv (hR : R.IsoInv) : R.atomClosure.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact atomClosure_eq_of_compat hf hag ε ε' G q (h.back q)
    (fun M M' hM => h.atomClosed_iff hag hM) fun M M' hM =>
      hR S S' φ hf g (agFict ag M) (agFict ag' M') (agFict_compat hag hM) h hT ε ε' hε {none} q

end RF

theorem odrsuw_t_IsoInv : (odrsuw_t K).IsoInv := RF.atomClosure_IsoInv odrsuw_IsoInv
theorem odrsuw_t_OCon : (odrsuw_t K).OCon := odrsuw_t_IsoInv.OCon
theorem odrsuw_t_Relabel : (odrsuw_t K).Relabel := odrsuw_t_IsoInv.Relabel
theorem odrsuw_t_ULI : (odrsuw_t K).ULI := odrsuw_t_IsoInv.ULI

/-! ### Local rewrites that keep the nesting of the group's labels: (IATdec), (IOAci) -/

/-- `t` and `t'` have the same labels and the same nested pairs, apart from labels with
property `P` -/
def NestKeep (P : S.Y → Prop) (t t' : GTree S O K) : Prop :=
  (∀ z, ¬ P z → (z ∈ t.decLabels ↔ z ∈ t'.decLabels)) ∧
    ∀ u v, ¬ P u → ¬ P v → ((u, v) ∈ t.nestPairs ↔ (u, v) ∈ t'.nestPairs)

/-- a derivation whose local rewrites keep the nesting keeps it -/
theorem Ctx.nestKeep {L : GTree S O K → GTree S O K → Type} (P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ l ∈ h.locals, NestKeep P l.1 l.2.1) → NestKeep P T T'
  | _, _, .outcome _, _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  | _, _, .here l, hL => hL _ List.mem_cons_self
  | _, _, .decision y hc, hL => by
      have ih := fun a => Ctx.nestKeep P (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩))
      refine ⟨fun z hz => ?_, fun u v hu hv => ?_⟩
      · rw [GTree.mem_decLabels_decision, GTree.mem_decLabels_decision]
        exact or_congr Iff.rfl (exists_congr fun a => (ih a).1 z hz)
      · rw [GTree.mem_nestPairs_decision, GTree.mem_nestPairs_decision]
        exact exists_congr fun a => or_congr (and_congr Iff.rfl ((ih a).1 v hv)) ((ih a).2 u v hu hv)
  | _, _, .ambiguity ι hc, hL => by
      have ih := fun i => Ctx.nestKeep P (hc i)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
      refine ⟨fun z hz => ?_, fun u v hu hv => ?_⟩
      · rw [GTree.mem_decLabels_ambiguity, GTree.mem_decLabels_ambiguity]
        exact exists_congr fun i => (ih i).1 z hz
      · rw [GTree.mem_nestPairs_ambiguity, GTree.mem_nestPairs_ambiguity]
        exact exists_congr fun i => (ih i).2 u v hu hv
  | _, _, .chance ι p hc, hL => by
      have ih := fun i => Ctx.nestKeep P (hc i)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
      refine ⟨fun z hz => ?_, fun u v hu hv => ?_⟩
      · rw [GTree.mem_decLabels_chance, GTree.mem_decLabels_chance]
        exact exists_congr fun i => (ih i).1 z hz
      · rw [GTree.mem_nestPairs_chance, GTree.mem_nestPairs_chance]
        exact exists_congr fun i => (ih i).2 u v hu hv

/-- if the nesting is kept apart from labels outside the group, the unions of atoms do not
change -/
theorem atomSets_eq_of_nestKeep {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I}
    {T T' : GTree S O K} (h : NestKeep (fun z => ag z ∉ G) T T') :
    atomSets ag T G = atomSets ag T' G := by
  unfold atomSets
  refine Finset.filter_congr fun M hM => ?_
  rw [Finset.mem_powerset] at hM
  have key : ∀ {T₁ T₂ : GTree S O K}, (∀ u v, ag u ∈ G → ag v ∈ G →
      ((u, v) ∈ T₂.nestPairs → (u, v) ∈ T₁.nestPairs)) →
      T₁.AtomClosed ag M → T₂.AtomClosed ag M := by
    intro T₁ T₂ h12 hA ⟨u, v⟩ huv he
    by_cases hu : ag u ∈ G
    · have hv : ag v ∈ G := he ▸ hu
      exact hA (u, v) (h12 u v hu hv huv) he
    · have hv : ag v ∉ G := he ▸ hu
      exact iff_of_false (fun hm => hu (mem_labelsOf.1 (hM hm)))
        (fun hm => hv (mem_labelsOf.1 (hM hm)))
  exact ⟨key fun u v hu hv => (h.2 u v (not_not.2 hu) (not_not.2 hv)).2,
    key fun u v hu hv => (h.2 u v (not_not.2 hu) (not_not.2 hv)).1⟩

/-- (IOAci) keeps the nesting apart from the converted label -/
theorem IOA.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : IOA t t') (hl : P l.label) :
    NestKeep P t t' := by
  cases l with
  | toAmb y child =>
    have hl' : P y := hl
    refine ⟨fun z hz => ?_, fun u v hu _ => ?_⟩
    · rw [GTree.mem_decLabels_decision, GTree.mem_decLabels_ambiguity]
      exact ⟨fun h => h.resolve_left fun e => hz (e ▸ hl'), Or.inr⟩
    · rw [GTree.mem_nestPairs_decision, GTree.mem_nestPairs_ambiguity]
      exact ⟨fun ⟨a, h⟩ => ⟨a, h.resolve_left fun e => hu (e.1 ▸ hl')⟩, fun ⟨a, h⟩ => ⟨a, Or.inr h⟩⟩

theorem GTree.mem_decLabels_optDec {ι : Ix} {X : GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} {z : (S.addLabel (.opt ι)).Y} :
    z ∈ (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a X other).decLabels ↔
      z = none ∨ z ∈ X.decLabels ∨ ∃ i, z ∈ (other i).decLabels := by
  rw [GTree.mem_decLabels_decision]
  constructor
  · rintro (h | ⟨a, ha⟩)
    · exact Or.inl h
    · cases a with
      | none => exact Or.inr (Or.inl ha)
      | some i => exact Or.inr (Or.inr ⟨i, ha⟩)
  · rintro (h | h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨none, h⟩
    · exact Or.inr ⟨some i, hi⟩

theorem GTree.mem_nestPairs_optDec {ι : Ix} {X : GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} {u v : (S.addLabel (.opt ι)).Y} :
    (u, v) ∈ (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a X other).nestPairs ↔
      (u = none ∧ (v ∈ X.decLabels ∨ ∃ i, v ∈ (other i).decLabels)) ∨ (u, v) ∈ X.nestPairs ∨
        ∃ i, (u, v) ∈ (other i).nestPairs := by
  rw [GTree.mem_nestPairs_decision]
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | none =>
      rcases h with ⟨hu, hv⟩ | h
      · exact Or.inl ⟨hu, Or.inl hv⟩
      · exact Or.inr (Or.inl h)
    | some i =>
      rcases h with ⟨hu, hv⟩ | h
      · exact Or.inl ⟨hu, Or.inr ⟨i, hv⟩⟩
      · exact Or.inr (Or.inr ⟨i, h⟩)
  · rintro (⟨hu, hv | ⟨i, hv⟩⟩ | h | ⟨i, h⟩)
    · exact ⟨none, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨some i, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some i, Or.inr h⟩

/-- (IATdec) keeps the nesting: the copies of the decision node carry its label, and below
them lie the same labels -/
theorem IATdec.nestKeep {ι κ : Ix} {P : (S.addLabel (.opt ι)).Y → Prop}
    {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t') : NestKeep P t t' := by
  cases l with
  | pull inner other =>
    refine ⟨fun z _ => ?_, fun u v _ _ => ?_⟩
    · rw [GTree.mem_decLabels_optDec, GTree.mem_decLabels_ambiguity, GTree.mem_decLabels_ambiguity]
      constructor
      · rintro (h | ⟨k, hk⟩ | ⟨i, hi⟩)
        · exact ⟨κ.default, GTree.mem_decLabels_optDec.2 (Or.inl h)⟩
        · exact ⟨k, GTree.mem_decLabels_optDec.2 (Or.inr (Or.inl hk))⟩
        · exact ⟨κ.default, GTree.mem_decLabels_optDec.2 (Or.inr (Or.inr ⟨i, hi⟩))⟩
      · rintro ⟨k, hk⟩
        rcases GTree.mem_decLabels_optDec.1 hk with h | hk | ⟨i, hi⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨k, hk⟩)
        · exact Or.inr (Or.inr ⟨i, hi⟩)
    · rw [GTree.mem_nestPairs_optDec, GTree.mem_nestPairs_ambiguity, GTree.mem_decLabels_ambiguity,
        GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro (⟨hu, ⟨k, hk⟩ | ⟨i, hi⟩⟩ | ⟨k, hk⟩ | ⟨i, hi⟩)
        · exact ⟨k, GTree.mem_nestPairs_optDec.2 (Or.inl ⟨hu, Or.inl hk⟩)⟩
        · exact ⟨κ.default, GTree.mem_nestPairs_optDec.2 (Or.inl ⟨hu, Or.inr ⟨i, hi⟩⟩)⟩
        · exact ⟨k, GTree.mem_nestPairs_optDec.2 (Or.inr (Or.inl hk))⟩
        · exact ⟨κ.default, GTree.mem_nestPairs_optDec.2 (Or.inr (Or.inr ⟨i, hi⟩))⟩
      · rintro ⟨k, hk⟩
        rcases GTree.mem_nestPairs_optDec.1 hk with ⟨hu, hk | ⟨i, hi⟩⟩ | hk | ⟨i, hi⟩
        · exact Or.inl ⟨hu, Or.inl ⟨k, hk⟩⟩
        · exact Or.inl ⟨hu, Or.inr ⟨i, hi⟩⟩
        · exact Or.inr (Or.inl ⟨k, hk⟩)
        · exact Or.inr (Or.inr ⟨i, hi⟩)

namespace RF

variable (R : RF K)

section inv
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T T' : GTree S O K}

theorem atomClosure_Rb_eq_of (hS : atomSets ag T G = atomSets ag T' G) {q : Path T'} {q₀ : Path T}
    (hk : ∀ M ∈ atomSets ag T G,
      R.Rb S (agFict ag M) T' ε {none} q = R.Rb S (agFict ag M) T ε {none} q₀) :
    R.atomClosure.Rb S ag T' ε G q = R.atomClosure.Rb S ag T ε G q₀ :=
  le_antisymm
    (R.atomClosure_Rb_le ag T' ε fun M hM => (hk M (hS ▸ hM)).le.trans
      (R.le_atomClosure_Rb ag T ε (hS ▸ hM) q₀))
    (R.atomClosure_Rb_le ag T ε fun M hM => (hk M hM).ge.trans
      (R.le_atomClosure_Rb ag T' ε (hS ▸ hM) q))

theorem atomClosure_Rf_eq_of (hS : atomSets ag T G = atomSets ag T' G) {q : Path T'} {q₀ : Path T}
    (hk : ∀ M ∈ atomSets ag T G,
      R.Rf S (agFict ag M) T' ε {none} q = R.Rf S (agFict ag M) T ε {none} q₀) :
    R.atomClosure.Rf S ag T' ε G q = R.atomClosure.Rf S ag T ε G q₀ :=
  le_antisymm
    (R.atomClosure_Rf_le ag T' ε fun M hM => (hk M (hS ▸ hM)).le.trans
      (R.le_atomClosure_Rf ag T ε (hS ▸ hM) q₀))
    (R.atomClosure_Rf_le ag T ε fun M hM => (hk M hM).ge.trans
      (R.le_atomClosure_Rf ag T' ε (hS ▸ hM) q))

end inv

theorem atomClosure_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T') (M : Finset S.Y), M ⊆ labelsOf ag G →
      cond I O S ag G T T' h → cond (Option I) O S (agFict ag M) {none} T T' h)
    (hA : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T'), cond I O S ag G T T' h →
      atomSets ag T G = atomSets ag T' G)
    (hR : R.InvariantUnder L bk cond) : R.atomClosure.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  have hS := hA I O S ag G T T' h hc
  exact ⟨fun hq => R.atomClosure_Rb_eq_of ag G ε hS fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none}
        (hcond I O S ag G T T' h M (mem_atomSets.1 hM).1 hc) q).1 hq,
    fun hq => R.atomClosure_Rf_eq_of ag G ε hS fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none}
        (hcond I O S ag G T T' h M (mem_atomSets.1 hM).1 hc) q).2 hq⟩

theorem atomClosure_IOAci (hR : R.IOAci) : R.atomClosure.IOAci :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ ag _ _ _ _ M hM hc l hl =>
      ⟨fun hm => (hc l hl).1 (mem_labelsOf.1 (hM ((agFict_mem_iff ag M _).1 hm))), (hc l hl).2⟩)
    (fun _ _ _ _ _ _ _ _ h hc => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l hl => IOA.nestKeep l.2.2 (hc l hl).1)) hR

theorem atomClosure_IATdec (hR : R.IATdec) : R.atomClosure.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  have hS : atomSets ag T G = atomSets ag T' G :=
    atomSets_eq_of_nestKeep (Ctx.nestKeep _ h fun l _ => IATdec.nestKeep l.2.2)
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · apply R.atomClosure_Rb_eq_of (S := S.addLabel (.opt ι)) ag G ε hS
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).1 hq
  · apply R.atomClosure_Rf_eq_of (S := S.addLabel (.opt ι)) ag G ε hS
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).2 hq

end RF

theorem odrsuw_t_IOAci : (odrsuw_t K).IOAci := RF.atomClosure_IOAci _ odrsuw_IOAci
theorem odrsuw_t_IATdec : (odrsuw_t K).IATdec := RF.atomClosure_IATdec _ odrsuw_IATdec

/-! ### Groups with one information set: (CFR) and the example axioms -/

namespace RF

variable (R : RF K)

/-- on groups with at most one information set the atom closure agrees with `R` -/
theorem atomClosure_Rb_card (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.atomClosure.Rb S ag T ε G p = R.Rb S ag T ε G p :=
  le_antisymm ((R.atomClosure_Rb_le_labelClosure ag T ε p).trans
      (R.labelClosure_Rb_card hO hT ag T ε hc p).le)
    (R.le_atomClosure_Rb_self ag T ε hO p)

theorem atomClosure_Rf_card (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.atomClosure.Rf S ag T ε G p = R.Rf S ag T ε G p :=
  le_antisymm ((R.atomClosure_Rf_le_labelClosure ag T ε p).trans
      (R.labelClosure_Rf_card hO hT ag T ε hc p).le)
    (R.le_atomClosure_Rf_self ag T ε hO p)

section examples
variable (hO : R.OwnOnly) (hT : R.Tame)
include hO hT

theorem atomClosure_Norm_iff : R.atomClosure.Norm ↔ R.Norm := by
  unfold RF.Norm
  rw [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1)]

theorem atomClosure_NWT_iff : R.atomClosure.NWT ↔ R.NWT := by
  unfold RF.NWT
  rw [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem atomClosure_NUT_iff : R.atomClosure.NUT ↔ R.NUT := by
  unfold RF.NUT
  rw [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem atomClosure_NFT_iff : R.atomClosure.NFT ↔ R.NFT := by
  unfold RF.NFT
  rw [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem atomClosure_NUD_iff : R.atomClosure.NUD ↔ R.NUD := by
  unfold RF.NUD
  rw [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem atomClosure_UFR_iff : R.atomClosure.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem atomClosure_MFR_iff : R.atomClosure.MFR ↔ R.MFR := by
  unfold RF.MFR
  rw [R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem atomClosure_CFR_iff : R.atomClosure.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem atomClosure_OPR_iff : R.atomClosure.OPR ↔ R.OPR := by
  unfold RF.OPR
  simp only [R.atomClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.atomClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1)]

end examples

end RF

theorem odrsuw_t_Norm : (odrsuw_t ℚ).Norm := (RF.atomClosure_Norm_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_Norm
theorem odrsuw_t_NWT : (odrsuw_t ℚ).NWT := (RF.atomClosure_NWT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NWT
theorem odrsuw_t_NUT : (odrsuw_t ℚ).NUT := (RF.atomClosure_NUT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NUT
theorem odrsuw_t_NFT : (odrsuw_t ℚ).NFT := (RF.atomClosure_NFT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NFT
theorem odrsuw_t_NUD : (odrsuw_t ℚ).NUD := (RF.atomClosure_NUD_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NUD
theorem odrsuw_t_UFR : (odrsuw_t ℚ).UFR := (RF.atomClosure_UFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_UFR
theorem odrsuw_t_MFR : (odrsuw_t ℚ).MFR := (RF.atomClosure_MFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_MFR
theorem odrsuw_t_CFR : (odrsuw_t ℚ).CFR := (RF.atomClosure_CFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_CFR

/-! ### The consistency theorem -/

/-- `odrsuw_t` has the load-and-shoot chain -/
theorem odrsuw_t_chain : (odrsuw_t ℚ).Chain :=
  ⟨odrsuw_t_OCon, odrsuw_t_Relabel, odrsuw_t_IATdec, odrsuw_t_CFR, odrsuw_t_Anon, odrsuw_t_ULI, odrsuw_t_IOAci⟩

-- `odrsuw_t_chain_GSM_IGCminus_NSRdom`: stated over every ordered field in `Results/ClaimsK.lean`

/-- `odrsuw_t` fails (IGC) (a consequence of the consistency theorem and
`no_chain_GSM_IGC_NSRdom`) -/
theorem odrsuw_t_not_IGC : ¬ (odrsuw_t ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (odrsuw_t ℚ) odrsuw_t_chain odrsuw_t_GSM h odrsuw_t_NSRdom

/-- `odrsuw_t` fails (NSR) (by `no_GSM_NSR`) -/
theorem odrsuw_t_not_NSR : ¬ (odrsuw_t ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := odrsuw_t_chain
  exact no_GSM_NSR (odrsuw_t ℚ) hO hRel hI hCFR hA hL hIOAci odrsuw_t_GSM h

open NSRweak in
/-- `odrsuw_t` fails (NSR) version (c): it lies above variant 7, which charges `{i}` in `Ex3` -/
theorem odrsuw_t_not_NSRmin : ¬ (odrsuw_t ℚ).NSRmin := fun h => by
  have hz : (odrsuw_t ℚ).Rb Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  have h1 := Ex3.one_le_Rb_odrsuw_g.trans (odrsuw_g_le_odrsuw_t Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q).1
  rw [hz] at h1
  norm_num at h1

/-- `odrsuw_t` fails (NUR): it lies above the nonnegative variant 7, which fails (NUR) -/
theorem odrsuw_t_not_NUR : ¬ (odrsuw_t ℚ).NUR := fun h => odrsuw_g_not_NUR fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hf => le_antisymm
    ((odrsuw_g_le_odrsuw_t S ag T ε G q).1.trans (hσ q hq hf).le) (Rb_odrsuw_g_nonneg ownerInfo ag ε T q)⟩

end Responsibility
