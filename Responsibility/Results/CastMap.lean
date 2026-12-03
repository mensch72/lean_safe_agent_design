import Responsibility.Results.CastTransport
import Responsibility.Results.LabelClosure

/-!
# Cast transport of responsibility functions

`RF.IsCast φ R R'` says that `R' : RF L` is the image of `R : RF K` under the ring hom
`φ : K →+* L`: on every tree `T'` that is the image of a well-formed tree `T` under `φ`
(`h : T.SameShape T'`, `h.IsMap φ`), the values of `R'` are the `φ`-images of those of `R`.

For a strictly monotone `φ` (e.g. `Rat.castHom K`), an axiom of `R'` implies the axiom of `R`
(`RF.IsCast.anon`, …): the instance over `K` is pulled back from the image tree
`T.mapP φ`.  Contrapositively every rational counterexample `¬ R.Ax` refutes the axiom
over every ordered field.  Closures preserve `IsCast` (`RF.IsCast.closure`,
`RF.IsCast.atomClosure`, `RF.IsCast.labelClosure`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-! ### The image of a tree -/

/-- map the chance probabilities of a tree along `φ` -/
def GTree.mapP (φ : K → L) : GTree S O K → GTree S O L
  | .outcome o => .outcome o
  | .decision y c => .decision y fun a => (c a).mapP φ
  | .ambiguity ι c => .ambiguity ι fun i => (c i).mapP φ
  | .chance ι p c => .chance ι (fun i => φ (p i)) fun i => (c i).mapP φ

namespace GTree.SameShape

/-- a tree and its image have the same shape -/
def ofMapP (φ : K → L) : (t : GTree S O K) → t.SameShape (t.mapP φ)
  | .outcome o => .outcome o
  | .decision y c => .decision y fun a => ofMapP φ (c a)
  | .ambiguity ι c => .ambiguity ι fun i => ofMapP φ (c i)
  | .chance ι p c => .chance ι p (fun i => φ (p i)) fun i => ofMapP φ (c i)

theorem ofMapP_isMap (φ : K → L) : ∀ t : GTree S O K, (ofMapP φ t).IsMap φ
  | .outcome _ => trivial
  | .decision _ c => fun a => ofMapP_isMap φ (c a)
  | .ambiguity _ c => fun i => ofMapP_isMap φ (c i)
  | .chance _ _ c => ⟨fun _ => rfl, fun i => ofMapP_isMap φ (c i)⟩

/-! ### Shape-only quantities -/

theorem map_map_eq {α β γ δ : Type*} (f : β → γ) (g : α → β) (f' : δ → γ) (g' : α → δ)
    (h : ∀ x, f (g x) = f' (g' x)) (l : List α) : (l.map g).map f = (l.map g').map f' := by
  simp only [List.map_map]; exact List.map_congr_left fun x _ => h x

theorem positions_eq (y : S.Y) : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'),
    positionsWithLabel y t' = (positionsWithLabel y t).map h.transport
  | _, _, .outcome _ => rfl
  | _, _, @SameShape.decision _ _ _ _ y' child child' h => by
      have e := fun a => positions_eq y (h a)
      simp only [positionsWithLabel, List.map_append, List.map_flatMap, List.map_map, e]
      congr 1
      · split_ifs <;> rfl
      · exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl
  | _, _, @SameShape.ambiguity _ _ _ _ ι child child' h => by
      have e := fun i => positions_eq y (h i)
      simp only [positionsWithLabel, List.map_flatMap, List.map_map, e]
      exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl
  | _, _, @SameShape.chance _ _ _ _ ι p p' child child' h => by
      have e := fun i => positions_eq y (h i)
      simp only [positionsWithLabel, List.map_flatMap, List.map_map, e]
      exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl

theorem countLabel_eq (y : S.Y) {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') :
    t'.countLabel y = t.countLabel y := by
  unfold GTree.countLabel
  rw [h.positions_eq y, List.length_map]

theorem isOutcome_eqH : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.isOutcome = t.isOutcome
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

theorem isDecision_eqH : ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'),
    t'.isDecision = t.isDecision
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

theorem isOutcome_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t) :
    (h.transport q).subtree.isOutcome = q.subtree.isOutcome :=
  (h.sub q).isOutcome_eqH

theorem isDecision_transport {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t) :
    (h.transport q).subtree.isDecision = q.subtree.isDecision :=
  (h.sub q).isDecision_eqH

/-- the image of a well-formed tree under an order embedding is well-formed -/
theorem IsMap.wf (φ : K →+* L) (hφ : StrictMono φ) :
    ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ → t.WF → t'.WF
  | _, _, .outcome _, _, _ => rfl
  | _, _, .decision _ h, hm, ht => by
      rw [GTree.wf_decision_iff] at ht ⊢
      exact ⟨fun a => ((h a).countLabel_eq _).trans (ht.1 a), fun a => IsMap.wf φ hφ (hm a) (ht.2 a)⟩
  | _, _, .ambiguity _ h, hm, ht => by
      rw [GTree.wf_ambiguity_iff] at ht ⊢
      exact fun i => IsMap.wf φ hφ (hm i) (ht i)
  | _, _, @SameShape.chance _ _ _ _ ι p p' _ _ h, hm, ht => by
      rw [GTree.wf_chance_iff] at ht ⊢
      refine ⟨fun i => ?_, ?_, fun i => IsMap.wf φ hφ (hm.2 i) (ht.2.2 i)⟩
      · rw [hm.1 i, ← map_zero φ]; exact hφ.monotone (ht.1 i)
      · have e : ι.elems.map p' = (ι.elems.map p).map φ := by
          rw [List.map_map]; exact List.map_congr_left fun i _ => hm.1 i
        rw [e, ← map_list_sum, ht.2.1, map_one]

end GTree.SameShape

open GTree.SameShape

/-! ### Responsibility functions that are images of each other -/

/-- `R'` is the image of `R` under `φ` on image trees -/
def RF.IsCast (φ : K →+* L) (R : RF K) (R' : RF L) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (T' : GTree S O L)
    (h : T.SameShape T'), h.IsMap φ → ∀ (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T),
      R'.Rb S ag T' ε G (h.transport p) = φ (R.Rb S ag T ε G p) ∧
        R'.Rf S ag T' ε G (h.transport p) = φ (R.Rf S ag T ε G p)

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L}

theorem comp_sup' {ι : Type*} (hφ : Monotone φ) (s : Finset ι) (H : s.Nonempty) (f : ι → K) :
    φ (s.sup' H f) = s.sup' H fun i => φ (f i) :=
  Finset.comp_sup'_eq_sup'_comp H φ fun x y => hφ.map_sup x y

theorem closure (hφ : Monotone φ) (hc : R.IsCast φ R') : R.closure.IsCast φ R'.closure := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ (fun H => R'.Rb S ag T' ε H (h.transport p)) =
      φ (G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => R.Rb S ag T ε H p)
    refine (Finset.sup'_congr _ rfl fun H _ => (hc S ag T T' h hm ε H p).1).trans (comp_sup' hφ _ _ _).symm
  · show G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ (fun H => R'.Rf S ag T' ε H (h.transport p)) =
      φ (G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => R.Rf S ag T ε H p)
    refine (Finset.sup'_congr _ rfl fun H _ => (hc S ag T T' h hm ε H p).2).trans (comp_sup' hφ _ _ _).symm

theorem labelClosure (hφ : Monotone φ) (hc : R.IsCast φ R') :
    R.labelClosure.IsCast φ R'.labelClosure := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show (labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => R'.Rb S (agFict ag M) T' ε {none} (h.transport p)) =
      φ ((labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun M => R.Rb S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ rfl fun M _ => (hc S (agFict ag M) T T' h hm ε {none} p).1).trans (comp_sup' hφ _ _ _).symm
  · show (labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => R'.Rf S (agFict ag M) T' ε {none} (h.transport p)) =
      φ ((labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun M => R.Rf S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ rfl fun M _ => (hc S (agFict ag M) T T' h hm ε {none} p).2).trans (comp_sup' hφ _ _ _).symm

theorem atomClosure (hφ : Monotone φ) (hc : R.IsCast φ R') :
    R.atomClosure.IsCast φ R'.atomClosure := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩ (fun M => R'.Rb S (agFict ag M) T' ε {none} (h.transport p)) =
      φ ((atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩ fun M => R.Rb S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ (h.atomSets_eq ag G) fun M _ =>
      (hc S (agFict ag M) T T' h hm ε {none} p).1).trans (comp_sup' hφ _ _ _).symm
  · show (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩ (fun M => R'.Rf S (agFict ag M) T' ε {none} (h.transport p)) =
      φ ((atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩ fun M => R.Rf S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ (h.atomSets_eq ag G) fun M _ =>
      (hc S (agFict ag M) T T' h hm ε {none} p).2).trans (comp_sup' hφ _ _ _).symm

end RF.IsCast

/-- variant 6 is mapped by every order embedding -/
theorem odrsuw_isCast (φ : K →+* L) (hφ : StrictMono φ) :
    (odrsuw (ownerInfos K)).IsCast φ (odrsuw (ownerInfos L)) :=
  fun S ag _ _ h hm ε _ G p => ⟨Rb_odrsuw_isMap ag G ε h φ hφ hm p, Rf_odrsuw_isMap ag G ε h φ hφ hm p⟩

theorem odrsuw_g_isCast (φ : K →+* L) (hφ : StrictMono φ) :
    (odrsuw_g (ownerInfos K)).IsCast φ (odrsuw_g (ownerInfos L)) :=
  RF.IsCast.closure hφ.monotone (odrsuw_isCast φ hφ)

theorem odrsuw_t_isCast (φ : K →+* L) (hφ : StrictMono φ) : (odrsuw_t K).IsCast φ (odrsuw_t L) :=
  RF.IsCast.atomClosure hφ.monotone (odrsuw_isCast φ hφ)

end Responsibility
