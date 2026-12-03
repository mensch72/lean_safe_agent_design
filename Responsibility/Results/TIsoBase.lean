import Responsibility.Results.Prop2

/-!
# Renamings of trees: the relation `TIso` and invariance under it

The relation `TIso φ g t t'` (labels renamed along `φ`, actions along the bijections `φ.e y`,
outcomes along `g`), its position map `back`, the two instances `ofMapO`, `ofRelabel`, the
invariance predicate `RF.IsoInv`, and the transport of label counts and well-formedness along
an injective label map.  Split off from `Results/TreeIso.lean` and `Results/INDclosure.lean` so
that the orbit of variant 10 (`Results/Subself.lean`) can contain the renamings as moves.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Shapes -/

theorem Ix.one_le_length (ι : Ix) : 1 ≤ ι.elems.length :=
  List.length_pos_of_ne_nil (Ix.elems_ne_nil ι)

theorem Ix.length_elems_equiv {ι ι' : Ix} (e : ι'.T ≃ ι.T) : ι'.elems.length = ι.elems.length := by
  have := (Ix.perm_map_equiv e).length_eq
  rwa [List.length_map] at this

theorem Ix.sum_map_equiv_nat {ι ι' : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → ℕ) :
    (ι'.elems.map fun j => f (e j)).sum = (ι.elems.map f).sum := by
  have : (ι'.elems.map fun j => f (e j)) = (ι'.elems.map e).map f := by
    rw [List.map_map]; rfl
  rw [this]
  exact ((Ix.perm_map_equiv e).map f).sum_eq

variable {S S' : Sig} {O O' : Type}

/-- `TIso φ g t t'`: `t'` is `t` with labels and actions renamed along `φ` and outcomes along
`g` -/
inductive TIso (φ : SigHom S S') (g : O → O') : GTree S O K → GTree S' O' K → Type
  | outcome (o : O) : TIso φ g (.outcome o) (.outcome (g o))
  | decision (y : S.Y) {child : S.Act y → GTree S O K} {child' : S'.Act (φ.f y) → GTree S' O' K}
      (h : ∀ b, TIso φ g (child (φ.actBack b)) (child' b)) :
      TIso φ g (.decision y child) (.decision (φ.f y) child')
  | ambiguity (ι : Ix) {child : ι.T → GTree S O K} {child' : ι.T → GTree S' O' K}
      (h : ∀ i, TIso φ g (child i) (child' i)) :
      TIso φ g (.ambiguity ι child) (.ambiguity ι child')
  | chance (ι : Ix) (p : ι.T → K) {child : ι.T → GTree S O K} {child' : ι.T → GTree S' O' K}
      (h : ∀ i, TIso φ g (child i) (child' i)) :
      TIso φ g (.chance ι p child) (.chance ι p child')

namespace TIso

variable {φ : SigHom S S'} {g : O → O'}

/-- positions of the renamed tree, mapped back -/
def back : {t : GTree S O K} → {t' : GTree S' O' K} → TIso φ g t t' → Path t' → Path t
  | _, _, .outcome _, _ => .here
  | _, _, .decision _ _, .here => .here
  | _, _, .decision _ h, .cons (.dec b) q => .cons (.dec (φ.actBack b)) ((h b).back q)
  | _, _, .ambiguity _ _, .here => .here
  | _, _, .ambiguity _ h, .cons (.amb i) q => .cons (.amb i) ((h i).back q)
  | _, _, .chance _ _ _, .here => .here
  | _, _, .chance _ _ h, .cons (.chn i) q => .cons (.chn i) ((h i).back q)

/-- the subtrees at corresponding positions are related -/
def atPos : {t : GTree S O K} → {t' : GTree S' O' K} → (h : TIso φ g t t') → (q : Path t') →
    TIso φ g (h.back q).subtree q.subtree
  | _, _, .outcome o, .here => .outcome o
  | _, _, .decision y h, .here => .decision y h
  | _, _, .decision _ h, .cons (.dec b) q => (h b).atPos q
  | _, _, .ambiguity ι h, .here => .ambiguity ι h
  | _, _, .ambiguity _ h, .cons (.amb i) q => (h i).atPos q
  | _, _, .chance ι p h, .here => .chance ι p h
  | _, _, .chance _ _ h, .cons (.chn i) q => (h i).atPos q

/-- steps from the root, mapped back -/
def stepBack : {t : GTree S O K} → {t' : GTree S' O' K} → TIso φ g t t' → Step t' → Step t
  | _, _, .decision _ _, .dec b => .dec (φ.actBack b)
  | _, _, .ambiguity _ _, .amb i => .amb i
  | _, _, .chance _ _ _, .chn i => .chn i

/-- the targets of corresponding steps are related -/
def stepAt : {t : GTree S O K} → {t' : GTree S' O' K} → (h : TIso φ g t t') → (s : Step t') →
    TIso φ g (h.stepBack s).target s.target
  | _, _, .decision _ h, .dec b => h b
  | _, _, .ambiguity _ h, .amb i => h i
  | _, _, .chance _ _ h, .chn i => h i

/-- resolutions, mapped forward -/
def resFwd : {t : GTree S O K} → {t' : GTree S' O' K} → TIso φ g t t' → Res t → Res t'
  | _, _, .outcome _, _ => ()
  | _, _, .decision _ h, r => fun b => (h b).resFwd (r (φ.actBack b))
  | _, _, .ambiguity _ h, (i, r) => (i, fun j => (h j).resFwd (r j))
  | _, _, .chance _ _ h, r => fun j => (h j).resFwd (r j)

/-! ### The two instances -/

/-- renaming the outcomes -/
def ofMapO (g : O → O') : (t : GTree S O K) → TIso (SigHom.id S) g t (t.mapO g)
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => ofMapO g (child b)
  | .ambiguity ι child => .ambiguity ι fun i => ofMapO g (child i)
  | .chance ι p child => .chance ι p fun i => ofMapO g (child i)

theorem back_ofMapO (g : O → O') :
    ∀ {t : GTree S O K} (q : Path (t.mapO g)), (ofMapO g t).back q = q.mapOBack g
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec a) q => congrArg (Path.cons (.dec a)) (back_ofMapO g q)
  | .ambiguity _ _, .cons (.amb i) q => congrArg (Path.cons (.amb i)) (back_ofMapO g q)
  | .chance _ _ _, .cons (.chn i) q => congrArg (Path.cons (.chn i)) (back_ofMapO g q)

/-- renaming the labels and actions -/
def ofRelabel (φ : SigHom S S') : (t : GTree S O K) → TIso φ id t (t.relabel φ)
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => ofRelabel φ (child (φ.actBack b))
  | .ambiguity ι child => .ambiguity ι fun i => ofRelabel φ (child i)
  | .chance ι p child => .chance ι p fun i => ofRelabel φ (child i)

theorem back_ofRelabel (φ : SigHom S S') :
    ∀ {t : GTree S O K} (q : Path (t.relabel φ)), (ofRelabel φ t).back q = q.relabelBack φ
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec b) q =>
      congrArg (Path.cons (.dec (φ.actBack b))) (back_ofRelabel φ q)
  | .ambiguity _ _, .cons (.amb i) q => congrArg (Path.cons (.amb i)) (back_ofRelabel φ q)
  | .chance _ _ _, .cons (.chn i) q => congrArg (Path.cons (.chn i)) (back_ofRelabel φ q)

end TIso

namespace RF

/-- `R` is invariant under renaming: the labels along an injective label map (the actions of
each label bijectively, the agents compatibly) and the outcomes compatibly with the event.
(OCon), (Relabel) and (ULI) are special cases (`IsoInv.OCon`, `IsoInv.Relabel`,
`IsoInv.ULI`). -/
def IsoInv (R : RF K) : Prop :=
  ∀ {I O O' : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S'), Function.Injective φ.f →
    ∀ (g : O → O') (ag : OwnerMap S I) (ag' : OwnerMap S' I), (∀ y, ag' (φ.f y) = ag y) →
    ∀ {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T'), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε'],
    (∀ o, ε' (g o) ↔ ε o) → ∀ (G : Group I) (q : Path T'),
      R.Rb S' ag' T' ε' G q = R.Rb S ag T ε G (h.back q) ∧
        R.Rf S' ag' T' ε' G q = R.Rf S ag T ε G (h.back q)

variable {R : RF K}

theorem IsoInv.OCon (hR : R.IsoInv) : R.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  have := hR S S (SigHom.id S) (fun _ _ e => e) g ag ag (fun _ => rfl) (TIso.ofMapO g T) hT
    ε ε' hg G q
  rwa [TIso.back_ofMapO] at this

theorem IsoInv.Relabel (hR : R.IsoInv) : R.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  have := hR S S' φ hφ.1 id ag ag' hag (TIso.ofRelabel φ T) hT ε ε (fun _ => Iff.rfl) G q
  rwa [TIso.back_ofRelabel] at this

theorem IsoInv.ULI (hR : R.IsoInv) : R.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  have := hR S (S.addLabel ι) (S.addLabelHom ι) (Option.some_injective _) id ag ag' hag
    (TIso.ofRelabel _ T) hT ε ε (fun _ => Iff.rfl) G q
  rwa [TIso.back_ofRelabel] at this

end RF

/-! ### Label counts and renamings -/

section counts
variable {S : Sig} {O : Type}

theorem cnt_decision (z y : S.Y) (child : S.Act y → GTree S O K) :
    (GTree.decision y child).countLabel z =
      (if y = z then 1 else 0) + ((S.act y).elems.map fun a => (child a).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_append, List.length_flatMap]
  congr 1
  · split_ifs <;> rfl
  · exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem cnt_ambiguity (z : S.Y) (ι : Ix) (child : ι.T → GTree S O K) :
    (GTree.ambiguity ι child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem cnt_chance (z : S.Y) (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) :
    (GTree.chance ι p child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

end counts

section tiso
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem list_sum_lt_sum {α : Type} {f g : α → ℕ} : ∀ {l : List α},
    (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, hle, ⟨x, hx, hlt⟩ => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.add_lt_add_of_lt_of_le hlt (List.sum_le_sum fun y hy => hle y (List.mem_cons_of_mem _ hy))
      · exact Nat.add_lt_add_of_le_of_lt (hle a List.mem_cons_self)
          (list_sum_lt_sum (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hlt⟩)

/-- label counts along a renaming with an injective label map -/
theorem TIso.countLabel_eq (hf : Function.Injective φ.f) (z : S.Y) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.countLabel (φ.f z) = t.countLabel z
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      rw [cnt_decision, cnt_decision]
      congr 1
      · by_cases e : y = z
        · subst e; simp
        · have e' : φ.f y ≠ φ.f z := fun e' => e (hf e')
          simp only [e, e', ite_false]
      · rw [← Ix.sum_map_equiv_nat (φ.e y) (fun b => (child' b).countLabel (φ.f z))]
        refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
        rw [TIso.countLabel_eq hf z (h (φ.e y a))]
        show (child ((φ.e y).symm (φ.e y a))).countLabel z = _
        rw [Equiv.symm_apply_apply]
  | _, _, .ambiguity _ h => by
      rw [cnt_ambiguity, cnt_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => TIso.countLabel_eq hf z (h i))
  | _, _, .chance _ _ h => by
      rw [cnt_chance, cnt_chance]
      exact congrArg List.sum (List.map_congr_left fun i _ => TIso.countLabel_eq hf z (h i))

/-- well-formedness is reflected by a renaming with an injective label map -/
theorem TIso.wf_of (hf : Function.Injective φ.f) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.WF → t.WF
  | _, _, .outcome _, _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw ⊢
      refine ⟨fun a _ => ?_, fun a _ => ?_⟩
      · have h1 := hw.1 (φ.e y a) (Ix.mem_elems _ _)
        rw [TIso.countLabel_eq hf y (h (φ.e y a))] at h1
        simpa [SigHom.actBack] using h1
      · have h2 := TIso.wf_of hf (h (φ.e y a)) (hw.2 (φ.e y a) (Ix.mem_elems _ _))
        have e : φ.actBack (φ.e y a) = a := (φ.e y).symm_apply_apply a
        rw [e] at h2
        exact h2
  | _, _, .ambiguity _ h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, List.all_eq_true] at hw ⊢
      exact fun i _ => TIso.wf_of hf (h i) (hw i (Ix.mem_elems _ _))
  | _, _, .chance _ _ h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      exact ⟨hw.1, fun i _ => TIso.wf_of hf (h i) (hw.2 i (Ix.mem_elems _ _))⟩

end tiso

section tiso2
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

/-- well-formedness is carried forward by a renaming with an injective label map -/
theorem TIso.wf_fwd (hf : Function.Injective φ.f) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t.WF → t'.WF
  | _, _, .outcome _, _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw ⊢
      refine ⟨fun b _ => ?_, fun b _ => ?_⟩
      · rw [TIso.countLabel_eq hf y (h b)]
        exact hw.1 _ (Ix.mem_elems _ _)
      · exact TIso.wf_fwd hf (h b) (hw.2 _ (Ix.mem_elems _ _))
  | _, _, .ambiguity _ h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, List.all_eq_true] at hw ⊢
      exact fun i _ => TIso.wf_fwd hf (h i) (hw i (Ix.mem_elems _ _))
  | _, _, .chance _ _ h, hw => by
      unfold GTree.WF at hw ⊢
      simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      exact ⟨hw.1, fun i _ => TIso.wf_fwd hf (h i) (hw.2 i (Ix.mem_elems _ _))⟩

end tiso2

end Responsibility
