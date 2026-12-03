import Responsibility.Results.HasMax
import Responsibility.Results.ForwardF

/-!
# Orbit invariants for variant 10 (agent B, round 4): the tree-level part

Variant 10 (`odrsuw_h`, `Results/Subself.lean`) is the greatest value of variant 6 on the orbit of a
configuration under the steps of `OrbitStep`.  An upper bound on variant 10 therefore needs a
property of configurations that every orbit step preserves and under which variant 6 is bounded.
This file provides the tree-level invariants and their transport along the local rewrites of the
steps (`Ctx` derivations of (IND), (IATdec), (IATchn), (IST), (CAM)):

* `GTree.ambLe1`: every ambiguity node has at most one successor.  Under it the (IAT) pulls copy
  nothing, so label counts do not change;
* label counts (`GTree.countLabel`) along the rewrites;
* `GTree.blk`: the number of *blocks* of the group along the worst path: maximal stretches of a
  path between chance nodes with at least two successors that contain a decision node of the group
  with at least two actions.

The orbit-level statements (`Results/OrbitB_Inv.lean`) combine these.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

variable {S S' : Sig} {O : Type}

/-! ### Lists of length at most one -/

theorem Ix.elems_eq_singleton_of_le_one {ι : Ix} (h : ι.elems.length ≤ 1) (k : ι.T) :
    ι.elems = [k] := by
  have hk := Ix.mem_elems ι k
  match hl : ι.elems, h, hk with
  | [], _, hk => simp at hk
  | [x], _, hk =>
    rw [List.mem_singleton] at hk
    rw [hk]
  | _ :: _ :: _, h, _ => simp at h

theorem Ix.length_le_one_of_subsingleton {ι : Ix} (h : ∀ a b : ι.T, a = b) :
    ι.elems.length ≤ 1 := by
  rw [Ix.elems_eq_of_subsingleton ι h]; simp

theorem Ix.subsingleton_of_length_le_one {ι : Ix} (h : ι.elems.length ≤ 1) (a b : ι.T) :
    a = b := by
  have := Ix.elems_eq_singleton_of_le_one h a
  have hb := Ix.mem_elems ι b
  rw [this, List.mem_singleton] at hb
  exact hb.symm

theorem Ix.opt_length (ι : Ix) : (Ix.opt ι).elems.length = ι.elems.length + 1 := by
  simp [Ix.elems]

theorem Ix.two_le_opt_length (ι : Ix) : 2 ≤ (Ix.opt ι).elems.length := by
  rw [Ix.opt_length]; have := Ix.one_le_length ι; omega

theorem Ix.sum_length (a b : Ix) : (Ix.sum a b).elems.length = a.elems.length + b.elems.length := by
  simp [Ix.elems]

theorem Ix.two_le_sum_length (a b : Ix) : 2 ≤ (Ix.sum a b).elems.length := by
  rw [Ix.sum_length]; have := Ix.one_le_length a; have := Ix.one_le_length b; omega

/-! ### Every ambiguity node has at most one successor -/

/-- every ambiguity node of `t` has at most one successor -/
def _root_.Responsibility.GTree.ambLe1 : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => GTree.ambLe1 (child a)
  | .ambiguity ι child => decide (ι.elems.length ≤ 1) && ι.elems.all fun i => GTree.ambLe1 (child i)
  | .chance ι _ child => ι.elems.all fun i => GTree.ambLe1 (child i)

theorem ambLe1_decision {y : S.Y} {child : S.Act y → GTree S O K} :
    (GTree.decision y child).ambLe1 = true ↔ ∀ a, (child a).ambLe1 = true := by
  simp only [GTree.ambLe1, List.all_eq_true]
  exact ⟨fun h a => h a (Ix.mem_elems _ a), fun h a _ => h a⟩

theorem ambLe1_ambiguity {ι : Ix} {child : ι.T → GTree S O K} :
    (GTree.ambiguity ι child).ambLe1 = true ↔
      ι.elems.length ≤ 1 ∧ ∀ i, (child i).ambLe1 = true := by
  simp only [GTree.ambLe1, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun h => ⟨h.1, fun i => h.2 i (Ix.mem_elems _ i)⟩, fun h => ⟨h.1, fun i _ => h.2 i⟩⟩

theorem ambLe1_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} :
    (GTree.chance ι p child).ambLe1 = true ↔ ∀ i, (child i).ambLe1 = true := by
  simp only [GTree.ambLe1, List.all_eq_true]
  exact ⟨fun h a => h a (Ix.mem_elems _ a), fun h a _ => h a⟩

theorem ambLe1_relabel (φ : SigHom S S') : ∀ t : GTree S O K, (t.relabel φ).ambLe1 = t.ambLe1
  | .outcome _ => rfl
  | .decision y child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, ambLe1_decision, ambLe1_decision]
      constructor
      · intro h a
        have := h (φ.act a)
        rwa [ambLe1_relabel φ, SigHom.actBack_act] at this
      · intro h b
        rw [ambLe1_relabel φ]; exact h _
  | .ambiguity ι child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, ambLe1_ambiguity, ambLe1_ambiguity]
      simp only [ambLe1_relabel φ]
  | .chance ι p child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, ambLe1_chance, ambLe1_chance]
      simp only [ambLe1_relabel φ]

section ctx
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

theorem Ctx.ambLe1_fwd (hL : ∀ {t t'} (_ : L t t'), t.ambLe1 = true → t'.ambLe1 = true) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.ambLe1 = true → T'.ambLe1 = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hL l h
  | _, _, .decision _ h, hT => ambLe1_decision.2 fun b =>
      Ctx.ambLe1_fwd hL (h b) (ambLe1_decision.1 hT _)
  | _, _, .ambiguity _ h, hT => ambLe1_ambiguity.2 ⟨(ambLe1_ambiguity.1 hT).1, fun i =>
      Ctx.ambLe1_fwd hL (h i) ((ambLe1_ambiguity.1 hT).2 i)⟩
  | _, _, .chance _ _ h, hT => ambLe1_chance.2 fun i =>
      Ctx.ambLe1_fwd hL (h i) (ambLe1_chance.1 hT i)

theorem Ctx.ambLe1_bwd (hL : ∀ {t t'} (_ : L t t'), t'.ambLe1 = true → t.ambLe1 = true) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.ambLe1 = true → T.ambLe1 = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hL l h
  | _, _, .decision _ h, hT => ambLe1_decision.2 fun a => by
      have := Ctx.ambLe1_bwd hL (h (φ.act a)) (ambLe1_decision.1 hT _)
      rwa [SigHom.actBack_act] at this
  | _, _, .ambiguity _ h, hT => ambLe1_ambiguity.2 ⟨(ambLe1_ambiguity.1 hT).1, fun i =>
      Ctx.ambLe1_bwd hL (h i) ((ambLe1_ambiguity.1 hT).2 i)⟩
  | _, _, .chance _ _ h, hT => ambLe1_chance.2 fun i =>
      Ctx.ambLe1_bwd hL (h i) (ambLe1_chance.1 hT i)

end ctx

/-! #### The local rewrites -/

theorem IND.ambLe1_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') :
    t'.ambLe1 = t.ambLe1 := by
  cases l with
  | merge child' other =>
    apply Bool.eq_iff_iff.2
    rw [ambLe1_decision, ambLe1_decision]
    constructor
    · intro h a
      cases a with
      | none =>
        refine ambLe1_decision.2 fun c => ?_
        have := h (Sum.inl c)
        simpa [ambLe1_relabel] using this
      | some i =>
        have := h (Sum.inr i)
        simpa [ambLe1_relabel] using this
    · intro h j
      cases j with
      | inl c =>
        have := ambLe1_decision.1 (h none) c
        simpa [ambLe1_relabel] using this
      | inr i =>
        have := h (some i)
        simpa [ambLe1_relabel] using this

theorem IATdec.ambLe1_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') :
    t'.ambLe1 = t.ambLe1 := by
  cases l with
  | pull inner other =>
    apply Bool.eq_iff_iff.2
    rw [ambLe1_ambiguity, ambLe1_decision]
    constructor
    · rintro ⟨hκ, h⟩ a
      cases a with
      | none =>
        exact ambLe1_ambiguity.2 ⟨hκ, fun k => ambLe1_decision.1 (h k) none⟩
      | some i =>
        exact ambLe1_decision.1 (h κ.default) (some i)
    · intro h
      have h0 := ambLe1_ambiguity.1 (h none)
      refine ⟨h0.1, fun k => ambLe1_decision.2 fun a => ?_⟩
      cases a with
      | none => exact h0.2 k
      | some i => exact h (some i)

theorem IATchn.ambLe1_iff {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') :
    t'.ambLe1 = t.ambLe1 := by
  cases l with
  | pull ι κ p inner other =>
    apply Bool.eq_iff_iff.2
    rw [ambLe1_ambiguity, ambLe1_chance]
    constructor
    · rintro ⟨hκ, h⟩ a
      cases a with
      | none =>
        exact ambLe1_ambiguity.2 ⟨hκ, fun k => ambLe1_chance.1 (h k) none⟩
      | some i =>
        exact ambLe1_chance.1 (h κ.default) (some i)
    · intro h
      have h0 := ambLe1_ambiguity.1 (h none)
      refine ⟨h0.1, fun k => ambLe1_chance.2 fun a => ?_⟩
      cases a with
      | none => exact h0.2 k
      | some i => exact h (some i)

theorem IST.ambLe1_fwd {t t' : GTree S O K} (l : IST t t') : t.ambLe1 = true → t'.ambLe1 = true := by
  cases l with
  | amb t => intro h; exact (ambLe1_ambiguity.1 h).2 0
  | chn p t => intro h; exact ambLe1_chance.1 h 0
  | dec y hy child => intro h; exact ambLe1_decision.1 h _

theorem IST.ambLe1_bwd {t t' : GTree S O K} (l : IST t t') : t'.ambLe1 = true → t.ambLe1 = true := by
  cases l with
  | amb t =>
    intro h
    refine ambLe1_ambiguity.2 ⟨by simp [Ix.elems], fun _ => h⟩
  | chn p t => intro h; exact ambLe1_chance.2 fun _ => h
  | dec y hy child =>
    intro h
    refine ambLe1_decision.2 fun a => ?_
    rwa [hy a (S.act y).default]

theorem CAM.ambLe1_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') :
    t.ambLe1 = true → t'.ambLe1 = true := by
  cases l with
  | remove y e child =>
    intro h
    refine ambLe1_decision.2 fun i => ?_
    rw [ambLe1_relabel]
    exact ambLe1_decision.1 h _

/-! ### Label counts -/

theorem Reindex.ambLe1_iff {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') :
    t'.ambLe1 = t.ambLe1 := by
  cases l with
  | amb ι ι' e child =>
    apply Bool.eq_iff_iff.2
    rw [ambLe1_ambiguity, ambLe1_ambiguity, Ix.length_elems_equiv e]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).ambLe1 = true))
  | chn ι ι' e p child =>
    apply Bool.eq_iff_iff.2
    rw [ambLe1_chance, ambLe1_chance]
    exact reidx_forall_iff e (P := fun i => (child i).ambLe1 = true)

section counts

open ForwardF in
theorem countLabel_relabel (φ : SigHom S S') (hφ : Function.Injective φ.f) (z : S.Y) :
    ∀ t : GTree S O K, (t.relabel φ).countLabel (φ.f z) = t.countLabel z
  | .outcome _ => rfl
  | .decision y child => by
      rw [GTree.relabel, countLabel_decision, countLabel_decision]
      congr 1
      · by_cases h : y = z
        · subst h; simp
        · rw [if_neg (fun h' => h (hφ h')), if_neg h]
      · simp only [countLabel_relabel φ hφ z]
        exact Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)
  | .ambiguity ι child => by
      rw [GTree.relabel, countLabel_ambiguity, countLabel_ambiguity]
      simp only [countLabel_relabel φ hφ z]
  | .chance ι p child => by
      rw [GTree.relabel, countLabel_chance, countLabel_chance]
      simp only [countLabel_relabel φ hφ z]

open ForwardF in
theorem countLabel_relabel_out (φ : SigHom S S') {z' : S'.Y} (hφ : ∀ y, φ.f y ≠ z') :
    ∀ t : GTree S O K, (t.relabel φ).countLabel z' = 0
  | .outcome _ => rfl
  | .decision y child => by
      rw [GTree.relabel, countLabel_decision, if_neg (hφ y)]
      simp [countLabel_relabel_out φ hφ]
  | .ambiguity ι child => by
      rw [GTree.relabel, countLabel_ambiguity]
      simp [countLabel_relabel_out φ hφ]
  | .chance ι p child => by
      rw [GTree.relabel, countLabel_chance]
      simp [countLabel_relabel_out φ hφ]

theorem countLabel_relabel_some (ι : Ix) (z : S.Y) (t : GTree S O K) :
    (t.relabel (S.addLabelHom ι)).countLabel (some z) = t.countLabel z :=
  countLabel_relabel (S.addLabelHom ι) (Option.some_injective _) z t

theorem countLabel_relabel_none (ι : Ix) (t : GTree S O K) :
    (t.relabel (S.addLabelHom ι)).countLabel none = 0 :=
  countLabel_relabel_out (S.addLabelHom ι) (fun y => by simp [Sig.addLabelHom]) t

theorem sum_le_sum_map {α : Type} (l : List α) {f g : α → ℕ} (h : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum :=
  List.sum_le_sum fun a _ => h a

section ctx
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

open ForwardF in
/-- counts do not increase along a derivation whose local rewrites do not increase them -/
theorem Ctx.count_le (z : S.Y) (z' : S'.Y) (hφ : ∀ y, φ.f y = z' → y = z)
    (hL : ∀ {t t'} (_ : L t t'), t.ambLe1 = true → t'.countLabel z' ≤ t.countLabel z) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.ambLe1 = true →
      T'.countLabel z' ≤ T.countLabel z
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hT => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : φ.f y = z'
        · rw [if_pos hy, if_pos (hφ y hy)]
        · rw [if_neg hy]; exact Nat.zero_le _
      · refine (sum_le_sum_map _ fun b => Ctx.count_le z z' hφ hL (h b)
          (ambLe1_decision.1 hT _)).trans (le_of_eq ?_)
        exact Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)
  | _, _, .ambiguity _ h, hT => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_le z z' hφ hL (h i) ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, hT => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_le z z' hφ hL (h i) (ambLe1_chance.1 hT i)

open ForwardF in
/-- counts do not decrease along a derivation whose local rewrites do not decrease them -/
theorem Ctx.count_ge (z : S.Y) (z' : S'.Y) (hφ : φ.f z = z')
    (hL : ∀ {t t'} (_ : L t t'), t'.ambLe1 = true → t.countLabel z ≤ t'.countLabel z') :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.ambLe1 = true →
      T.countLabel z ≤ T'.countLabel z'
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hT => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : y = z
        · subst hy; rw [if_pos rfl, if_pos hφ]
        · rw [if_neg hy]; exact Nat.zero_le _
      · refine (le_of_eq ?_).trans (sum_le_sum_map _ fun b => Ctx.count_ge z z' hφ hL (h b)
          (ambLe1_decision.1 hT _))
        exact (Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)).symm
  | _, _, .ambiguity _ h, hT => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_ge z z' hφ hL (h i) ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, hT => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_ge z z' hφ hL (h i) (ambLe1_chance.1 hT i)

open ForwardF in
/-- a label outside the image of the relabelling occurs only at the local rewrites -/
theorem Ctx.count_out_le (z' : S'.Y) (hφ : ∀ y, φ.f y ≠ z')
    (hL : ∀ {t t'} (_ : L t t'), t'.countLabel z' ≤ 1) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), T'.countLabel z' ≤ h.locals.length
  | _, _, .outcome _ => Nat.zero_le _
  | _, _, .here l => by simpa [Ctx.locals] using hL l
  | _, _, .decision y h => by
      rw [countLabel_decision, if_neg (hφ y), Nat.zero_add]
      simp only [Ctx.locals, List.length_flatMap]
      exact sum_le_sum_map _ fun b => Ctx.count_out_le z' hφ hL (h b)
  | _, _, .ambiguity _ h => by
      rw [countLabel_ambiguity]
      simp only [Ctx.locals, List.length_flatMap]
      exact sum_le_sum_map _ fun i => Ctx.count_out_le z' hφ hL (h i)
  | _, _, .chance _ _ h => by
      rw [countLabel_chance]
      simp only [Ctx.locals, List.length_flatMap]
      exact sum_le_sum_map _ fun i => Ctx.count_out_le z' hφ hL (h i)

end ctx

/-! #### The local rewrites -/

open ForwardF in
theorem IND.count_some {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    (x : (S.addLabel (.opt ι)).Y) :
    t'.countLabel (some x) + (if none = x then 1 else 0) + (if some y' = x then 1 else 0) =
      t.countLabel x := by
  cases l with
  | merge child' other =>
    rw [countLabel_decision, countLabel_decision, if_neg (by simp)]
    simp only [Ix.elems, List.map_cons, List.map_append, List.map_map, List.sum_cons,
      List.sum_append, Function.comp_def, Option.elim, Sum.elim_inl, Sum.elim_inr]
    rw [countLabel_decision]
    have h1 : ∀ c, (GTree.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))
        (child' c)).countLabel (some x) = (child' c).countLabel x := fun c =>
      countLabel_relabel_some _ x _
    have h2 : ∀ i, (GTree.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))
        (other i)).countLabel (some x) = (other i).countLabel x := fun i =>
      countLabel_relabel_some _ x _
    simp only [h1, h2]
    ring

theorem IND.count_some_le {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    (x : (S.addLabel (.opt ι)).Y) : t'.countLabel (some x) ≤ t.countLabel x := by
  have := IND.count_some l x; omega

theorem IND.count_some_ge {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    {x : (S.addLabel (.opt ι)).Y} (h1 : x ≠ none) (h2 : x ≠ some y') :
    t.countLabel x ≤ t'.countLabel (some x) := by
  have := IND.count_some l x
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)] at this; omega

open ForwardF in
theorem IATdec.count_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) (z : (S.addLabel (.opt ι)).Y) :
    t'.countLabel z = t.countLabel z := by
  cases l with
  | pull inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_decision.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    rw [countLabel_ambiguity, countLabel_decision, Ix.elems_eq_singleton_of_le_one hk κ.default]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [countLabel_decision]
    simp only [Ix.elems, List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      Option.elim]
    rw [countLabel_ambiguity, Ix.elems_eq_singleton_of_le_one hk κ.default]
    simp

open ForwardF in
theorem IATchn.count_eq {t t'} (l : IATchn (S := S) (O := O) (K := K) t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) (z : S.Y) :
    t'.countLabel z = t.countLabel z := by
  cases l with
  | pull ι κ p inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_chance.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    rw [countLabel_ambiguity, countLabel_chance, Ix.elems_eq_singleton_of_le_one hk κ.default]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [countLabel_chance]
    simp only [Ix.elems, List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      Option.elim]
    rw [countLabel_ambiguity, Ix.elems_eq_singleton_of_le_one hk κ.default]
    simp

open ForwardF in
theorem IST.count_le {t t' : GTree S O K} (l : IST t t') (z : S.Y) :
    t'.countLabel z ≤ t.countLabel z := by
  cases l with
  | amb t => rw [countLabel_ambiguity]; simp [Ix.elems]
  | chn p t => rw [countLabel_chance]; simp [Ix.elems]
  | dec y hy child =>
    rw [countLabel_decision, Ix.elems_eq_of_subsingleton _ hy]
    simp

open ForwardF in
theorem IST.count_ge {t t' : GTree S O K} (l : IST t t') {z : S.Y}
    (hz : 2 ≤ (S.act z).elems.length) : t.countLabel z ≤ t'.countLabel z := by
  cases l with
  | amb t => rw [countLabel_ambiguity]; simp [Ix.elems]
  | chn p t => rw [countLabel_chance]; simp [Ix.elems]
  | dec y hy child =>
    have hne : y ≠ z := by
      rintro rfl
      have := Ix.length_le_one_of_subsingleton hy; omega
    rw [countLabel_decision, Ix.elems_eq_of_subsingleton _ hy, if_neg hne]
    simp

open ForwardF in
theorem CAM.count_some_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') (x : S.Y) :
    t'.countLabel (some x) ≤ t.countLabel x := by
  cases l with
  | remove y e child =>
    rw [countLabel_decision, countLabel_decision, if_neg (by simp)]
    have h1 : ∀ i, (GTree.relabel (S.addLabelHom ι) (child (e.symm (some i)))).countLabel
        (some x) = (child (e.symm (some i))).countLabel x := fun i => countLabel_relabel_some _ x _
    simp only [h1, Nat.zero_add]
    have := Ix.sum_map_equiv_nat e.symm (fun a => (child a).countLabel x)
    simp only [Ix.elems, List.map_cons, List.map_map, List.sum_cons, Function.comp_def] at this
    linarith [Nat.zero_le (if y = x then 1 else 0), Nat.zero_le ((child (e.symm none)).countLabel x)]

open ForwardF in
theorem CAM.count_none_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') :
    t'.countLabel none ≤ 1 := by
  cases l with
  | remove y e child =>
    rw [countLabel_decision, if_pos rfl]
    simp [countLabel_relabel_none]

open ForwardF in
theorem Reindex.count_eq' {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') (z : S.Y) :
    t'.countLabel z = t.countLabel z := by
  cases l with
  | amb ι ι' e child =>
    rw [countLabel_ambiguity, countLabel_ambiguity]
    exact Ix.sum_map_equiv_nat e fun i => (child i).countLabel z
  | chn ι ι' e p child =>
    rw [countLabel_chance, countLabel_chance]
    exact Ix.sum_map_equiv_nat e fun i => (child i).countLabel z

theorem Reindex.count_eq {t t'} (l : Reindex (S := S) (O := O) (K := K) t t')
    (_ : t.ambLe1 = true ∨ t'.ambLe1 = true) (z : S.Y) :
    t'.countLabel z = t.countLabel z := Reindex.count_eq' l z

end counts

/-! ### Blocks of the group -/

section blk
variable {I I' : Type} [DecidableEq I] [DecidableEq I']

/-- a decision node of the group with at least two actions -/
def gnode (ag : OwnerMap S I) (G : Group I) (y : S.Y) : Bool :=
  decide (ag y ∈ G) && decide (2 ≤ (S.act y).elems.length)

/-- the number of blocks of the group along the worst path below the root, where `o` says that
the current block has already been counted: a block is a maximal stretch between chance nodes
with at least two successors; it counts if it contains a decision node of the group with at
least two actions -/
def _root_.Responsibility.GTree.blk (ag : OwnerMap S I) (G : Group I) : GTree S O K → Bool → ℕ
  | .outcome _, _ => 0
  | .decision y child, o =>
      (if gnode ag G y && !o then 1 else 0) +
        natMax ((S.act y).elems.map fun a => GTree.blk ag G (child a) (o || gnode ag G y))
  | .ambiguity ι child, o => natMax (ι.elems.map fun i => GTree.blk ag G (child i) o)
  | .chance ι _ child, o =>
      natMax (ι.elems.map fun i => GTree.blk ag G (child i) (if 2 ≤ ι.elems.length then false else o))

theorem natMax_append (l l' : List ℕ) : natMax (l ++ l') = max (natMax l) (natMax l') := by
  induction l with
  | nil => simp [natMax]
  | cons a l ih => rw [List.cons_append, natMax_cons, natMax_cons, ih, max_assoc]

theorem natMax_singleton (a : ℕ) : natMax [a] = a := by simp [natMax]

theorem natMax_map_equiv {ι ι' : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → ℕ) :
    natMax (ι'.elems.map fun j => f (e j)) = natMax (ι.elems.map f) := by
  apply le_antisymm
  · exact natMax_le fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact le_natMax (List.mem_map_of_mem (Ix.mem_elems _ _))
  · exact natMax_le fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      have : f a = f (e (e.symm a)) := by rw [e.apply_symm_apply]
      rw [this]
      exact le_natMax (List.mem_map.2 ⟨e.symm a, Ix.mem_elems _ _, rfl⟩)

theorem natMax_map_congr {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a = g a) :
    natMax (l.map f) = natMax (l.map g) := by rw [List.map_congr_left h]

theorem natMax_map_le_add_one {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a + 1) :
    natMax (l.map f) ≤ natMax (l.map g) + 1 :=
  natMax_le fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (h a ha).trans (Nat.add_le_add_right (le_natMax (List.mem_map_of_mem ha)) 1)

theorem natMax_elems_singleton {ι : Ix} (h : ι.elems.length ≤ 1) (f : ι.T → ℕ) (k : ι.T) :
    natMax (ι.elems.map f) = f k := by
  rw [Ix.elems_eq_singleton_of_le_one h k]; simp [natMax]

variable (ag : OwnerMap S I) (G : Group I)

theorem blk_le_flag : ∀ (t : GTree S O K),
    t.blk ag G true ≤ t.blk ag G false ∧ t.blk ag G false ≤ t.blk ag G true + 1
  | .outcome _ => ⟨le_rfl, Nat.le_succ _⟩
  | .decision y child => by
      simp only [GTree.blk, Bool.not_true, Bool.and_false, Bool.true_or, Bool.not_false,
        Bool.and_true, Bool.false_or]
      cases hg : gnode ag G y
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ⟨natMax_mono fun a _ => (blk_le_flag (child a)).1,
          natMax_map_le_add_one fun a _ => (blk_le_flag (child a)).2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
  | .ambiguity ι child => by
      simp only [GTree.blk]
      exact ⟨natMax_mono fun a _ => (blk_le_flag (child a)).1,
        natMax_map_le_add_one fun a _ => (blk_le_flag (child a)).2⟩
  | .chance ι p child => by
      simp only [GTree.blk]
      split_ifs
      · exact ⟨le_rfl, Nat.le_succ _⟩
      · exact ⟨natMax_mono fun a _ => (blk_le_flag (child a)).1,
          natMax_map_le_add_one fun a _ => (blk_le_flag (child a)).2⟩

theorem blk_true_le (t : GTree S O K) : t.blk ag G true ≤ t.blk ag G false := (blk_le_flag ag G t).1
theorem blk_false_le (t : GTree S O K) : t.blk ag G false ≤ t.blk ag G true + 1 :=
  (blk_le_flag ag G t).2

theorem blk_le_of_flag (t : GTree S O K) (o : Bool) :
    t.blk ag G o ≤ (if !o then 1 else 0) + t.blk ag G true := by
  cases o
  · simpa [Nat.add_comm] using blk_false_le ag G t
  · simp

variable {ag G}

theorem gnode_congr {ag' : OwnerMap S I'} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (y : S.Y) :
    gnode ag G y = gnode ag' G' y := by
  simp only [gnode, h y]

theorem blk_congr {ag' : OwnerMap S I'} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') :
    ∀ (t : GTree S O K) (o : Bool), t.blk ag G o = t.blk ag' G' o
  | .outcome _, _ => rfl
  | .decision y child, o => by
      simp only [GTree.blk, gnode_congr h y, blk_congr h]
  | .ambiguity ι child, o => by simp only [GTree.blk, blk_congr h]
  | .chance ι p child, o => by simp only [GTree.blk, blk_congr h]

theorem blk_mono {H : Group I} (hGH : G ⊆ H) :
    ∀ (t : GTree S O K) (o : Bool), t.blk ag G o ≤ t.blk ag H o
  | .outcome _, _ => le_rfl
  | .decision y child, o => by
      simp only [GTree.blk]
      have hgh : gnode ag G y = true → gnode ag H y = true := by
        simp only [gnode, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => ⟨hGH h.1, h.2⟩
      cases hg : gnode ag G y <;> cases hh : gnode ag H y
      · simp only [Bool.false_and, Bool.or_false]
        exact Nat.add_le_add_left (natMax_mono fun a _ => blk_mono hGH (child a) o) _
      · simp only [Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        refine natMax_le fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        refine (blk_mono hGH (child a) o).trans ((blk_le_of_flag ag H (child a) o).trans ?_)
        exact Nat.add_le_add_left
          (le_natMax (List.mem_map_of_mem (f := fun a => GTree.blk ag H (child a) true) ha)) _
      · exact absurd (hgh hg) (by simp [hh])
      · simp only [Bool.true_and, Bool.or_true]
        exact Nat.add_le_add_left (natMax_mono fun a _ => blk_mono hGH (child a) true) _
  | .ambiguity ι child, o => by
      simp only [GTree.blk]
      exact natMax_mono fun a _ => blk_mono hGH (child a) o
  | .chance ι p child, o => by
      simp only [GTree.blk]
      exact natMax_mono fun a _ => blk_mono hGH (child a) _

theorem gnode_relabel {ag' : OwnerMap S' I} (φ : SigHom S S') (hag : ∀ y, ag' (φ.f y) = ag y)
    (y : S.Y) : gnode ag' G (φ.f y) = gnode ag G y := by
  simp only [gnode, hag y, Ix.length_elems_equiv (φ.e y).symm]

theorem blk_relabel {ag' : OwnerMap S' I} (φ : SigHom S S') (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ (t : GTree S O K) (o : Bool), (t.relabel φ).blk ag' G o = t.blk ag G o
  | .outcome _, _ => rfl
  | .decision y child, o => by
      simp only [GTree.relabel, GTree.blk, gnode_relabel φ hag y, blk_relabel φ hag]
      congr 1
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).blk ag G (o || gnode ag G y))
  | .ambiguity ι child, o => by simp only [GTree.relabel, GTree.blk, blk_relabel φ hag]
  | .chance ι p child, o => by simp only [GTree.relabel, GTree.blk, blk_relabel φ hag]

section ctx
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} {ag' : OwnerMap S' I}

theorem Ctx.blk_le (hag : ∀ y, ag' (φ.f y) = ag y)
    (hL : ∀ {t t'} (_ : L t t') (o : Bool), t.ambLe1 = true → t'.blk ag' G o ≤ t.blk ag G o) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (o : Bool), T.ambLe1 = true →
      T'.blk ag' G o ≤ T.blk ag G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, o, h => hL l o h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, o, hT => by
      simp only [GTree.blk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.blk_le hag hL (h b) _ (ambLe1_decision.1 hT _)).trans
        (le_of_eq ?_)
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).blk ag G (o || gnode ag G y))
  | _, _, .ambiguity _ h, o, hT => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_le hag hL (h i) _ ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, o, hT => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_le hag hL (h i) _ (ambLe1_chance.1 hT i)

theorem Ctx.blk_ge (hag : ∀ y, ag' (φ.f y) = ag y)
    (hL : ∀ {t t'} (_ : L t t') (o : Bool), t'.ambLe1 = true → t.blk ag G o ≤ t'.blk ag' G o) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (o : Bool), T'.ambLe1 = true →
      T.blk ag G o ≤ T'.blk ag' G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, o, h => hL l o h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, o, hT => by
      simp only [GTree.blk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (le_of_eq ?_).trans
        (natMax_mono fun b _ => Ctx.blk_ge hag hL (h b) _ (ambLe1_decision.1 hT _))
      exact (natMax_map_equiv (φ.e y).symm (fun a => (child a).blk ag G (o || gnode ag G y))).symm
  | _, _, .ambiguity _ h, o, hT => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_ge hag hL (h i) _ ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, o, hT => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_ge hag hL (h i) _ (ambLe1_chance.1 hT i)

end ctx

end blk

/-! #### Blocks along the local rewrites -/

section blkLocal
variable {I : Type} [DecidableEq I] {G : Group I}

theorem natMax_opt {ι : Ix} (f : (Ix.opt ι).T → ℕ) :
    natMax ((Ix.opt ι).elems.map f) = max (f none) (natMax (ι.elems.map fun i => f (some i))) := by
  simp only [Ix.elems, List.map_cons, List.map_map, natMax_cons, Function.comp_def]

theorem natMax_sum {a b : Ix} (f : (Ix.sum a b).T → ℕ) :
    natMax ((Ix.sum a b).elems.map f) =
      max (natMax (a.elems.map fun i => f (.inl i))) (natMax (b.elems.map fun i => f (.inr i))) := by
  simp only [Ix.elems, List.map_append, List.map_map, natMax_append, Function.comp_def]

theorem IND.blk_eq {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    {ag : Option S.Y → I} (hag : ag none = ag (some y')) (o : Bool) :
    t'.blk (fun z : Option (Option S.Y) => z.elim (ag none) ag) G o = t.blk ag G o := by
  cases l with
  | merge child' other =>
    have hr : ∀ (u : GTree (S.addLabel (.opt ι)) O K) (o' : Bool),
        (u.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))).blk
          (fun z : Option (Option S.Y) => z.elim (ag none) ag) G o' = u.blk ag G o' :=
      fun u o' => blk_relabel (ag' := fun z : Option (Option S.Y) => z.elim (ag none) ag)
        ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)) (fun _ => rfl) u o'
    have hg : gnode (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι))
        (fun z : Option (Option S.Y) => z.elim (ag none) ag) G none =
          gnode (S := S.addLabel (.opt ι)) ag G none := by
      show (decide (ag none ∈ G) && decide (2 ≤ (Ix.sum (S.act y') ι).elems.length)) =
        (decide (ag none ∈ G) && decide (2 ≤ (Ix.opt ι).elems.length))
      rw [decide_eq_true (Ix.two_le_sum_length _ _), decide_eq_true (Ix.two_le_opt_length _)]
    simp only [GTree.blk]
    rw [hg, natMax_sum, natMax_opt]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none, hr, GTree.blk]
    congr 1
    cases hgn : gnode (S := S.addLabel (.opt ι)) ag G none
    · have hgi : gnode (S := S.addLabel (.opt ι)) ag G (some y') = false := by
        unfold gnode at hgn ⊢
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hgn ⊢
        rcases hgn with h | h
        · exact Or.inl (hag ▸ h)
        · exact absurd (Ix.two_le_opt_length ι) h
      simp only [Bool.or_false, hgi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [Bool.or_true, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add]

theorem IATdec.blk_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : Option S.Y → I} (o : Bool) :
    t'.blk ag G o = t.blk ag G o := by
  cases l with
  | pull inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_decision.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    simp only [GTree.blk]
    rw [natMax_elems_singleton hk _ κ.default]
    congr 1
    refine natMax_map_congr fun a _ => ?_
    cases a with
    | none =>
      simp only [Option.elim, GTree.blk]
      rw [natMax_elems_singleton hk _ κ.default]
    | some i => rfl

theorem IATchn.blk_eq {t t'} (l : IATchn (S := S) (O := O) (K := K) t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : OwnerMap S I} (o : Bool) :
    t'.blk ag G o = t.blk ag G o := by
  cases l with
  | pull ι κ p inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_chance.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    simp only [GTree.blk]
    rw [natMax_elems_singleton hk _ κ.default]
    refine natMax_map_congr fun a _ => ?_
    cases a with
    | none =>
      simp only [Option.elim, GTree.blk]
      rw [natMax_elems_singleton hk _ κ.default]
    | some i => rfl

theorem IST.blk_eq {t t' : GTree S O K} (l : IST t t') {ag : OwnerMap S I} (o : Bool) :
    t'.blk ag G o = t.blk ag G o := by
  cases l with
  | amb t => simp [GTree.blk, Ix.elems, natMax]
  | chn p t => simp [GTree.blk, Ix.elems, natMax]
  | dec y hy child =>
    have hg : gnode ag G y = false := by
      have := Ix.length_le_one_of_subsingleton hy
      simp only [gnode, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    simp only [GTree.blk, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Bool.or_false]
    rw [Ix.elems_eq_of_subsingleton _ hy]
    simp [natMax]

theorem CAM.blk_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') {ag : OwnerMap S I} {y : S.Y}
    (hy : CAM.label l = y) (o : Bool) :
    t'.blk (fun z : Option S.Y => z.elim (ag y) ag) G o ≤ t.blk ag G o := by
  cases l with
  | remove y₀ e child =>
    simp only [CAM.label] at hy
    subst hy
    have hr : ∀ (u : GTree S O K) (o' : Bool),
        (u.relabel (S.addLabelHom ι)).blk (fun z : Option S.Y => z.elim (ag y₀) ag) G o' =
          u.blk ag G o' :=
      fun u o' => blk_relabel (ag' := fun z : Option S.Y => z.elim (ag y₀) ag)
        (S.addLabelHom ι) (fun _ => rfl) u o'
    simp only [GTree.blk, hr]
    have hgg : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none = true →
        gnode ag G y₀ = true := by
      intro h
      unfold gnode at h ⊢
      simp only [Option.elim_none, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨of_decide_eq_true h.1, ?_⟩
      rw [Ix.length_elems_equiv e]; exact Ix.two_le_opt_length ι
    have hsub : ∀ (f : S.Act y₀ → ℕ),
        natMax (ι.elems.map fun i => f (e.symm (some i))) ≤ natMax ((S.act y₀).elems.map f) :=
      fun f => natMax_le fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact le_natMax (List.mem_map_of_mem (Ix.mem_elems _ _))
    cases hg' : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none
    · cases hg : gnode ag G y₀
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.or_false]
        exact hsub (fun a => GTree.blk ag G (child a) o)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.or_false,
          Bool.or_true]
        refine natMax_le fun x hx => ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        refine (blk_le_of_flag ag G _ o).trans (Nat.add_le_add_left ?_ _)
        exact le_natMax (List.mem_map_of_mem (f := fun a => GTree.blk ag G (child a) true)
          (Ix.mem_elems _ _))
    · rw [hgg hg']
      simp only [Bool.or_true]
      exact Nat.add_le_add_left (hsub (fun a => GTree.blk ag G (child a) true)) _

theorem Reindex.blk_eq {t t'} (l : Reindex (S := S) (O := O) (K := K) t t')
    (_ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : OwnerMap S I} (o : Bool) :
    t'.blk ag G o = t.blk ag G o := by
  cases l with
  | amb ι ι' e child =>
    simp only [GTree.blk]
    exact natMax_map_equiv e fun i => (child i).blk ag G o
  | chn ι ι' e p child =>
    simp only [GTree.blk]
    rw [Ix.length_elems_equiv e]
    exact natMax_map_equiv e fun i => (child i).blk ag G (if 2 ≤ ι.elems.length then false else o)

end blkLocal

/-! ### Along renamings (the `iso` move of the orbit) -/

section tiso
variable {O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem _root_.Responsibility.TIso.ambLe1_eq : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.ambLe1 = t.ambLe1
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      apply Bool.eq_iff_iff.2
      rw [ambLe1_decision, ambLe1_decision]
      constructor
      · intro hc a
        have := hc (φ.act a)
        rw [TIso.ambLe1_eq (h (φ.act a)), SigHom.actBack_act] at this
        exact this
      · intro hc b
        rw [TIso.ambLe1_eq (h b)]; exact hc _
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      apply Bool.eq_iff_iff.2
      rw [ambLe1_ambiguity, ambLe1_ambiguity]
      exact and_congr Iff.rfl (forall_congr' fun i => by rw [TIso.ambLe1_eq (h i)])
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      apply Bool.eq_iff_iff.2
      rw [ambLe1_chance, ambLe1_chance]
      exact forall_congr' fun i => by rw [TIso.ambLe1_eq (h i)]

/-- a label outside the image of the label map does not occur in the renamed tree -/
theorem _root_.Responsibility.TIso.countLabel_out {z : S'.Y} (hz : ∀ y, φ.f y ≠ z) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.countLabel z = 0
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      rw [cnt_decision, if_neg (hz y)]
      simp [TIso.countLabel_out hz (h _)]
  | _, _, .ambiguity _ h => by
      rw [cnt_ambiguity]
      simp [TIso.countLabel_out hz (h _)]
  | _, _, .chance _ _ h => by
      rw [cnt_chance]
      simp [TIso.countLabel_out hz (h _)]

theorem _root_.Responsibility.TIso.blk_eq {I : Type} [DecidableEq I] {G : Group I} {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') (o : Bool),
      t'.blk ag' G o = t.blk ag G o
  | _, _, .outcome _, _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, o => by
      simp only [GTree.blk, gnode_relabel φ hag y]
      congr 1
      rw [natMax_map_congr fun b _ => TIso.blk_eq hag (h b) _]
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).blk ag G (o || gnode ag G y))
  | _, _, .ambiguity _ h, o => by
      simp only [GTree.blk]
      exact natMax_map_congr fun i _ => TIso.blk_eq hag (h i) _
  | _, _, .chance _ _ h, o => by
      simp only [GTree.blk]
      exact natMax_map_congr fun i _ => TIso.blk_eq hag (h i) _

/-- a function invariant under renaming takes the same value at both ends of an `iso` move -/
theorem val_iso (R : RF K) (hR : R.IsoInv) {I : Type} [DecidableEq I] (S S' : Sig)
    (φ : SigHom S S') (hf : Function.Injective φ.f) (g : O → O') (ag : OwnerMap S I) (ag' : OwnerMap S' I)
    (hag : ∀ y, ag' (φ.f y) = ag y) (T : GTree S O K) (T' : GTree S' O' K) (h : TIso φ g T T')
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
    (hε : ∀ o, ε' (g o) ↔ ε o) (G : Group I) (q : Path T') (b : Bool) :
    (Config.mk S' ag' T' ε' G q b).val R = (Config.mk S ag T ε G (h.back q) b).val R := by
  cases b
  · exact (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
  · exact (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).2

end tiso

end OrbitB

end Responsibility
