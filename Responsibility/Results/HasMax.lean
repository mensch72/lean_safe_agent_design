import Responsibility.Results.Subself
import Responsibility.Results.NURtransfer

/-!
# The orbit values of variant 10 have a maximum (`HasMax`)

Variant 10 is the greatest value of variant 6 on the orbit of a configuration
(`Results/Subself.lean`).  This file proves that the greatest value exists for every
configuration (`hasMax`), so the hypothesis `HasMax` of the variant 10 theorems is discharged.

The proof shows that the values of variant 6 on an orbit form a finite set, over every ordered
field `K`.  Three kinds of invariants travel along every orbit step (`Deriv.boundsF`):

* every path passes at most `Kn` chance nodes other than sure-thing nodes (one branch,
  probability one) (`GTree.CD`);
* every chance probability lies in a set `V` containing `1`, and every chance node has at most
  `N` successors (`GTree.FB`): every step only copies, permutes or deletes the probability vectors
  of chance nodes, or inserts or removes the sure-thing vector `[1]` ((IST)), so `V` can be the
  finite set of the original probabilities and `1`;
* a size measure `GTree.psi` — at a decision node the number of actions beyond the first
  plus the sum over the branches, at ambiguity and chance nodes the maximum over the
  branches — is exactly invariant under (IND) (the merged node carries the actions of both)
  and both parts of (IAT) (the copies sit below an ambiguity node), and does not increase
  under the deletions of (PAM) and (CAM);
* all these measures are invariant under renamings (`TIso.CD_iff`, `TIso.FB_iff`,
  `TIso.psi_eq`), so the renaming moves of the orbit (`EqStep.iso`) keep them, and under
  re-indexing (`Reindex.CD_iff`, `Reindex.FB_iff`, `Reindex.psi_eq`: the successors are only
  permuted), so the re-indexing moves (`EqStep.reidx`) keep them.

A likelihood is then a sum of at most `N` products of an element of `V` and a likelihood of
smaller chance depth (`likeSet`), a risk term a difference of two likelihoods (`riskSet`), and
a value of variant 6 a sum of at most `psi` risk terms (`Config.val_fin`, `valSet`); these sets
are finite (`orbit_finite`).

For `K = ℚ` the older grid invariants are kept (`GTree.PD`: probabilities in `ℤ/D`, `GTree.MB`:
mass bound, `Bounds`, `Config.val_bounds`: values on the grid `1/D^Kn`, bounded by
`(psi + 1) · 2 M^Kn`); they serve the rational bases of `Results/SubselfBase.lean`
(`GridBounded`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {O : Type}

/-! ### Maxima of lists of natural numbers -/

/-- the maximum of a list of natural numbers (`0` for the empty list) -/
def natMax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_natMax {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ natMax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem natMax_le {l : List ℕ} {y : ℕ} (h : ∀ x ∈ l, x ≤ y) : natMax l ≤ y := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem natMax_cons (a : ℕ) (l : List ℕ) : natMax (a :: l) = max a (natMax l) := rfl

theorem exists_natMax_eq {α : Type} (f : α → ℕ) {l : List α} (hl : l ≠ []) :
    ∃ x ∈ l, natMax (l.map f) = f x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · exact ⟨a, List.mem_cons_self, by simp [natMax]⟩
    · obtain ⟨x, hx, hx'⟩ := ih hl'
      rw [List.map_cons, natMax_cons, hx']
      rcases le_total (f a) (f x) with h | h
      · exact ⟨x, List.mem_cons_of_mem _ hx, max_eq_right h⟩
      · exact ⟨a, List.mem_cons_self, max_eq_left h⟩

theorem natMax_map_add {α : Type} (f : α → ℕ) (c : ℕ) {l : List α} (hl : l ≠ []) :
    natMax (l.map fun x => c + f x) = c + natMax (l.map f) := by
  apply le_antisymm
  · exact natMax_le fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Nat.add_le_add_left (le_natMax (List.mem_map_of_mem hx)) c
  · obtain ⟨x, hx, hx'⟩ := exists_natMax_eq f hl
    rw [hx']
    exact le_natMax (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem natMax_map_max {α : Type} (f : α → ℕ) (c : ℕ) {l : List α} (hl : l ≠ []) :
    natMax (l.map fun x => max (f x) c) = max (natMax (l.map f)) c := by
  apply le_antisymm
  · exact natMax_le fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact max_le_max (le_natMax (List.mem_map_of_mem hx)) le_rfl
  · obtain ⟨x, hx, hx'⟩ := exists_natMax_eq f hl
    rw [hx']
    exact le_natMax (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem natMax_mono {α : Type} {f g : α → ℕ} {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    natMax (l.map f) ≤ natMax (l.map g) :=
  natMax_le fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (h x hx).trans (le_natMax (List.mem_map_of_mem hx))

/-! ### Shapes: `Ix.one_le_length`, `Ix.length_elems_equiv`, `Ix.sum_map_equiv_nat` are in
`Results/TIsoBase.lean` -/

/-! ### The measures -/

/-- the size measure: at a decision node the number of actions beyond the first plus the sum
over the branches, at ambiguity and chance nodes the maximum over the branches -/
def GTree.psi {S : Sig} : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child =>
      ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
  | .ambiguity ι child => natMax (ι.elems.map fun i => (child i).psi)
  | .chance ι _ child => natMax (ι.elems.map fun i => (child i).psi)

/-- every path passes at most `K` chance nodes other than sure-thing nodes (a single branch
with probability one), which (IST) may insert and remove -/
def GTree.CD {S : Sig} : ℕ → GTree S O K → Prop
  | _, .outcome _ => True
  | Kn, .decision _ child => ∀ a, (child a).CD Kn
  | Kn, .ambiguity _ child => ∀ i, (child i).CD Kn
  | Kn, .chance ι p child =>
      (0 < Kn ∧ ∀ i, (child i).CD (Kn - 1)) ∨ (ι.elems.map p = [1] ∧ ∀ i, (child i).CD Kn)

theorem GTree.CD.mono {S : Sig} : ∀ {t : GTree S O K} {Kn Kn' : ℕ}, t.CD Kn → Kn ≤ Kn' → t.CD Kn'
  | .outcome _, _, _, _, _ => trivial
  | .decision _ _, _, _, h, hK => fun a => GTree.CD.mono (h a) hK
  | .ambiguity _ _, _, _, h, hK => fun i => GTree.CD.mono (h i) hK
  | .chance _ _ _, _, _, h, hK => Or.imp
      (fun h => ⟨lt_of_lt_of_le h.1 hK, fun i => GTree.CD.mono (h.2 i) (Nat.sub_le_sub_right hK 1)⟩)
      (fun h => ⟨h.1, fun i => GTree.CD.mono (h.2 i) hK⟩) h

/-- all chance probabilities are integer multiples of `1/D` -/
def GTree.PD {S : Sig} (D : ℕ) : GTree S O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, (child a).PD D
  | .ambiguity _ child => ∀ i, (child i).PD D
  | .chance _ p child => (∀ i, ∃ z : ℤ, (D : K) * p i = z) ∧ ∀ i, (child i).PD D

/-- at every chance node the absolute probabilities sum to at most `M` -/
def GTree.MB {S : Sig} (M : K) : GTree S O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, (child a).MB M
  | .ambiguity _ child => ∀ i, (child i).MB M
  | .chance ι p child => (ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, (child i).MB M

/-! ### Relabelling preserves the measures -/

section relabel
variable {S S' : Sig} (φ : SigHom S S')

theorem GTree.CD_relabel : ∀ (Kn : ℕ) (t : GTree S O K), (t.relabel φ).CD Kn ↔ t.CD Kn
  | _, .outcome _ => Iff.rfl
  | Kn, .decision y child => by
      show (∀ b, ((child (φ.actBack b)).relabel φ).CD Kn) ↔ ∀ a, (child a).CD Kn
      constructor
      · intro h a
        have := (GTree.CD_relabel Kn (child (φ.actBack (φ.act a)))).1 (h (φ.act a))
        rwa [φ.actBack_act] at this
      · intro h b
        exact (GTree.CD_relabel Kn _).2 (h _)
  | Kn, .ambiguity ι child => by
      show (∀ i, ((child i).relabel φ).CD Kn) ↔ ∀ i, (child i).CD Kn
      exact forall_congr' fun i => GTree.CD_relabel Kn (child i)
  | Kn, .chance ι p child => by
      show ((0 < Kn ∧ ∀ i, ((child i).relabel φ).CD (Kn - 1)) ∨
          (ι.elems.map p = [1] ∧ ∀ i, ((child i).relabel φ).CD Kn)) ↔
        ((0 < Kn ∧ ∀ i, (child i).CD (Kn - 1)) ∨ (ι.elems.map p = [1] ∧ ∀ i, (child i).CD Kn))
      exact or_congr (and_congr Iff.rfl (forall_congr' fun i => GTree.CD_relabel (Kn - 1) (child i)))
        (and_congr Iff.rfl (forall_congr' fun i => GTree.CD_relabel Kn (child i)))

theorem GTree.PD_relabel (D : ℕ) : ∀ t : GTree S O K, (t.relabel φ).PD D ↔ t.PD D
  | .outcome _ => Iff.rfl
  | .decision y child => by
      show (∀ b, ((child (φ.actBack b)).relabel φ).PD D) ↔ ∀ a, (child a).PD D
      constructor
      · intro h a
        have := (GTree.PD_relabel D (child (φ.actBack (φ.act a)))).1 (h (φ.act a))
        rwa [φ.actBack_act] at this
      · intro h b
        exact (GTree.PD_relabel D _).2 (h _)
  | .ambiguity ι child => by
      show (∀ i, ((child i).relabel φ).PD D) ↔ ∀ i, (child i).PD D
      exact forall_congr' fun i => GTree.PD_relabel D (child i)
  | .chance ι p child => by
      show ((∀ i, ∃ z : ℤ, (D : K) * p i = z) ∧ ∀ i, ((child i).relabel φ).PD D) ↔
        ((∀ i, ∃ z : ℤ, (D : K) * p i = z) ∧ ∀ i, (child i).PD D)
      exact and_congr Iff.rfl (forall_congr' fun i => GTree.PD_relabel D (child i))

theorem GTree.MB_relabel (M : K) : ∀ t : GTree S O K, (t.relabel φ).MB M ↔ t.MB M
  | .outcome _ => Iff.rfl
  | .decision y child => by
      show (∀ b, ((child (φ.actBack b)).relabel φ).MB M) ↔ ∀ a, (child a).MB M
      constructor
      · intro h a
        have := (GTree.MB_relabel M (child (φ.actBack (φ.act a)))).1 (h (φ.act a))
        rwa [φ.actBack_act] at this
      · intro h b
        exact (GTree.MB_relabel M _).2 (h _)
  | .ambiguity ι child => by
      show (∀ i, ((child i).relabel φ).MB M) ↔ ∀ i, (child i).MB M
      exact forall_congr' fun i => GTree.MB_relabel M (child i)
  | .chance ι p child => by
      show ((ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, ((child i).relabel φ).MB M) ↔
        ((ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, (child i).MB M)
      exact and_congr Iff.rfl (forall_congr' fun i => GTree.MB_relabel M (child i))

/-- a decision node whose branches are no larger than the corresponding branches of another
decision node, the actions corresponding along a signature morphism -/
theorem GTree.psi_decision_le (y : S.Y) (child : S.Act y → GTree S O K)
    (child' : S'.Act (φ.f y) → GTree S' O K) (h : ∀ b, (child' b).psi ≤ (child (φ.actBack b)).psi) :
    (GTree.decision (φ.f y) child').psi ≤ (GTree.decision y child).psi := by
  show ((S'.act (φ.f y)).elems.length - 1) + ((S'.act (φ.f y)).elems.map fun b => (child' b).psi).sum ≤
    ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
  rw [Ix.length_elems_equiv (φ.e y).symm,
    ← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).psi)]
  exact Nat.add_le_add_left (List.sum_le_sum fun b _ => h b) _

theorem GTree.psi_decision_ge (y : S.Y) (child : S.Act y → GTree S O K)
    (child' : S'.Act (φ.f y) → GTree S' O K) (h : ∀ b, (child (φ.actBack b)).psi ≤ (child' b).psi) :
    (GTree.decision y child).psi ≤ (GTree.decision (φ.f y) child').psi := by
  show ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum ≤
    ((S'.act (φ.f y)).elems.length - 1) + ((S'.act (φ.f y)).elems.map fun b => (child' b).psi).sum
  rw [Ix.length_elems_equiv (φ.e y).symm,
    ← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).psi)]
  exact Nat.add_le_add_left (List.sum_le_sum fun b _ => h b) _

theorem GTree.psi_relabel : ∀ t : GTree S O K, (t.relabel φ).psi = t.psi
  | .outcome _ => rfl
  | .decision y child => le_antisymm
      (GTree.psi_decision_le φ y child _ fun b => (GTree.psi_relabel _).le)
      (GTree.psi_decision_ge φ y child _ fun b => (GTree.psi_relabel _).ge)
  | .ambiguity ι child => by
      show natMax (ι.elems.map fun i => ((child i).relabel φ).psi) =
        natMax (ι.elems.map fun i => (child i).psi)
      rw [List.map_congr_left fun i _ => GTree.psi_relabel (child i)]
  | .chance ι p child => by
      show natMax (ι.elems.map fun i => ((child i).relabel φ).psi) =
        natMax (ι.elems.map fun i => (child i).psi)
      rw [List.map_congr_left fun i _ => GTree.psi_relabel (child i)]

end relabel

/-! ### Renamings preserve the measures -/

section tiso
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem TIso.CD_iff : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') (Kn : ℕ),
    t'.CD Kn ↔ t.CD Kn
  | _, _, .outcome _, _ => Iff.rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, Kn => by
      show (∀ b, (child' b).CD Kn) ↔ ∀ a, (child a).CD Kn
      constructor
      · intro hc a
        have := (TIso.CD_iff (h (φ.act a)) Kn).1 (hc (φ.act a))
        rwa [φ.actBack_act] at this
      · intro hc b
        exact (TIso.CD_iff (h b) Kn).2 (hc _)
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h, Kn => by
      show (∀ i, (child' i).CD Kn) ↔ ∀ i, (child i).CD Kn
      exact forall_congr' fun i => TIso.CD_iff (h i) Kn
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h, Kn => by
      show ((0 < Kn ∧ ∀ i, (child' i).CD (Kn - 1)) ∨ (ι.elems.map p = [1] ∧ ∀ i, (child' i).CD Kn)) ↔
        ((0 < Kn ∧ ∀ i, (child i).CD (Kn - 1)) ∨ (ι.elems.map p = [1] ∧ ∀ i, (child i).CD Kn))
      exact or_congr (and_congr Iff.rfl (forall_congr' fun i => TIso.CD_iff (h i) (Kn - 1)))
        (and_congr Iff.rfl (forall_congr' fun i => TIso.CD_iff (h i) Kn))

theorem TIso.PD_iff (D : ℕ) : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.PD D ↔ t.PD D
  | _, _, .outcome _ => Iff.rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show (∀ b, (child' b).PD D) ↔ ∀ a, (child a).PD D
      constructor
      · intro hc a
        have := (TIso.PD_iff D (h (φ.act a))).1 (hc (φ.act a))
        rwa [φ.actBack_act] at this
      · intro hc b
        exact (TIso.PD_iff D (h b)).2 (hc _)
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show (∀ i, (child' i).PD D) ↔ ∀ i, (child i).PD D
      exact forall_congr' fun i => TIso.PD_iff D (h i)
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show ((∀ i, ∃ z : ℤ, (D : K) * p i = z) ∧ ∀ i, (child' i).PD D) ↔
        ((∀ i, ∃ z : ℤ, (D : K) * p i = z) ∧ ∀ i, (child i).PD D)
      exact and_congr Iff.rfl (forall_congr' fun i => TIso.PD_iff D (h i))

theorem TIso.MB_iff (M : K) : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.MB M ↔ t.MB M
  | _, _, .outcome _ => Iff.rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show (∀ b, (child' b).MB M) ↔ ∀ a, (child a).MB M
      constructor
      · intro hc a
        have := (TIso.MB_iff M (h (φ.act a))).1 (hc (φ.act a))
        rwa [φ.actBack_act] at this
      · intro hc b
        exact (TIso.MB_iff M (h b)).2 (hc _)
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show (∀ i, (child' i).MB M) ↔ ∀ i, (child i).MB M
      exact forall_congr' fun i => TIso.MB_iff M (h i)
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show ((ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, (child' i).MB M) ↔
        ((ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, (child i).MB M)
      exact and_congr Iff.rfl (forall_congr' fun i => TIso.MB_iff M (h i))

theorem TIso.psi_eq : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.psi = t.psi
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show ((S'.act (φ.f y)).elems.length - 1) + ((S'.act (φ.f y)).elems.map fun b => (child' b).psi).sum =
        ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
      rw [Ix.length_elems_equiv (φ.e y).symm,
        ← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).psi)]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun b _ => TIso.psi_eq (h b))
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show natMax (ι.elems.map fun i => (child' i).psi) = natMax (ι.elems.map fun i => (child i).psi)
      rw [List.map_congr_left fun i _ => TIso.psi_eq (h i)]
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show natMax (ι.elems.map fun i => (child' i).psi) = natMax (ι.elems.map fun i => (child i).psi)
      rw [List.map_congr_left fun i _ => TIso.psi_eq (h i)]

end tiso

/-! ### Lifting along derivations -/

section lift
variable {S S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

theorem Ctx.CD_fwd (hL : ∀ {t t'} (_ : L t t') (Kn : ℕ), t.CD Kn → t'.CD Kn) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (Kn : ℕ), T.CD Kn → T'.CD Kn
  | _, _, .outcome _, _, _ => trivial
  | _, _, .here l, Kn, hT => hL l Kn hT
  | _, _, .decision _ h, Kn, hT => fun b => Ctx.CD_fwd hL (h b) Kn (hT _)
  | _, _, .ambiguity _ h, Kn, hT => fun i => Ctx.CD_fwd hL (h i) Kn (hT i)
  | _, _, .chance _ _ h, Kn, hT => Or.imp
      (fun hT => ⟨hT.1, fun i => Ctx.CD_fwd hL (h i) (Kn - 1) (hT.2 i)⟩)
      (fun hT => ⟨hT.1, fun i => Ctx.CD_fwd hL (h i) Kn (hT.2 i)⟩) hT

theorem Ctx.CD_bwd (hL : ∀ {t t'} (_ : L t t') (Kn : ℕ), t'.CD Kn → t.CD Kn) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (Kn : ℕ), T'.CD Kn → T.CD Kn
  | _, _, .outcome _, _, _ => trivial
  | _, _, .here l, Kn, hT => hL l Kn hT
  | _, _, .decision (child := child) _ h, Kn, hT => fun a => by
      have := Ctx.CD_bwd hL (h (φ.act a)) Kn (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, Kn, hT => fun i => Ctx.CD_bwd hL (h i) Kn (hT i)
  | _, _, .chance _ _ h, Kn, hT => Or.imp
      (fun hT => ⟨hT.1, fun i => Ctx.CD_bwd hL (h i) (Kn - 1) (hT.2 i)⟩)
      (fun hT => ⟨hT.1, fun i => Ctx.CD_bwd hL (h i) Kn (hT.2 i)⟩) hT

/-! For the converse of (IST) the local bounds need the well-formedness of the old subtree
(the inserted sure-thing chance node has probability one). -/

theorem Ctx.CD_bwd_wf (hL : ∀ {t t'} (_ : L t t'), t.WF → ∀ Kn : ℕ, t'.CD Kn → t.CD Kn) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.WF → ∀ Kn : ℕ, T'.CD Kn → T.CD Kn
  | _, _, .outcome _, _, _, _ => trivial
  | _, _, .here l, hwf, Kn, hT => hL l hwf Kn hT
  | _, _, .decision (child := child) _ h, hwf, Kn, hT => fun a => by
      have := Ctx.CD_bwd_wf hL (h (φ.act a)) (hwf.decision _) Kn (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hwf, Kn, hT => fun i => Ctx.CD_bwd_wf hL (h i) (hwf.ambiguity i) Kn (hT i)
  | _, _, .chance _ _ h, hwf, Kn, hT => Or.imp
      (fun hT => ⟨hT.1, fun i => Ctx.CD_bwd_wf hL (h i) (hwf.chance.2.2 i) (Kn - 1) (hT.2 i)⟩)
      (fun hT => ⟨hT.1, fun i => Ctx.CD_bwd_wf hL (h i) (hwf.chance.2.2 i) Kn (hT.2 i)⟩) hT

theorem Ctx.PD_bwd_wf (D : ℕ) (hL : ∀ {t t'} (_ : L t t'), t.WF → t'.PD D → t.PD D) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.WF → T'.PD D → T.PD D
  | _, _, .outcome _, _, _ => trivial
  | _, _, .here l, hwf, hT => hL l hwf hT
  | _, _, .decision (child := child) _ h, hwf, hT => fun a => by
      have := Ctx.PD_bwd_wf D hL (h (φ.act a)) (hwf.decision _) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hwf, hT => fun i => Ctx.PD_bwd_wf D hL (h i) (hwf.ambiguity i) (hT i)
  | _, _, .chance _ _ h, hwf, hT => ⟨hT.1, fun i => Ctx.PD_bwd_wf D hL (h i) (hwf.chance.2.2 i) (hT.2 i)⟩

theorem Ctx.MB_bwd_wf (M : K) (hL : ∀ {t t'} (_ : L t t'), t.WF → t'.MB M → t.MB M) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.WF → T'.MB M → T.MB M
  | _, _, .outcome _, _, _ => trivial
  | _, _, .here l, hwf, hT => hL l hwf hT
  | _, _, .decision (child := child) _ h, hwf, hT => fun a => by
      have := Ctx.MB_bwd_wf M hL (h (φ.act a)) (hwf.decision _) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hwf, hT => fun i => Ctx.MB_bwd_wf M hL (h i) (hwf.ambiguity i) (hT i)
  | _, _, .chance _ _ h, hwf, hT => ⟨hT.1, fun i => Ctx.MB_bwd_wf M hL (h i) (hwf.chance.2.2 i) (hT.2 i)⟩

theorem Ctx.PD_fwd (D : ℕ) (hL : ∀ {t t'} (_ : L t t'), t.PD D → t'.PD D) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.PD D → T'.PD D
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision _ h, hT => fun b => Ctx.PD_fwd D hL (h b) (hT _)
  | _, _, .ambiguity _ h, hT => fun i => Ctx.PD_fwd D hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.PD_fwd D hL (h i) (hT.2 i)⟩

theorem Ctx.PD_bwd (D : ℕ) (hL : ∀ {t t'} (_ : L t t'), t'.PD D → t.PD D) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.PD D → T.PD D
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision (child := child) _ h, hT => fun a => by
      have := Ctx.PD_bwd D hL (h (φ.act a)) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hT => fun i => Ctx.PD_bwd D hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.PD_bwd D hL (h i) (hT.2 i)⟩

theorem Ctx.MB_fwd (M : K) (hL : ∀ {t t'} (_ : L t t'), t.MB M → t'.MB M) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.MB M → T'.MB M
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision _ h, hT => fun b => Ctx.MB_fwd M hL (h b) (hT _)
  | _, _, .ambiguity _ h, hT => fun i => Ctx.MB_fwd M hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.MB_fwd M hL (h i) (hT.2 i)⟩

theorem Ctx.MB_bwd (M : K) (hL : ∀ {t t'} (_ : L t t'), t'.MB M → t.MB M) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.MB M → T.MB M
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision (child := child) _ h, hT => fun a => by
      have := Ctx.MB_bwd M hL (h (φ.act a)) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hT => fun i => Ctx.MB_bwd M hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.MB_bwd M hL (h i) (hT.2 i)⟩

theorem Ctx.psi_le (hL : ∀ {t t'} (_ : L t t'), t'.psi ≤ t.psi) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.psi ≤ T.psi
  | _, _, .outcome _ => le_rfl
  | _, _, .here l => hL l
  | _, _, .decision y h => GTree.psi_decision_le φ y _ _ fun b => Ctx.psi_le hL (h b)
  | _, _, .ambiguity _ h => natMax_mono fun i _ => Ctx.psi_le hL (h i)
  | _, _, .chance _ _ h => natMax_mono fun i _ => Ctx.psi_le hL (h i)

theorem Ctx.psi_ge (hL : ∀ {t t'} (_ : L t t'), t.psi ≤ t'.psi) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.psi ≤ T'.psi
  | _, _, .outcome _ => le_rfl
  | _, _, .here l => hL l
  | _, _, .decision y h => GTree.psi_decision_ge φ y _ _ fun b => Ctx.psi_ge hL (h b)
  | _, _, .ambiguity _ h => natMax_mono fun i _ => Ctx.psi_ge hL (h i)
  | _, _, .chance _ _ h => natMax_mono fun i _ => Ctx.psi_ge hL (h i)

end lift


/-! ### The local rewrites -/

section rewrites
variable {S : Sig}

theorem psi_opt_node {ι : Ix} (X : GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a X other).psi =
      ι.elems.length + (X.psi + (ι.elems.map fun i => (other i).psi).sum) := by
  show ((Ix.opt ι).elems.length - 1) +
      ((Ix.opt ι).elems.map fun a => (Option.elim a X other).psi).sum = _
  simp [Ix.elems, List.map_map, Function.comp_def]

theorem psi_chance_opt {S' : Sig} {ι : Ix} (p : (Ix.opt ι).T → K) (X : GTree S' O K)
    (other : ι.T → GTree S' O K) :
    (GTree.chance (.opt ι) p fun j => Option.elim j X other).psi =
      max X.psi (natMax (ι.elems.map fun i => (other i).psi)) := by
  show natMax ((Ix.opt ι).elems.map fun j => (Option.elim j X other).psi) = _
  simp [Ix.elems, natMax_cons, List.map_map, Function.comp_def]

theorem IND.CD_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') (Kn : ℕ) :
    t'.CD Kn ↔ t.CD Kn := by
  cases l with
  | merge child' other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun c => (GTree.CD_relabel _ Kn _).1 (h (.inl c))
      | some i => exact (GTree.CD_relabel _ Kn _).1 (h (.inr i))
    · intro h j
      cases j with
      | inl c => exact (GTree.CD_relabel _ Kn _).2 (h none c)
      | inr i => exact (GTree.CD_relabel _ Kn _).2 (h (some i))

theorem IND.PD_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') (D : ℕ) :
    t'.PD D ↔ t.PD D := by
  cases l with
  | merge child' other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun c => (GTree.PD_relabel _ D _).1 (h (.inl c))
      | some i => exact (GTree.PD_relabel _ D _).1 (h (.inr i))
    · intro h j
      cases j with
      | inl c => exact (GTree.PD_relabel _ D _).2 (h none c)
      | inr i => exact (GTree.PD_relabel _ D _).2 (h (some i))

theorem IND.MB_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') (M : K) :
    t'.MB M ↔ t.MB M := by
  cases l with
  | merge child' other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun c => (GTree.MB_relabel _ M _).1 (h (.inl c))
      | some i => exact (GTree.MB_relabel _ M _).1 (h (.inr i))
    · intro h j
      cases j with
      | inl c => exact (GTree.MB_relabel _ M _).2 (h none c)
      | inr i => exact (GTree.MB_relabel _ M _).2 (h (some i))

theorem IND.psi_eq {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') : t'.psi = t.psi := by
  cases l with
  | merge child' other =>
    rw [psi_opt_node]
    have h1 := Ix.one_le_length (S.act y')
    show ((Ix.sum (S.act y') ι).elems.length - 1) +
        ((Ix.sum (S.act y') ι).elems.map fun j => (Sum.elim
          (fun c => (child' c).relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)))
          (fun i => (other i).relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))) j).psi).sum =
      ι.elems.length + (((S.act y').elems.length - 1) +
        ((S.act y').elems.map fun c => (child' c).psi).sum + (ι.elems.map fun i => (other i).psi).sum)
    simp only [Ix.elems, List.map_append, List.map_map, List.sum_append, List.length_append,
      List.length_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr, GTree.psi_relabel]
    show (S.act y').elems.length + ι.elems.length - 1 +
        ((List.map (fun x : (S.act y').T => (child' x).psi) (S.act y').elems).sum +
          (List.map (fun x => (other x).psi) ι.elems).sum) =
      ι.elems.length + ((S.act y').elems.length - 1 +
        (List.map (fun x : (S.act y').T => (child' x).psi) (S.act y').elems).sum +
          (List.map (fun x => (other x).psi) ι.elems).sum)
    omega

theorem IATdec.CD_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') (Kn : ℕ) :
    t'.CD Kn ↔ t.CD Kn := by
  cases l with
  | pull inner other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun k => h k none
      | some i => exact h κ.default (some i)
    · intro h k a
      cases a with
      | none => exact h none k
      | some i => exact h (some i)

theorem IATdec.PD_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') (D : ℕ) :
    t'.PD D ↔ t.PD D := by
  cases l with
  | pull inner other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun k => h k none
      | some i => exact h κ.default (some i)
    · intro h k a
      cases a with
      | none => exact h none k
      | some i => exact h (some i)

theorem IATdec.MB_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') (M : K) :
    t'.MB M ↔ t.MB M := by
  cases l with
  | pull inner other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun k => h k none
      | some i => exact h κ.default (some i)
    · intro h k a
      cases a with
      | none => exact h none k
      | some i => exact h (some i)

theorem IATdec.psi_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') :
    t'.psi = t.psi := by
  cases l with
  | pull inner other =>
    rw [psi_opt_node]
    show natMax (κ.elems.map fun k =>
        (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).psi) =
      ι.elems.length + (natMax (κ.elems.map fun k => (inner k).psi) +
        (ι.elems.map fun i => (other i).psi).sum)
    have e : (κ.elems.map fun k =>
        (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).psi) =
        κ.elems.map fun k => (ι.elems.length + (ι.elems.map fun i => (other i).psi).sum) +
          (inner k).psi := by
      refine List.map_congr_left fun k _ => ?_
      rw [psi_opt_node]
      omega
    rw [e, natMax_map_add _ _ (Ix.elems_ne_nil κ)]
    omega

/-- a chance node with an `Option`-shaped index has at least two branches, so it is no
sure-thing node -/
theorem Ix.opt_not_sure (ι : Ix) (p : (Ix.opt ι).T → K) : ¬ ((Ix.opt ι).elems.map p = [1]) := by
  intro h
  have h2 : ((Ix.opt ι).elems.map p).length = 1 := by rw [h]; rfl
  rw [List.length_map] at h2
  have h3 : (Ix.opt ι).elems.length = ι.elems.length + 1 := by simp [Ix.elems]
  have h1 := Ix.one_le_length ι
  omega

theorem IATchn.CD_iff {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') (Kn : ℕ) : t'.CD Kn ↔ t.CD Kn := by
  cases l with
  | pull ι κ p inner other =>
    have hns := Ix.opt_not_sure ι p
    constructor
    · intro h
      have h' : ∀ k, 0 < Kn ∧ ∀ j, (Option.elim j (inner k) other).CD (Kn - 1) :=
        fun k => Or.resolve_right (h k) fun hh => hns hh.1
      refine Or.inl ⟨(h' κ.default).1, fun j => ?_⟩
      cases j with
      | none => exact fun k => (h' k).2 none
      | some i => exact (h' κ.default).2 (some i)
    · intro h
      have h' : 0 < Kn ∧ ∀ j, (Option.elim j (GTree.ambiguity κ inner) other).CD (Kn - 1) :=
        Or.resolve_right h fun hh => hns hh.1
      intro k
      refine Or.inl ⟨h'.1, fun j => ?_⟩
      cases j with
      | none => exact h'.2 none k
      | some i => exact h'.2 (some i)

theorem IATchn.PD_iff {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') (D : ℕ) : t'.PD D ↔ t.PD D := by
  cases l with
  | pull ι κ p inner other =>
    constructor
    · intro h
      refine ⟨(h κ.default).1, fun j => ?_⟩
      cases j with
      | none => exact fun k => (h k).2 none
      | some i => exact (h κ.default).2 (some i)
    · intro h k
      refine ⟨h.1, fun j => ?_⟩
      cases j with
      | none => exact h.2 none k
      | some i => exact h.2 (some i)

theorem IATchn.MB_iff {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') (M : K) : t'.MB M ↔ t.MB M := by
  cases l with
  | pull ι κ p inner other =>
    constructor
    · intro h
      refine ⟨(h κ.default).1, fun j => ?_⟩
      cases j with
      | none => exact fun k => (h k).2 none
      | some i => exact (h κ.default).2 (some i)
    · intro h k
      refine ⟨h.1, fun j => ?_⟩
      cases j with
      | none => exact h.2 none k
      | some i => exact h.2 (some i)

theorem IATchn.psi_eq {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') : t'.psi = t.psi := by
  cases l with
  | pull ι κ p inner other =>
    rw [psi_chance_opt]
    show natMax (κ.elems.map fun k =>
        (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).psi) =
      max (natMax (κ.elems.map fun k => (inner k).psi)) (natMax (ι.elems.map fun i => (other i).psi))
    rw [List.map_congr_left fun k _ => psi_chance_opt p (inner k) other,
      natMax_map_max _ _ (Ix.elems_ne_nil κ)]

theorem CAM.CD_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') (Kn : ℕ) :
    t.CD Kn → t'.CD Kn := by
  cases l with
  | remove y e child => exact fun h i => (GTree.CD_relabel _ Kn _).2 (h _)

theorem CAM.PD_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') (D : ℕ) :
    t.PD D → t'.PD D := by
  cases l with
  | remove y e child => exact fun h i => (GTree.PD_relabel _ D _).2 (h _)

theorem CAM.MB_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') (M : K) :
    t.MB M → t'.MB M := by
  cases l with
  | remove y e child => exact fun h i => (GTree.MB_relabel _ M _).2 (h _)

theorem CAM.psi_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') : t'.psi ≤ t.psi := by
  cases l with
  | remove y e child =>
    have hl := Ix.length_elems_equiv e
    have hs := Ix.sum_map_equiv_nat e.symm (fun a => (child a).psi)
    show (ι.elems.length - 1) +
        (ι.elems.map fun i => ((child (e.symm (some i))).relabel (S.addLabelHom ι)).psi).sum ≤
      ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
    simp only [GTree.psi_relabel]
    rw [← hs]
    simp only [Ix.elems, List.map_cons, List.sum_cons, List.length_cons, List.map_map,
      List.length_map, Function.comp_def] at hl ⊢
    omega

/-- an index shape all of whose elements are equal has a single element -/
theorem Ix.elems_eq_of_subsingleton (ι : Ix) (h : ∀ a b : ι.T, a = b) : ι.elems = [ι.default] := by
  have hnd := Ix.elems_nodup ι
  have hrep : ι.elems = List.replicate ι.elems.length ι.default :=
    List.eq_replicate_iff.2 ⟨rfl, fun b _ => h b _⟩
  rw [hrep] at hnd
  have hle := List.nodup_replicate.1 hnd
  have hge := Ix.one_le_length ι
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (le_antisymm hle hge)
  rw [hx, h x ι.default]

theorem IST.psi_eq {t t' : GTree S O K} (l : IST t t') : t'.psi = t.psi := by
  cases l with
  | amb u => show t'.psi = natMax ((Ix.fin 0).elems.map fun _ => t'.psi); simp [natMax, Ix.elems]
  | chn p u => show t'.psi = natMax ((Ix.fin 0).elems.map fun _ => t'.psi); simp [natMax, Ix.elems]
  | dec y hy child =>
    show (child (S.act y).default).psi =
      ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
    rw [Ix.elems_eq_of_subsingleton _ hy]
    simp

theorem IST.CD_fwd {t t' : GTree S O K} (l : IST t t') (Kn : ℕ) : t.CD Kn → t'.CD Kn := by
  cases l with
  | amb u => exact fun h => h 0
  | chn p u => exact fun h => Or.elim h (fun h => (h.2 0).mono (Nat.sub_le Kn 1)) (fun h => h.2 0)
  | dec y hy child => exact fun h => h _

theorem IST.CD_bwd {t t' : GTree S O K} (l : IST t t') (hwf : t.WF) (Kn : ℕ) : t'.CD Kn → t.CD Kn := by
  cases l with
  | amb u => exact fun h _ => h
  | chn p u =>
    intro h
    have hp := IST.prob_eq_one p hwf
    exact Or.inr ⟨by simp [Ix.elems, List.finRange_succ, hp], fun _ => h⟩
  | dec y hy child => exact fun h a => by rw [hy a (S.act y).default]; exact h

theorem IST.PD_fwd {t t' : GTree S O K} (l : IST t t') (D : ℕ) : t.PD D → t'.PD D := by
  cases l with
  | amb u => exact fun h => h 0
  | chn p u => exact fun h => h.2 0
  | dec y hy child => exact fun h => h _

theorem IST.PD_bwd {t t' : GTree S O K} (l : IST t t') (hwf : t.WF) (D : ℕ) : t'.PD D → t.PD D := by
  cases l with
  | amb u => exact fun h _ => h
  | chn p u =>
    intro h
    have hp := IST.prob_eq_one p hwf
    refine ⟨fun i => ⟨D, ?_⟩, fun _ => h⟩
    obtain rfl := Fin.one_eq_zero' i
    rw [hp]
    simp
  | dec y hy child => exact fun h a => by rw [hy a (S.act y).default]; exact h

theorem IST.MB_fwd {t t' : GTree S O K} (l : IST t t') (M : K) : t.MB M → t'.MB M := by
  cases l with
  | amb u => exact fun h => h 0
  | chn p u => exact fun h => h.2 0
  | dec y hy child => exact fun h => h _

theorem IST.MB_bwd {t t' : GTree S O K} (l : IST t t') (hwf : t.WF) {M : K} (hM : 1 ≤ M) :
    t'.MB M → t.MB M := by
  cases l with
  | amb u => exact fun h _ => h
  | chn p u =>
    intro h
    have hp := IST.prob_eq_one p hwf
    exact ⟨by simp [Ix.elems, List.finRange_succ, hp, hM], fun _ => h⟩
  | dec y hy child => exact fun h a => by rw [hy a (S.act y).default]; exact h

/-! #### Re-indexing (the `reidx` moves of the orbit) -/

/-- a statement about every successor, re-indexed along a bijection -/
theorem reidx_forall_iff {α β : Type} (e : α ≃ β) {P : β → Prop} :
    (∀ a, P (e a)) ↔ ∀ b, P b :=
  ⟨fun h b => e.apply_symm_apply b ▸ h (e.symm b), fun h a => h (e a)⟩

/-- the values over the successors, re-indexed along a bijection, are a permutation -/
theorem Ix.perm_map_equiv' {α : Type} {ι ι' : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → α) :
    (ι'.elems.map fun j => f (e j)).Perm (ι.elems.map f) := by
  have := (Ix.perm_map_equiv e).map f
  rwa [List.map_map] at this

theorem natMax_perm {l l' : List ℕ} (h : l.Perm l') : natMax l = natMax l' :=
  le_antisymm (natMax_le fun _ hx => le_natMax (h.mem_iff.1 hx))
    (natMax_le fun _ hx => le_natMax (h.mem_iff.2 hx))

theorem natMax_map_equiv' {ι ι' : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → ℕ) :
    natMax (ι'.elems.map fun j => f (e j)) = natMax (ι.elems.map f) :=
  natMax_perm (Ix.perm_map_equiv' e f)

theorem Ix.map_equiv_eq_one {ι ι' : Ix} (e : ι'.T ≃ ι.T) (p : ι.T → K) :
    (ι'.elems.map fun j => p (e j)) = [1] ↔ ι.elems.map p = [1] := by
  have h := Ix.perm_map_equiv' e p
  constructor
  · intro h1; rw [h1] at h; exact (List.perm_singleton.1 h.symm)
  · intro h1; rw [h1] at h; exact List.perm_singleton.1 h

theorem Reindex.CD_iff {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') (Kn : ℕ) : t'.CD Kn ↔ t.CD Kn := by
  cases l with
  | amb ι ι' e child =>
    exact reidx_forall_iff e (P := fun i => (child i).CD Kn)
  | chn ι ι' e p child =>
    exact or_congr (and_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).CD (Kn - 1))))
      (and_congr (Ix.map_equiv_eq_one e p) (reidx_forall_iff e (P := fun i => (child i).CD Kn)))

theorem Reindex.PD_iff {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') (D : ℕ) : t'.PD D ↔ t.PD D := by
  cases l with
  | amb ι ι' e child => exact reidx_forall_iff e (P := fun i => (child i).PD D)
  | chn ι ι' e p child =>
    exact and_congr (reidx_forall_iff e (P := fun i => ∃ z : ℤ, (D : K) * p i = z))
      (reidx_forall_iff e (P := fun i => (child i).PD D))

theorem Reindex.MB_iff {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') (M : K) : t'.MB M ↔ t.MB M := by
  cases l with
  | amb ι ι' e child => exact reidx_forall_iff e (P := fun i => (child i).MB M)
  | chn ι ι' e p child =>
    show ((ι'.elems.map fun j => |p (e j)|).sum ≤ M ∧ ∀ j, (child (e j)).MB M) ↔
      ((ι.elems.map fun i => |p i|).sum ≤ M ∧ ∀ i, (child i).MB M)
    rw [Ix.sum_map_equiv e (fun i => |p i|)]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).MB M))

theorem Reindex.psi_eq {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') : t'.psi = t.psi := by
  cases l with
  | amb ι ι' e child => exact natMax_map_equiv' e fun i => (child i).psi
  | chn ι ι' e p child => exact natMax_map_equiv' e fun i => (child i).psi

end rewrites

/-! ### The bounds travel along orbit steps -/

/-- the bounds that travel along orbit steps: chance depth `K`, probability grid `1/D`,
probability mass `M`, size `B` -/
structure Bounds (c : Config K) (Kn D : ℕ) (M : K) (B : ℕ) : Prop where
  cd : c.T.CD Kn
  pd : c.T.PD D
  mb : c.T.MB M
  psi : c.T.psi ≤ B

theorem EqStep.bounds_fwd {c c' : Config K} (h : EqStep c c') {Kn D : ℕ} {M : K} {B : ℕ}
    (hb : Bounds c Kn D M B) : Bounds c' Kn D M B := by
  cases h with
  | own S ag ag' T ε G G' hm p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IND.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IND.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IND.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IND.psi_eq l).le) h).trans hb.psi⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IND.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IND.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IND.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IND.psi_eq l).le) h).trans hb.psi⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATdec.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IATdec.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IATdec.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IATdec.psi_eq l).le) h).trans hb.psi⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATdec.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IATdec.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IATdec.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IATdec.psi_eq l).le) h).trans hb.psi⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATchn.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IATchn.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IATchn.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IATchn.psi_eq l).le) h).trans hb.psi⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATchn.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (IATchn.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (IATchn.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (IATchn.psi_eq l).le) h).trans hb.psi⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => IST.CD_fwd l Kn) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => IST.PD_fwd l D) h hb.pd,
      Ctx.MB_fwd M (fun l => IST.MB_fwd l M) h hb.mb,
      (Ctx.psi_le (fun l => (IST.psi_eq l).le) h).trans hb.psi⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => IST.CD_fwd l Kn) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => IST.PD_fwd l D) h hb.pd,
      Ctx.MB_fwd M (fun l => IST.MB_fwd l M) h hb.mb,
      (Ctx.psi_le (fun l => (IST.psi_eq l).le) h).trans hb.psi⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (Reindex.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (Reindex.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (Reindex.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (Reindex.psi_eq l).le) h).trans hb.psi⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (Reindex.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => (Reindex.PD_iff l D).2) h hb.pd,
      Ctx.MB_fwd M (fun l => (Reindex.MB_iff l M).2) h hb.mb,
      (Ctx.psi_le (fun l => (Reindex.psi_eq l).le) h).trans hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨(h.CD_iff Kn).2 hb.cd, (h.PD_iff D).2 hb.pd, (h.MB_iff M).2 hb.mb,
      h.psi_eq.le.trans hb.psi⟩

theorem EqStep.bounds_bwd {c c' : Config K} (h : EqStep c c') {Kn D : ℕ} {M : K} {B : ℕ}
    (hM1 : 1 ≤ M) (hb : Bounds c' Kn D M B) : Bounds c Kn D M B := by
  cases h with
  | own S ag ag' T ε G G' hm p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IND.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IND.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IND.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IND.psi_eq l).ge) h).trans hb.psi⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IND.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IND.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IND.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IND.psi_eq l).ge) h).trans hb.psi⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATdec.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IATdec.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IATdec.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IATdec.psi_eq l).ge) h).trans hb.psi⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATdec.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IATdec.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IATdec.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IATdec.psi_eq l).ge) h).trans hb.psi⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATchn.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IATchn.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IATchn.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IATchn.psi_eq l).ge) h).trans hb.psi⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATchn.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (IATchn.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (IATchn.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (IATchn.psi_eq l).ge) h).trans hb.psi⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_bwd_wf (fun l hw Kn => IST.CD_bwd l hw Kn) h hT Kn hb.cd,
      Ctx.PD_bwd_wf D (fun l hw => IST.PD_bwd l hw D) h hT hb.pd,
      Ctx.MB_bwd_wf M (fun l hw => IST.MB_bwd l hw hM1) h hT hb.mb,
      (Ctx.psi_ge (fun l => (IST.psi_eq l).ge) h).trans hb.psi⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_bwd_wf (fun l hw Kn => IST.CD_bwd l hw Kn) h hT Kn hb.cd,
      Ctx.PD_bwd_wf D (fun l hw => IST.PD_bwd l hw D) h hT hb.pd,
      Ctx.MB_bwd_wf M (fun l hw => IST.MB_bwd l hw hM1) h hT hb.mb,
      (Ctx.psi_ge (fun l => (IST.psi_eq l).ge) h).trans hb.psi⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (Reindex.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (Reindex.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (Reindex.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (Reindex.psi_eq l).ge) h).trans hb.psi⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (Reindex.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.PD_bwd D (fun l => (Reindex.PD_iff l D).1) h hb.pd,
      Ctx.MB_bwd M (fun l => (Reindex.MB_iff l M).1) h hb.mb,
      (Ctx.psi_ge (fun l => (Reindex.psi_eq l).ge) h).trans hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨(h.CD_iff Kn).1 hb.cd, (h.PD_iff D).1 hb.pd, (h.MB_iff M).1 hb.mb,
      h.psi_eq.ge.trans hb.psi⟩

theorem OrbitStep.bounds {c c' : Config K} (h : OrbitStep c c') {Kn D : ℕ} {M : K} {B : ℕ}
    (hM1 : 1 ≤ M) (hb : Bounds c Kn D M B) : Bounds c' Kn D M B := by
  cases h with
  | eq h => exact h.bounds_fwd hb
  | eq' h => exact h.bounds_bwd hM1 hb
  | sub S ag T hT ε G H hH p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exact ⟨Ctx.CD_fwd (fun l Kn => CAM.CD_fwd l Kn) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => CAM.PD_fwd l D) h hb.pd,
      Ctx.MB_fwd M (fun l => CAM.MB_fwd l M) h hb.mb,
      (Ctx.psi_le (fun l => CAM.psi_le l) h).trans hb.psi⟩
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exact ⟨Ctx.CD_fwd (fun l Kn => CAM.CD_fwd l Kn) h Kn hb.cd,
      Ctx.PD_fwd D (fun l => CAM.PD_fwd l D) h hb.pd,
      Ctx.MB_fwd M (fun l => CAM.MB_fwd l M) h hb.mb,
      (Ctx.psi_le (fun l => CAM.psi_le l) h).trans hb.psi⟩

theorem Deriv.bounds {c c' : Config K} (h : Deriv c c') {Kn D : ℕ} {M : K} {B : ℕ}
    (hM1 : 1 ≤ M) (hb : Bounds c Kn D M B) : Bounds c' Kn D M B := by
  induction h with
  | refl => exact hb
  | tail _ hs ih => exact hs.bounds hM1 ih


/-! ### Finite-set invariants (for every ordered field)

Over a general ordered field the probabilities need not lie on a common grid.  Instead every
orbit step only copies, permutes or deletes the probability vectors of chance nodes, or inserts
or removes the sure-thing vector `[1]` ((IST)), so the probabilities stay in a finite set `V`
containing `1`, and the number of successors of a chance node stays bounded (`GTree.FB`). -/

section fb
variable {S S' : Sig}

/-- every chance probability lies in `V` and every chance node has at most `N` successors -/
def GTree.FB (V : Set K) (N : ℕ) : GTree S O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, (child a).FB V N
  | .ambiguity _ child => ∀ i, (child i).FB V N
  | .chance ι p child => ((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, (child i).FB V N

theorem GTree.FB_relabel (φ : SigHom S S') (V : Set K) (N : ℕ) :
    ∀ t : GTree S O K, (t.relabel φ).FB V N ↔ t.FB V N
  | .outcome _ => Iff.rfl
  | .decision y child => by
      show (∀ b, ((child (φ.actBack b)).relabel φ).FB V N) ↔ ∀ a, (child a).FB V N
      constructor
      · intro h a
        have := (GTree.FB_relabel φ V N (child (φ.actBack (φ.act a)))).1 (h (φ.act a))
        rwa [φ.actBack_act] at this
      · intro h b
        exact (GTree.FB_relabel φ V N _).2 (h _)
  | .ambiguity ι child => by
      show (∀ i, ((child i).relabel φ).FB V N) ↔ ∀ i, (child i).FB V N
      exact forall_congr' fun i => GTree.FB_relabel φ V N (child i)
  | .chance ι p child => by
      show (((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, ((child i).relabel φ).FB V N) ↔
        (((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, (child i).FB V N)
      exact and_congr Iff.rfl (forall_congr' fun i => GTree.FB_relabel φ V N (child i))

theorem GTree.FB.subtree {V : Set K} {N : ℕ} :
    ∀ {t : GTree S O K}, t.FB V N → (q : Path t) → q.subtree.FB V N
  | _, h, .here => h
  | .decision _ _, h, .cons (.dec a) q => GTree.FB.subtree (h a) q
  | .ambiguity _ _, h, .cons (.amb i) q => GTree.FB.subtree (h i) q
  | .chance _ _ _, h, .cons (.chn i) q => GTree.FB.subtree (h.2 i) q

theorem GTree.FB.mono {V V' : Set K} {N N' : ℕ} (hV : V ⊆ V') (hN : N ≤ N') :
    ∀ {t : GTree S O K}, t.FB V N → t.FB V' N'
  | .outcome _, _ => trivial
  | .decision _ _, h => fun a => GTree.FB.mono hV hN (h a)
  | .ambiguity _ _, h => fun i => GTree.FB.mono hV hN (h i)
  | .chance _ _ _, h => ⟨⟨fun i => hV (h.1.1 i), h.1.2.trans hN⟩, fun i => GTree.FB.mono hV hN (h.2 i)⟩

end fb

section fbiso
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem TIso.FB_iff (V : Set K) (N : ℕ) : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'),
    t'.FB V N ↔ t.FB V N
  | _, _, .outcome _ => Iff.rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show (∀ b, (child' b).FB V N) ↔ ∀ a, (child a).FB V N
      constructor
      · intro hc a
        have := (TIso.FB_iff V N (h (φ.act a))).1 (hc (φ.act a))
        rwa [φ.actBack_act] at this
      · intro hc b
        exact (TIso.FB_iff V N (h b)).2 (hc _)
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show (∀ i, (child' i).FB V N) ↔ ∀ i, (child i).FB V N
      exact forall_congr' fun i => TIso.FB_iff V N (h i)
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show (((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, (child' i).FB V N) ↔
        (((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, (child i).FB V N)
      exact and_congr Iff.rfl (forall_congr' fun i => TIso.FB_iff V N (h i))

end fbiso

section fblift
variable {S S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

theorem Ctx.FB_fwd (V : Set K) (N : ℕ) (hL : ∀ {t t'} (_ : L t t'), t.FB V N → t'.FB V N) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.FB V N → T'.FB V N
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision _ h, hT => fun b => Ctx.FB_fwd V N hL (h b) (hT _)
  | _, _, .ambiguity _ h, hT => fun i => Ctx.FB_fwd V N hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.FB_fwd V N hL (h i) (hT.2 i)⟩

theorem Ctx.FB_bwd (V : Set K) (N : ℕ) (hL : ∀ {t t'} (_ : L t t'), t'.FB V N → t.FB V N) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T'.FB V N → T.FB V N
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision (child := child) _ h, hT => fun a => by
      have := Ctx.FB_bwd V N hL (h (φ.act a)) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hT => fun i => Ctx.FB_bwd V N hL (h i) (hT i)
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.FB_bwd V N hL (h i) (hT.2 i)⟩

theorem Ctx.FB_bwd_wf (V : Set K) (N : ℕ) (hL : ∀ {t t'} (_ : L t t'), t.WF → t'.FB V N → t.FB V N) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T'), T.WF → T'.FB V N → T.FB V N
  | _, _, .outcome _, _, _ => trivial
  | _, _, .here l, hwf, hT => hL l hwf hT
  | _, _, .decision (child := child) _ h, hwf, hT => fun a => by
      have := Ctx.FB_bwd_wf V N hL (h (φ.act a)) (hwf.decision _) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hwf, hT => fun i => Ctx.FB_bwd_wf V N hL (h i) (hwf.ambiguity i) (hT i)
  | _, _, .chance _ _ h, hwf, hT =>
      ⟨hT.1, fun i => Ctx.FB_bwd_wf V N hL (h i) (hwf.chance.2.2 i) (hT.2 i)⟩

end fblift

section fbrewrites
variable {S : Sig} {V : Set K} {N : ℕ}

theorem IND.FB_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t') :
    t'.FB V N ↔ t.FB V N := by
  cases l with
  | merge child' other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun c => (GTree.FB_relabel _ V N _).1 (h (.inl c))
      | some i => exact (GTree.FB_relabel _ V N _).1 (h (.inr i))
    · intro h j
      cases j with
      | inl c => exact (GTree.FB_relabel _ V N _).2 (h none c)
      | inr i => exact (GTree.FB_relabel _ V N _).2 (h (some i))

theorem IATdec.FB_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t') :
    t'.FB V N ↔ t.FB V N := by
  cases l with
  | pull inner other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun k => h k none
      | some i => exact h κ.default (some i)
    · intro h k a
      cases a with
      | none => exact h none k
      | some i => exact h (some i)

theorem IATchn.FB_iff {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') : t'.FB V N ↔ t.FB V N := by
  cases l with
  | pull ι κ p inner other =>
    constructor
    · intro h
      refine ⟨(h κ.default).1, fun j => ?_⟩
      cases j with
      | none => exact fun k => (h k).2 none
      | some i => exact (h κ.default).2 (some i)
    · intro h k
      refine ⟨h.1, fun j => ?_⟩
      cases j with
      | none => exact h.2 none k
      | some i => exact h.2 (some i)

theorem CAM.FB_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') : t.FB V N → t'.FB V N := by
  cases l with
  | remove y e child => exact fun h i => (GTree.FB_relabel _ V N _).2 (h _)

theorem IST.FB_fwd {t t' : GTree S O K} (l : IST t t') : t.FB V N → t'.FB V N := by
  cases l with
  | amb u => exact fun h => h 0
  | chn p u => exact fun h => h.2 0
  | dec y hy child => exact fun h => h _

theorem IST.FB_bwd {t t' : GTree S O K} (l : IST t t') (hwf : t.WF)
    (hV1 : (1 : K) ∈ V) (hN1 : 1 ≤ N) : t'.FB V N → t.FB V N := by
  cases l with
  | amb u => exact fun h _ => h
  | chn p u =>
    intro h
    have hp := IST.prob_eq_one p hwf
    refine ⟨⟨fun i => ?_, ?_⟩, fun _ => h⟩
    · obtain rfl := Fin.one_eq_zero' i
      rw [hp]
      exact hV1
    · simpa [Ix.elems] using hN1
  | dec y hy child => exact fun h a => by rw [hy a (S.act y).default]; exact h

theorem Reindex.FB_iff {t t'} (l : Reindex (S := S) (O := O) (K := K) t t') : t'.FB V N ↔ t.FB V N := by
  cases l with
  | amb ι ι' e child => exact reidx_forall_iff e (P := fun i => (child i).FB V N)
  | chn ι ι' e p child =>
    show (((∀ j, p (e j) ∈ V) ∧ ι'.elems.length ≤ N) ∧ ∀ j, (child (e j)).FB V N) ↔
      (((∀ i, p i ∈ V) ∧ ι.elems.length ≤ N) ∧ ∀ i, (child i).FB V N)
    rw [Ix.length_elems_equiv e]
    exact and_congr (and_congr (reidx_forall_iff e (P := fun i => p i ∈ V)) Iff.rfl)
      (reidx_forall_iff e (P := fun i => (child i).FB V N))

end fbrewrites

/-- the bounds that travel along orbit steps over every ordered field: chance depth `Kn`,
probabilities in `V`, at most `N` successors at chance nodes, size `B` -/
structure BoundsF (c : Config K) (Kn : ℕ) (V : Set K) (N : ℕ) (B : ℕ) : Prop where
  cd : c.T.CD Kn
  fb : c.T.FB V N
  psi : c.T.psi ≤ B

theorem EqStep.boundsF_fwd {c c' : Config K} (h : EqStep c c') {Kn : ℕ} {V : Set K} {N : ℕ} {B : ℕ}
    (hb : BoundsF c Kn V N B) : BoundsF c' Kn V N B := by
  cases h with
  | own S ag ag' T ε G G' hm p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IND.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IND.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IND.psi_eq l).le) h).trans hb.psi⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IND.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IND.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IND.psi_eq l).le) h).trans hb.psi⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATdec.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IATdec.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IATdec.psi_eq l).le) h).trans hb.psi⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATdec.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IATdec.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IATdec.psi_eq l).le) h).trans hb.psi⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATchn.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IATchn.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IATchn.psi_eq l).le) h).trans hb.psi⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (IATchn.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (IATchn.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (IATchn.psi_eq l).le) h).trans hb.psi⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => IST.CD_fwd l Kn) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => IST.FB_fwd l) h hb.fb,
      (Ctx.psi_le (fun l => (IST.psi_eq l).le) h).trans hb.psi⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => IST.CD_fwd l Kn) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => IST.FB_fwd l) h hb.fb,
      (Ctx.psi_le (fun l => (IST.psi_eq l).le) h).trans hb.psi⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (Reindex.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (Reindex.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (Reindex.psi_eq l).le) h).trans hb.psi⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_fwd (fun l Kn => (Reindex.CD_iff l Kn).2) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => (Reindex.FB_iff l).2) h hb.fb,
      (Ctx.psi_le (fun l => (Reindex.psi_eq l).le) h).trans hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨(h.CD_iff Kn).2 hb.cd, (h.FB_iff V N).2 hb.fb,
      h.psi_eq.le.trans hb.psi⟩

theorem EqStep.boundsF_bwd {c c' : Config K} (h : EqStep c c') {Kn : ℕ} {V : Set K} {N : ℕ} {B : ℕ}
    (hV1 : 1 ∈ V) (hN1 : 1 ≤ N) (hb : BoundsF c' Kn V N B) : BoundsF c Kn V N B := by
  cases h with
  | own S ag ag' T ε G G' hm p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IND.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IND.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IND.psi_eq l).ge) h).trans hb.psi⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IND.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IND.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IND.psi_eq l).ge) h).trans hb.psi⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATdec.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IATdec.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IATdec.psi_eq l).ge) h).trans hb.psi⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATdec.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IATdec.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IATdec.psi_eq l).ge) h).trans hb.psi⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATchn.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IATchn.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IATchn.psi_eq l).ge) h).trans hb.psi⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (IATchn.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (IATchn.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (IATchn.psi_eq l).ge) h).trans hb.psi⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_bwd_wf (fun l hw Kn => IST.CD_bwd l hw Kn) h hT Kn hb.cd,
      Ctx.FB_bwd_wf V N (fun l hw => IST.FB_bwd l hw hV1 hN1) h hT hb.fb,
      (Ctx.psi_ge (fun l => (IST.psi_eq l).ge) h).trans hb.psi⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨Ctx.CD_bwd_wf (fun l hw Kn => IST.CD_bwd l hw Kn) h hT Kn hb.cd,
      Ctx.FB_bwd_wf V N (fun l hw => IST.FB_bwd l hw hV1 hN1) h hT hb.fb,
      (Ctx.psi_ge (fun l => (IST.psi_eq l).ge) h).trans hb.psi⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (Reindex.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (Reindex.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (Reindex.psi_eq l).ge) h).trans hb.psi⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨Ctx.CD_bwd (fun l Kn => (Reindex.CD_iff l Kn).1) h Kn hb.cd,
      Ctx.FB_bwd V N (fun l => (Reindex.FB_iff l).1) h hb.fb,
      (Ctx.psi_ge (fun l => (Reindex.psi_eq l).ge) h).trans hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨(h.CD_iff Kn).1 hb.cd, (h.FB_iff V N).1 hb.fb,
      h.psi_eq.ge.trans hb.psi⟩

theorem OrbitStep.boundsF {c c' : Config K} (h : OrbitStep c c') {Kn : ℕ} {V : Set K} {N : ℕ} {B : ℕ}
    (hV1 : 1 ∈ V) (hN1 : 1 ≤ N) (hb : BoundsF c Kn V N B) : BoundsF c' Kn V N B := by
  cases h with
  | eq h => exact h.boundsF_fwd hb
  | eq' h => exact h.boundsF_bwd hV1 hN1 hb
  | sub S ag T hT ε G H hH p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exact ⟨Ctx.CD_fwd (fun l Kn => CAM.CD_fwd l Kn) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => CAM.FB_fwd l) h hb.fb,
      (Ctx.psi_le (fun l => CAM.psi_le l) h).trans hb.psi⟩
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exact ⟨Ctx.CD_fwd (fun l Kn => CAM.CD_fwd l Kn) h Kn hb.cd,
      Ctx.FB_fwd V N (fun l => CAM.FB_fwd l) h hb.fb,
      (Ctx.psi_le (fun l => CAM.psi_le l) h).trans hb.psi⟩

theorem Deriv.boundsF {c c' : Config K} (h : Deriv c c') {Kn : ℕ} {V : Set K} {N : ℕ} {B : ℕ}
    (hV1 : 1 ∈ V) (hN1 : 1 ≤ N) (hb : BoundsF c Kn V N B) : BoundsF c' Kn V N B := by
  induction h with
  | refl => exact hb
  | tail _ hs ih => exact hs.boundsF hV1 hN1 ih


/-! ### Values of variant 6 are bounded and lie on a grid -/

/-- `x` is an integer multiple of `1/N` -/
def OnGrid (N : ℕ) (x : K) : Prop := ∃ z : ℤ, (N : K) * x = z

theorem OnGrid.zero (N : ℕ) : OnGrid N (0 : K) := ⟨0, by simp⟩

theorem OnGrid.add {N : ℕ} {x y : K} (hx : OnGrid N x) (hy : OnGrid N y) : OnGrid N (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by push_cast; rw [mul_add, ha, hb]⟩

theorem OnGrid.sub {N : ℕ} {x y : K} (hx : OnGrid N x) (hy : OnGrid N y) : OnGrid N (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by push_cast; rw [mul_sub, ha, hb]⟩

theorem OnGrid.mul {N N' : ℕ} {x y : K} (hx : OnGrid N x) (hy : OnGrid N' y) :
    OnGrid (N * N') (x * y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by push_cast; rw [← ha, ← hb]; ring⟩

theorem OnGrid.one (N : ℕ) : OnGrid N (1 : K) := ⟨N, by simp⟩

theorem OnGrid.sum_map {α : Type} {N : ℕ} (f : α → K) :
    ∀ {l : List α}, (∀ a ∈ l, OnGrid N (f a)) → OnGrid N (l.map f).sum
  | [], _ => by simpa using OnGrid.zero N
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons]
      exact (h a List.mem_cons_self).add
        (OnGrid.sum_map f fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem abs_sum_map_le {α : Type} (f : α → K) (g : α → K) :
    ∀ {l : List α}, (∀ a ∈ l, |f a| ≤ g a) → |(l.map f).sum| ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
        (abs_sum_map_le f g fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem nat_le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
      rw [List.sum_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_add_right _ _
      · exact (nat_le_sum_of_mem h).trans (Nat.le_add_left _ _)

theorem eq_of_mem_of_length_le_one {α : Type} :
    ∀ {l : List α}, l.length ≤ 1 → ∀ {x y : α}, x ∈ l → y ∈ l → x = y
  | [], _, _, _, hx, _ => absurd hx List.not_mem_nil
  | [_], _, _, _, hx, hy => by rw [List.mem_singleton] at hx hy; rw [hx, hy]
  | _ :: _ :: _, hl, _, _, _, _ => by simp at hl

/-- a property of the maximum of a list that holds for `0` and for every member -/
theorem lmax_prop {α : Type} (f : α → K) (P : K → Prop) (h0 : P 0) {l : List α}
    (h : ∀ a ∈ l, P (f a)) : P (lmax f l) := by
  rcases eq_or_ne l [] with rfl | hl
  · exact h0
  · obtain ⟨a, ha, he⟩ := exists_lmax_eq f hl
    rw [he]
    exact h a ha

theorem pmin_prop {S : Sig} (f : Profile S → K) (P : K → Prop) (h : ∀ σ, P (f σ)) :
    P (pmin f) := by
  obtain ⟨σ, he⟩ := exists_pmin_eq f
  rw [he]; exact h σ

theorem pmax_prop {S : Sig} (f : Profile S → K) (P : K → Prop) (h : ∀ σ, P (f σ)) :
    P (pmax f) := by
  obtain ⟨σ, he⟩ := exists_pmax_eq f
  rw [he]; exact h σ

theorem rmax_prop {S : Sig} {T : GTree S O K} (f : Res T → K) (P : K → Prop) (h : ∀ r, P (f r)) :
    P (rmax T f) := by
  obtain ⟨r, he⟩ := exists_rmax_eq f
  rw [he]; exact h r

section values
variable {S : Sig}

theorem GTree.CD.subtree : ∀ {t : GTree S O K} {Kn : ℕ}, t.CD Kn → (q : Path t) → q.subtree.CD Kn
  | _, _, h, .here => h
  | .decision _ _, _, h, .cons (.dec a) q => GTree.CD.subtree (h a) q
  | .ambiguity _ _, _, h, .cons (.amb i) q => GTree.CD.subtree (h i) q
  | .chance _ _ _, Kn, h, .cons (.chn i) q => Or.elim h
      (fun h => GTree.CD.subtree ((h.2 i).mono (Nat.sub_le Kn 1)) q) (fun h => GTree.CD.subtree (h.2 i) q)

theorem GTree.PD.subtree {D : ℕ} : ∀ {t : GTree S O K}, t.PD D → (q : Path t) → q.subtree.PD D
  | _, h, .here => h
  | .decision _ _, h, .cons (.dec a) q => GTree.PD.subtree (h a) q
  | .ambiguity _ _, h, .cons (.amb i) q => GTree.PD.subtree (h i) q
  | .chance _ _ _, h, .cons (.chn i) q => GTree.PD.subtree (h.2 i) q

theorem GTree.MB.subtree {M : K} : ∀ {t : GTree S O K}, t.MB M → (q : Path t) → q.subtree.MB M
  | _, h, .here => h
  | .decision _ _, h, .cons (.dec a) q => GTree.MB.subtree (h a) q
  | .ambiguity _ _, h, .cons (.amb i) q => GTree.MB.subtree (h i) q
  | .chance _ _ _, h, .cons (.chn i) q => GTree.MB.subtree (h.2 i) q

variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem like_onGrid (D : ℕ) (σ τ : Profile S) :
    ∀ (Kn : ℕ) (t : GTree S O K), t.CD Kn → t.PD D → ∀ r : Res t,
      OnGrid (D ^ Kn) (like ag G ε σ τ t r)
  | Kn, .outcome o, _, _, _ => by
      simp only [like]
      split_ifs
      · exact OnGrid.one _
      · exact OnGrid.zero _
  | Kn, .decision y child, hK, hD, r => by
      simp only [like]
      exact like_onGrid D σ τ Kn _ (hK _) (hD _) _
  | Kn, .ambiguity ι child, hK, hD, (i, r) => like_onGrid D σ τ Kn (child i) (hK i) (hD i) (r i)
  | Kn, .chance ι p child, hK, hD, r => by
      simp only [like]
      rcases hK with hK | hK
      · obtain ⟨Kn', rfl⟩ : ∃ Kn', Kn = Kn' + 1 := ⟨Kn - 1, (Nat.sub_add_cancel hK.1).symm⟩
        refine OnGrid.sum_map _ fun i _ => ?_
        have h1 := hD.1 i
        have h2 := like_onGrid D σ τ Kn' (child i) (by simpa using hK.2 i) (hD.2 i) (r i)
        have := OnGrid.mul (N := D) (N' := D ^ Kn') h1 h2
        rwa [← pow_succ'] at this
      · obtain ⟨i0, hi0, hp⟩ := List.map_eq_singleton_iff.1 hK.1
        rw [hi0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, one_mul, add_zero]
        exact like_onGrid D σ τ Kn (child i0) (hK.2 i0) (hD.2 i0) (r i0)

theorem like_abs_le (M : K) (hM : 1 ≤ M) (σ τ : Profile S) :
    ∀ (Kn : ℕ) (t : GTree S O K), t.CD Kn → t.MB M → ∀ r : Res t,
      |like ag G ε σ τ t r| ≤ M ^ Kn
  | Kn, .outcome o, _, _, _ => by
      simp only [like]
      split_ifs
      · rw [abs_one]; exact one_le_pow₀ hM
      · rw [abs_zero]; exact pow_nonneg (by linarith) Kn
  | Kn, .decision y child, hK, hM', r => by
      simp only [like]
      exact like_abs_le M hM σ τ Kn _ (hK _) (hM' _) _
  | Kn, .ambiguity ι child, hK, hM', (i, r) =>
      like_abs_le M hM σ τ Kn (child i) (hK i) (hM' i) (r i)
  | Kn, .chance ι p child, hK, hM', r => by
      simp only [like]
      rcases hK with hK | hK
      swap
      · obtain ⟨i0, hi0, hp⟩ := List.map_eq_singleton_iff.1 hK.1
        rw [hi0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, one_mul, add_zero]
        exact like_abs_le M hM σ τ Kn (child i0) (hK.2 i0) (hM'.2 i0) (r i0)
      obtain ⟨Kn', rfl⟩ : ∃ Kn', Kn = Kn' + 1 := ⟨Kn - 1, (Nat.sub_add_cancel hK.1).symm⟩
      have hM0 : 0 ≤ M ^ Kn' := pow_nonneg (by linarith) Kn'
      calc |(ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum|
          ≤ (ι.elems.map fun i => |p i| * M ^ Kn').sum := by
            refine abs_sum_map_le _ _ fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (like_abs_le M hM σ τ Kn' (child i) (by simpa using hK.2 i) (hM'.2 i) (r i))
              (abs_nonneg _)
        _ = (ι.elems.map fun i => |p i|).sum * M ^ Kn' := List.sum_map_mul_right _ _ _
        _ ≤ M * M ^ Kn' := mul_le_mul_of_nonneg_right hM'.1 hM0
        _ = M ^ (Kn' + 1) := (pow_succ' M Kn').symm

variable {T : GTree S O K} {Kn D : ℕ} {M : K}

theorem likeAt_bounds (hM1 : 1 ≤ M) (hK : T.CD Kn) (hD : T.PD D) (hM : T.MB M)
    (σ τ : Profile S) (r : Res T) (q : Path T) :
    OnGrid (D ^ Kn) (likeAt ag G ε σ τ T r q) ∧ |likeAt ag G ε σ τ T r q| ≤ M ^ Kn :=
  ⟨like_onGrid ag G ε D σ τ Kn _ (hK.subtree q) (hD.subtree q) _,
    like_abs_le ag G ε M hM1 σ τ Kn _ (hK.subtree q) (hM.subtree q) _⟩

theorem Step.single_of_length {t : GTree S O K} (s : Step t) (hl : (Step.all t).length ≤ 1) :
    ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a := by
  cases s with
  | dec a' =>
    intro y a h b
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain rfl := eq_of_heq h2
    simp only [Step.all, List.length_map] at hl
    exact eq_of_mem_of_length_le_one hl (Ix.mem_elems _ b) (Ix.mem_elems _ _)
  | amb i => intro y a h; simp [Step.actAt] at h
  | chn i => intro y a h; simp [Step.actAt] at h

theorem riskZ_odrsuw_bounds (hM1 : 1 ≤ M) (hK : T.CD Kn) (hD : T.PD D) (hM : T.MB M)
    (τ : Profile S) (r : Res T) (q : Path T) (s : Step q.subtree) :
    OnGrid (D ^ Kn) (riskZ_odrsuw ownerInfo ag G ε T τ r q s) ∧
      |riskZ_odrsuw ownerInfo ag G ε T τ r q s| ≤ 2 * M ^ Kn := by
  have h2 : (0 : K) ≤ 2 * M ^ Kn := by have := pow_nonneg (show (0 : K) ≤ M by linarith) Kn; linarith
  unfold riskZ_odrsuw
  split
  · refine lmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ 2 * M ^ Kn)
      ⟨OnGrid.zero _, by simpa using h2⟩ fun x _ => ?_
    refine pmin_prop _ (fun u => ∀ v : K, OnGrid (D ^ Kn) v ∧ |v| ≤ M ^ Kn →
        OnGrid (D ^ Kn) (u - v) ∧ |u - v| ≤ 2 * M ^ Kn) (fun σ v hv => ?_) _
      (pmin_prop _ (fun v => OnGrid (D ^ Kn) v ∧ |v| ≤ M ^ Kn)
        fun σ => likeAt_bounds ag G ε hM1 hK hD hM σ τ r x)
    obtain ⟨hu1, hu2⟩ := likeAt_bounds ag G ε hM1 hK hD hM (Function.update σ _ _) τ r x
    refine ⟨hu1.sub hv.1, ?_⟩
    calc |likeAt ag G ε (Function.update σ _ _) τ T r x - v|
        ≤ |likeAt ag G ε (Function.update σ _ _) τ T r x| + |v| := abs_sub _ _
      _ ≤ M ^ Kn + M ^ Kn := add_le_add hu2 hv.2
      _ = 2 * M ^ Kn := by ring
  · exact ⟨OnGrid.zero _, by simpa using h2⟩

/-- the path sum of a risk bounded by `B` and vanishing at single-action steps is bounded by
`psi · B` -/
theorem pathSum_bounds (N : ℕ) (B : K) (hB : 0 ≤ B) :
    ∀ {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K),
      (∀ q s, OnGrid N (Δ q s) ∧ |Δ q s| ≤ B) →
      (∀ q s, (Step.all q.subtree).length ≤ 1 → Δ q s = 0) →
      ∀ p : Path T, OnGrid N (pathSum ag G T Δ p) ∧ |pathSum ag G T Δ p| ≤ T.psi * B
  | _, Δ, _, _, .here => by
      have : pathSum ag G _ Δ .here = 0 := rfl
      rw [this]
      exact ⟨OnGrid.zero _, by simpa using mul_nonneg (Nat.cast_nonneg _) hB⟩
  | T, Δ, hΔ, h1, .cons s p => by
      rw [pathSum_cons ag G Δ s p]
      have ih := pathSum_bounds N B hB (fun q s' => Δ (.cons s q) s') (fun q s' => hΔ _ _)
        (fun q s' h => h1 (.cons s q) s' h) p
      cases s with
      | dec a =>
        rename_i y child
        have hle : (child a).psi ≤ ((S.act y).elems.map fun b => (child b).psi).sum :=
          nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ a))
        have hpsi : (GTree.decision y child).psi =
            ((S.act y).elems.length - 1) + ((S.act y).elems.map fun b => (child b).psi).sum := rfl
        -- the first term
        have hfirst : OnGrid N (if (GTree.decision y child).isGdec ag G then Δ .here (.dec a) else 0) ∧
            |(if (GTree.decision y child).isGdec ag G then Δ .here (.dec a) else 0)| ≤
              (((S.act y).elems.length - 1 : ℕ) : K) * B := by
          rcases le_or_gt (S.act y).elems.length 1 with hn | hn
          · have h0 : Δ .here (.dec a) = 0 :=
              h1 .here (.dec a) (by simpa [Step.all] using hn)
            split_ifs <;> simpa [h0, OnGrid.zero] using mul_nonneg (Nat.cast_nonneg _) hB
          · have hn' : (1 : K) ≤ (((S.act y).elems.length - 1 : ℕ) : K) := by
              exact_mod_cast Nat.le_sub_of_add_le hn
            split_ifs
            · exact ⟨(hΔ _ _).1, (hΔ _ _).2.trans (le_mul_of_one_le_left hB hn')⟩
            · exact ⟨OnGrid.zero _, by simpa using mul_nonneg (by linarith) hB⟩
        refine ⟨hfirst.1.add ih.1, (abs_add_le _ _).trans ?_⟩
        calc _ ≤ (((S.act y).elems.length - 1 : ℕ) : K) * B + ((child a).psi : K) * B :=
              add_le_add hfirst.2 ih.2
          _ = ((((S.act y).elems.length - 1) + (child a).psi : ℕ) : K) * B := by push_cast; ring
          _ ≤ ((GTree.decision y child).psi : K) * B := by
              refine mul_le_mul_of_nonneg_right ?_ hB
              rw [hpsi]
              exact_mod_cast Nat.add_le_add_left hle _
      | amb i =>
        rename_i κ child
        have hle : (child i).psi ≤ (GTree.ambiguity κ child).psi :=
          le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
        have hg : (GTree.ambiguity κ child).isGdec ag G = false := rfl
        rw [if_neg (by simp [hg]), zero_add]
        exact ⟨ih.1, ih.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hB)⟩
      | chn i =>
        rename_i κ p' child
        have hle : (child i).psi ≤ (GTree.chance κ p' child).psi :=
          le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
        have hg : (GTree.chance κ p' child).isGdec ag G = false := rfl
        rw [if_neg (by simp [hg]), zero_add]
        exact ⟨ih.1, ih.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hB)⟩

theorem Rb_odrsuw_bounds (hM1 : 1 ≤ M) (hK : T.CD Kn) (hD : T.PD D) (hM : T.MB M) (p : Path T) :
    OnGrid (D ^ Kn) (Rb_odrsuw ownerInfo ag G ε T p) ∧ |Rb_odrsuw ownerInfo ag G ε T p| ≤ T.psi * (2 * M ^ Kn) := by
  have h2 : (0 : K) ≤ 2 * M ^ Kn := by have := pow_nonneg (show (0 : K) ≤ M by linarith) Kn; linarith
  unfold Rb_odrsuw
  refine pmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ T.psi * (2 * M ^ Kn))
    fun τ => rmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ T.psi * (2 * M ^ Kn)) fun r => ?_
  exact pathSum_bounds ag G (D ^ Kn) (2 * M ^ Kn) h2 _
    (fun q s => riskZ_odrsuw_bounds ag G ε hM1 hK hD hM τ r q s)
    (fun q s h => riskZ_odrsuw_eq_zero_of_single ownerInfo ag G ε τ r q s (Step.single_of_length s h)) p

theorem Rf_odrsuw_bounds (hM1 : 1 ≤ M) (hK : T.CD Kn) (hD : T.PD D) (hM : T.MB M) (p : Path T) :
    OnGrid (D ^ Kn) (Rf_odrsuw ownerInfo ag G ε T p) ∧ |Rf_odrsuw ownerInfo ag G ε T p| ≤ 2 * M ^ Kn := by
  have h2 : (0 : K) ≤ 2 * M ^ Kn := by have := pow_nonneg (show (0 : K) ≤ M by linarith) Kn; linarith
  unfold Rf_odrsuw stepMax rho_odrsuw
  refine lmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ 2 * M ^ Kn)
    ⟨OnGrid.zero _, by simpa using h2⟩ fun s _ => ?_
  exact pmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ 2 * M ^ Kn)
    fun τ => rmax_prop _ (fun x => OnGrid (D ^ Kn) x ∧ |x| ≤ 2 * M ^ Kn)
      fun r => riskZ_odrsuw_bounds ag G ε hM1 hK hD hM τ r p s

end values

/-- the value of variant 6 at a configuration lies on the grid `1/D^K` and is bounded by
`(psi + 1) · 2 M^K` -/
theorem Config.val_bounds (c : Config K) {Kn D : ℕ} {M : K} (hM1 : 1 ≤ M) (hK : c.T.CD Kn)
    (hD : c.T.PD D) (hM : c.T.MB M) :
    OnGrid (D ^ Kn) (c.val (odrsuw (ownerInfos K))) ∧
      |c.val (odrsuw (ownerInfos K))| ≤ (c.T.psi + 1) * (2 * M ^ Kn) := by
  have h2 : (0 : K) ≤ 2 * M ^ Kn := by have := pow_nonneg (show (0 : K) ≤ M by linarith) Kn; linarith
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · obtain ⟨h1, h3⟩ := Rb_odrsuw_bounds ag G ε hM1 hK hD hM p
    exact ⟨h1, h3.trans (mul_le_mul_of_nonneg_right (by linarith) h2)⟩
  · obtain ⟨h1, h3⟩ := Rf_odrsuw_bounds ag G ε hM1 hK hD hM p
    refine ⟨h1, h3.trans ?_⟩
    have : (1 : K) ≤ (T.psi : K) + 1 := by have := Nat.cast_nonneg (α := K) T.psi; linarith
    nlinarith



/-! ### Values of variant 6 lie in a finite set (for every ordered field)

With probabilities in `V` and at most `N` successors per chance node, a likelihood at chance
depth `Kn` lies in `likeSet V N Kn` (sums of at most `N` products of an element of `V` and a
likelihood at depth `Kn - 1`), a risk term in `riskSet` (differences of two likelihoods), and a
path sum in `sumSet (riskSet …) psi` (at most `psi` risk terms).  All these sets are finite when
`V` is. -/

/-- sums of `m` products `v * x` with `v ∈ V` and `x ∈ X` -/
def prodSums (V X : Set K) : ℕ → Set K
  | 0 => {0}
  | m + 1 => {y | ∃ v ∈ V, ∃ x ∈ X, ∃ s ∈ prodSums V X m, y = v * x + s}

theorem prodSums_finite {V X : Set K} (hV : V.Finite) (hX : X.Finite) :
    ∀ m, (prodSums V X m).Finite
  | 0 => Set.finite_singleton 0
  | m + 1 => by
      refine ((hV.prod (hX.prod (prodSums_finite hV hX m))).image
        fun t : K × K × K => t.1 * t.2.1 + t.2.2).subset ?_
      rintro y ⟨v, hv, x, hx, s, hs, rfl⟩
      exact ⟨(v, x, s), ⟨hv, hx, hs⟩, rfl⟩

theorem sum_mem_prodSums {α : Type} {V X : Set K} (p f : α → K) :
    ∀ l : List α, (∀ a ∈ l, p a ∈ V ∧ f a ∈ X) →
      (l.map fun a => p a * f a).sum ∈ prodSums V X l.length
  | [], _ => Set.mem_singleton _
  | a :: l, h => ⟨p a, (h a List.mem_cons_self).1, f a, (h a List.mem_cons_self).2, _,
      sum_mem_prodSums p f l fun b hb => h b (List.mem_cons_of_mem _ hb), by simp⟩

/-- the possible likelihoods at chance depth `n` -/
def likeSet (V : Set K) (N : ℕ) : ℕ → Set K
  | 0 => {0, 1}
  | n + 1 => likeSet V N n ∪ ⋃ m ∈ Finset.range (N + 1), prodSums V (likeSet V N n) m

theorem likeSet_mono {V : Set K} {N : ℕ} {m n : ℕ} (h : m ≤ n) : likeSet V N m ⊆ likeSet V N n :=
  (monotone_nat_of_le_succ fun _ => Set.subset_union_left) h

theorem zero_mem_likeSet (V : Set K) (N n : ℕ) : (0 : K) ∈ likeSet V N n :=
  likeSet_mono (Nat.zero_le n) (Set.mem_insert _ _)

theorem one_mem_likeSet (V : Set K) (N n : ℕ) : (1 : K) ∈ likeSet V N n :=
  likeSet_mono (Nat.zero_le n) (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem likeSet_finite {V : Set K} (hV : V.Finite) (N : ℕ) : ∀ n, (likeSet V N n).Finite
  | 0 => (Set.finite_singleton 1).insert 0
  | n + 1 => (likeSet_finite hV N n).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun m _ =>
        prodSums_finite hV (likeSet_finite hV N n) m)

/-- the possible risk terms: `0` and the differences of two likelihoods -/
def riskSet (V : Set K) (N Kn : ℕ) : Set K :=
  insert 0 {d | ∃ u ∈ likeSet V N Kn, ∃ v ∈ likeSet V N Kn, d = u - v}

theorem riskSet_finite {V : Set K} (hV : V.Finite) (N Kn : ℕ) : (riskSet V N Kn).Finite := by
  refine Set.Finite.insert 0 ((((likeSet_finite hV N Kn).prod (likeSet_finite hV N Kn)).image
    fun t : K × K => t.1 - t.2).subset ?_)
  rintro d ⟨u, hu, v, hv, rfl⟩
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- sums of `n` elements of `R` -/
def sumSet (R : Set K) : ℕ → Set K
  | 0 => {0}
  | n + 1 => {y | ∃ x ∈ R, ∃ s ∈ sumSet R n, y = x + s}

theorem sumSet_finite {R : Set K} (hR : R.Finite) : ∀ n, (sumSet R n).Finite
  | 0 => Set.finite_singleton 0
  | n + 1 => by
      refine ((hR.prod (sumSet_finite hR n)).image fun t : K × K => t.1 + t.2).subset ?_
      rintro y ⟨x, hx, s, hs, rfl⟩
      exact ⟨(x, s), ⟨hx, hs⟩, rfl⟩

theorem sumSet_mono {R : Set K} (h0 : (0 : K) ∈ R) {m n : ℕ} (h : m ≤ n) : sumSet R m ⊆ sumSet R n :=
  (monotone_nat_of_le_succ fun _ y hy => ⟨0, h0, y, hy, (zero_add y).symm⟩) h

theorem zero_mem_sumSet {R : Set K} (h0 : (0 : K) ∈ R) (n : ℕ) : (0 : K) ∈ sumSet R n :=
  sumSet_mono h0 (Nat.zero_le n) (Set.mem_singleton _)

theorem mem_sumSet_one {R : Set K} {x : K} (h : x ∈ R) : x ∈ sumSet R 1 :=
  ⟨x, h, 0, Set.mem_singleton _, (add_zero x).symm⟩

theorem sumSet_add {R : Set K} : ∀ (a : ℕ) {b : ℕ} {x y : K}, x ∈ sumSet R a → y ∈ sumSet R b →
    x + y ∈ sumSet R (a + b)
  | 0, b, x, y, hx, hy => by
      rw [Set.mem_singleton_iff.1 hx]
      simpa using hy
  | a + 1, b, _, y, ⟨u, hu, s, hs, rfl⟩, hy => by
      rw [Nat.add_right_comm]
      exact ⟨u, hu, s + y, sumSet_add a hs hy, add_assoc _ _ _⟩

/-- the possible values of variant 6 -/
def valSet (V : Set K) (N Kn n : ℕ) : Set K := riskSet V N Kn ∪ sumSet (riskSet V N Kn) n

theorem valSet_finite {V : Set K} (hV : V.Finite) (N Kn n : ℕ) : (valSet V N Kn n).Finite :=
  (riskSet_finite hV N Kn).union (sumSet_finite (riskSet_finite hV N Kn) n)

theorem valSet_mono {V : Set K} {N Kn m n : ℕ} (h : m ≤ n) : valSet V N Kn m ⊆ valSet V N Kn n :=
  Set.union_subset_union_right _ (sumSet_mono (Set.mem_insert _ _) h)

section fvalues
variable {S : Sig} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem like_fin (V : Set K) (N : ℕ) (σ τ : Profile S) :
    ∀ (Kn : ℕ) (t : GTree S O K), t.CD Kn → t.FB V N → ∀ r : Res t,
      like ag G ε σ τ t r ∈ likeSet V N Kn
  | Kn, .outcome o, _, _, _ => by
      simp only [like]
      split_ifs
      · exact one_mem_likeSet V N Kn
      · exact zero_mem_likeSet V N Kn
  | Kn, .decision y child, hK, hF, r => by
      simp only [like]
      exact like_fin V N σ τ Kn _ (hK _) (hF _) _
  | Kn, .ambiguity ι child, hK, hF, (i, r) => like_fin V N σ τ Kn (child i) (hK i) (hF i) (r i)
  | Kn, .chance ι p child, hK, hF, r => by
      simp only [like]
      rcases hK with hK | hK
      · obtain ⟨Kn', rfl⟩ : ∃ Kn', Kn = Kn' + 1 := ⟨Kn - 1, (Nat.sub_add_cancel hK.1).symm⟩
        refine Or.inr (Set.mem_iUnion₂.2 ⟨ι.elems.length,
          Finset.mem_range.2 (Nat.lt_succ_of_le hF.1.2), ?_⟩)
        exact sum_mem_prodSums _ _ _ fun i _ => ⟨hF.1.1 i,
          like_fin V N σ τ Kn' (child i) (by simpa using hK.2 i) (hF.2 i) (r i)⟩
      · obtain ⟨i0, hi0, hp⟩ := List.map_eq_singleton_iff.1 hK.1
        rw [hi0]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hp, one_mul, add_zero]
        exact like_fin V N σ τ Kn (child i0) (hK.2 i0) (hF.2 i0) (r i0)

variable {T : GTree S O K} {Kn : ℕ} {V : Set K} {N : ℕ}

theorem likeAt_fin (hK : T.CD Kn) (hF : T.FB V N) (σ τ : Profile S) (r : Res T) (q : Path T) :
    likeAt ag G ε σ τ T r q ∈ likeSet V N Kn :=
  like_fin ag G ε V N σ τ Kn _ (hK.subtree q) (hF.subtree q) _

theorem riskZ_odrsuw_fin (hK : T.CD Kn) (hF : T.FB V N) (τ : Profile S) (r : Res T) (q : Path T)
    (s : Step q.subtree) : riskZ_odrsuw ownerInfo ag G ε T τ r q s ∈ riskSet V N Kn := by
  unfold riskZ_odrsuw
  split
  · refine lmax_prop _ (· ∈ riskSet V N Kn) (Set.mem_insert _ _) fun x _ => ?_
    refine pmin_prop _ (fun u => ∀ v : K, v ∈ likeSet V N Kn → u - v ∈ riskSet V N Kn)
      (fun σ v hv => ?_) _ (pmin_prop _ (· ∈ likeSet V N Kn) fun σ => likeAt_fin ag G ε hK hF σ τ r x)
    exact Set.mem_insert_of_mem _ ⟨_, likeAt_fin ag G ε hK hF (Function.update σ _ _) τ r x, v, hv, rfl⟩
  · exact Set.mem_insert _ _

/-- the path sum of a risk with values in `R` (containing `0`) and vanishing at single-action
steps is a sum of at most `psi` elements of `R` -/
theorem pathSum_fin (R : Set K) (h0 : (0 : K) ∈ R) :
    ∀ {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K),
      (∀ q s, Δ q s ∈ R) →
      (∀ q s, (Step.all q.subtree).length ≤ 1 → Δ q s = 0) →
      ∀ p : Path T, pathSum ag G T Δ p ∈ sumSet R T.psi
  | _, Δ, _, _, .here => by
      have : pathSum ag G _ Δ .here = 0 := rfl
      rw [this]
      exact zero_mem_sumSet h0 _
  | T, Δ, hΔ, h1, .cons s p => by
      rw [pathSum_cons ag G Δ s p]
      have ih := pathSum_fin R h0 (fun q s' => Δ (.cons s q) s') (fun q s' => hΔ _ _)
        (fun q s' h => h1 (.cons s q) s' h) p
      cases s with
      | dec a =>
        rename_i y child
        have hle : (child a).psi ≤ ((S.act y).elems.map fun b => (child b).psi).sum :=
          nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ a))
        have hpsi : (GTree.decision y child).psi =
            ((S.act y).elems.length - 1) + ((S.act y).elems.map fun b => (child b).psi).sum := rfl
        have hfirst : (if (GTree.decision y child).isGdec ag G then Δ .here (.dec a) else 0) ∈
            sumSet R ((S.act y).elems.length - 1) := by
          rcases le_or_gt (S.act y).elems.length 1 with hn | hn
          · have h0' : Δ .here (.dec a) = 0 :=
              h1 .here (.dec a) (by simpa [Step.all] using hn)
            have e : (if (GTree.decision y child).isGdec ag G then Δ .here (.dec a) else 0) = 0 := by
              split_ifs <;> simp [h0']
            rw [e]
            exact zero_mem_sumSet h0 _
          · split_ifs
            · exact sumSet_mono h0 (Nat.le_sub_of_add_le hn) (mem_sumSet_one (hΔ _ _))
            · exact zero_mem_sumSet h0 _
        rw [hpsi]
        exact sumSet_mono h0 (Nat.add_le_add_left hle _) (sumSet_add _ hfirst ih)
      | amb i =>
        rename_i κ child
        have hle : (child i).psi ≤ (GTree.ambiguity κ child).psi :=
          le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
        have hg : (GTree.ambiguity κ child).isGdec ag G = false := rfl
        rw [if_neg (by simp [hg]), zero_add]
        exact sumSet_mono h0 hle ih
      | chn i =>
        rename_i κ p' child
        have hle : (child i).psi ≤ (GTree.chance κ p' child).psi :=
          le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
        have hg : (GTree.chance κ p' child).isGdec ag G = false := rfl
        rw [if_neg (by simp [hg]), zero_add]
        exact sumSet_mono h0 hle ih

theorem Rb_odrsuw_fin (hK : T.CD Kn) (hF : T.FB V N) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p ∈ sumSet (riskSet V N Kn) T.psi := by
  unfold Rb_odrsuw
  refine pmax_prop _ (· ∈ sumSet (riskSet V N Kn) T.psi)
    fun τ => rmax_prop _ (· ∈ sumSet (riskSet V N Kn) T.psi) fun r => ?_
  exact pathSum_fin ag G _ (Set.mem_insert _ _) _ (fun q s => riskZ_odrsuw_fin ag G ε hK hF τ r q s)
    (fun q s h => riskZ_odrsuw_eq_zero_of_single ownerInfo ag G ε τ r q s (Step.single_of_length s h)) p

theorem Rf_odrsuw_fin (hK : T.CD Kn) (hF : T.FB V N) (p : Path T) :
    Rf_odrsuw ownerInfo ag G ε T p ∈ riskSet V N Kn := by
  unfold Rf_odrsuw stepMax rho_odrsuw
  refine lmax_prop _ (· ∈ riskSet V N Kn) (Set.mem_insert _ _) fun s _ => ?_
  exact pmax_prop _ (· ∈ riskSet V N Kn)
    fun τ => rmax_prop _ (· ∈ riskSet V N Kn) fun r => riskZ_odrsuw_fin ag G ε hK hF τ r p s

end fvalues

/-- the value of variant 6 at a configuration lies in the finite set `valSet V N Kn psi` -/
theorem Config.val_fin (c : Config K) {Kn N : ℕ} {V : Set K} (hK : c.T.CD Kn) (hF : c.T.FB V N) :
    c.val (odrsuw (ownerInfos K)) ∈ valSet V N Kn c.T.psi := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact Or.inr (Rb_odrsuw_fin ag G ε hK hF p)
  · exact Or.inl (Rf_odrsuw_fin ag G ε hK hF p)

/-! ### Every tree has bounds -/

section exist
variable {S : Sig}

theorem GTree.PD.dvd {D D' : ℕ} (hDD : D ∣ D') : ∀ {t : GTree S O K}, t.PD D → t.PD D'
  | .outcome _, _ => trivial
  | .decision _ _, h => fun a => GTree.PD.dvd hDD (h a)
  | .ambiguity _ _, h => fun i => GTree.PD.dvd hDD (h i)
  | .chance _ p _, h => ⟨fun i => by
        obtain ⟨z, hz⟩ := h.1 i
        obtain ⟨m, rfl⟩ := hDD
        exact ⟨m * z, by push_cast; rw [← hz]; ring⟩,
      fun i => GTree.PD.dvd hDD (h.2 i)⟩

theorem GTree.MB.mono {M M' : K} (hMM : M ≤ M') : ∀ {t : GTree S O K}, t.MB M → t.MB M'
  | .outcome _, _ => trivial
  | .decision _ _, h => fun a => GTree.MB.mono hMM (h a)
  | .ambiguity _ _, h => fun i => GTree.MB.mono hMM (h i)
  | .chance _ _ _, h => ⟨h.1.trans hMM, fun i => GTree.MB.mono hMM (h.2 i)⟩

theorem nat_prod_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => Nat.one_pos
  | a :: l, h => by
      rw [List.prod_cons]
      exact Nat.mul_pos (h a List.mem_cons_self)
        (nat_prod_pos fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem rat_le_sum_of_mem {α : Type} (f : α → K) :
    ∀ {l : List α}, (∀ x ∈ l, 0 ≤ f x) → ∀ {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: l, hnn, a, h => by
      rw [List.map_cons, List.sum_cons]
      have h0 : 0 ≤ (l.map f).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hnn y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.1 h with rfl | h
      · linarith
      · have := rat_le_sum_of_mem f (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) h
        linarith [hnn b List.mem_cons_self]

theorem GTree.exists_CD : ∀ t : GTree S O K, ∃ Kn, t.CD Kn
  | .outcome _ => ⟨0, trivial⟩
  | .decision y child => by
      choose Kn hK using fun a => GTree.exists_CD (child a)
      exact ⟨((S.act y).elems.map Kn).sum, fun a =>
        (hK a).mono (nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ a)))⟩
  | .ambiguity ι child => by
      choose Kn hK using fun i => GTree.exists_CD (child i)
      exact ⟨(ι.elems.map Kn).sum, fun i =>
        (hK i).mono (nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ i)))⟩
  | .chance ι p child => by
      choose Kn hK using fun i => GTree.exists_CD (child i)
      refine ⟨(ι.elems.map Kn).sum + 1, Or.inl ⟨Nat.succ_pos _, fun i => (hK i).mono ?_⟩⟩
      simpa using nat_le_sum_of_mem (List.mem_map_of_mem (f := Kn) (Ix.mem_elems _ i))

theorem GTree.exists_PD : ∀ t : GTree S O ℚ, ∃ D : ℕ, 0 < D ∧ t.PD D
  | .outcome _ => ⟨1, Nat.one_pos, trivial⟩
  | .decision y child => by
      choose D hD0 hD using fun a => GTree.exists_PD (child a)
      refine ⟨((S.act y).elems.map D).prod, nat_prod_pos fun x hx => ?_, fun a =>
        (hD a).dvd (List.dvd_prod (List.mem_map_of_mem (Ix.mem_elems _ a)))⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      exact hD0 a
  | .ambiguity ι child => by
      choose D hD0 hD using fun i => GTree.exists_PD (child i)
      refine ⟨(ι.elems.map D).prod, nat_prod_pos fun x hx => ?_, fun i =>
        (hD i).dvd (List.dvd_prod (List.mem_map_of_mem (Ix.mem_elems _ i)))⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact hD0 i
  | .chance ι p child => by
      choose D hD0 hD using fun i => GTree.exists_PD (child i)
      refine ⟨(ι.elems.map fun i => (p i).den).prod * (ι.elems.map D).prod,
        Nat.mul_pos (nat_prod_pos fun x hx => ?_) (nat_prod_pos fun x hx => ?_),
        fun i => ?_, fun i => (hD i).dvd (Dvd.dvd.mul_left
          (List.dvd_prod (List.mem_map_of_mem (Ix.mem_elems _ i))) _)⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact Nat.pos_of_ne_zero (p i).den_nz
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact hD0 i
      · obtain ⟨m, hm⟩ : (p i).den ∣ (ι.elems.map fun i => (p i).den).prod * (ι.elems.map D).prod :=
          Dvd.dvd.mul_right (List.dvd_prod (List.mem_map_of_mem (f := fun i => (p i).den)
            (Ix.mem_elems _ i))) _
        refine ⟨(p i).num * m, ?_⟩
        rw [hm]
        push_cast
        rw [← Rat.mul_den_eq_num (p i)]
        ring

theorem GTree.exists_MB : ∀ t : GTree S O K, ∃ M : K, 1 ≤ M ∧ t.MB M
  | .outcome _ => ⟨1, le_rfl, trivial⟩
  | .decision y child => by
      choose M hM1 hM using fun a => GTree.exists_MB (child a)
      have hnn : ∀ a ∈ (S.act y).elems, 0 ≤ M a := fun a _ => by linarith [hM1 a]
      have h0 : 0 ≤ ((S.act y).elems.map M).sum := List.sum_nonneg fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact hnn a ha
      refine ⟨((S.act y).elems.map M).sum + 1, by linarith, fun a => (hM a).mono ?_⟩
      have := rat_le_sum_of_mem M hnn (Ix.mem_elems _ a)
      linarith
  | .ambiguity ι child => by
      choose M hM1 hM using fun i => GTree.exists_MB (child i)
      have hnn : ∀ i ∈ ι.elems, 0 ≤ M i := fun i _ => by linarith [hM1 i]
      have h0 : 0 ≤ (ι.elems.map M).sum := List.sum_nonneg fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hnn i hi
      refine ⟨(ι.elems.map M).sum + 1, by linarith, fun i => (hM i).mono ?_⟩
      have := rat_le_sum_of_mem M hnn (Ix.mem_elems _ i)
      linarith
  | .chance ι p child => by
      choose M hM1 hM using fun i => GTree.exists_MB (child i)
      have hnn : ∀ i ∈ ι.elems, 0 ≤ M i := fun i _ => by linarith [hM1 i]
      have h0 : 0 ≤ (ι.elems.map M).sum := List.sum_nonneg fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hnn i hi
      have h1 : 0 ≤ (ι.elems.map fun i => |p i|).sum := List.sum_nonneg fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _
      refine ⟨(ι.elems.map M).sum + (ι.elems.map fun i => |p i|).sum + 1, by linarith,
        by linarith, fun i => (hM i).mono ?_⟩
      have := rat_le_sum_of_mem M hnn (Ix.mem_elems _ i)
      linarith

end exist

/-! ### The orbit values are finite, so variant 10 is well defined -/

section probs
variable {S : Sig}

/-- the chance probabilities of a tree -/
def GTree.probs : GTree S O K → List K
  | .outcome _ => []
  | .decision y child => (S.act y).elems.flatMap fun a => (child a).probs
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).probs
  | .chance ι p child => ι.elems.map p ++ ι.elems.flatMap fun i => (child i).probs

/-- the largest number of successors of a chance node -/
def GTree.maxBranch : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child => natMax ((S.act y).elems.map fun a => (child a).maxBranch)
  | .ambiguity ι child => natMax (ι.elems.map fun i => (child i).maxBranch)
  | .chance ι _ child => max ι.elems.length (natMax (ι.elems.map fun i => (child i).maxBranch))

/-- every tree satisfies the finite-set invariant for its own probabilities and branching -/
theorem GTree.FB_probs : ∀ t : GTree S O K, t.FB {x | x ∈ t.probs} t.maxBranch
  | .outcome _ => trivial
  | .decision y child => fun a => (GTree.FB_probs (child a)).mono
      (fun x hx => List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)
      (le_natMax (List.mem_map_of_mem (Ix.mem_elems _ a)))
  | .ambiguity ι child => fun i => (GTree.FB_probs (child i)).mono
      (fun x hx => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)
      (le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i)))
  | .chance ι p child =>
      ⟨⟨fun i => List.mem_append_left _ (List.mem_map_of_mem (Ix.mem_elems _ i)), le_max_left _ _⟩,
        fun i => (GTree.FB_probs (child i)).mono
          (fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩))
          ((le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))).trans (le_max_right _ _))⟩

end probs

/-- the values of variant 6 on the orbit of a configuration form a finite set (over every
ordered field: the orbit's probabilities stay in the finite set of the original ones and `1`) -/
theorem orbit_finite (c : Config K) : (orbit c).Finite := by
  obtain ⟨Kn, hK⟩ := c.T.exists_CD
  set V : Set K := {x | x ∈ c.T.probs} ∪ {1} with hVdef
  set N : ℕ := max 1 c.T.maxBranch with hNdef
  have hV1 : (1 : K) ∈ V := Or.inr rfl
  have hN1 : 1 ≤ N := le_max_left _ _
  have hF : c.T.FB V N := c.T.FB_probs.mono Set.subset_union_left (le_max_right _ _)
  refine (valSet_finite (c.T.probs.finite_toSet.union (Set.finite_singleton 1)) N Kn c.T.psi).subset ?_
  rintro x ⟨c', hd, rfl⟩
  have hb := hd.boundsF hV1 hN1 (⟨hK, hF, le_rfl⟩ : BoundsF c Kn V N c.T.psi)
  exact valSet_mono hb.psi (c'.val_fin hb.cd hb.fb)

/-- every orbit has a greatest value of variant 6: the hypothesis of the variant 10 theorems
holds -/
theorem hasMax : HasMax K := HasMax.of_finite orbit_finite

/-- variant 10 satisfies (OwnOnly), (GSM), (IGC), (IND), (IAT), (IST), (PAM) and (CAM) -/
theorem odrsuw_h_axioms :
    (odrsuw_h K).OwnOnly ∧ (odrsuw_h K).GSM ∧ (odrsuw_h K).IGC ∧ (odrsuw_h K).IND ∧ (odrsuw_h K).IAT ∧ (odrsuw_h K).IST ∧ (odrsuw_h K).PAM ∧ (odrsuw_h K).CAM :=
  ⟨odrsuw_h_OwnOnly hasMax, odrsuw_h_GSM hasMax, odrsuw_h_IGC hasMax, odrsuw_h_IND hasMax, odrsuw_h_IAT hasMax,
    odrsuw_h_IST hasMax, odrsuw_h_PAM hasMax, odrsuw_h_CAM hasMax⟩

/-- variant 10 lies above variant 6 -/
theorem odrsuw_below_odrsuw_h (c : Config K) : c.val (odrsuw (ownerInfos K)) ≤ c.val (odrsuw_h K) :=
  odrsuw_le_odrsuw_h hasMax c

/-- variant 10 is invariant under renamings, so it satisfies (OCon), (Relabel) (the paper's
(ACon)) and (ULI): its value does not depend on the presentation of the tree -/
theorem odrsuw_h_isoInv : (odrsuw_h K).IsoInv := odrsuw_h_IsoInv hasMax
theorem odrsuw_h_OCon : (odrsuw_h K).OCon := odrsuw_h_isoInv.OCon
theorem odrsuw_h_Relabel : (odrsuw_h K).Relabel := odrsuw_h_isoInv.Relabel
theorem odrsuw_h_ULI : (odrsuw_h K).ULI := odrsuw_h_isoInv.ULI

/-- **variant 10 is invariant under re-indexing** (the successors of ambiguity and chance nodes
form a set): a re-indexing anywhere in the tree is an equality move of the orbit -/
theorem odrsuw_h_reindex : (odrsuw_h K).Reindex := odrsuw_h_Reindex hasMax

/-- variant 10 is the least function above variant 6 (on well-formed trees) with (OwnOnly),
(GSM), (IGC), (IND), (IAT), (IST), (PAM), (CAM) and invariance under renaming (`RF.IsoInv`,
which contains (OCon), (Relabel), (ULI)) and under re-indexing (`RF.Reindex`) -/
theorem odrsuw_h_isLeast (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC) (hN : R.IND)
    (hA : R.IAT) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv) (hX : R.Reindex)
    (hle : ∀ c : Config K, c.T.WF → c.val (odrsuw (ownerInfos K)) ≤ c.val R)
    (c : Config K) (hc : c.T.WF) : c.val (odrsuw_h K) ≤ c.val R :=
  odrsuw_h_least hasMax R hO hG hI hN hA hS hP hC hR hX hle c hc

/-- the corrected variant 10 satisfies (IST) -/
theorem odrsuw_hc_IST : (odrsuw_hc K).IST := RF.nurCorrect_IST _ (odrsuw_h_IST hasMax)

/-- the corrected variant 10 satisfies (NUR), (OwnOnly), (IGC), (IND), (IAT) and (IST) -/
theorem odrsuw_hc_axioms : (odrsuw_hc K).NUR ∧ (odrsuw_hc K).OwnOnly ∧ (odrsuw_hc K).IGC ∧ (odrsuw_hc K).IND ∧ (odrsuw_hc K).IAT ∧ (odrsuw_hc K).IST :=
  ⟨odrsuw_hc_NUR, odrsuw_hc_OwnOnly hasMax, odrsuw_hc_IGC hasMax, odrsuw_hc_IND hasMax, odrsuw_hc_IAT hasMax, odrsuw_hc_IST⟩

end Responsibility
