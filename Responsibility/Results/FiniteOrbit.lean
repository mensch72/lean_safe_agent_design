import Responsibility.Results.HasMax
import Responsibility.Results.Convention

/-!
# Finitely many essentially different re-descriptions

**Convention.** No node has a single successor (`GTree.NoUnary`, `Results/Convention.lean`): a
decision with one option is no decision, and (IST) says such a node does not matter.  Orbit
steps can create such nodes ((IND) read backwards splits off a node with one action; a
deletion of (PAM)/(CAM) can leave one action; the converse of (IST), which is in the orbit, inserts
them), so under the convention every orbit step is followed by contracting them into their only
child (`GTree.contract`).  Without the convention the orbit of a configuration contains
re-descriptions of every size (chains of single-action nodes).

This file shows that under the convention the orbit has only finitely many members up to
renaming:

* `GTree.mu` — the sum over the branches at decision and chance nodes, one plus the maximum
  at ambiguity nodes with at least two branches — bounds the number of such ambiguity nodes on
  every path.  Like `GTree.psi` it is invariant under (IND), both parts of (IAT) and (IST), and
  does not increase under the deletions;
* `GTree.AB N` — every ambiguity and chance node has at most `N` branches — travels along
  the orbit, since the steps only copy these nodes;
* without nodes with a single successor a path passes at most `psi` decision nodes, so the
  height is at most `psi + K + mu` (`GTree.height_le`), and with all arities at most `A`
  the size is at most `(A+1)^(height+1)` (`GTree.size_le`); hence the sizes on the
  contracted orbit are bounded (`corbit_size_bounded`);
* `Config.erase` forgets the names of labels, agents, outcomes (keeping only whether an
  outcome lies in the event) and actions; with bounded size there are finitely many label and
  agent numbers, and the probabilities lie on a finite grid, so the erasures of the contracted
  orbit form a finite set (`corbit_erase_finite`).

The renaming moves of the orbit (`EqStep.iso`) only add renamed copies: the measures are
invariant under `TIso` (`TIso.amu_eq`, `TIso.AB_iff`, and `TIso.CD_iff`, `TIso.PD_iff`,
`TIso.MB_iff`, `TIso.psi_eq` of `Results/HasMax.lean`), and the erasure forgets the names, so the
bounds and the finiteness up to renaming are unchanged.  The re-indexing moves (`EqStep.reidx`)
only permute successors and keep the measures as well (`Reindex.mu_eq`, `Reindex.AB_iff`).

The contracted orbit (`CStep`) lets the evaluated position move anywhere in the contracted
tree.  This only enlarges the orbit, so the finiteness holds for every narrower rule of where
the position goes.  Variant 10 (`odrsuw_h`) is defined on the orbit itself, which contains the
(IST) steps in both directions, so its value does not change under contraction (`odrsuw_h_IST`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {O : Type}

/-! ### Measures -/

/-- an ambiguity node counts unless it has a single branch -/
def Ix.ambW (ι : Ix) : ℕ := if ι.elems.length = 1 then 0 else 1

/-- the ambiguity measure: at decision and chance nodes the sum over the branches, at
ambiguity nodes one (none for a single branch) plus the maximum over the branches -/
def GTree.mu {S : Sig} : GTree S O ℚ → ℕ
  | .outcome _ => 0
  | .decision y child => ((S.act y).elems.map fun a => (child a).mu).sum
  | .ambiguity ι child => ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
  | .chance ι _ child => (ι.elems.map fun i => (child i).mu).sum

/-- every ambiguity and chance node has at most `N` branches -/
def GTree.AB {S : Sig} (N : ℕ) : GTree S O ℚ → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, (child a).AB N
  | .ambiguity ι child => ι.elems.length ≤ N ∧ ∀ i, (child i).AB N
  | .chance ι _ child => ι.elems.length ≤ N ∧ ∀ i, (child i).AB N

/-- every node has at most `A` successors -/
def GTree.Ar {S : Sig} (A : ℕ) : GTree S O ℚ → Prop
  | .outcome _ => True
  | .decision y child => (S.act y).elems.length ≤ A ∧ ∀ a, (child a).Ar A
  | .ambiguity ι child => ι.elems.length ≤ A ∧ ∀ i, (child i).Ar A
  | .chance ι _ child => ι.elems.length ≤ A ∧ ∀ i, (child i).Ar A

/-- the height: the greatest number of steps from the root to a leaf -/
def GTree.height {S : Sig} : GTree S O ℚ → ℕ
  | .outcome _ => 0
  | .decision y child => 1 + natMax ((S.act y).elems.map fun a => (child a).height)
  | .ambiguity ι child => 1 + natMax (ι.elems.map fun i => (child i).height)
  | .chance ι _ child => 1 + natMax (ι.elems.map fun i => (child i).height)

/-- the number of nodes -/
def GTree.size {S : Sig} : GTree S O ℚ → ℕ
  | .outcome _ => 1
  | .decision y child => 1 + ((S.act y).elems.map fun a => (child a).size).sum
  | .ambiguity ι child => 1 + (ι.elems.map fun i => (child i).size).sum
  | .chance ι _ child => 1 + (ι.elems.map fun i => (child i).size).sum

/-- contract every node with a single successor into its only child -/
def GTree.contract {S : Sig} : GTree S O ℚ → GTree S O ℚ
  | .outcome o => .outcome o
  | .decision y child =>
      if (S.act y).elems.length = 1 then (child (S.act y).default).contract
      else .decision y fun a => (child a).contract
  | .ambiguity ι child =>
      if ι.elems.length = 1 then (child ι.default).contract else .ambiguity ι fun i => (child i).contract
  | .chance ι p child =>
      if ι.elems.length = 1 then (child ι.default).contract else .chance ι p fun i => (child i).contract

theorem Ix.elems_eq_default (ι : Ix) (h : ι.elems.length = 1) : ι.elems = [ι.default] := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
  have := ι.mem_elems ι.default
  rw [hx, List.mem_singleton] at this
  rw [hx, this]

/-! ### Relabelling preserves the measures -/

section relabel
variable {S S' : Sig} (φ : SigHom S S')

theorem GTree.mu_decision_le (y : S.Y) (child : S.Act y → GTree S O ℚ)
    (child' : S'.Act (φ.f y) → GTree S' O ℚ) (h : ∀ b, (child' b).mu ≤ (child (φ.actBack b)).mu) :
    (GTree.decision (φ.f y) child').mu ≤ (GTree.decision y child).mu := by
  show ((S'.act (φ.f y)).elems.map fun b => (child' b).mu).sum ≤
    ((S.act y).elems.map fun a => (child a).mu).sum
  rw [← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).mu)]
  exact List.sum_le_sum fun b _ => h b

theorem GTree.mu_decision_ge (y : S.Y) (child : S.Act y → GTree S O ℚ)
    (child' : S'.Act (φ.f y) → GTree S' O ℚ) (h : ∀ b, (child (φ.actBack b)).mu ≤ (child' b).mu) :
    (GTree.decision y child).mu ≤ (GTree.decision (φ.f y) child').mu := by
  show ((S.act y).elems.map fun a => (child a).mu).sum ≤
    ((S'.act (φ.f y)).elems.map fun b => (child' b).mu).sum
  rw [← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).mu)]
  exact List.sum_le_sum fun b _ => h b

theorem GTree.mu_relabel : ∀ t : GTree S O ℚ, (t.relabel φ).mu = t.mu
  | .outcome _ => rfl
  | .decision y child => le_antisymm
      (GTree.mu_decision_le φ y child _ fun b => (GTree.mu_relabel _).le)
      (GTree.mu_decision_ge φ y child _ fun b => (GTree.mu_relabel _).ge)
  | .ambiguity ι child => by
      show ι.ambW + natMax (ι.elems.map fun i => ((child i).relabel φ).mu) =
        ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
      rw [List.map_congr_left fun i _ => GTree.mu_relabel (child i)]
  | .chance ι p child => by
      show (ι.elems.map fun i => ((child i).relabel φ).mu).sum =
        (ι.elems.map fun i => (child i).mu).sum
      rw [List.map_congr_left fun i _ => GTree.mu_relabel (child i)]

theorem GTree.AB_relabel (N : ℕ) : ∀ t : GTree S O ℚ, (t.relabel φ).AB N ↔ t.AB N
  | .outcome _ => Iff.rfl
  | .decision y child => by
      show (∀ b, ((child (φ.actBack b)).relabel φ).AB N) ↔ ∀ a, (child a).AB N
      constructor
      · intro h a
        have := (GTree.AB_relabel N (child (φ.actBack (φ.act a)))).1 (h (φ.act a))
        rwa [φ.actBack_act] at this
      · intro h b
        exact (GTree.AB_relabel N _).2 (h _)
  | .ambiguity ι child => by
      show (ι.elems.length ≤ N ∧ ∀ i, ((child i).relabel φ).AB N) ↔
        (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
      exact and_congr Iff.rfl (forall_congr' fun i => GTree.AB_relabel N (child i))
  | .chance ι p child => by
      show (ι.elems.length ≤ N ∧ ∀ i, ((child i).relabel φ).AB N) ↔
        (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
      exact and_congr Iff.rfl (forall_congr' fun i => GTree.AB_relabel N (child i))

end relabel

section tiso
variable {S S' : Sig} {O' : Type} {φ : SigHom S S'} {g : O → O'}

/-- renamings preserve the ambiguity measure -/
theorem TIso.amu_eq : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t'), t'.mu = t.mu
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show ((S'.act (φ.f y)).elems.map fun b => (child' b).mu).sum =
        ((S.act y).elems.map fun a => (child a).mu).sum
      rw [← Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).mu)]
      exact congrArg List.sum (List.map_congr_left fun b _ => TIso.amu_eq (h b))
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show ι.ambW + natMax (ι.elems.map fun i => (child' i).mu) =
        ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
      rw [List.map_congr_left fun i _ => TIso.amu_eq (h i)]
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show (ι.elems.map fun i => (child' i).mu).sum = (ι.elems.map fun i => (child i).mu).sum
      rw [List.map_congr_left fun i _ => TIso.amu_eq (h i)]

/-- renamings preserve the branching bound -/
theorem TIso.AB_iff (N : ℕ) : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t'),
    t'.AB N ↔ t.AB N
  | _, _, .outcome _ => Iff.rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      show (∀ b, (child' b).AB N) ↔ ∀ a, (child a).AB N
      constructor
      · intro hc a
        have := (TIso.AB_iff N (h (φ.act a))).1 (hc (φ.act a))
        rwa [φ.actBack_act] at this
      · intro hc b
        exact (TIso.AB_iff N (h b)).2 (hc _)
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      show (ι.elems.length ≤ N ∧ ∀ i, (child' i).AB N) ↔ (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
      exact and_congr Iff.rfl (forall_congr' fun i => TIso.AB_iff N (h i))
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      show (ι.elems.length ≤ N ∧ ∀ i, (child' i).AB N) ↔ (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
      exact and_congr Iff.rfl (forall_congr' fun i => TIso.AB_iff N (h i))

end tiso

/-! ### Lifting along derivations -/

section lift
variable {S S' : Sig} {φ : SigHom S S'} {L : GTree S O ℚ → GTree S' O ℚ → Type}

theorem Ctx.AB_fwd (N : ℕ) (hL : ∀ {t t'} (_ : L t t'), t.AB N → t'.AB N) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), T.AB N → T'.AB N
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision _ h, hT => fun b => Ctx.AB_fwd N hL (h b) (hT _)
  | _, _, .ambiguity _ h, hT => ⟨hT.1, fun i => Ctx.AB_fwd N hL (h i) (hT.2 i)⟩
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.AB_fwd N hL (h i) (hT.2 i)⟩

theorem Ctx.AB_bwd (N : ℕ) (hL : ∀ {t t'} (_ : L t t'), t'.AB N → t.AB N) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), T'.AB N → T.AB N
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, hT => hL l hT
  | _, _, .decision (child := child) _ h, hT => fun a => by
      have := Ctx.AB_bwd N hL (h (φ.act a)) (hT _)
      rwa [φ.actBack_act] at this
  | _, _, .ambiguity _ h, hT => ⟨hT.1, fun i => Ctx.AB_bwd N hL (h i) (hT.2 i)⟩
  | _, _, .chance _ _ h, hT => ⟨hT.1, fun i => Ctx.AB_bwd N hL (h i) (hT.2 i)⟩

theorem Ctx.mu_le (hL : ∀ {t t'} (_ : L t t'), t'.mu ≤ t.mu) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), T'.mu ≤ T.mu
  | _, _, .outcome _ => le_rfl
  | _, _, .here l => hL l
  | _, _, .decision y h => GTree.mu_decision_le φ y _ _ fun b => Ctx.mu_le hL (h b)
  | _, _, .ambiguity _ h => Nat.add_le_add_left (natMax_mono fun i _ => Ctx.mu_le hL (h i)) _
  | _, _, .chance _ _ h => List.sum_le_sum fun i _ => Ctx.mu_le hL (h i)

theorem Ctx.mu_ge (hL : ∀ {t t'} (_ : L t t'), t.mu ≤ t'.mu) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), T.mu ≤ T'.mu
  | _, _, .outcome _ => le_rfl
  | _, _, .here l => hL l
  | _, _, .decision y h => GTree.mu_decision_ge φ y _ _ fun b => Ctx.mu_ge hL (h b)
  | _, _, .ambiguity _ h => Nat.add_le_add_left (natMax_mono fun i _ => Ctx.mu_ge hL (h i)) _
  | _, _, .chance _ _ h => List.sum_le_sum fun i _ => Ctx.mu_ge hL (h i)

end lift

/-! ### The local rewrites -/

section rewrites
variable {S : Sig}

theorem mu_opt_node {ι : Ix} (X : GTree (S.addLabel (.opt ι)) O ℚ)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O ℚ) :
    (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a X other).mu =
      X.mu + (ι.elems.map fun i => (other i).mu).sum := by
  show ((Ix.opt ι).elems.map fun a => (Option.elim a X other).mu).sum = _
  simp [Ix.elems, List.map_map, Function.comp_def]

theorem mu_chance_opt {S' : Sig} {ι : Ix} (p : (Ix.opt ι).T → ℚ) (X : GTree S' O ℚ)
    (other : ι.T → GTree S' O ℚ) :
    (GTree.chance (.opt ι) p fun j => Option.elim j X other).mu =
      X.mu + (ι.elems.map fun i => (other i).mu).sum := by
  show ((Ix.opt ι).elems.map fun j => (Option.elim j X other).mu).sum = _
  simp [Ix.elems, List.map_map, Function.comp_def]

theorem IND.AB_iff {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) y' ι t t') (N : ℕ) :
    t'.AB N ↔ t.AB N := by
  cases l with
  | merge child' other =>
    constructor
    · intro h a
      cases a with
      | none => exact fun c => (GTree.AB_relabel _ N _).1 (h (.inl c))
      | some i => exact (GTree.AB_relabel _ N _).1 (h (.inr i))
    · intro h j
      cases j with
      | inl c => exact (GTree.AB_relabel _ N _).2 (h none c)
      | inr i => exact (GTree.AB_relabel _ N _).2 (h (some i))

theorem IND.mu_eq {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) y' ι t t') : t'.mu = t.mu := by
  cases l with
  | merge child' other =>
    rw [mu_opt_node]
    show ((Ix.sum (S.act y') ι).elems.map fun j => (Sum.elim
          (fun c => (child' c).relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)))
          (fun i => (other i).relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))) j).mu).sum =
      ((S.act y').elems.map fun c => (child' c).mu).sum + (ι.elems.map fun i => (other i).mu).sum
    simp only [Ix.elems, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, GTree.mu_relabel]

theorem IATdec.AB_iff {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) ι κ t t') (N : ℕ) :
    t'.AB N ↔ t.AB N := by
  cases l with
  | pull inner other =>
    constructor
    · intro h a
      cases a with
      | none => exact ⟨h.1, fun k => h.2 k none⟩
      | some i => exact h.2 κ.default (some i)
    · intro h
      refine ⟨(h none).1, fun k a => ?_⟩
      cases a with
      | none => exact (h none).2 k
      | some i => exact h (some i)

theorem IATdec.mu_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) ι κ t t') :
    t'.mu = t.mu := by
  cases l with
  | pull inner other =>
    rw [mu_opt_node]
    show κ.ambW + natMax (κ.elems.map fun k =>
        (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).mu) =
      (κ.ambW + natMax (κ.elems.map fun k => (inner k).mu)) + (ι.elems.map fun i => (other i).mu).sum
    have e : (κ.elems.map fun k =>
        (GTree.decision (S := S.addLabel (.opt ι)) none fun a => Option.elim a (inner k) other).mu) =
        κ.elems.map fun k => (ι.elems.map fun i => (other i).mu).sum + (inner k).mu := by
      refine List.map_congr_left fun k _ => ?_
      rw [mu_opt_node]
      omega
    rw [e, natMax_map_add _ _ (Ix.elems_ne_nil κ)]
    omega

theorem IATchn.AB_iff {t t'} (l : IATchn (S := S) (O := O) t t') (N : ℕ) : t'.AB N ↔ t.AB N := by
  cases l with
  | pull ι κ p inner other =>
    constructor
    · intro h
      refine ⟨(h.2 κ.default).1, fun j => ?_⟩
      cases j with
      | none => exact ⟨h.1, fun k => (h.2 k).2 none⟩
      | some i => exact (h.2 κ.default).2 (some i)
    · intro h
      refine ⟨(h.2 none).1, fun k => ⟨h.1, fun j => ?_⟩⟩
      cases j with
      | none => exact (h.2 none).2 k
      | some i => exact h.2 (some i)

theorem IATchn.mu_eq {t t'} (l : IATchn (S := S) (O := O) t t') : t'.mu = t.mu := by
  cases l with
  | pull ι κ p inner other =>
    rw [mu_chance_opt]
    show κ.ambW + natMax (κ.elems.map fun k =>
        (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).mu) =
      (κ.ambW + natMax (κ.elems.map fun k => (inner k).mu)) + (ι.elems.map fun i => (other i).mu).sum
    have e : (κ.elems.map fun k =>
        (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).mu) =
        κ.elems.map fun k => (ι.elems.map fun i => (other i).mu).sum + (inner k).mu := by
      refine List.map_congr_left fun k _ => ?_
      rw [mu_chance_opt]
      omega
    rw [e, natMax_map_add _ _ (Ix.elems_ne_nil κ)]
    omega

theorem CAM.AB_fwd {ι : Ix} {t t'} (l : CAM (S := S) (O := O) ι t t') (N : ℕ) :
    t.AB N → t'.AB N := by
  cases l with
  | remove y e child => exact fun h i => (GTree.AB_relabel _ N _).2 (h _)

theorem CAM.mu_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) ι t t') : t'.mu ≤ t.mu := by
  cases l with
  | remove y e child =>
    have hs := Ix.sum_map_equiv_nat e.symm (fun a => (child a).mu)
    show (ι.elems.map fun i => ((child (e.symm (some i))).relabel (S.addLabelHom ι)).mu).sum ≤
      ((S.act y).elems.map fun a => (child a).mu).sum
    simp only [GTree.mu_relabel]
    rw [← hs]
    simp only [Ix.elems, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    omega

theorem Ix.ambW_fin0 : (Ix.fin 0).ambW = 0 := rfl

theorem IST.mu_eq {t t' : GTree S O ℚ} (l : IST t t') : t'.mu = t.mu := by
  cases l with
  | amb u =>
    show t'.mu = (Ix.fin 0).ambW + natMax ((Ix.fin 0).elems.map fun _ => t'.mu)
    simp [natMax, Ix.elems, Ix.ambW_fin0]
  | chn p u =>
    show t'.mu = ((Ix.fin 0).elems.map fun _ => t'.mu).sum
    simp [Ix.elems]
  | dec y hy child =>
    show (child (S.act y).default).mu = ((S.act y).elems.map fun a => (child a).mu).sum
    rw [Ix.elems_eq_of_subsingleton _ hy]
    simp

theorem IST.AB_fwd {t t' : GTree S O ℚ} (l : IST t t') (N : ℕ) : t.AB N → t'.AB N := by
  cases l with
  | amb u => exact fun h => h.2 0
  | chn p u => exact fun h => h.2 0
  | dec y hy child => exact fun h => h _

theorem IST.AB_bwd {t t' : GTree S O ℚ} (l : IST t t') {N : ℕ} (hN : 1 ≤ N) : t'.AB N → t.AB N := by
  cases l with
  | amb u => exact fun h => ⟨hN, fun _ => h⟩
  | chn p u => exact fun h => ⟨hN, fun _ => h⟩
  | dec y hy child => exact fun h a => by rw [hy a (S.act y).default]; exact h

theorem Reindex.AB_iff {t t'} (l : Reindex (S := S) (O := O) t t') (N : ℕ) : t'.AB N ↔ t.AB N := by
  cases l with
  | amb ι ι' e child =>
    show (ι'.elems.length ≤ N ∧ ∀ j, (child (e j)).AB N) ↔ (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
    rw [Ix.length_elems_equiv e]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).AB N))
  | chn ι ι' e p child =>
    show (ι'.elems.length ≤ N ∧ ∀ j, (child (e j)).AB N) ↔ (ι.elems.length ≤ N ∧ ∀ i, (child i).AB N)
    rw [Ix.length_elems_equiv e]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).AB N))

theorem Reindex.mu_eq {t t'} (l : Reindex (S := S) (O := O) t t') : t'.mu = t.mu := by
  cases l with
  | amb ι ι' e child =>
    show ι'.ambW + natMax (ι'.elems.map fun j => (child (e j)).mu) =
      ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
    rw [natMax_map_equiv' e fun i => (child i).mu, Ix.ambW, Ix.ambW, Ix.length_elems_equiv e]
  | chn ι ι' e p child => exact Ix.sum_map_equiv_nat e fun i => (child i).mu

end rewrites

/-! ### The new bounds travel along orbit steps -/

theorem EqStep.mu_ab_fwd {c c' : Config ℚ} (h : EqStep c c') {U N : ℕ} (hm : c.T.mu ≤ U)
    (ha : c.T.AB N) : c'.T.mu ≤ U ∧ c'.T.AB N := by
  cases h with
  | own S ag ag' T ε G G' hm' p b => exact ⟨hm, ha⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hm, ha⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IND.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IND.AB_iff l N).2) h ha⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨(Ctx.mu_le (fun l => (IND.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IND.AB_iff l N).2) h ha⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IATdec.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IATdec.AB_iff l N).2) h ha⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IATdec.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IATdec.AB_iff l N).2) h ha⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IATchn.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IATchn.AB_iff l N).2) h ha⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IATchn.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (IATchn.AB_iff l N).2) h ha⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IST.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => IST.AB_fwd l N) h ha⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (IST.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => IST.AB_fwd l N) h ha⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (Reindex.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (Reindex.AB_iff l N).2) h ha⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_le (fun l => (Reindex.mu_eq l).le) h).trans hm,
      Ctx.AB_fwd N (fun l => (Reindex.AB_iff l N).2) h ha⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.amu_eq.le.trans hm, (h.AB_iff N).2 ha⟩

theorem EqStep.mu_ab_bwd {c c' : Config ℚ} (h : EqStep c c') {U N : ℕ} (hN1 : 1 ≤ N)
    (hm : c'.T.mu ≤ U) (ha : c'.T.AB N) : c.T.mu ≤ U ∧ c.T.AB N := by
  cases h with
  | own S ag ag' T ε G G' hm' p b => exact ⟨hm, ha⟩
  | igc S ag T hT ε G i i' hi hi' p b => exact ⟨hm, ha⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IND.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IND.AB_iff l N).1) h ha⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨(Ctx.mu_ge (fun l => (IND.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IND.AB_iff l N).1) h ha⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IATdec.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IATdec.AB_iff l N).1) h ha⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IATdec.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IATdec.AB_iff l N).1) h ha⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IATchn.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IATchn.AB_iff l N).1) h ha⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IATchn.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (IATchn.AB_iff l N).1) h ha⟩
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IST.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => IST.AB_bwd l hN1) h ha⟩
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (IST.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => IST.AB_bwd l hN1) h ha⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (Reindex.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (Reindex.AB_iff l N).1) h ha⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact ⟨(Ctx.mu_ge (fun l => (Reindex.mu_eq l).ge) h).trans hm,
      Ctx.AB_bwd N (fun l => (Reindex.AB_iff l N).1) h ha⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.amu_eq.ge.trans hm, (h.AB_iff N).1 ha⟩

theorem OrbitStep.mu_ab {c c' : Config ℚ} (h : OrbitStep c c') {U N : ℕ} (hN1 : 1 ≤ N)
    (hm : c.T.mu ≤ U) (ha : c.T.AB N) : c'.T.mu ≤ U ∧ c'.T.AB N := by
  cases h with
  | eq h => exact h.mu_ab_fwd hm ha
  | eq' h => exact h.mu_ab_bwd hN1 hm ha
  | sub S ag T hT ε G H hH p b => exact ⟨hm, ha⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exact ⟨(Ctx.mu_le (fun l => CAM.mu_le l) h).trans hm, Ctx.AB_fwd N (fun l => CAM.AB_fwd l N) h ha⟩
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exact ⟨(Ctx.mu_le (fun l => CAM.mu_le l) h).trans hm, Ctx.AB_fwd N (fun l => CAM.AB_fwd l N) h ha⟩

/-! ### Contraction keeps the bounds and removes single-action nodes -/

section contract
variable {S : Sig}

theorem GTree.contract_decision_single (y : S.Y) (child : S.Act y → GTree S O ℚ)
    (h : (S.act y).elems.length = 1) :
    (GTree.decision y child).contract = (child (S.act y).default).contract := by
  rw [GTree.contract, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem GTree.contract_decision (y : S.Y) (child : S.Act y → GTree S O ℚ)
    (h : ¬ (S.act y).elems.length = 1) :
    (GTree.decision y child).contract = .decision y fun a => (child a).contract := by
  simp only [GTree.contract, h, ↓reduceIte]

theorem GTree.contract_ambiguity_single (ι : Ix) (child : ι.T → GTree S O ℚ)
    (h : ι.elems.length = 1) : (GTree.ambiguity ι child).contract = (child ι.default).contract := by
  rw [GTree.contract, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem GTree.contract_ambiguity (ι : Ix) (child : ι.T → GTree S O ℚ) (h : ¬ ι.elems.length = 1) :
    (GTree.ambiguity ι child).contract = .ambiguity ι fun i => (child i).contract := by
  simp only [GTree.contract, h, ↓reduceIte]

theorem GTree.contract_chance_single (ι : Ix) (p : ι.T → ℚ) (child : ι.T → GTree S O ℚ)
    (h : ι.elems.length = 1) : (GTree.chance ι p child).contract = (child ι.default).contract := by
  rw [GTree.contract, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem GTree.contract_chance (ι : Ix) (p : ι.T → ℚ) (child : ι.T → GTree S O ℚ)
    (h : ¬ ι.elems.length = 1) :
    (GTree.chance ι p child).contract = .chance ι p fun i => (child i).contract := by
  simp only [GTree.contract, h, ↓reduceIte]

theorem Ix.ambW_of_single {ι : Ix} (h : ι.elems.length = 1) : ι.ambW = 0 := by
  simp [Ix.ambW, h]

theorem Ix.ambW_of_two {ι : Ix} (h : 2 ≤ ι.elems.length) : ι.ambW = 1 := by
  unfold Ix.ambW
  split_ifs with h' <;> omega

theorem GTree.psi_contract : ∀ t : GTree S O ℚ, t.contract.psi = t.psi
  | .outcome _ => rfl
  | .decision y child => by
      by_cases h : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child h, GTree.psi_contract (child (S.act y).default)]
        show _ = ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
        rw [Ix.elems_eq_default _ h]
        simp
      · rw [GTree.contract_decision y child h]
        show ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).contract.psi).sum =
          ((S.act y).elems.length - 1) + ((S.act y).elems.map fun a => (child a).psi).sum
        rw [List.map_congr_left fun a _ => GTree.psi_contract (child a)]
  | .ambiguity ι child => by
      by_cases h : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child h, GTree.psi_contract (child ι.default)]
        show _ = natMax (ι.elems.map fun i => (child i).psi)
        rw [Ix.elems_eq_default _ h]
        simp [natMax]
      · rw [GTree.contract_ambiguity ι child h]
        show natMax (ι.elems.map fun i => (child i).contract.psi) =
          natMax (ι.elems.map fun i => (child i).psi)
        rw [List.map_congr_left fun i _ => GTree.psi_contract (child i)]
  | .chance ι p child => by
      by_cases h : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child h, GTree.psi_contract (child ι.default)]
        show _ = natMax (ι.elems.map fun i => (child i).psi)
        rw [Ix.elems_eq_default _ h]
        simp [natMax]
      · rw [GTree.contract_chance ι p child h]
        show natMax (ι.elems.map fun i => (child i).contract.psi) =
          natMax (ι.elems.map fun i => (child i).psi)
        rw [List.map_congr_left fun i _ => GTree.psi_contract (child i)]

theorem GTree.mu_contract : ∀ t : GTree S O ℚ, t.contract.mu = t.mu
  | .outcome _ => rfl
  | .decision y child => by
      by_cases h : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child h, GTree.mu_contract (child (S.act y).default)]
        show _ = ((S.act y).elems.map fun a => (child a).mu).sum
        rw [Ix.elems_eq_default _ h]
        simp
      · rw [GTree.contract_decision y child h]
        show ((S.act y).elems.map fun a => (child a).contract.mu).sum =
          ((S.act y).elems.map fun a => (child a).mu).sum
        rw [List.map_congr_left fun a _ => GTree.mu_contract (child a)]
  | .ambiguity ι child => by
      by_cases h : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child h, GTree.mu_contract (child ι.default)]
        show _ = ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
        rw [Ix.ambW_of_single h, Ix.elems_eq_default _ h]
        simp [natMax]
      · rw [GTree.contract_ambiguity ι child h]
        show ι.ambW + natMax (ι.elems.map fun i => (child i).contract.mu) =
          ι.ambW + natMax (ι.elems.map fun i => (child i).mu)
        rw [List.map_congr_left fun i _ => GTree.mu_contract (child i)]
  | .chance ι p child => by
      by_cases h : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child h, GTree.mu_contract (child ι.default)]
        show _ = (ι.elems.map fun i => (child i).mu).sum
        rw [Ix.elems_eq_default _ h]
        simp
      · rw [GTree.contract_chance ι p child h]
        show (ι.elems.map fun i => (child i).contract.mu).sum =
          (ι.elems.map fun i => (child i).mu).sum
        rw [List.map_congr_left fun i _ => GTree.mu_contract (child i)]

theorem GTree.CD_contract : ∀ (K : ℕ) (t : GTree S O ℚ), t.CD K → t.contract.CD K
  | _, .outcome _, _ => trivial
  | K, .decision y child, h => by
      by_cases hl : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child hl]
        exact GTree.CD_contract K _ (h _)
      · rw [GTree.contract_decision y child hl]
        exact fun a => GTree.CD_contract K _ (h a)
  | K, .ambiguity ι child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child hl]
        exact GTree.CD_contract K _ (h _)
      · rw [GTree.contract_ambiguity ι child hl]
        exact fun i => GTree.CD_contract K _ (h i)
  | K, .chance ι p child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child hl]
        exact GTree.CD_contract K _
          (Or.elim h (fun h => (h.2 _).mono (Nat.sub_le K 1)) (fun h => h.2 _))
      · rw [GTree.contract_chance ι p child hl]
        exact Or.imp (fun h => ⟨h.1, fun i => GTree.CD_contract (K - 1) _ (h.2 i)⟩)
          (fun h => ⟨h.1, fun i => GTree.CD_contract K _ (h.2 i)⟩) h

theorem GTree.PD_contract (D : ℕ) : ∀ t : GTree S O ℚ, t.PD D → t.contract.PD D
  | .outcome _, _ => trivial
  | .decision y child, h => by
      by_cases hl : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child hl]
        exact GTree.PD_contract D _ (h _)
      · rw [GTree.contract_decision y child hl]
        exact fun a => GTree.PD_contract D _ (h a)
  | .ambiguity ι child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child hl]
        exact GTree.PD_contract D _ (h _)
      · rw [GTree.contract_ambiguity ι child hl]
        exact fun i => GTree.PD_contract D _ (h i)
  | .chance ι p child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child hl]
        exact GTree.PD_contract D _ (h.2 _)
      · rw [GTree.contract_chance ι p child hl]
        exact ⟨h.1, fun i => GTree.PD_contract D _ (h.2 i)⟩

theorem GTree.MB_contract (M : ℚ) : ∀ t : GTree S O ℚ, t.MB M → t.contract.MB M
  | .outcome _, _ => trivial
  | .decision y child, h => by
      by_cases hl : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child hl]
        exact GTree.MB_contract M _ (h _)
      · rw [GTree.contract_decision y child hl]
        exact fun a => GTree.MB_contract M _ (h a)
  | .ambiguity ι child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child hl]
        exact GTree.MB_contract M _ (h _)
      · rw [GTree.contract_ambiguity ι child hl]
        exact fun i => GTree.MB_contract M _ (h i)
  | .chance ι p child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child hl]
        exact GTree.MB_contract M _ (h.2 _)
      · rw [GTree.contract_chance ι p child hl]
        exact ⟨h.1, fun i => GTree.MB_contract M _ (h.2 i)⟩

theorem GTree.AB_contract (N : ℕ) : ∀ t : GTree S O ℚ, t.AB N → t.contract.AB N
  | .outcome _, _ => trivial
  | .decision y child, h => by
      by_cases hl : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child hl]
        exact GTree.AB_contract N _ (h _)
      · rw [GTree.contract_decision y child hl]
        exact fun a => GTree.AB_contract N _ (h a)
  | .ambiguity ι child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child hl]
        exact GTree.AB_contract N _ (h.2 _)
      · rw [GTree.contract_ambiguity ι child hl]
        exact ⟨h.1, fun i => GTree.AB_contract N _ (h.2 i)⟩
  | .chance ι p child, h => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child hl]
        exact GTree.AB_contract N _ (h.2 _)
      · rw [GTree.contract_chance ι p child hl]
        exact ⟨h.1, fun i => GTree.AB_contract N _ (h.2 i)⟩

theorem GTree.NoUnary_contract : ∀ t : GTree S O ℚ, t.contract.NoUnary
  | .outcome _ => trivial
  | .decision y child => by
      by_cases hl : (S.act y).elems.length = 1
      · rw [GTree.contract_decision_single y child hl]
        exact GTree.NoUnary_contract _
      · rw [GTree.contract_decision y child hl]
        exact ⟨by have := Ix.one_le_length (S.act y); omega, fun a => GTree.NoUnary_contract _⟩
  | .ambiguity ι child => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_ambiguity_single ι child hl]
        exact GTree.NoUnary_contract _
      · rw [GTree.contract_ambiguity ι child hl]
        exact ⟨by have := Ix.one_le_length ι; omega, fun i => GTree.NoUnary_contract _⟩
  | .chance ι p child => by
      by_cases hl : ι.elems.length = 1
      · rw [GTree.contract_chance_single ι p child hl]
        exact GTree.NoUnary_contract _
      · rw [GTree.contract_chance ι p child hl]
        exact ⟨by have := Ix.one_le_length ι; omega, fun i => GTree.NoUnary_contract _⟩

end contract

/-! ### Height and size -/

section size
variable {S : Sig}

/-- without nodes with a single successor, a path passes at most `psi` decision nodes, at most
`K` chance nodes and at most `mu` ambiguity nodes -/
theorem GTree.height_le : ∀ (t : GTree S O ℚ) (K : ℕ), t.NoUnary → t.CD K →
    t.height ≤ t.psi + K + t.mu
  | .outcome _, _, _, _ => Nat.zero_le _
  | .decision y child, K, hn, hc => by
      have h2 := hn.1
      have hb : natMax ((S.act y).elems.map fun a => (child a).height) ≤
          ((S.act y).elems.map fun a => (child a).psi).sum + K +
            ((S.act y).elems.map fun a => (child a).mu).sum :=
        natMax_le fun x hx => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          have h1 := GTree.height_le (child a) K (hn.2 a) (hc a)
          have hp : (child a).psi ≤ ((S.act y).elems.map fun a => (child a).psi).sum :=
            nat_le_sum_of_mem (List.mem_map_of_mem ha)
          have hm : (child a).mu ≤ ((S.act y).elems.map fun a => (child a).mu).sum :=
            nat_le_sum_of_mem (List.mem_map_of_mem ha)
          omega
      show 1 + natMax ((S.act y).elems.map fun a => (child a).height) ≤
        ((S.act y).elems.length - 1 + ((S.act y).elems.map fun a => (child a).psi).sum) + K +
          ((S.act y).elems.map fun a => (child a).mu).sum
      omega
  | .ambiguity ι child, K, hn, hc => by
      have hb : natMax (ι.elems.map fun i => (child i).height) ≤
          natMax (ι.elems.map fun i => (child i).psi) + K +
            natMax (ι.elems.map fun i => (child i).mu) :=
        natMax_le fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          have h1 := GTree.height_le (child i) K (hn.2 i) (hc i)
          have hp : (child i).psi ≤ natMax (ι.elems.map fun i => (child i).psi) :=
            le_natMax (List.mem_map_of_mem hi)
          have hm : (child i).mu ≤ natMax (ι.elems.map fun i => (child i).mu) :=
            le_natMax (List.mem_map_of_mem hi)
          omega
      show 1 + natMax (ι.elems.map fun i => (child i).height) ≤
        natMax (ι.elems.map fun i => (child i).psi) + K +
          (ι.ambW + natMax (ι.elems.map fun i => (child i).mu))
      rw [Ix.ambW_of_two hn.1]
      omega
  | .chance ι p child, K, hn, hc => by
      have hc : 0 < K ∧ ∀ i, (child i).CD (K - 1) := Or.resolve_right hc fun hh => by
        have := congrArg List.length hh.1
        simp only [List.length_map, List.length_singleton] at this
        have := hn.1
        omega
      have hK := hc.1
      have hb : natMax (ι.elems.map fun i => (child i).height) ≤
          natMax (ι.elems.map fun i => (child i).psi) + (K - 1) +
            (ι.elems.map fun i => (child i).mu).sum :=
        natMax_le fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          have h1 := GTree.height_le (child i) (K - 1) (hn.2 i) (hc.2 i)
          have hp : (child i).psi ≤ natMax (ι.elems.map fun i => (child i).psi) :=
            le_natMax (List.mem_map_of_mem hi)
          have hm : (child i).mu ≤ (ι.elems.map fun i => (child i).mu).sum :=
            nat_le_sum_of_mem (List.mem_map_of_mem hi)
          omega
      show 1 + natMax (ι.elems.map fun i => (child i).height) ≤
        natMax (ι.elems.map fun i => (child i).psi) + K + (ι.elems.map fun i => (child i).mu).sum
      omega

theorem GTree.Ar.mono {A A' : ℕ} (hA : A ≤ A') : ∀ {t : GTree S O ℚ}, t.Ar A → t.Ar A'
  | .outcome _, _ => trivial
  | .decision _ _, h => ⟨h.1.trans hA, fun a => GTree.Ar.mono hA (h.2 a)⟩
  | .ambiguity _ _, h => ⟨h.1.trans hA, fun i => GTree.Ar.mono hA (h.2 i)⟩
  | .chance _ _ _, h => ⟨h.1.trans hA, fun i => GTree.Ar.mono hA (h.2 i)⟩

/-- a decision node has at most `psi + 1` actions -/
theorem GTree.Ar_of_AB (N : ℕ) : ∀ t : GTree S O ℚ, t.AB N → t.Ar (max N (t.psi + 1))
  | .outcome _, _ => trivial
  | .decision y child, h => by
      have h1 := Ix.one_le_length (S.act y)
      refine ⟨le_max_of_le_right ?_, fun a => (GTree.Ar_of_AB N (child a) (h a)).mono
        (max_le_max le_rfl ?_)⟩
      · show (S.act y).elems.length ≤
          ((S.act y).elems.length - 1 + ((S.act y).elems.map fun a => (child a).psi).sum) + 1
        omega
      · have hp : (child a).psi ≤ ((S.act y).elems.map fun a => (child a).psi).sum :=
          nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ a))
        show (child a).psi + 1 ≤
          ((S.act y).elems.length - 1 + ((S.act y).elems.map fun a => (child a).psi).sum) + 1
        omega
  | .ambiguity ι child, h => by
      refine ⟨h.1.trans (le_max_left _ _), fun i => (GTree.Ar_of_AB N (child i) (h.2 i)).mono
        (max_le_max le_rfl ?_)⟩
      have hp : (child i).psi ≤ natMax (ι.elems.map fun i => (child i).psi) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
      show (child i).psi + 1 ≤ natMax (ι.elems.map fun i => (child i).psi) + 1
      omega
  | .chance ι p child, h => by
      refine ⟨h.1.trans (le_max_left _ _), fun i => (GTree.Ar_of_AB N (child i) (h.2 i)).mono
        (max_le_max le_rfl ?_)⟩
      have hp : (child i).psi ≤ natMax (ι.elems.map fun i => (child i).psi) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
      show (child i).psi + 1 ≤ natMax (ι.elems.map fun i => (child i).psi) + 1
      omega

theorem sum_map_le_length_mul {α : Type} (f : α → ℕ) (m : ℕ) :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ m) → (l.map f).sum ≤ l.length * m
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := h a List.mem_cons_self
      have h2 := sum_map_le_length_mul f m (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
      omega

theorem size_node_le {α : Type} (A : ℕ) (l : List α) (hl : l.length ≤ A) (sz ht : α → ℕ)
    (h : ∀ x ∈ l, sz x ≤ (A + 1) ^ (ht x + 1)) :
    1 + (l.map sz).sum ≤ (A + 1) ^ ((1 + natMax (l.map ht)) + 1) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (A + 1) ^ (natMax (l.map ht) + 1) := ⟨_, rfl⟩
  have hc : ∀ x ∈ l, sz x ≤ X := fun x hx => by
    rw [hX]
    exact (h x hx).trans (Nat.pow_le_pow_right (Nat.succ_pos A)
      (Nat.add_le_add_right (le_natMax (List.mem_map_of_mem hx)) 1))
  have hs := sum_map_le_length_mul sz X hc
  have h1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ (Nat.succ_pos A)
  have hm : l.length * X ≤ A * X := Nat.mul_le_mul_right X hl
  have he : (A + 1) ^ ((1 + natMax (l.map ht)) + 1) = A * X + X := by
    rw [hX, show (1 + natMax (l.map ht)) + 1 = (natMax (l.map ht) + 1) + 1 by omega, pow_succ]
    ring
  rw [he]
  omega

/-- with all arities at most `A`, the size is at most `(A+1)^(height+1)` -/
theorem GTree.size_le (A : ℕ) : ∀ t : GTree S O ℚ, t.Ar A → t.size ≤ (A + 1) ^ (t.height + 1)
  | .outcome _, _ => Nat.one_le_pow _ _ (Nat.succ_pos A)
  | .decision y child, h =>
      size_node_le A (S.act y).elems h.1 (fun a => (child a).size) (fun a => (child a).height)
        fun a _ => GTree.size_le A (child a) (h.2 a)
  | .ambiguity ι child, h =>
      size_node_le A ι.elems h.1 (fun i => (child i).size) (fun i => (child i).height)
        fun i _ => GTree.size_le A (child i) (h.2 i)
  | .chance ι _ child, h =>
      size_node_le A ι.elems h.1 (fun i => (child i).size) (fun i => (child i).height)
        fun i _ => GTree.size_le A (child i) (h.2 i)

theorem GTree.AB.mono {N N' : ℕ} (hN : N ≤ N') : ∀ {t : GTree S O ℚ}, t.AB N → t.AB N'
  | .outcome _, _ => trivial
  | .decision _ _, h => fun a => GTree.AB.mono hN (h a)
  | .ambiguity _ _, h => ⟨h.1.trans hN, fun i => GTree.AB.mono hN (h.2 i)⟩
  | .chance _ _ _, h => ⟨h.1.trans hN, fun i => GTree.AB.mono hN (h.2 i)⟩

theorem GTree.exists_AB : ∀ t : GTree S O ℚ, ∃ N, t.AB N
  | .outcome _ => ⟨0, trivial⟩
  | .decision y child => by
      choose N hN using fun a => GTree.exists_AB (child a)
      exact ⟨((S.act y).elems.map N).sum, fun a =>
        (hN a).mono (nat_le_sum_of_mem (List.mem_map_of_mem (Ix.mem_elems _ a)))⟩
  | .ambiguity ι child => by
      choose N hN using fun i => GTree.exists_AB (child i)
      refine ⟨ι.elems.length + (ι.elems.map N).sum, Nat.le_add_right _ _, fun i => (hN i).mono ?_⟩
      have := nat_le_sum_of_mem (List.mem_map_of_mem (f := N) (Ix.mem_elems _ i))
      omega
  | .chance ι p child => by
      choose N hN using fun i => GTree.exists_AB (child i)
      refine ⟨ι.elems.length + (ι.elems.map N).sum, Nat.le_add_right _ _, fun i => (hN i).mono ?_⟩
      have := nat_le_sum_of_mem (List.mem_map_of_mem (f := N) (Ix.mem_elems _ i))
      omega

end size

/-! ### The contracted orbit -/

/-- a step of the contracted orbit: an orbit step, then contraction of every node with a single
successor; the position may move anywhere in the contracted tree (which only enlarges the
orbit) -/
inductive CStep : Config ℚ → Config ℚ → Prop
  | mk {c c' : Config ℚ} (h : OrbitStep c c') (p : Path c'.T.contract) :
      CStep c (Config.mk c'.S c'.ag c'.T.contract c'.ε c'.G p c'.fwd)

/-- derivations in the contracted orbit -/
def CDeriv : Config ℚ → Config ℚ → Prop := Relation.ReflTransGen CStep

/-- the contracted orbit of a configuration -/
def corbit (c : Config ℚ) : Set (Config ℚ) := {c' | CDeriv c c'}

/-- the bounds that travel along the contracted orbit -/
structure CBounds (c : Config ℚ) (K D : ℕ) (M : ℚ) (B U N : ℕ) : Prop where
  base : Bounds c K D M B
  mu : c.T.mu ≤ U
  ab : c.T.AB N
  ns : c.T.NoUnary

theorem CStep.cbounds {c c' : Config ℚ} (h : CStep c c') {K D : ℕ} {M : ℚ} {B U N : ℕ}
    (hM1 : 1 ≤ M) (hN1 : 1 ≤ N) (hb : CBounds c K D M B U N) : CBounds c' K D M B U N := by
  cases h with
  | mk h _ =>
    have hb' := h.bounds hM1 hb.base
    obtain ⟨hm, ha⟩ := h.mu_ab hN1 hb.mu hb.ab
    exact ⟨⟨GTree.CD_contract K _ hb'.cd, GTree.PD_contract D _ hb'.pd,
      GTree.MB_contract M _ hb'.mb, (GTree.psi_contract _).le.trans hb'.psi⟩,
      (GTree.mu_contract _).le.trans hm, GTree.AB_contract N _ ha, GTree.NoUnary_contract _⟩

theorem CDeriv.cbounds {c c' : Config ℚ} (h : CDeriv c c') {K D : ℕ} {M : ℚ} {B U N : ℕ}
    (hM1 : 1 ≤ M) (hN1 : 1 ≤ N) (hb : CBounds c K D M B U N) : CBounds c' K D M B U N := by
  induction h with
  | refl => exact hb
  | tail _ hs ih => exact hs.cbounds hM1 hN1 ih

/-- the sizes on the contracted orbit of a configuration without nodes with a single successor
are bounded -/
theorem corbit_size_bounded (c : Config ℚ) (hc : c.T.NoUnary) :
    ∃ n, ∀ c' ∈ corbit c, c'.T.size ≤ n := by
  obtain ⟨K, hK⟩ := c.T.exists_CD
  obtain ⟨D, -, hD⟩ := c.T.exists_PD
  obtain ⟨M, hM1, hM⟩ := c.T.exists_MB
  obtain ⟨N₀, hN₀⟩ := c.T.exists_AB
  obtain ⟨N, hN, hN1⟩ : ∃ N, c.T.AB N ∧ 1 ≤ N := ⟨N₀ + 1, hN₀.mono (Nat.le_succ _), Nat.succ_pos _⟩
  refine ⟨(max N (c.T.psi + 1) + 1) ^ (c.T.psi + K + c.T.mu + 1), fun c' hc' => ?_⟩
  have hb := CDeriv.cbounds hc' hM1 hN1
    (⟨⟨hK, hD, hM, le_rfl⟩, le_rfl, hN, hc⟩ : CBounds c K D M c.T.psi c.T.mu N)
  have hh := c'.T.height_le K hb.ns hb.base.cd
  have har := (c'.T.Ar_of_AB N hb.ab).mono
    (max_le_max le_rfl (Nat.add_le_add_right hb.base.psi 1))
  refine (c'.T.size_le _ har).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  have := hb.base.psi
  have := hb.mu
  omega

/-! ### Erasing names -/

/-- a tree without names: decision nodes carry a label number, children are numbered, and an
outcome only records whether it lies in the event -/
inductive Skel : Type
  | leaf (inEvent : Bool)
  | dec (label n : ℕ) (child : Fin n → Skel)
  | amb (n : ℕ) (child : Fin n → Skel)
  | chn (n : ℕ) (p : Fin n → ℚ) (child : Fin n → Skel)

namespace Skel

/-- trees of height at most `H` with at most `A` successors per node, label numbers below `L`
and probabilities in `P` -/
def Box (A L : ℕ) (P : Set ℚ) : ℕ → Skel → Prop
  | _, .leaf _ => True
  | 0, .dec _ _ _ => False
  | 0, .amb _ _ => False
  | 0, .chn _ _ _ => False
  | H + 1, .dec l n child => l < L ∧ n ≤ A ∧ ∀ i, (child i).Box A L P H
  | H + 1, .amb n child => n ≤ A ∧ ∀ i, (child i).Box A L P H
  | H + 1, .chn n p child => n ≤ A ∧ (∀ i, p i ∈ P) ∧ ∀ i, (child i).Box A L P H

theorem box_finite (A L : ℕ) {P : Set ℚ} (hP : P.Finite) :
    ∀ H, {s : Skel | s.Box A L P H}.Finite
  | 0 => (Set.finite_range Skel.leaf).subset fun s hs => by
      cases s with
      | leaf b => exact ⟨b, rfl⟩
      | dec _ _ _ => exact absurd hs id
      | amb _ _ => exact absurd hs id
      | chn _ _ _ => exact absurd hs id
  | H + 1 => by
      have ih := box_finite A L hP H
      have hpi : ∀ n, (Set.pi Set.univ fun _ : Fin n => {s : Skel | s.Box A L P H}).Finite :=
        fun n => Set.Finite.pi fun _ => ih
      have hpp : ∀ n, (Set.pi Set.univ fun _ : Fin n => P).Finite :=
        fun n => Set.Finite.pi fun _ => hP
      refine Set.Finite.subset ((((Set.finite_range Skel.leaf).union
        ((Set.finite_Iio L).biUnion fun l _ => (Set.finite_Iic A).biUnion fun n _ =>
          (hpi n).image (Skel.dec l n))).union
        ((Set.finite_Iic A).biUnion fun n _ => (hpi n).image (Skel.amb n))).union
        ((Set.finite_Iic A).biUnion fun n _ =>
          ((hpp n).prod (hpi n)).image fun x => Skel.chn n x.1 x.2)) ?_
      intro s hs
      cases s with
      | leaf b => exact Or.inl (Or.inl (Or.inl ⟨b, rfl⟩))
      | dec l n child =>
        exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion hs.1 (Set.mem_biUnion hs.2.1
          (Set.mem_image_of_mem _ (Set.mem_univ_pi.2 hs.2.2))))))
      | amb n child =>
        exact Or.inl (Or.inr (Set.mem_biUnion hs.1
          (Set.mem_image_of_mem _ (Set.mem_univ_pi.2 hs.2))))
      | chn n p child =>
        exact Or.inr (Set.mem_biUnion hs.1
          (Set.mem_image_of_mem (fun x : (Fin n → ℚ) × (Fin n → Skel) => Skel.chn n x.1 x.2)
            (Set.mk_mem_prod (Set.mem_univ_pi.2 hs.2.1) (Set.mem_univ_pi.2 hs.2.2))))

end Skel

/-- the rationals on the grid `1/D` with absolute value at most `M` -/
def gridSet (D : ℕ) (M : ℚ) : Set ℚ := {x | OnGrid D x ∧ |x| ≤ M}

theorem gridSet_finite {D : ℕ} (hD : 0 < D) (M : ℚ) : (gridSet D M).Finite := by
  have hN0 : (0 : ℚ) < D := by exact_mod_cast hD
  set Z : ℤ := ⌈M * D⌉ with hZ
  refine ((Finset.Icc (-Z) Z).image fun z : ℤ => (z : ℚ) / D).finite_toSet.subset ?_
  rintro x ⟨⟨z, hz⟩, hx⟩
  rw [Finset.coe_image]
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_Icc]
    have hz' : |(z : ℚ)| ≤ M * D := by
      rw [← hz, abs_mul, abs_of_pos hN0, mul_comm]
      exact mul_le_mul_of_nonneg_right hx hN0.le
    have hceil := Int.le_ceil (M * D)
    have h1 := (abs_le.1 hz').1
    have h2 := (abs_le.1 hz').2
    constructor
    · have : ((-Z : ℤ) : ℚ) ≤ (z : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : (z : ℚ) ≤ (Z : ℚ) := by linarith
      exact_mod_cast this
  · show (z : ℚ) / D = x
    rw [← hz]
    field_simp

theorem finite_bounded_lists (n m : ℕ) :
    {l : List ℕ | l.length ≤ n ∧ ∀ x ∈ l, x < m}.Finite := by
  refine ((List.finite_length_le (Fin m) n).image (List.map Fin.val)).subset ?_
  rintro l ⟨hl, hx⟩
  refine ⟨l.attach.map fun x => ⟨x.1, hx x.1 x.2⟩, ?_, ?_⟩
  · show (l.attach.map _).length ≤ n
    simpa using hl
  · simp [List.map_map, Function.comp_def]

section erase
variable {S : Sig}

/-- the labels of the decision nodes -/
def GTree.labels : GTree S O ℚ → List S.Y
  | .outcome _ => []
  | .decision y child => y :: (S.act y).elems.flatMap fun a => (child a).labels
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).labels
  | .chance ι _ child => ι.elems.flatMap fun i => (child i).labels

/-- erase the names: labels become numbers, actions and branches become positions, and an
outcome only records whether it lies in the event -/
def GTree.erase (ε : Event O) [DecidablePred ε] (num : S.Y → ℕ) : GTree S O ℚ → Skel
  | .outcome o => .leaf (decide (ε o))
  | .decision y child =>
      .dec (num y) (S.act y).elems.length fun i => (child ((S.act y).elems[i.1]'i.2)).erase ε num
  | .ambiguity ι child => .amb ι.elems.length fun i => (child (ι.elems[i.1]'i.2)).erase ε num
  | .chance ι p child =>
      .chn ι.elems.length (fun i => p (ι.elems[i.1]'i.2))
        fun i => (child (ι.elems[i.1]'i.2)).erase ε num

/-- the positions of the steps of a path -/
def Path.erase : {t : GTree S O ℚ} → Path t → List ℕ
  | _, .here => []
  | .decision y _, .cons (.dec a) q => (S.act y).elems.idxOf a :: q.erase
  | .ambiguity ι _, .cons (.amb i) q => ι.elems.idxOf i :: q.erase
  | .chance ι _ _, .cons (.chn i) q => ι.elems.idxOf i :: q.erase

theorem length_flatMap_le {α β : Type} (f : α → List β) (g : α → ℕ) :
    ∀ {l : List α}, (∀ a ∈ l, (f a).length ≤ g a) → (l.flatMap f).length ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (length_flatMap_le f g fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem GTree.labels_length_le : ∀ t : GTree S O ℚ, t.labels.length ≤ t.size
  | .outcome _ => Nat.zero_le _
  | .decision y child => by
      show (y :: (S.act y).elems.flatMap fun a => (child a).labels).length ≤
        1 + ((S.act y).elems.map fun a => (child a).size).sum
      rw [List.length_cons, Nat.add_comm]
      exact Nat.add_le_add_left
        (length_flatMap_le _ _ fun a _ => GTree.labels_length_le (child a)) 1
  | .ambiguity ι child =>
      (length_flatMap_le (l := ι.elems) (fun i => (child i).labels) (fun i => (child i).size)
        fun i _ => GTree.labels_length_le (child i)).trans (Nat.le_add_left _ 1)
  | .chance ι _ child =>
      (length_flatMap_le (l := ι.elems) (fun i => (child i).labels) (fun i => (child i).size)
        fun i _ => GTree.labels_length_le (child i)).trans (Nat.le_add_left _ 1)

theorem GTree.erase_box (ε : Event O) [DecidablePred ε] (num : S.Y → ℕ) (A L D : ℕ) (M : ℚ) :
    ∀ (t : GTree S O ℚ) (H : ℕ), t.height ≤ H → t.Ar A → (∀ y ∈ t.labels, num y < L) →
      t.PD D → t.MB M → (t.erase ε num).Box A L (gridSet D M) H
  | .outcome _, H, _, _, _, _, _ => by cases H <;> trivial
  | .decision y child, H, hh, ha, hl, hd, hm => by
      have hh' : 1 + natMax ((S.act y).elems.map fun a => (child a).height) ≤ H := hh
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      refine ⟨hl y List.mem_cons_self, ha.1, fun i => GTree.erase_box ε num A L D M _ H' ?_
        (ha.2 _) (fun z hz => hl z (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨_, Ix.mem_elems _ _, hz⟩))) (hd _) (hm _)⟩
      have : (child ((S.act y).elems[i.1]'i.2)).height ≤
          natMax ((S.act y).elems.map fun a => (child a).height) :=
        le_natMax (List.mem_map_of_mem (List.getElem_mem i.2))
      omega
  | .ambiguity ι child, H, hh, ha, hl, hd, hm => by
      have hh' : 1 + natMax (ι.elems.map fun i => (child i).height) ≤ H := hh
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      refine ⟨ha.1, fun i => GTree.erase_box ε num A L D M _ H' ?_ (ha.2 _)
        (fun z hz => hl z (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hz⟩)) (hd _) (hm _)⟩
      have : (child (ι.elems[i.1]'i.2)).height ≤ natMax (ι.elems.map fun i => (child i).height) :=
        le_natMax (List.mem_map_of_mem (List.getElem_mem i.2))
      omega
  | .chance ι p child, H, hh, ha, hl, hd, hm => by
      have hh' : 1 + natMax (ι.elems.map fun i => (child i).height) ≤ H := hh
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      refine ⟨ha.1, fun i => ⟨hd.1 _, (rat_le_sum_of_mem (fun j => |p j|)
        (fun _ _ => abs_nonneg _) (Ix.mem_elems _ _)).trans hm.1⟩,
        fun i => GTree.erase_box ε num A L D M _ H' ?_ (ha.2 _)
          (fun z hz => hl z (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hz⟩)) (hd.2 _) (hm.2 _)⟩
      have : (child (ι.elems[i.1]'i.2)).height ≤ natMax (ι.elems.map fun i => (child i).height) :=
        le_natMax (List.mem_map_of_mem (List.getElem_mem i.2))
      omega

theorem Path.erase_length_le : ∀ {t : GTree S O ℚ} (q : Path t), q.erase.length ≤ t.height
  | _, .here => Nat.zero_le _
  | .decision y child, .cons (.dec a) q => by
      have h1 : q.erase.length ≤ (child a).height := Path.erase_length_le q
      have h2 : (child a).height ≤ natMax ((S.act y).elems.map fun a => (child a).height) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ a))
      show q.erase.length + 1 ≤ 1 + natMax ((S.act y).elems.map fun a => (child a).height)
      omega
  | .ambiguity ι child, .cons (.amb i) q => by
      have h1 : q.erase.length ≤ (child i).height := Path.erase_length_le q
      have h2 : (child i).height ≤ natMax (ι.elems.map fun i => (child i).height) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
      show q.erase.length + 1 ≤ 1 + natMax (ι.elems.map fun i => (child i).height)
      omega
  | .chance ι p child, .cons (.chn i) q => by
      have h1 : q.erase.length ≤ (child i).height := Path.erase_length_le q
      have h2 : (child i).height ≤ natMax (ι.elems.map fun i => (child i).height) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ i))
      show q.erase.length + 1 ≤ 1 + natMax (ι.elems.map fun i => (child i).height)
      omega

theorem Path.erase_lt {A : ℕ} : ∀ {t : GTree S O ℚ} (q : Path t), t.Ar A → ∀ x ∈ q.erase, x < A
  | _, .here, _, x, hx => absurd hx List.not_mem_nil
  | .decision y child, .cons (.dec a) q, ha, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (Ix.mem_elems _ a)) ha.1
      · exact Path.erase_lt q (ha.2 a) x hx
  | .ambiguity ι child, .cons (.amb i) q, ha, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (Ix.mem_elems _ i)) ha.1
      · exact Path.erase_lt q (ha.2 i) x hx
  | .chance ι p child, .cons (.chn i) q, ha, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (Ix.mem_elems _ i)) ha.1
      · exact Path.erase_lt q (ha.2 i) x hx

end erase

/-- a configuration with its names erased -/
structure SkelConfig where
  tree : Skel
  /-- the agent number of each label number -/
  agents : List ℕ
  /-- membership in the group, for each agent number -/
  group : List Bool
  pos : List ℕ
  fwd : Bool

/-- erase the names of a configuration: labels are numbered in the order of `GTree.labels`,
agents in the order of their first label, outcomes only record their membership in the event,
and actions and branches become positions.  Two configurations with the same erasure differ
only by renaming labels, agents, outcomes and actions. -/
def Config.erase (c : Config ℚ) : SkelConfig :=
  let labs := c.T.labels.dedup
  let ags := (labs.map c.ag).dedup
  { tree := c.T.erase c.ε fun y => labs.idxOf y
    agents := labs.map fun y => ags.idxOf (c.ag y)
    group := ags.map fun i => decide (i ∈ c.G)
    pos := c.p.erase
    fwd := c.fwd }

theorem skelConfig_finite (A L H : ℕ) {P : Set ℚ} (hP : P.Finite) :
    {sc : SkelConfig | sc.tree.Box A L P H ∧ (sc.agents.length ≤ L ∧ ∀ x ∈ sc.agents, x < L) ∧
      sc.group.length ≤ L ∧ (sc.pos.length ≤ H ∧ ∀ x ∈ sc.pos, x < A)}.Finite := by
  have h1 := Skel.box_finite A L hP H
  have h2 := finite_bounded_lists L L
  have h3 := List.finite_length_le Bool L
  have h4 := finite_bounded_lists H A
  refine (((((h1.prod h2).prod h3).prod h4).prod (Set.finite_univ (α := Bool))).image
    fun x => SkelConfig.mk x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2).subset ?_
  rintro ⟨t, ag, g, pos, f⟩ ⟨ht, hag, hg, hpos⟩
  exact ⟨((((t, ag), g), pos), f), ⟨⟨⟨⟨ht, hag⟩, hg⟩, hpos⟩, trivial⟩, rfl⟩

/-- **Finitely many essentially different re-descriptions.**  The contracted orbit of a
configuration without nodes with a single successor has only finitely many members up to
renaming labels, agents, outcomes (keeping their membership in the event) and actions -/
theorem corbit_erase_finite (c : Config ℚ) (hc : c.T.NoUnary) :
    (Config.erase '' corbit c).Finite := by
  obtain ⟨K, hK⟩ := c.T.exists_CD
  obtain ⟨D, hD0, hD⟩ := c.T.exists_PD
  obtain ⟨M, hM1, hM⟩ := c.T.exists_MB
  obtain ⟨N₀, hN₀⟩ := c.T.exists_AB
  obtain ⟨N, hN, hN1⟩ : ∃ N, c.T.AB N ∧ 1 ≤ N := ⟨N₀ + 1, hN₀.mono (Nat.le_succ _), Nat.succ_pos _⟩
  obtain ⟨A, hA⟩ : ∃ A, A = max N (c.T.psi + 1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = c.T.psi + K + c.T.mu := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (A + 1) ^ (H + 1) := ⟨_, rfl⟩
  refine (skelConfig_finite A L H (gridSet_finite hD0 M)).subset ?_
  rintro _ ⟨c', hc', rfl⟩
  have hb := CDeriv.cbounds hc' hM1 hN1
    (⟨⟨hK, hD, hM, le_rfl⟩, le_rfl, hN, hc⟩ : CBounds c K D M c.T.psi c.T.mu N)
  have hh : c'.T.height ≤ H := by
    have := c'.T.height_le K hb.ns hb.base.cd
    have := hb.base.psi
    have := hb.mu
    omega
  have har : c'.T.Ar A := by
    rw [hA]
    exact (c'.T.Ar_of_AB N hb.ab).mono (max_le_max le_rfl (Nat.add_le_add_right hb.base.psi 1))
  have hsize : c'.T.size ≤ L := by
    rw [hL]
    exact (c'.T.size_le A har).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.add_le_add_right hh 1))
  have hlab : c'.T.labels.dedup.length ≤ L :=
    (List.dedup_sublist _).length_le.trans ((c'.T.labels_length_le).trans hsize)
  have hags : ((c'.T.labels.dedup).map c'.ag).dedup.length ≤ L :=
    (List.dedup_sublist _).length_le.trans (by rw [List.length_map]; exact hlab)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact c'.T.erase_box c'.ε _ A L D M H hh har
      (fun y hy => lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_dedup.2 hy)) hlab)
      hb.base.pd hb.base.mb
  · show ((c'.T.labels.dedup).map _).length ≤ L
    rw [List.length_map]
    exact hlab
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem
      (List.mem_dedup.2 (List.mem_map_of_mem hy))) hags
  · show (((c'.T.labels.dedup).map c'.ag).dedup.map _).length ≤ L
    rw [List.length_map]
    exact hags
  · exact (Path.erase_length_le c'.p).trans hh
  · exact Path.erase_lt c'.p har

/-! ### Variant 10 under the convention -/

/-- variant 10 satisfies the convention's (PAM): delete, then contract -/
theorem odrsuw_h_PAMc : (odrsuw_h K).PAMc := RF.PAMc_of (odrsuw_h_PAM hasMax) (odrsuw_h_IST hasMax)

/-- variant 10 satisfies the convention's (CAM) -/
theorem odrsuw_h_CAMc : (odrsuw_h K).CAMc := RF.CAMc_of (odrsuw_h_CAM hasMax) (odrsuw_h_IST hasMax)

end Responsibility
