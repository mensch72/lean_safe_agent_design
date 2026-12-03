import Responsibility.Results.OrbitE
import Responsibility.Results.GapsBIZP1

/-!
# Orbit 10F: an orbit bound with a branching ambiguity node; (ICPs), (INA)

The upper bounds of agent B (`Results/OrbitB_K.lean`) need every ambiguity node to have at most
one successor (`GTree.ambLe1`), since the (IAT) moves read backwards merge the copies below an
ambiguity node and can turn an information set of the group into a complete-information node.
This file allows one ambiguity node with several successors at the root (below nodes with one
successor), provided one of its successors is *inert* (`inert`): below nodes with one successor,
an outcome.  Then neither (IATdec) nor (IATchn) read backwards applies at the root ambiguity node
(they need all successors to be copies of a decision node, resp. of a chance node), it cannot be
pulled up (only nodes with one successor are above it), and below it every ambiguity node has at
most one successor.  The class `rootA` is kept by every orbit move (`Ctx.rootA_fwd`,
`Ctx.rootA_bwd`, `TIso.rootA_eq`, and `Reindex.rootA_iff` for the re-indexing moves), the label
counts behave as under `ambLe1` (`Ctx.count_le_R`, `Ctx.count_ge_R`), and agent B's argument goes
through: `odrsuw_h_val_le_odrsuw_i_R` (variant 10 below variant 8 when no label of the group with two
actions occurs once), `odrsuw_h_Rb_eq_odrsuw_of_card_R`, `odrspuw_h_Rb_le_odrsuw_of_card_R`.

Failures (all with the group `{i}` owning one node `d` with three actions, `Results/OrbitE.lean`;
`0` on the class, at least `1` where the two copies of `d` merge):
* (ICPs) ✗: `amb[d, o]` against `amb[d, d, o]` (the clone makes `d` an information set of two
  nodes; the outcome `o` is an inert successor).  Not an artefact of index shapes.
* (INA) ✗: `amb[amb[d, d], o]` against `amb[d, d, o]`: in the nested tree the inner
  ambiguity node merges the two copies of `d` ((IATdec) backwards); after (INA) the harmless
  possibility is a successor of the merged node, which stays inert.  Not an artefact.

Round 7 (re-indexing is an orbit move, `EqStep.reidx`): the earlier version of the class also
counted a chance node with at least two successors of shape other than `.opt _` as inert.  That
is not kept by re-indexing (a coin of shape `.fin 1` becomes one of shape `.opt (.fin 0)`, to
which (IATchn) applies), so it was dropped, and with it the witnesses of (IZP1′)/(IZP′), (INP)
and (Reindex), whose low values were computed on the class:
* (Reindex) now holds by construction (`odrsuw_h_Reindex`, `odrspuw_h_Reindex`); the old witness was an
  artefact of the index shapes.
* (INP): the two equal coins of shape `.sum _ _` of the old witness can be re-indexed to shape
  `.opt _`, after which (IATchn) read backwards merges them, so the witness is not expected to
  separate any more (not formalised); (INP) is open.
* (IZP1′), (IZP′): the two coins of the old witness have different numbers of successors and do
  not merge even after re-indexing, but the class that showed the low value is gone; open.
The high values (`highN`, `highZ`, both at least `1`) remain.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitF

open OrbitB

variable {S S' : Sig} {O : Type}

/-! ### Inert successors and the class -/

/-- below nodes with one successor, an outcome.  (Before re-indexing became an orbit move, a
chance node with at least two successors of shape other than `.opt _` was inert as well; a
re-indexing turns it into one of shape `.opt _`, to which (IATchn) applies.) -/
def inert : GTree S O ℚ → Bool
  | .outcome _ => true
  | .decision y child =>
      decide ((S.act y).elems.length ≤ 1) && (S.act y).elems.all fun a => inert (child a)
  | .ambiguity ι child => decide (ι.elems.length ≤ 1) && ι.elems.all fun i => inert (child i)
  | .chance ι _ child => decide (ι.elems.length ≤ 1) && ι.elems.all fun i => inert (child i)

/-- the class: below nodes with one successor, either every ambiguity node has at most one
successor, or the node is an ambiguity node all of whose successors have that property and one of
which is inert -/
def rootA : GTree S O ℚ → Bool
  | .outcome _ => true
  | .decision y child => ((S.act y).elems.all fun a => rootA (child a)) &&
      (decide ((S.act y).elems.length ≤ 1) || (S.act y).elems.all fun a => (child a).ambLe1)
  | .ambiguity ι child => (decide (ι.elems.length ≤ 1) && ι.elems.all fun i => rootA (child i)) ||
      ((ι.elems.all fun i => (child i).ambLe1) && ι.elems.any fun i => inert (child i))
  | .chance ι _ child => (ι.elems.all fun i => rootA (child i)) &&
      (decide (ι.elems.length ≤ 1) || ι.elems.all fun i => (child i).ambLe1)

section iff
variable {y : S.Y} {ι : Ix}

theorem inert_decision {child : S.Act y → GTree S O ℚ} :
    inert (.decision y child) = true ↔ (S.act y).elems.length ≤ 1 ∧ ∀ a, inert (child a) = true := by
  simp [inert, Ix.mem_elems]

theorem inert_ambiguity {child : ι.T → GTree S O ℚ} :
    inert (.ambiguity ι child) = true ↔ ι.elems.length ≤ 1 ∧ ∀ i, inert (child i) = true := by
  simp [inert, Ix.mem_elems]

theorem inert_chance {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ} :
    inert (.chance ι p child) = true ↔ ι.elems.length ≤ 1 ∧ ∀ i, inert (child i) = true := by
  simp [inert, Ix.mem_elems]

theorem rootA_decision {child : S.Act y → GTree S O ℚ} :
    rootA (.decision y child) = true ↔ (∀ a, rootA (child a) = true) ∧
      ((S.act y).elems.length ≤ 1 ∨ ∀ a, (child a).ambLe1 = true) := by
  simp [rootA, Ix.mem_elems]

theorem rootA_ambiguity {child : ι.T → GTree S O ℚ} :
    rootA (.ambiguity ι child) = true ↔ (ι.elems.length ≤ 1 ∧ ∀ i, rootA (child i) = true) ∨
      ((∀ i, (child i).ambLe1 = true) ∧ ∃ i, inert (child i) = true) := by
  simp [rootA, Ix.mem_elems]

theorem rootA_chance {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ} :
    rootA (.chance ι p child) = true ↔ (∀ i, rootA (child i) = true) ∧
      (ι.elems.length ≤ 1 ∨ ∀ i, (child i).ambLe1 = true) := by
  simp [rootA, Ix.mem_elems]

end iff

theorem ambLe1_of_inert : ∀ {t : GTree S O ℚ}, inert t = true → t.ambLe1 = true
  | .outcome _, _ => rfl
  | .decision _ _, h => ambLe1_decision.2 fun a => ambLe1_of_inert ((inert_decision.1 h).2 a)
  | .ambiguity _ _, h => ambLe1_ambiguity.2
      ⟨(inert_ambiguity.1 h).1, fun i => ambLe1_of_inert ((inert_ambiguity.1 h).2 i)⟩
  | .chance _ _ _, h => ambLe1_chance.2 fun i => ambLe1_of_inert ((inert_chance.1 h).2 i)

theorem rootA_of_ambLe1 : ∀ {t : GTree S O ℚ}, t.ambLe1 = true → rootA t = true
  | .outcome _, _ => rfl
  | .decision _ _, h => rootA_decision.2
      ⟨fun a => rootA_of_ambLe1 (ambLe1_decision.1 h a), Or.inr (ambLe1_decision.1 h)⟩
  | .ambiguity _ _, h => rootA_ambiguity.2 (Or.inl
      ⟨(ambLe1_ambiguity.1 h).1, fun i => rootA_of_ambLe1 ((ambLe1_ambiguity.1 h).2 i)⟩)
  | .chance _ _ _, h => rootA_chance.2
      ⟨fun i => rootA_of_ambLe1 (ambLe1_chance.1 h i), Or.inr (ambLe1_chance.1 h)⟩

theorem rootA_dec_child {y : S.Y} {child : S.Act y → GTree S O ℚ}
    (h : rootA (.decision y child) = true) (a : S.Act y) : rootA (child a) = true :=
  (rootA_decision.1 h).1 a

theorem rootA_amb_child {ι : Ix} {child : ι.T → GTree S O ℚ}
    (h : rootA (.ambiguity ι child) = true) (i : ι.T) : rootA (child i) = true := by
  rcases rootA_ambiguity.1 h with ⟨_, h⟩ | ⟨h, _⟩
  · exact h i
  · exact rootA_of_ambLe1 (h i)

theorem rootA_chn_child {ι : Ix} {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ}
    (h : rootA (.chance ι p child) = true) (i : ι.T) : rootA (child i) = true :=
  (rootA_chance.1 h).1 i

/-- a decision node with two actions in the class has no branching ambiguity node -/
theorem ambLe1_of_rootA_dec {y : S.Y} {child : S.Act y → GTree S O ℚ}
    (h2 : 2 ≤ (S.act y).elems.length) (h : rootA (.decision y child) = true) :
    (GTree.decision y child).ambLe1 = true := by
  rcases (rootA_decision.1 h).2 with h1 | h1
  · omega
  · exact ambLe1_decision.2 h1

theorem ambLe1_of_rootA_chn {ι : Ix} {p : ι.T → ℚ} {child : ι.T → GTree S O ℚ}
    (h2 : 2 ≤ ι.elems.length) (h : rootA (.chance ι p child) = true) :
    (GTree.chance ι p child).ambLe1 = true := by
  rcases (rootA_chance.1 h).2 with h1 | h1
  · omega
  · exact ambLe1_chance.2 h1

theorem not_inert_dec {y : S.Y} {child : S.Act y → GTree S O ℚ}
    (h2 : 2 ≤ (S.act y).elems.length) : inert (.decision y child) ≠ true := fun h => by
  have := (inert_decision.1 h).1; omega

theorem not_inert_opt {ι : Ix} {p : (Ix.opt ι).T → ℚ} {child : (Ix.opt ι).T → GTree S O ℚ} :
    inert (.chance (.opt ι) p child) ≠ true := fun h => by
  have := (inert_chance.1 h).1; have := Ix.two_le_opt_length ι; omega

/-! ### Transport along derivations -/

section ctx
variable {φ : SigHom S S'} {L : GTree S O ℚ → GTree S' O ℚ → Type}

theorem len_act (φ : SigHom S S') (y : S.Y) :
    (S'.act (φ.f y)).elems.length = (S.act y).elems.length :=
  (Ix.length_elems_equiv (φ.e y)).symm

theorem Ctx.inert_fwd (hA : ∀ {t t'} (_ : L t t'), t.ambLe1 = true → t'.ambLe1 = true)
    (hL : ∀ {t t'} (_ : L t t'), inert t = true → inert t' = true) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), inert T = true → inert T' = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y _ _ h, hT => by
      rw [inert_decision] at hT ⊢
      exact ⟨(len_act φ y).trans_le hT.1, fun b => Ctx.inert_fwd hA hL (h b) (hT.2 _)⟩
  | _, _, .ambiguity _ h, hT => by
      rw [inert_ambiguity] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.inert_fwd hA hL (h i) (hT.2 i)⟩
  | _, _, .chance _ _ h, hT => by
      rw [inert_chance] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.inert_fwd hA hL (h i) (hT.2 i)⟩

theorem Ctx.inert_bwd (hA : ∀ {t t'} (_ : L t t'), t'.ambLe1 = true → t.ambLe1 = true)
    (hL : ∀ {t t'} (_ : L t t'), inert t' = true → inert t = true) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), inert T' = true → inert T = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y _ _ h, hT => by
      rw [inert_decision] at hT ⊢
      refine ⟨(len_act φ y).symm.trans_le hT.1, fun a => ?_⟩
      have := Ctx.inert_bwd hA hL (h (φ.act a)) (hT.2 _)
      rwa [SigHom.actBack_act] at this
  | _, _, .ambiguity _ h, hT => by
      rw [inert_ambiguity] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.inert_bwd hA hL (h i) (hT.2 i)⟩
  | _, _, .chance _ _ h, hT => by
      rw [inert_chance] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.inert_bwd hA hL (h i) (hT.2 i)⟩

theorem Ctx.rootA_fwd (hA : ∀ {t t'} (_ : L t t'), t.ambLe1 = true → t'.ambLe1 = true)
    (hI : ∀ {t t'} (_ : L t t'), inert t = true → inert t' = true)
    (hR : ∀ {t t'} (_ : L t t'), rootA t = true → rootA t' = true) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), rootA T = true → rootA T' = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hR l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y _ _ h, hT => by
      rw [rootA_decision] at hT ⊢
      refine ⟨fun b => Ctx.rootA_fwd hA hI hR (h b) (hT.1 _), ?_⟩
      rcases hT.2 with h1 | h1
      · exact Or.inl ((len_act φ y).trans_le h1)
      · exact Or.inr fun b => Ctx.ambLe1_fwd hA (h b) (h1 _)
  | _, _, .ambiguity _ h, hT => by
      rw [rootA_ambiguity] at hT ⊢
      rcases hT with ⟨h1, h2⟩ | ⟨h1, k, h2⟩
      · exact Or.inl ⟨h1, fun i => Ctx.rootA_fwd hA hI hR (h i) (h2 i)⟩
      · exact Or.inr ⟨fun i => Ctx.ambLe1_fwd hA (h i) (h1 i), k, Ctx.inert_fwd hA hI (h k) h2⟩
  | _, _, .chance _ _ h, hT => by
      rw [rootA_chance] at hT ⊢
      refine ⟨fun i => Ctx.rootA_fwd hA hI hR (h i) (hT.1 i), ?_⟩
      rcases hT.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr fun i => Ctx.ambLe1_fwd hA (h i) (h1 i)

theorem Ctx.rootA_bwd (hA : ∀ {t t'} (_ : L t t'), t'.ambLe1 = true → t.ambLe1 = true)
    (hI : ∀ {t t'} (_ : L t t'), inert t' = true → inert t = true)
    (hR : ∀ {t t'} (_ : L t t'), rootA t' = true → rootA t = true) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), rootA T' = true → rootA T = true
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, h => hR l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y _ _ h, hT => by
      rw [rootA_decision] at hT ⊢
      refine ⟨fun a => ?_, ?_⟩
      · have := Ctx.rootA_bwd hA hI hR (h (φ.act a)) (hT.1 _)
        rwa [SigHom.actBack_act] at this
      · rcases hT.2 with h1 | h1
        · exact Or.inl ((len_act φ y).symm.trans_le h1)
        · refine Or.inr fun a => ?_
          have := Ctx.ambLe1_bwd hA (h (φ.act a)) (h1 _)
          rwa [SigHom.actBack_act] at this
  | _, _, .ambiguity _ h, hT => by
      rw [rootA_ambiguity] at hT ⊢
      rcases hT with ⟨h1, h2⟩ | ⟨h1, k, h2⟩
      · exact Or.inl ⟨h1, fun i => Ctx.rootA_bwd hA hI hR (h i) (h2 i)⟩
      · exact Or.inr ⟨fun i => Ctx.ambLe1_bwd hA (h i) (h1 i), k, Ctx.inert_bwd hA hI (h k) h2⟩
  | _, _, .chance _ _ h, hT => by
      rw [rootA_chance] at hT ⊢
      refine ⟨fun i => Ctx.rootA_bwd hA hI hR (h i) (hT.1 i), ?_⟩
      rcases hT.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr fun i => Ctx.ambLe1_bwd hA (h i) (h1 i)

open ForwardF in
/-- counts do not increase along a derivation whose local rewrites in the class do not increase
them -/
theorem Ctx.count_le_R (z : S.Y) (z' : S'.Y) (hφ : ∀ y, φ.f y = z' → y = z)
    (hL : ∀ {t t'} (_ : L t t'), rootA t = true → t'.countLabel z' ≤ t.countLabel z) :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), rootA T = true →
      T'.countLabel z' ≤ T.countLabel z
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hT => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : φ.f y = z'
        · rw [_root_.if_pos hy, _root_.if_pos (hφ y hy)]
        · rw [_root_.if_neg hy]; exact Nat.zero_le _
      · refine (sum_le_sum_map _ fun b => Ctx.count_le_R z z' hφ hL (h b)
          (rootA_dec_child hT _)).trans (le_of_eq ?_)
        exact Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)
  | _, _, .ambiguity _ h, hT => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_le_R z z' hφ hL (h i) (rootA_amb_child hT i)
  | _, _, .chance _ _ h, hT => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_le_R z z' hφ hL (h i) (rootA_chn_child hT i)

open ForwardF in
/-- counts do not decrease along a derivation whose local rewrites in the class do not decrease
them -/
theorem Ctx.count_ge_R (z : S.Y) (z' : S'.Y) (hφ : φ.f z = z')
    (hL : ∀ {t t'} (_ : L t t'), rootA t' = true → t.countLabel z ≤ t'.countLabel z') :
    ∀ {T : GTree S O ℚ} {T' : GTree S' O ℚ} (_ : Ctx φ L T T'), rootA T' = true →
      T.countLabel z ≤ T'.countLabel z'
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, h => hL l h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hT => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : y = z
        · subst hy; rw [_root_.if_pos rfl, _root_.if_pos hφ]
        · rw [_root_.if_neg hy]; exact Nat.zero_le _
      · refine (le_of_eq ?_).trans (sum_le_sum_map _ fun b => Ctx.count_ge_R z z' hφ hL (h b)
          (rootA_dec_child hT _))
        exact (Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)).symm
  | _, _, .ambiguity _ h, hT => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_ge_R z z' hφ hL (h i) (rootA_amb_child hT i)
  | _, _, .chance _ _ h, hT => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_ge_R z z' hφ hL (h i) (rootA_chn_child hT i)

end ctx

/-! ### The local rewrites -/

section locals
variable {y' : S.Y} {ι κ : Ix}

theorem IND.inert_fwd {t t'} (l : IND (O := O) y' ι t t') : inert t = true → inert t' = true := by
  cases l with
  | merge child' other => exact fun h => absurd h (not_inert_dec (Ix.two_le_opt_length ι))

theorem IND.inert_bwd {t t'} (l : IND (O := O) y' ι t t') : inert t' = true → inert t = true := by
  cases l with
  | merge child' other => exact fun h => absurd h (not_inert_dec (Ix.two_le_sum_length _ _))

theorem IND.rootA_fwd {t t'} (l : IND (O := O) y' ι t t') : rootA t = true → rootA t' = true := by
  have e := IND.ambLe1_iff l
  cases l with
  | merge child' other =>
    intro h
    exact rootA_of_ambLe1 (e.trans (ambLe1_of_rootA_dec (Ix.two_le_opt_length ι) h))

theorem IND.rootA_bwd {t t'} (l : IND (O := O) y' ι t t') : rootA t' = true → rootA t = true := by
  have e := IND.ambLe1_iff l
  cases l with
  | merge child' other =>
    intro h
    exact rootA_of_ambLe1 (e.symm.trans (ambLe1_of_rootA_dec (Ix.two_le_sum_length _ _) h))

theorem IND.ambLe1_src {t t'} (l : IND (O := O) y' ι t t') (h : rootA t = true) : t.ambLe1 = true := by
  cases l with
  | merge child' other => exact ambLe1_of_rootA_dec (Ix.two_le_opt_length ι) h

theorem IATdec.inert_fwd {t t'} (l : IATdec (S := S) (O := O) ι κ t t') :
    inert t = true → inert t' = true := by
  cases l with
  | pull inner other => exact fun h => absurd h (not_inert_dec (Ix.two_le_opt_length ι))

theorem IATdec.inert_bwd {t t'} (l : IATdec (S := S) (O := O) ι κ t t') :
    inert t' = true → inert t = true := by
  cases l with
  | pull inner other =>
    intro h
    exact absurd ((inert_ambiguity.1 h).2 κ.default) (not_inert_dec (Ix.two_le_opt_length ι))

theorem IATdec.ambLe1_src {t t'} (l : IATdec (S := S) (O := O) ι κ t t') (h : rootA t = true) :
    t.ambLe1 = true := by
  cases l with
  | pull inner other => exact ambLe1_of_rootA_dec (Ix.two_le_opt_length ι) h

theorem IATdec.ambLe1_tgt {t t'} (l : IATdec (S := S) (O := O) ι κ t t') (h : rootA t' = true) :
    t'.ambLe1 = true := by
  cases l with
  | pull inner other =>
    rcases rootA_ambiguity.1 h with ⟨h1, h2⟩ | ⟨_, k, h2⟩
    · exact ambLe1_ambiguity.2 ⟨h1, fun k => ambLe1_of_rootA_dec (Ix.two_le_opt_length ι) (h2 k)⟩
    · exact absurd h2 (not_inert_dec (Ix.two_le_opt_length ι))

theorem IATdec.rootA_fwd {t t'} (l : IATdec (S := S) (O := O) ι κ t t') :
    rootA t = true → rootA t' = true := fun h =>
  rootA_of_ambLe1 ((IATdec.ambLe1_iff l).trans (IATdec.ambLe1_src l h))

theorem IATdec.rootA_bwd {t t'} (l : IATdec (S := S) (O := O) ι κ t t') :
    rootA t' = true → rootA t = true := fun h =>
  rootA_of_ambLe1 ((IATdec.ambLe1_iff l).symm.trans (IATdec.ambLe1_tgt l h))

theorem IATchn.inert_fwd {t t'} (l : IATchn (S := S) (O := O) t t') :
    inert t = true → inert t' = true := by
  cases l with
  | pull ι κ p inner other => exact fun h => absurd h not_inert_opt

theorem IATchn.inert_bwd {t t'} (l : IATchn (S := S) (O := O) t t') :
    inert t' = true → inert t = true := by
  cases l with
  | pull ι κ p inner other =>
    intro h
    exact absurd ((inert_ambiguity.1 h).2 κ.default) not_inert_opt

theorem IATchn.ambLe1_src {t t'} (l : IATchn (S := S) (O := O) t t') (h : rootA t = true) :
    t.ambLe1 = true := by
  cases l with
  | pull ι κ p inner other => exact ambLe1_of_rootA_chn (Ix.two_le_opt_length ι) h

theorem IATchn.ambLe1_tgt {t t'} (l : IATchn (S := S) (O := O) t t') (h : rootA t' = true) :
    t'.ambLe1 = true := by
  cases l with
  | pull ι κ p inner other =>
    rcases rootA_ambiguity.1 h with ⟨h1, h2⟩ | ⟨_, k, h2⟩
    · exact ambLe1_ambiguity.2 ⟨h1, fun k => ambLe1_of_rootA_chn (Ix.two_le_opt_length ι) (h2 k)⟩
    · exact absurd h2 not_inert_opt

theorem IATchn.rootA_fwd {t t'} (l : IATchn (S := S) (O := O) t t') :
    rootA t = true → rootA t' = true := fun h =>
  rootA_of_ambLe1 ((IATchn.ambLe1_iff l).trans (IATchn.ambLe1_src l h))

theorem IATchn.rootA_bwd {t t'} (l : IATchn (S := S) (O := O) t t') :
    rootA t' = true → rootA t = true := fun h =>
  rootA_of_ambLe1 ((IATchn.ambLe1_iff l).symm.trans (IATchn.ambLe1_tgt l h))

theorem fin0_length : (Ix.fin 0).elems.length ≤ 1 := by simp [Ix.elems]

theorem IST.inert_fwd {t t' : GTree S O ℚ} (l : IST t t') : inert t = true → inert t' = true := by
  cases l with
  | amb t => exact fun h => (inert_ambiguity.1 h).2 0
  | chn p t => exact fun h => (inert_chance.1 h).2 0
  | dec y hy child => exact fun h => (inert_decision.1 h).2 _

theorem IST.inert_bwd {t t' : GTree S O ℚ} (l : IST t t') : inert t' = true → inert t = true := by
  cases l with
  | amb t => exact fun h => inert_ambiguity.2 ⟨fin0_length, fun _ => h⟩
  | chn p t => exact fun h => inert_chance.2 ⟨fin0_length, fun _ => h⟩
  | dec y hy child =>
    intro h
    refine inert_decision.2 ⟨Ix.length_le_one_of_subsingleton hy, fun a => ?_⟩
    rwa [hy a (S.act y).default]

theorem IST.rootA_fwd {t t' : GTree S O ℚ} (l : IST t t') : rootA t = true → rootA t' = true := by
  cases l with
  | amb t => exact fun h => rootA_amb_child h 0
  | chn p t => exact fun h => rootA_chn_child h 0
  | dec y hy child => exact fun h => rootA_dec_child h _

theorem IST.rootA_bwd {t t' : GTree S O ℚ} (l : IST t t') : rootA t' = true → rootA t = true := by
  cases l with
  | amb t => exact fun h => rootA_ambiguity.2 (Or.inl ⟨fin0_length, fun _ => h⟩)
  | chn p t => exact fun h => rootA_chance.2 ⟨fun _ => h, Or.inl fin0_length⟩
  | dec y hy child =>
    intro h
    refine rootA_decision.2 ⟨fun a => ?_, Or.inl (Ix.length_le_one_of_subsingleton hy)⟩
    rwa [hy a (S.act y).default]

theorem Reindex.inert_iff {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    inert t' = true ↔ inert t = true := by
  cases l with
  | amb ι ι' e child =>
    rw [inert_ambiguity, inert_ambiguity, Ix.length_elems_equiv e]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => inert (child i) = true))
  | chn ι ι' e p child =>
    rw [inert_chance, inert_chance, Ix.length_elems_equiv e]
    exact and_congr Iff.rfl (reidx_forall_iff e (P := fun i => inert (child i) = true))

theorem Reindex.rootA_iff {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    rootA t' = true ↔ rootA t = true := by
  cases l with
  | amb ι ι' e child =>
    rw [rootA_ambiguity, rootA_ambiguity, Ix.length_elems_equiv e]
    refine or_congr (and_congr Iff.rfl (reidx_forall_iff e (P := fun i => rootA (child i) = true)))
      (and_congr (reidx_forall_iff e (P := fun i => (child i).ambLe1 = true)) ?_)
    exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by rwa [e.apply_symm_apply]⟩⟩
  | chn ι ι' e p child =>
    rw [rootA_chance, rootA_chance, Ix.length_elems_equiv e]
    exact and_congr (reidx_forall_iff e (P := fun i => rootA (child i) = true))
      (or_congr Iff.rfl (reidx_forall_iff e (P := fun i => (child i).ambLe1 = true)))

theorem Reindex.inert_fwd {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    inert t = true → inert t' = true := (Reindex.inert_iff l).2
theorem Reindex.inert_bwd {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    inert t' = true → inert t = true := (Reindex.inert_iff l).1
theorem Reindex.rootA_fwd {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    rootA t = true → rootA t' = true := (Reindex.rootA_iff l).2
theorem Reindex.rootA_bwd {t t'} (l : Reindex (S := S) (O := O) (K := ℚ) t t') :
    rootA t' = true → rootA t = true := (Reindex.rootA_iff l).1

end locals

/-! ### Along renamings -/

section tiso
variable {O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem _root_.Responsibility.TIso.inert_eq : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t'),
    inert t' = inert t
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      apply Bool.eq_iff_iff.2
      rw [inert_decision, inert_decision, len_act φ y]
      refine and_congr Iff.rfl ⟨fun hc a => ?_, fun hc b => ?_⟩
      · have := hc (φ.act a)
        rw [TIso.inert_eq (h (φ.act a)), SigHom.actBack_act] at this
        exact this
      · rw [TIso.inert_eq (h b)]; exact hc _
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      apply Bool.eq_iff_iff.2
      rw [inert_ambiguity, inert_ambiguity]
      exact and_congr Iff.rfl (forall_congr' fun i => by rw [TIso.inert_eq (h i)])
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      apply Bool.eq_iff_iff.2
      rw [inert_chance, inert_chance]
      exact and_congr Iff.rfl (forall_congr' fun i => by rw [TIso.inert_eq (h i)])

theorem _root_.Responsibility.TIso.rootA_eq : ∀ {t : GTree S O ℚ} {t' : GTree S' O' ℚ} (_ : TIso φ g t t'),
    rootA t' = rootA t
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      apply Bool.eq_iff_iff.2
      rw [rootA_decision, rootA_decision, len_act φ y]
      refine and_congr ⟨fun hc a => ?_, fun hc b => ?_⟩ (or_congr Iff.rfl ⟨fun hc a => ?_, fun hc b => ?_⟩)
      · have := hc (φ.act a)
        rw [TIso.rootA_eq (h (φ.act a)), SigHom.actBack_act] at this
        exact this
      · rw [TIso.rootA_eq (h b)]; exact hc _
      · have := hc (φ.act a)
        rw [TIso.ambLe1_eq (h (φ.act a)), SigHom.actBack_act] at this
        exact this
      · rw [TIso.ambLe1_eq (h b)]; exact hc _
  | _, _, @TIso.ambiguity _ _ _ _ _ _ _ ι child child' h => by
      apply Bool.eq_iff_iff.2
      rw [rootA_ambiguity, rootA_ambiguity]
      refine or_congr (and_congr Iff.rfl (forall_congr' fun i => by rw [TIso.rootA_eq (h i)]))
        (and_congr (forall_congr' fun i => by rw [TIso.ambLe1_eq (h i)])
          (exists_congr fun i => by rw [TIso.inert_eq (h i)]))
  | _, _, @TIso.chance _ _ _ _ _ _ _ ι p child child' h => by
      apply Bool.eq_iff_iff.2
      rw [rootA_chance, rootA_chance]
      exact and_congr (forall_congr' fun i => by rw [TIso.rootA_eq (h i)])
        (or_congr Iff.rfl (forall_congr' fun i => by rw [TIso.ambLe1_eq (h i)]))

end tiso


/-! ### The orbit bound -/

/-- the class of configurations: well formed, in `rootA`, no complete-information label of the
group with at least two actions, value of variant 8 at most `v` -/
structure InvR (c : Config ℚ) (v : ℚ) : Prop where
  wf : c.T.WF
  ra : rootA c.T = true
  kc : KC c.ag c.G c.T
  val : c.val (odrsuw_i ℚ) ≤ v

theorem EqStep.invR_fwd {c c' : Config ℚ} (h : EqStep c c') {v : ℚ} (hc : InvR c v) : InvR c' v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    refine ⟨hc.wf, hc.ra, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_Rb_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p).symm
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_Rf_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p).symm
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    refine ⟨hc.wf, hc.ra, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).1
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).2
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_opt_length ι) c1
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IND.ambLe1_iff l).trans h)
      (fun l => IND.inert_fwd l) (fun l => IND.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).1 hq) hc.val⟩
    rintro (_ | x) hx hl
    · exact absurd hx hout
    · have h1 : x ≠ none := by rintro rfl; exact hout hx
      have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
      have e : T'.countLabel (some x) = T.countLabel x :=
        le_antisymm (Ctx.count_le_R x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.ra)
          (Ctx.count_ge_R x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hra')
      rw [e]; exact hc.kc x hx hl
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_opt_length ι) c1
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IND.ambLe1_iff l).trans h)
      (fun l => IND.inert_fwd l) (fun l => IND.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).2 hq hql) hc.val⟩
    rintro (_ | x) hx hl
    · exact absurd hx hout
    · have h1 : x ≠ none := by rintro rfl; exact hout hx
      have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
      have e : T'.countLabel (some x) = T.countLabel x :=
        le_antisymm (Ctx.count_le_R x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.ra)
          (Ctx.count_ge_R x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hra')
      rw [e]; exact hc.kc x hx hl
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IATdec.ambLe1_iff l).trans h)
      (fun l => IATdec.inert_fwd l) (fun l => IATdec.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl (IATdec.ambLe1_src l ht)) z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATdec.count_eq l (Or.inr (IATdec.ambLe1_tgt l ht)) z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IATdec.ambLe1_iff l).trans h)
      (fun l => IATdec.inert_fwd l) (fun l => IATdec.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl (IATdec.ambLe1_src l ht)) z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATdec.count_eq l (Or.inr (IATdec.ambLe1_tgt l ht)) z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IATchn.ambLe1_iff l).trans h)
      (fun l => IATchn.inert_fwd l) (fun l => IATchn.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl (IATchn.ambLe1_src l ht)) z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATchn.count_eq l (Or.inr (IATchn.ambLe1_tgt l ht)) z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (Reindex.ambLe1_iff l).trans h)
      (fun l => Reindex.inert_fwd l) (fun l => Reindex.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (Reindex.count_eq' l z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (Reindex.count_eq' l z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (IATchn.ambLe1_iff l).trans h)
      (fun l => IATchn.inert_fwd l) (fun l => IATchn.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl (IATchn.ambLe1_src l ht)) z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATchn.count_eq l (Or.inr (IATchn.ambLe1_tgt l ht)) z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => (Reindex.ambLe1_iff l).trans h)
      (fun l => Reindex.inert_fwd l) (fun l => Reindex.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (Reindex.count_eq' l z).le) h hc.ra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (Reindex.count_eq' l z).ge) h hra')
    rw [e]; exact hc.kc z hz hl
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => IST.ambLe1_fwd l h)
      (fun l => IST.inert_fwd l) (fun l => IST.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).1 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.ra)
        (Ctx.count_ge_R z z rfl (fun l _ => IST.count_ge l hl) h hra')
    rw [e]; exact hc.kc z hz hl
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hra' : rootA T' = true := Ctx.rootA_fwd (fun l h => IST.ambLe1_fwd l h)
      (fun l => IST.inert_fwd l) (fun l => IST.rootA_fwd l) h hc.ra
    refine ⟨hT', hra', fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).2 hq) hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.ra)
        (Ctx.count_ge_R z z rfl (fun l _ => IST.count_ge l hl) h hra')
    rw [e]; exact hc.kc z hz hl
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, (TIso.rootA_eq h).trans hc.ra, KC.tiso_fwd hf hag h hc.kc,
      le_of_eq_of_le (val_iso (odrsuw_i ℚ) odrsuw_i_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b)
        hc.val⟩

theorem EqStep.invR_bwd {c c' : Config ℚ} (h : EqStep c c') {v : ℚ} (hc : InvR c' v) : InvR c v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    refine ⟨hc.wf, hc.ra, KC.congr hm' hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_Rb_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p)
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_Rf_eq_of_labels odrsuw_ownOnly ag ag' T ε
        (labelsOf_congr hm) p)
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    refine ⟨hc.wf, hc.ra, KC.congr hm hc.kc, le_of_eq_of_le ?_ hc.val⟩
    cases b
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).1.symm
    · exact ((odrsuw (ownerInfos ℚ)).labelClosure_IGC odrsuw_ownOnly S ag T hT ε G i i' hi hi' p).2.symm
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_sum_length _ _) c3
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h)
      (fun l => IND.inert_bwd l) (fun l => IND.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).1 hq).symm hc.val⟩
    intro x hx hl
    have h1 : x ≠ none := by rintro rfl; exact hout hx
    have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
    have e : T'.countLabel (some x) = T.countLabel x :=
      le_antisymm (Ctx.count_le_R x (some x) (fun y h => Option.some.inj h)
        (fun l _ => IND.count_some_le l x) h hra)
        (Ctx.count_ge_R x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.ra)
    rw [← e]; exact hc.kc (some x) hx hl
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hout : ag none ∉ G := hc.kc.not_mem_of_count (Ix.two_le_sum_length _ _) c3
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h)
      (fun l => IND.inert_bwd l) (fun l => IND.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, ?_, le_of_eq_of_le
      ((odrsuw_i_IND_out S y' ι ag hT hT' h ε hag hout c1 c2 c3 c4 c5 q).2 hq hql).symm hc.val⟩
    intro x hx hl
    have h1 : x ≠ none := by rintro rfl; exact hout hx
    have h2 : x ≠ some y' := by rintro rfl; exact hout (hag ▸ hx)
    have e : T'.countLabel (some x) = T.countLabel x :=
      le_antisymm (Ctx.count_le_R x (some x) (fun y h => Option.some.inj h)
        (fun l _ => IND.count_some_le l x) h hra)
        (Ctx.count_ge_R x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.ra)
    rw [← e]; exact hc.kc (some x) hx hl
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h)
      (fun l => IATdec.inert_bwd l) (fun l => IATdec.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl (IATdec.ambLe1_src l ht)) z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATdec.count_eq l (Or.inr (IATdec.ambLe1_tgt l ht)) z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h)
      (fun l => IATdec.inert_bwd l) (fun l => IATdec.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATdec odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATdec.count_eq l (Or.inl (IATdec.ambLe1_src l ht)) z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATdec.count_eq l (Or.inr (IATdec.ambLe1_tgt l ht)) z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h)
      (fun l => IATchn.inert_bwd l) (fun l => IATchn.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl (IATchn.ambLe1_src l ht)) z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATchn.count_eq l (Or.inr (IATchn.ambLe1_tgt l ht)) z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h)
      (fun l => Reindex.inert_bwd l) (fun l => Reindex.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (Reindex.count_eq' l z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (Reindex.count_eq' l z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h)
      (fun l => IATchn.inert_bwd l) (fun l => IATchn.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IATchn odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (IATchn.count_eq l (Or.inl (IATchn.ambLe1_src l ht)) z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (IATchn.count_eq l (Or.inr (IATchn.ambLe1_tgt l ht)) z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h)
      (fun l => Reindex.inert_bwd l) (fun l => Reindex.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_Reindex odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq).symm
        hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h)
          (fun l ht => (Reindex.count_eq' l z).le) h hra)
        (Ctx.count_ge_R z z rfl
          (fun l ht => (Reindex.count_eq' l z).ge) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => IST.ambLe1_bwd l h)
      (fun l => IST.inert_bwd l) (fun l => IST.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).1 hq).symm hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h) (fun l _ => IST.count_le l z) h hra)
        (Ctx.count_ge_R z z rfl (fun l _ => IST.count_ge l hl) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hra : rootA T = true := Ctx.rootA_bwd (fun l h => IST.ambLe1_bwd l h)
      (fun l => IST.inert_bwd l) (fun l => IST.rootA_bwd l) h hc.ra
    refine ⟨hT, hra, fun z hz hl => ?_, le_of_eq_of_le
      (((odrsuw (ownerInfos ℚ)).labelClosure_IST odrsuw_IST S ag hT hT' h ε G hcl q).2 hq).symm hc.val⟩
    have e : T'.countLabel z = T.countLabel z :=
      le_antisymm (Ctx.count_le_R z z (fun y h => h) (fun l _ => IST.count_le l z) h hra)
        (Ctx.count_ge_R z z rfl (fun l _ => IST.count_ge l hl) h hc.ra)
    rw [← e]; exact hc.kc z hz hl
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, (TIso.rootA_eq h).symm.trans hc.ra, KC.tiso_bwd hf hag h hc.kc,
      le_of_eq_of_le (val_iso (odrsuw_i ℚ) odrsuw_i_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b).symm
        hc.val⟩

theorem OrbitStep.invR {c c' : Config ℚ} (h : OrbitStep c c') {v : ℚ} (hc : InvR c v) :
    InvR c' v := by
  cases h with
  | eq h => exact EqStep.invR_fwd h hc
  | eq' h => exact EqStep.invR_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    refine ⟨hc.wf, hc.ra, fun y hy hl => hc.kc y (hH hy) hl, le_trans ?_ hc.val⟩
    cases b
    · exact (odrsuw (ownerInfos ℚ)).labelClosure_Rb_mono ag T ε hH p
    · exact (odrsuw (ownerInfos ℚ)).labelClosure_Rf_mono ag T ε hH p
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exfalso
    have hne : h.locals ≠ [] := fun he => by rw [he] at hl; simp at hl
    obtain ⟨l, hlm⟩ := List.exists_mem_of_ne_nil _ hne
    have hlab : CAM.label l.2.2 = y := by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hlm
      rw [hl, List.mem_singleton] at this; exact this
    have h2 := CAM.two_le l.2.2
    rw [hlab] at h2
    exact hc.kc y hy h2 c1
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exfalso
    have hne : h.locals ≠ [] := fun he => by rw [he] at hl; simp at hl
    obtain ⟨l, hlm⟩ := List.exists_mem_of_ne_nil _ hne
    have hlab : CAM.label l.2.2 = y := by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hlm
      rw [hl, List.mem_singleton] at this; exact this
    have h2 := CAM.two_le l.2.2
    rw [hlab] at h2
    exact hc.kc y hy h2 c1

theorem Deriv.invR {c c' : Config ℚ} (h : Deriv c c') {v : ℚ} (hc : InvR c v) : InvR c' v := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.invR hs ih

/-- **the orbit bound of the class**: the orbit of a configuration in `rootA` without
complete-information nodes of the group stays below variant 8 at the start -/
theorem orbitR_le {c c' : Config ℚ} (hwf : c.T.WF) (hra : rootA c.T = true)
    (hkc : KC c.ag c.G c.T) (hd : Deriv c c') : c'.val (odrsuw (ownerInfos ℚ)) ≤ c.val (odrsuw_i ℚ) :=
  (val_odrsuw_le_odrsuw_i c').trans (Deriv.invR hd ⟨hwf, hra, hkc, le_rfl⟩).val

theorem odrsuw_h_val_le_odrsuw_i_R {c : Config ℚ} (hwf : c.T.WF) (hra : rootA c.T = true)
    (hkc : KC c.ag c.G c.T) : c.val (odrsuw_h ℚ) ≤ c.val (odrsuw_i ℚ) := by
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]; exact orbitR_le hwf hra hkc hd

section api
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O)
  [DecidablePred ε] (G : Group I)

theorem odrsuw_h_Rb_le_odrsuw_i_R (hT : T.WF) (hra : rootA T = true) (hkc : KC ag G T) (p : Path T) :
    (odrsuw_h ℚ).Rb S ag T ε G p ≤ (odrsuw_i ℚ).Rb S ag T ε G p :=
  odrsuw_h_val_le_odrsuw_i_R (c := Config.mk S ag T ε G p false) hT hra hkc

/-- **on the class, a group with one information set gets variant 6's values from variant 10** -/
theorem odrsuw_h_Rb_eq_odrsuw_of_card_R (hT : T.WF) (hra : rootA T = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrsuw_h ℚ).Rb S ag T ε G p = (odrsuw (ownerInfos ℚ)).Rb S ag T ε G p := by
  refine le_antisymm ((odrsuw_h_Rb_le_odrsuw_i_R S ag T ε G hT hra hkc p).trans (le_of_eq ?_))
    (odrsuw_below_odrsuw_h (Config.mk S ag T ε G p false))
  exact (odrsuw (ownerInfos ℚ)).labelClosure_Rb_card odrsuw_ownOnly (odrsuw_tame _) ag T ε hc p

theorem odrspuw_h_Rb_le_odrsuw_of_card_R (hT : T.WF) (hra : rootA T = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    (odrspuw_h ℚ).Rb S ag T ε G p ≤ (odrsuw (ownerInfos ℚ)).Rb S ag T ε G p :=
  (odrspuw_h_le_odrsuw_h (Config.mk S ag T ε G p false) hT).trans
    (le_of_eq (odrsuw_h_Rb_eq_odrsuw_of_card_R S ag T ε G hT hra hkc hc p))

/-- variant 10 and 10h vanish where variant 6 does, on the class with one information set -/
theorem odrsuw_h_odrspuw_h_zero_R (hT : T.WF) (hra : rootA T = true) (hkc : KC ag G T)
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) (h0 : (odrsuw (ownerInfos ℚ)).Rb S ag T ε G p = 0)
    (h0h : (odrspuw (ownerInfos ℚ)).Rb S ag T ε G p = 0) :
    (odrsuw_h ℚ).Rb S ag T ε G p = 0 ∧ (odrspuw_h ℚ).Rb S ag T ε G p = 0 := by
  refine ⟨(odrsuw_h_Rb_eq_odrsuw_of_card_R S ag T ε G hT hra hkc hc p).trans h0, le_antisymm
    ((odrspuw_h_Rb_le_odrsuw_of_card_R S ag T ε G hT hra hkc hc p).trans (le_of_eq h0)) ?_⟩
  have := le_odrspuw_h_of_deriv (Deriv.refl (Config.mk S ag T ε G p false))
  rw [Config.val_mk_false, Config.val_mk_false, h0h] at this
  exact this

end api


/-! ### The examples -/

namespace Ex

open OrbitE

/-! #### Lower bounds: a complete-information `d` in the merged form of (IND) -/

/-- `d` with its actions `s1`, `b` in the inner node and `s2` in the outer node -/
def innerU0 : (B.act 0).T → GTree S1 (Fin 4) ℚ := ![.outcome 0, .outcome 2]
def Km0 : GTree D (Fin 4) ℚ :=
  .decision none fun j => Sum.elim (fun c => (innerU0 c).relabel ψ) (fun i => (otherU i).relabel ψ) j
def Ku0 : GTree S1 (Fin 4) ℚ := .decision none fun a => Option.elim a (.decision (some 0) innerU0) otherU

def isoD0 : TIso φ id d Km0 :=
  TIso.decision (φ := φ) (g := id) (none : Sg.Y) fun (b : Fin 2 ⊕ Fin 1) => match b with
    | .inl 0 => TIso.outcome 0
    | .inl 1 => TIso.outcome 2
    | .inr 0 => TIso.outcome 1

def mergeD0 : Responsibility.IND (S := B) 0 (.fin 0) Ku0 Km0 := IND.merge innerU0 otherU

/-- the derivation of `Results/OrbitE.lean`: unmerge, hand the inner node to agent `2`, back
to `{i}` -/
theorem derivU {U : GTree S1 (Fin 4) ℚ} {M : GTree D (Fin 4) ℚ} (wfU : U.WF) (wfM : M.WF)
    (h : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) U M)
    (c1 : U.countLabel none = 1) (c2 : U.countLabel (some 0) = 1) (c3 : M.countLabel none = 1)
    (c4 : M.countLabel (some none) = 0) (c5 : M.countLabel (some (some 0)) = 0) (q : Path M)
    (hq : q.subtree.isOutcome = true) :
    Deriv (Config.mk D agM M ε G q false) (Config.mk S1 agU2 U ε Hk (h.back IND.bk q) false) := by
  have s1 := OrbitStep.eq' (EqStep.ind B 0 (.fin 0) agU U M wfU wfM h ε G rfl c1 c2 c3 c4 c5 q hq)
  have s2 := OrbitStep.eq (EqStep.own S1 agU agU2 U ε G G2 hm2 (h.back IND.bk q) false)
  have s3 := OrbitStep.sub S1 agU2 U wfU ε G2 Hk (by decide) (h.back IND.bk q) false
  exact (Deriv.single s1).trans ((Deriv.single s2).trans (Deriv.single s3))

theorem lowerM {U : GTree S1 (Fin 4) ℚ} {M : GTree D (Fin 4) ℚ} (wfU : U.WF) (wfM : M.WF)
    (h : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) U M)
    (c1 : U.countLabel none = 1) (c2 : U.countLabel (some 0) = 1) (c3 : M.countLabel none = 1)
    (c4 : M.countLabel (some none) = 0) (c5 : M.countLabel (some (some 0)) = 0) (q : Path M)
    (hq : q.subtree.isOutcome = true)
    (h6 : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (h.back IND.bk q) = 1)
    (h6h : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (h.back IND.bk q) = 1) :
    1 ≤ (odrsuw_h ℚ).Rb D agM M ε G q ∧ 1 ≤ (odrspuw_h ℚ).Rb D agM M ε G q := by
  have d := derivU wfU wfM h c1 c2 c3 c4 c5 q hq
  have X := le_odrsuw_h_of_deriv d
  have Y := le_odrspuw_h_of_deriv d
  rw [Config.val_mk_false, Config.val_mk_false, h6] at X
  rw [Config.val_mk_false, Config.val_mk_false, h6h] at Y
  exact ⟨X, Y⟩

theorem kcSg {T : GTree Sg (Fin 4) ℚ} (h : T.countLabel none ≠ 1) : KC ag G T := by
  intro y hy hl
  rcases y with _ | y
  · exact h
  · exact absurd hy (by fin_cases y; decide)

/-! #### (ICPs) -/

def chi : (Ix.fin 1).T → GTree Sg (Fin 4) ℚ := ![d, .outcome 3]
/-- `d` next to a harmless possibility -/
def ThiC : GTree Sg (Fin 4) ℚ := .ambiguity (.fin 1) chi
/-- the possibility `d` cloned -/
def TloC : GTree Sg (Fin 4) ℚ := .ambiguity (.opt (.fin 1)) fun j => j.elim (chi 0) chi
def hICP : Ctx (SigHom.id Sg) Responsibility.ICP ThiC TloC := .here (ICP.clone (.fin 1) chi 0)

def qC : Path TloC := .cons (.amb none) (.cons (.dec none) .here)
theorem backC : hICP.back ICP.bk qC = .cons (.amb 0) (.cons (.dec none) .here) := rfl

theorem lowC : (odrsuw_h ℚ).Rb Sg ag TloC ε G qC = 0 ∧ (odrspuw_h ℚ).Rb Sg ag TloC ε G qC = 0 :=
  odrsuw_h_odrspuw_h_zero_R Sg ag TloC ε G (by decide +kernel) (by decide +kernel)
    (kcSg (by decide +kernel)) card_old qC (by decide +kernel) (by decide +kernel)

def MiC : GTree D (Fin 4) ℚ := .ambiguity (.fin 1) ![Km0, .outcome 3]
def isoC : TIso φ id ThiC MiC := TIso.ambiguity (.fin 1) fun k => match k with
  | 0 => isoD0
  | 1 => TIso.outcome 3
def UiC : GTree S1 (Fin 4) ℚ := .ambiguity (.fin 1) ![Ku0, .outcome 3]
def hIndC : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) UiC MiC :=
  Ctx.ambiguity (.fin 1) fun k => match k with
    | 0 => Ctx.here mergeD0
    | 1 => Ctx.outcome 3
def qMC : Path MiC := .cons (.amb 0) (.cons (.dec (.inl 0)) .here)
theorem backMC : isoC.back qMC = hICP.back ICP.bk qC := rfl

theorem highC : 1 ≤ (odrsuw_h ℚ).Rb Sg ag ThiC ε G (hICP.back ICP.bk qC) ∧
    1 ≤ (odrspuw_h ℚ).Rb Sg ag ThiC ε G (hICP.back ICP.bk qC) := by
  have wf : ThiC.WF := by decide +kernel
  have e := fun (R : RF ℚ) (hR : R.IsoInv) =>
    (hR Sg D φ fφ_inj id ag agM hagφ isoC wf ε ε (fun _ => Iff.rfl) G qMC).1
  rw [backMC] at e
  obtain ⟨X, Y⟩ := lowerM (by decide +kernel) (by decide +kernel) hIndC (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qMC rfl
    (by decide +kernel) (by decide +kernel)
  exact ⟨(e (odrsuw_h ℚ) odrsuw_h_isoInv) ▸ X, (e (odrspuw_h ℚ) odrspuw_h_IsoInv) ▸ Y⟩

/-! #### Two coins below an ambiguity node, with `d` in the shared part -/

def oth2 : (Ix.fin 1).T → GTree Sg (Fin 4) ℚ := ![d, .outcome 3]
/-- a coin whose first branch is `X` -/
def Ck (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : GTree Sg (Fin 4) ℚ :=
  .chance (.opt (.fin 1)) p fun j => j.elim X oth2
/-- two copies of the coin below an ambiguity node -/
def Thi2 (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : GTree Sg (Fin 4) ℚ :=
  .ambiguity (.fin 1) fun _ => Ck X p
/-- (IATchn) backwards: the copies merged -/
def T1c (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : GTree Sg (Fin 4) ℚ :=
  .chance (.opt (.fin 1)) p fun j => j.elim (.ambiguity (.fin 1) fun _ => X) oth2
def h1c (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) :
    Ctx (SigHom.id Sg) Responsibility.IATchn (T1c X p) (Thi2 X p) :=
  .here (IATchn.pull (.fin 1) (.fin 1) p (fun _ => X) oth2)
/-- `s1` in the first copy -/
def q2 (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : Path (Thi2 X p) :=
  .cons (.amb 0) (.cons (.chn (some 0)) (.cons (.dec none) .here))
theorem back2c (X : GTree Sg (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) :
    (h1c X p).back IATchn.bk (q2 X p) = .cons (.chn (some 0)) (.cons (.dec none) .here) := rfl

def othM : (Ix.fin 1).T → GTree D (Fin 4) ℚ := ![Km0, .outcome 3]
def othU1 : (Ix.fin 1).T → GTree S1 (Fin 4) ℚ := ![Ku0, .outcome 3]

/-- the merged tree renamed: `XD` is `X` over the merged signature -/
def M1c (XD : GTree D (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : GTree D (Fin 4) ℚ :=
  .chance (.opt (.fin 1)) p fun j => j.elim (.ambiguity (.fin 1) fun _ => XD) othM
def U1c (XU : GTree S1 (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : GTree S1 (Fin 4) ℚ :=
  .chance (.opt (.fin 1)) p fun j => j.elim (.ambiguity (.fin 1) fun _ => XU) othU1

def iso1c {X : GTree Sg (Fin 4) ℚ} {XD : GTree D (Fin 4) ℚ} (iX : TIso φ id X XD)
    (p : (Ix.opt (.fin 1)).T → ℚ) : TIso φ id (T1c X p) (M1c XD p) :=
  TIso.chance (.opt (.fin 1)) p fun j => match j with
    | none => TIso.ambiguity (.fin 1) fun _ => iX
    | some 0 => isoD0
    | some 1 => TIso.outcome 3

def hInd1c {XU : GTree S1 (Fin 4) ℚ} {XD : GTree D (Fin 4) ℚ}
    (hX : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) XU XD) (p : (Ix.opt (.fin 1)).T → ℚ) :
    Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) (U1c XU p) (M1c XD p) :=
  Ctx.chance (.opt (.fin 1)) p fun j => match j with
    | none => Ctx.ambiguity (.fin 1) fun _ => hX
    | some 0 => Ctx.here mergeD0
    | some 1 => Ctx.outcome 3

def qM1 (XD : GTree D (Fin 4) ℚ) (p : (Ix.opt (.fin 1)).T → ℚ) : Path (M1c XD p) :=
  .cons (.chn (some 0)) (.cons (.dec (.inl 0)) .here)

/-- **the high value**: the two copies merge and `d` becomes a complete-information node -/
theorem high2 {X : GTree Sg (Fin 4) ℚ} {XD : GTree D (Fin 4) ℚ} {XU : GTree S1 (Fin 4) ℚ}
    (iX : TIso φ id X XD) (hX : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) XU XD)
    (p : (Ix.opt (.fin 1)).T → ℚ)
    (wfT1 : (T1c X p).WF) (wfThi : (Thi2 X p).WF) (wfU : (U1c XU p).WF) (wfM : (M1c XD p).WF)
    (c1 : (U1c XU p).countLabel none = 1) (c2 : (U1c XU p).countLabel (some 0) = 1)
    (c3 : (M1c XD p).countLabel none = 1) (c4 : (M1c XD p).countLabel (some none) = 0)
    (c5 : (M1c XD p).countLabel (some (some 0)) = 0)
    (h6 : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 (U1c XU p) ε Hk ((hInd1c hX p).back IND.bk (qM1 XD p)) = 1)
    (h6h : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 (U1c XU p) ε Hk ((hInd1c hX p).back IND.bk (qM1 XD p)) = 1) :
    1 ≤ (odrsuw_h ℚ).Rb Sg ag (Thi2 X p) ε G (q2 X p) ∧ 1 ≤ (odrspuw_h ℚ).Rb Sg ag (Thi2 X p) ε G (q2 X p) := by
  have chainR : ∀ R : RF ℚ, R.IAT → R.IsoInv →
      R.Rb Sg ag (Thi2 X p) ε G (q2 X p) = R.Rb D agM (M1c XD p) ε G (qM1 XD p) := by
    intro R hA hR
    have e1 := (hA.1 Sg ag wfT1 wfThi (h1c X p) ε G trivial (q2 X p)).1 rfl
    have e3 := (hR Sg D φ fφ_inj id ag agM hagφ (iso1c iX p) wfT1 ε ε (fun _ => Iff.rfl) G
      (qM1 XD p)).1
    rw [back2c] at e1
    have hb : (iso1c iX p).back (qM1 XD p) = .cons (.chn (some 0)) (.cons (.dec none) .here) := rfl
    rw [hb] at e3
    rw [e1, e3]
  obtain ⟨X1, Y1⟩ := lowerM wfU wfM (hInd1c hX p) c1 c2 c3 c4 c5 (qM1 XD p) rfl h6 h6h
  exact ⟨(chainR (odrsuw_h ℚ) (odrsuw_h_IAT hasMax) odrsuw_h_isoInv) ▸ X1, (chainR (odrspuw_h ℚ) odrspuw_h_IAT odrspuw_h_IsoInv) ▸ Y1⟩

/-! #### (INP) -/

def pN : (Ix.opt (.fin 1)).T → ℚ := fun j => j.elim (1/2) ![1/4, 1/4]
/-- a nested coin of harmless outcomes, over any signature -/
def Xn (S : Sig) : GTree S (Fin 4) ℚ := .chance (.fin 1) (fun _ => 1/2) fun _ => .outcome 3
def iXn : TIso φ id (Xn Sg) (Xn D) := TIso.chance (.fin 1) _ fun _ => TIso.outcome 3
def hXn : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) (Xn S1) (Xn D) :=
  Ctx.chance (.fin 1) _ fun _ => Ctx.outcome 3

theorem highN : 1 ≤ (odrsuw_h ℚ).Rb Sg ag (Thi2 (Xn Sg) pN) ε G (q2 (Xn Sg) pN) ∧
    1 ≤ (odrspuw_h ℚ).Rb Sg ag (Thi2 (Xn Sg) pN) ε G (q2 (Xn Sg) pN) :=
  high2 iXn hXn pN (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! #### (IZP1′) -/

/-- the first branch has probability `0` -/
def pZ : (Ix.opt (.fin 1)).T → ℚ := fun j => j.elim 0 ![1/2, 1/2]
def iXo : TIso φ id (.outcome 3 : GTree Sg (Fin 4) ℚ) (.outcome 3 : GTree D (Fin 4) ℚ) := TIso.outcome 3
def hXo : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) (.outcome 3 : GTree S1 (Fin 4) ℚ)
    (.outcome 3 : GTree D (Fin 4) ℚ) := Ctx.outcome 3

theorem highZ : 1 ≤ (odrsuw_h ℚ).Rb Sg ag (Thi2 (.outcome 3) pZ) ε G (q2 (.outcome 3) pZ) ∧
    1 ≤ (odrspuw_h ℚ).Rb Sg ag (Thi2 (.outcome 3) pZ) ε G (q2 (.outcome 3) pZ) :=
  high2 iXo hXo pZ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! #### (INA) -/

/-- two copies of `d` below an inner ambiguity node, next to a harmless possibility -/
def ThiA : GTree Sg (Fin 4) ℚ :=
  .ambiguity (.opt (.fin 0)) fun j => j.elim (.ambiguity (.fin 1) fun _ => d) oth
/-- (INA): the inner ambiguity node pulled into the outer one; the harmless possibility is an
inert successor of the merged node -/
def TloA : GTree Sg (Fin 4) ℚ := .ambiguity (.sum (.fin 1) (.fin 0)) fun j => j.elim (fun _ => d) oth
def hINA : Ctx (SigHom.id Sg) Responsibility.INA ThiA TloA :=
  .here (INA.flat (.fin 0) (.fin 1) (fun _ => d) oth)

def qA : Path TloA := .cons (.amb (.inl 0)) (.cons (.dec none) .here)
theorem backA : hINA.back INA.bk qA = .cons (.amb none) (.cons (.amb 0) (.cons (.dec none) .here)) :=
  rfl

theorem lowA : (odrsuw_h ℚ).Rb Sg ag TloA ε G qA = 0 ∧ (odrspuw_h ℚ).Rb Sg ag TloA ε G qA = 0 :=
  odrsuw_h_odrspuw_h_zero_R Sg ag TloA ε G (by decide +kernel) (by decide +kernel)
    (kcSg (by decide +kernel)) card_old qA (by decide +kernel) (by decide +kernel)

/-- (IATdec) backwards at the inner ambiguity node: `d` becomes a complete-information node -/
def T2A : GTree Sg (Fin 4) ℚ := .ambiguity (.opt (.fin 0)) fun j => j.elim dm oth
def h2A : Ctx (SigHom.id Sg) (Responsibility.IATdec (S := S0) (.fin 1) (.fin 1)) T2A ThiA :=
  Ctx.ambiguity (.opt (.fin 0)) fun j => match j with
    | none => Ctx.here (IATdec.pull (S := S0) (ι := .fin 1) (κ := .fin 1) (fun _ => .outcome 0) dOther)
    | some _ => Ctx.outcome 3
def p2A : Path T2A := .cons (.amb none) (.cons (.dec none) (.cons (.amb 0) .here))
theorem back2A : h2A.back IATdec.bk (hINA.back INA.bk qA) = p2A := rfl

def MA : GTree D (Fin 4) ℚ := .ambiguity (.opt (.fin 0)) fun j => j.elim Km othD
def isoA : TIso φ id T2A MA := TIso.ambiguity (.opt (.fin 0)) fun j => match j with
  | none => isoD
  | some _ => TIso.outcome 3
def UA : GTree S1 (Fin 4) ℚ := .ambiguity (.opt (.fin 0)) fun j => j.elim Ku othU
def hIndA : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) UA MA :=
  Ctx.ambiguity (.opt (.fin 0)) fun j => match j with
    | none => Ctx.here (IND.merge (S := B) (y' := 0) (ι := .fin 0) innerU otherU)
    | some _ => Ctx.outcome 3
def qMA : Path MA := .cons (.amb none) (.cons (.dec (.inl 0)) (.cons (.amb 0) .here))
theorem backMA : isoA.back qMA = p2A := rfl

theorem highA : 1 ≤ (odrsuw_h ℚ).Rb Sg ag ThiA ε G (hINA.back INA.bk qA) ∧
    1 ≤ (odrspuw_h ℚ).Rb Sg ag ThiA ε G (hINA.back INA.bk qA) := by
  have wf2 : T2A.WF := by decide +kernel
  have chainR : ∀ R : RF ℚ, R.IAT → R.IsoInv →
      R.Rb Sg ag ThiA ε G (hINA.back INA.bk qA) = R.Rb D agM MA ε G qMA := by
    intro R hA hR
    have e2 := (hA.2 S0 (.fin 1) (.fin 1) ag wf2 (by decide +kernel) h2A ε G (by decide +kernel)
      (hINA.back INA.bk qA)).1 rfl
    have e3 := (hR Sg D φ fφ_inj id ag agM hagφ isoA wf2 ε ε (fun _ => Iff.rfl) G qMA).1
    rw [back2A] at e2
    rw [backMA] at e3
    rw [e2, e3]
  obtain ⟨X, Y⟩ := lowerM (by decide +kernel) (by decide +kernel) hIndA (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qMA rfl
    (by decide +kernel) (by decide +kernel)
  exact ⟨(chainR (odrsuw_h ℚ) (odrsuw_h_IAT hasMax) odrsuw_h_isoInv) ▸ X, (chainR (odrspuw_h ℚ) odrspuw_h_IAT odrspuw_h_IsoInv) ▸ Y⟩

end Ex

end OrbitF

open OrbitE OrbitF.Ex in
/-- **variant 10 fails (ICPs)** -/
theorem odrsuw_h_not_ICPs : ¬ (odrsuw_h ℚ).ICPs := by
  intro h
  have e := (h Sg ag (by decide +kernel) (by decide +kernel) hICP ε G trivial qC).1 rfl
  have := highC.1
  rw [← e, lowC.1] at this
  norm_num at this

open OrbitE OrbitF.Ex in
/-- **variant 10h fails (ICPs)** -/
theorem odrspuw_h_not_ICPs : ¬ (odrspuw_h ℚ).ICPs := by
  intro h
  have e := (h Sg ag (by decide +kernel) (by decide +kernel) hICP ε G trivial qC).1 rfl
  have := highC.2
  rw [← e, lowC.2] at this
  norm_num at this

end Responsibility

namespace Responsibility

open OrbitE OrbitF.Ex in
/-- **variant 10 fails (INA)** -/
theorem odrsuw_h_not_INA : ¬ (odrsuw_h ℚ).INA := by
  intro h
  have e := (h Sg ag (by decide +kernel) (by decide +kernel) hINA ε G trivial qA).1 rfl
  have := highA.1
  rw [← e, lowA.1] at this
  norm_num at this

open OrbitE OrbitF.Ex in
/-- **variant 10h fails (INA)** -/
theorem odrspuw_h_not_INA : ¬ (odrspuw_h ℚ).INA := by
  intro h
  have e := (h Sg ag (by decide +kernel) (by decide +kernel) hINA ε G trivial qA).1 rfl
  have := highA.2
  rw [← e, lowA.2] at this
  norm_num at this

end Responsibility
