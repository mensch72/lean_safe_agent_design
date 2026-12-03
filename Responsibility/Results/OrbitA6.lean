import Responsibility.Results.OrbitB_K
import Responsibility.Results.OrbitA4
import Responsibility.Results.CalbSeq

/-!
# A bound by the group's multi-action decisions: (CFR) and (UFR) for variants 10 and 10h

`GTree.gmax`: the greatest number, along a path, of decision nodes of the group with two or more
actions.  Variant 6 is at most `gmax` backward (`Rb_odrsuw_le_gmax`: every term of the path sum is at
most `1` and vanishes at single-action nodes).  The class `InvG` — the group owns at most one
occurring label with two or more actions (`OneMulti`), with at most two actions (`TwoG`), and
`gmax ≤ n` — is kept by every orbit move, renamings included (all conditions are semantic): an
(IND) merge of the group's nodes merges its one multi-action label with a single-action node
(`IND.multi_fwd`, `IND.multi_bwd`, `IND.gmax_eq`), (IAT) moves copy nodes into different
branches (`IATdec.gmax_eq`, `IATchn.gmax_eq`, occurrences `IATdec.occ_iff`), deletions lower
`gmax`.  So variant 10 is at most `gmax` on the class (`odrsuw_h_Rb_le_gmax`).

Shooting (`Examples.Shoot`, one information set of two nodes below an ambiguity node with two
possibilities; `gmax = 1`) is in the class: `odrsuw_h_CFR`, `odrsuw_h_UFR`, `odrspuw_h_CFR`, `odrspuw_h_UFR`.

The shape class of the earlier version of this file (no labels or chance nodes of shape `.opt _`,
on which (IND), (IAT) cannot apply) is not kept by renamings and is no longer used for orbit
bounds; its shape predicates and the count lemmas for derivations (`Ctx.count_le'`,
`Ctx.count_ge'`) remain.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitA

open OrbitB ForwardF

variable {S S' : Sig} {O : Type}

/-! ### The shapes -/

def Ix.isOpt : Ix → Bool
  | .opt _ => true
  | _ => false

/-- no chance node of index shape `.opt _` -/
def _root_.Responsibility.GTree.noOptChn : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child => (S.act y).elems.all fun a => (child a).noOptChn
  | .ambiguity ι child => ι.elems.all fun i => (child i).noOptChn
  | .chance ι _ child => !Ix.isOpt ι && ι.elems.all fun i => (child i).noOptChn

theorem noOptChn_decision {y : S.Y} {child : S.Act y → GTree S O K} :
    (GTree.decision y child).noOptChn = true ↔ ∀ a, (child a).noOptChn = true := by
  simp [GTree.noOptChn, List.all_eq_true, Ix.mem_elems]

theorem noOptChn_ambiguity {ι : Ix} {child : ι.T → GTree S O K} :
    (GTree.ambiguity ι child).noOptChn = true ↔ ∀ i, (child i).noOptChn = true := by
  simp [GTree.noOptChn, List.all_eq_true, Ix.mem_elems]

theorem noOptChn_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} :
    (GTree.chance ι p child).noOptChn = true ↔ Ix.isOpt ι = false ∧ ∀ i, (child i).noOptChn = true := by
  simp [GTree.noOptChn, List.all_eq_true, Ix.mem_elems]

theorem noOptChn_relabel (φ : SigHom S S') : ∀ t : GTree S O K, (t.relabel φ).noOptChn = t.noOptChn
  | .outcome _ => rfl
  | .decision y child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, noOptChn_decision, noOptChn_decision]
      constructor
      · intro h a
        have := h (φ.act a)
        rwa [noOptChn_relabel, φ.actBack_act] at this
      · intro h b
        rw [noOptChn_relabel]
        exact h _
  | .ambiguity ι child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, noOptChn_ambiguity, noOptChn_ambiguity]
      exact forall_congr' fun i => by rw [noOptChn_relabel]
  | .chance ι p child => by
      apply Bool.eq_iff_iff.2
      rw [GTree.relabel, noOptChn_chance, noOptChn_chance]
      exact and_congr_right fun _ => forall_congr' fun i => by rw [noOptChn_relabel]

/-- the signature has no label of action shape `.opt _` -/
def NoOpt (S : Sig) : Prop := ∀ (y : S.Y) (κ : Ix), S.act y ≠ .opt κ

/-! ### Derivations, with the membership of the local rewrites -/

section ctx
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}

theorem Ctx.noOptChn_fwd :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.noOptChn = true → t'.noOptChn = true) →
      T.noOptChn = true → T'.noOptChn = true
  | _, _, .outcome _, _, hT => hT
  | _, _, .here l, hl, hT => hl l List.mem_cons_self hT
  | _, _, .decision _ hc, hl, hT => by
      rw [noOptChn_decision] at hT ⊢
      exact fun b => Ctx.noOptChn_fwd (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) (hT _)
  | _, _, .ambiguity _ hc, hl, hT => by
      rw [noOptChn_ambiguity] at hT ⊢
      exact fun i => Ctx.noOptChn_fwd (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hT i)
  | _, _, .chance _ _ hc, hl, hT => by
      rw [noOptChn_chance] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.noOptChn_fwd (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hT.2 i)⟩

theorem Ctx.noOptChn_bwd :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t'.noOptChn = true → t.noOptChn = true) →
      T'.noOptChn = true → T.noOptChn = true
  | _, _, .outcome _, _, hT => hT
  | _, _, .here l, hl, hT => hl l List.mem_cons_self hT
  | _, _, .decision y hc, hl, hT => by
      rw [noOptChn_decision] at hT ⊢
      intro a
      obtain ⟨b, rfl⟩ : ∃ b, φ.actBack b = a := ⟨φ.act a, φ.actBack_act a⟩
      exact Ctx.noOptChn_bwd (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) (hT b)
  | _, _, .ambiguity _ hc, hl, hT => by
      rw [noOptChn_ambiguity] at hT ⊢
      exact fun i => Ctx.noOptChn_bwd (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hT i)
  | _, _, .chance _ _ hc, hl, hT => by
      rw [noOptChn_chance] at hT ⊢
      exact ⟨hT.1, fun i => Ctx.noOptChn_bwd (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hT.2 i)⟩

/-- counts do not increase, if they do not at the local rewrites -/
theorem Ctx.count_le' (z : S.Y) (z' : S'.Y) (hφ : ∀ y, φ.f y = z' → y = z) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t'.countLabel z' ≤ t.countLabel z) →
      T'.countLabel z' ≤ T.countLabel z
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, hl => hl l List.mem_cons_self
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ hc, hl => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : φ.f y = z'
        · rw [if_pos hy, if_pos (hφ y hy)]
        · rw [if_neg hy]; exact Nat.zero_le _
      · refine (sum_le_sum_map _ fun b => Ctx.count_le' z z' hφ (hc b)
          (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩))).trans (le_of_eq ?_)
        exact Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)
  | _, _, .ambiguity _ hc, hl => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_le' z z' hφ (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
  | _, _, .chance _ _ hc, hl => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_le' z z' hφ (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))

/-- counts do not decrease, if they do not at the local rewrites -/
theorem Ctx.count_ge' (z : S.Y) (z' : S'.Y) (hφ : φ.f z = z') :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.countLabel z ≤ t'.countLabel z') →
      T.countLabel z ≤ T'.countLabel z'
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, hl => hl l List.mem_cons_self
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ hc, hl => by
      rw [countLabel_decision, countLabel_decision]
      refine Nat.add_le_add ?_ ?_
      · by_cases hy : y = z
        · subst hy; rw [if_pos rfl, if_pos hφ]
        · rw [if_neg hy]; exact Nat.zero_le _
      · refine (le_of_eq ?_).trans (sum_le_sum_map _ fun b => Ctx.count_ge' z z' hφ (hc b)
          (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)))
        exact (Ix.sum_map_equiv_nat (φ.e y).symm (fun a => (child a).countLabel z)).symm
  | _, _, .ambiguity _ hc, hl => by
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_le_sum_map _ fun i => Ctx.count_ge' z z' hφ (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
  | _, _, .chance _ _ hc, hl => by
      rw [countLabel_chance, countLabel_chance]
      exact sum_le_sum_map _ fun i => Ctx.count_ge' z z' hφ (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))

theorem Ctx.local_src_noOptChn :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), T.noOptChn = true →
      ∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.noOptChn = true
  | _, _, .outcome _, _, _, _, _, hl => by simp [Ctx.locals] at hl
  | _, _, .here l₀, hT, _, _, l, hl => by
      rw [Ctx.locals, List.mem_singleton] at hl
      cases hl
      exact hT
  | _, _, .decision y hc, hT, _, _, l, hl => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_src_noOptChn (hc b) ((noOptChn_decision.1 hT) _) l hb
  | _, _, .ambiguity _ hc, hT, _, _, l, hl => by
      obtain ⟨i, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_src_noOptChn (hc i) ((noOptChn_ambiguity.1 hT) i) l hb
  | _, _, .chance _ _ hc, hT, _, _, l, hl => by
      obtain ⟨i, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_src_noOptChn (hc i) ((noOptChn_chance.1 hT).2 i) l hb

theorem Ctx.local_tgt_noOptChn :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), T'.noOptChn = true →
      ∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t'.noOptChn = true
  | _, _, .outcome _, _, _, _, _, hl => by simp [Ctx.locals] at hl
  | _, _, .here l₀, hT, _, _, l, hl => by
      rw [Ctx.locals, List.mem_singleton] at hl
      cases hl
      exact hT
  | _, _, .decision y hc, hT, _, _, l, hl => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_tgt_noOptChn (hc b) ((noOptChn_decision.1 hT) b) l hb
  | _, _, .ambiguity _ hc, hT, _, _, l, hl => by
      obtain ⟨i, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_tgt_noOptChn (hc i) ((noOptChn_ambiguity.1 hT) i) l hb
  | _, _, .chance _ _ hc, hT, _, _, l, hl => by
      obtain ⟨i, -, hb⟩ := List.mem_flatMap.1 hl
      exact Ctx.local_tgt_noOptChn (hc i) ((noOptChn_chance.1 hT).2 i) l hb

end ctx

/-! ### The local rewrites and the shapes -/

theorem IATchn.src_not_noOptChn {t t' : GTree S O K} (l : IATchn t t') : t.noOptChn = false := by
  cases l with
  | pull ι κ p inner other => simp [GTree.noOptChn, Ix.isOpt]

theorem IATchn.tgt_not_noOptChn {t t' : GTree S O K} (l : IATchn t t') : t'.noOptChn = false := by
  cases l with
  | pull ι κ p inner other =>
    cases h : (GTree.ambiguity κ fun k => GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).noOptChn
    · rfl
    · rw [noOptChn_ambiguity] at h
      have := h κ.default
      simp [GTree.noOptChn, Ix.isOpt] at this

theorem IST.noOptChn_fwd {t t' : GTree S O K} (l : IST t t') (h : t.noOptChn = true) :
    t'.noOptChn = true := by
  cases l with
  | amb u => exact (noOptChn_ambiguity.1 h) 0
  | chn p u => exact (noOptChn_chance.1 h).2 0
  | dec y hy child => exact (noOptChn_decision.1 h) _

theorem IST.noOptChn_bwd {t t' : GTree S O K} (l : IST t t') (h : t'.noOptChn = true) :
    t.noOptChn = true := by
  cases l with
  | amb u => exact noOptChn_ambiguity.2 fun _ => h
  | chn p u => exact noOptChn_chance.2 ⟨rfl, fun _ => h⟩
  | dec y hy child =>
    refine noOptChn_decision.2 fun a => ?_
    rw [hy a (S.act y).default]
    exact h

/-! ### Multi-action labels of the group -/

section multi
variable {I : Type} [DecidableEq I]

/-- the group owns at most one occurring label with two or more actions -/
def OneMulti (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Prop :=
  ∀ y y', ag y ∈ G → ag y' ∈ G → 2 ≤ (S.act y).elems.length → 2 ≤ (S.act y').elems.length →
    T.countLabel y ≠ 0 → T.countLabel y' ≠ 0 → y = y'

/-- at most two actions per label -/
def TwoAct (S : Sig) : Prop := ∀ y : S.Y, (S.act y).elems.length ≤ 2

/-- the group's occurring labels have at most two actions -/
def TwoG (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) : Prop :=
  ∀ y, ag y ∈ G → T.countLabel y ≠ 0 → (S.act y).elems.length ≤ 2

theorem OneMulti.congr {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
    {G' : Group I'} {T : GTree S O K} (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (h : OneMulti ag G T) :
    OneMulti ag' G' T :=
  fun y y' hy hy' hl hl' hc hc' => h y y' ((hm y).2 hy) ((hm y').2 hy') hl hl' hc hc'

theorem TwoG.congr {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
    {G' : Group I'} {T : GTree S O K} (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (h : TwoG ag G T) :
    TwoG ag' G' T :=
  fun y hy hc => h y ((hm y).2 hy) hc

theorem countEq_onemulti {ag : OwnerMap S I} {G : Group I} {T T' : GTree S O K}
    (he : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z) :
    (OneMulti ag G T → OneMulti ag G T') ∧ (CIm ag G T → CIm ag G T') ∧
      (TwoG ag G T → TwoG ag G T') := by
  refine ⟨fun h y y' hy hy' hl hl' hc hc' => h y y' hy hy' hl hl' (he y hl ▸ hc) (he y' hl' ▸ hc'),
    fun h z hz hl => (he z hl) ▸ h z hz hl, fun h y hy hc => ?_⟩
  by_contra hl
  have h2 : 2 ≤ (S.act y).elems.length := by omega
  exact hl (h y hy (by rwa [he y h2] at hc))

/-- the same with equality of occurrence only -/
theorem occEq_onemulti {ag : OwnerMap S I} {G : Group I} {T T' : GTree S O K}
    (he : ∀ z, 2 ≤ (S.act z).elems.length → (T'.countLabel z ≠ 0 ↔ T.countLabel z ≠ 0)) :
    (OneMulti ag G T → OneMulti ag G T') ∧ (TwoG ag G T → TwoG ag G T') := by
  refine ⟨fun h y y' hy hy' hl hl' hc hc' => h y y' hy hy' hl hl' ((he y hl).1 hc) ((he y' hl').1 hc'),
    fun h y hy hc => ?_⟩
  by_contra hl
  have h2 : 2 ≤ (S.act y).elems.length := by omega
  exact hl (h y hy ((he y h2).1 hc))

end multi

/-! #### Along (IND) -/

section indM
variable {I : Type} [DecidableEq I] {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I}
  {T : GTree (S.addLabel (.opt ι)) O K}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}

theorem IND.count_eq_of (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    {x : (S.addLabel (.opt ι)).Y} (h1 : x ≠ none) (h2 : x ≠ some y') :
    T'.countLabel (some x) = T.countLabel x :=
  le_antisymm (Ctx.count_le' x (some x) (fun y h => Option.some.inj h) h
      (fun l _ => IND.count_some_le l x))
    (Ctx.count_ge' x (some x) rfl h (fun l _ => IND.count_some_ge l h1 h2))

theorem IND.multi_fwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    (hone : OneMulti ag G T) (htwo : TwoG ag G T) :
    OneMulti (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T' ∧
      TwoG (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T' := by
  have e := fun {x} h1 h2 => IND.count_eq_of (x := x) h h1 h2
  have hsrc : ∀ x : (S.addLabel (.opt ι)).Y, T'.countLabel (some x) ≠ 0 →
      x ≠ none ∧ x ≠ some y' := fun x hx => ⟨by rintro rfl; exact hx c4, by rintro rfl; exact hx c5⟩
  refine ⟨?_, ?_⟩
  · have key : ∀ u : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
        u.elim (ag none) ag ∈ G →
        2 ≤ (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act u).elems.length →
        T'.countLabel u ≠ 0 → ∃ x : (S.addLabel (.opt ι)).Y, u.elim none id = x ∧
          (u = none → x = none) ∧ ag x ∈ G ∧ 2 ≤ ((S.addLabel (.opt ι)).act x).elems.length ∧
          T.countLabel x ≠ 0 := by
      rintro (_ | x) hu hl hc
      · exact ⟨none, rfl, fun _ => rfl, hu, Ix.two_le_opt_length ι, by rw [c1]; exact one_ne_zero⟩
      · obtain ⟨h1, h2⟩ := hsrc x hc
        exact ⟨x, rfl, (fun h => by cases h), hu, hl, by rw [← e h1 h2]; exact hc⟩
    intro u u' hu hu' hl hl' hc hc'
    obtain ⟨x, ex, nx, hx1, hx2, hx3⟩ := key u hu hl hc
    obtain ⟨x', ex', nx', hx1', hx2', hx3'⟩ := key u' hu' hl' hc'
    have hxx := hone x x' hx1 hx1' hx2 hx2' hx3 hx3'
    rcases u with _ | z <;> rcases u' with _ | z'
    · rfl
    · subst hxx; rw [nx rfl] at ex'; exact absurd ex' (hsrc z' hc').1
    · subst hxx; rw [nx' rfl] at ex; exact absurd ex (hsrc z hc).1
    · simp only [Option.elim, id] at ex ex'
      rw [← ex, ← ex'] at hxx
      rw [hxx]
  · rintro (_ | x) hx hc
    · show (Ix.sum (S.act y') ι).elems.length ≤ 2
      rw [Ix.sum_length]
      have hn := htwo none hx (by rw [c1]; exact one_ne_zero)
      change (Ix.opt ι).elems.length ≤ 2 at hn
      rw [Ix.opt_length] at hn
      have hy : (S.act y').elems.length ≤ 1 := by
        by_contra hy
        have := hone none (some y') hx (hag ▸ hx) (Ix.two_le_opt_length ι)
          (by change 2 ≤ (S.act y').elems.length; omega)
          (by rw [c1]; exact one_ne_zero) (by rw [c2]; exact one_ne_zero)
        cases this
      omega
    · obtain ⟨h1, h2⟩ := hsrc x hc
      exact htwo x hx (by rw [← e h1 h2]; exact hc)

theorem IND.multi_bwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c3 : T'.countLabel none = 1)
    (hone : OneMulti (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T')
    (htwo : TwoG (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T') :
    OneMulti ag G T ∧ TwoG ag G T := by
  have e := fun {x} h1 h2 => IND.count_eq_of (x := x) h h1 h2
  have hm : ag none ∈ G → (S.act y').elems.length + ι.elems.length ≤ 2 := fun hg => by
    have := htwo none hg (by rw [c3]; exact one_ne_zero)
    change (Ix.sum (S.act y') ι).elems.length ≤ 2 at this
    rwa [Ix.sum_length] at this
  have hy1 := Ix.one_le_length (S.act y')
  have hι1 := Ix.one_le_length ι
  refine ⟨?_, ?_⟩
  · have hy' : ∀ x : (S.addLabel (.opt ι)).Y, ag x ∈ G →
        2 ≤ ((S.addLabel (.opt ι)).act x).elems.length → x ≠ some y' := by
      rintro x hx hl rfl
      have := hm (hag ▸ hx)
      change 2 ≤ (S.act y').elems.length at hl
      omega
    have key : ∀ x : (S.addLabel (.opt ι)).Y, ag x ∈ G →
        2 ≤ ((S.addLabel (.opt ι)).act x).elems.length → T.countLabel x ≠ 0 →
        ∃ u : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y, (x = none → u = none) ∧
          (x ≠ none → u = some x) ∧ u.elim (ag none) ag ∈ G ∧
          2 ≤ (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act u).elems.length ∧
          T'.countLabel u ≠ 0 := by
      intro x hx hl hc
      by_cases h1 : x = none
      · subst h1
        exact ⟨none, fun _ => rfl, fun h => absurd rfl h, hx, Ix.two_le_sum_length _ _,
          by rw [c3]; exact one_ne_zero⟩
      · have h2 := hy' x hx hl
        exact ⟨some x, fun h => absurd h h1, fun _ => rfl, hx, hl, by rw [e h1 h2]; exact hc⟩
    intro x x' hx hx' hl hl' hc hc'
    obtain ⟨u, n1, n2, hu1, hu2, hu3⟩ := key x hx hl hc
    obtain ⟨u', n1', n2', hu1', hu2', hu3'⟩ := key x' hx' hl' hc'
    have huu := hone u u' hu1 hu1' hu2 hu2' hu3 hu3'
    by_cases h1 : x = none <;> by_cases h1' : x' = none
    · rw [h1, h1']
    · rw [n1 h1, n2' h1'] at huu; cases huu
    · rw [n2 h1, n1' h1'] at huu; cases huu
    · rw [n2 h1, n2' h1'] at huu; exact Option.some.inj huu
  · intro x hx hc
    by_cases h1 : x = none
    · subst h1
      show (Ix.opt ι).elems.length ≤ 2
      have := hm hx
      rw [Ix.opt_length]; omega
    by_cases h2 : x = some y'
    · subst h2
      show (S.act y').elems.length ≤ 2
      have := hm (hag ▸ hx); omega
    exact htwo (some x) hx (by rw [e h1 h2]; exact hc)

end indM

/-! #### Along renamings -/

section isoM
variable {I : Type} [DecidableEq I] {S' : Sig} {O' : Type} {φ : SigHom S S'} {g : O → O'}
  {ag : OwnerMap S I} {ag' : OwnerMap S' I} {G : Group I} {T : GTree S O K} {T' : GTree S' O' K}

theorem OneMulti.tiso_fwd (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y)
    (h : TIso φ g T T') (hc : OneMulti ag G T) : OneMulti ag' G T' := by
  have hpre : ∀ z, T'.countLabel z ≠ 0 → ∃ y, φ.f y = z := fun z hz => by
    by_contra hex
    push_neg at hex
    exact hz (h.countLabel_out hex)
  intro z z' hz hz' hl hl' hc' hc''
  obtain ⟨y, rfl⟩ := hpre z hc'
  obtain ⟨y', rfl⟩ := hpre z' hc''
  rw [h.countLabel_eq hf] at hc' hc''
  exact congrArg φ.f (hc y y' (hag y ▸ hz) (hag y' ▸ hz') (Ix.length_elems_equiv (φ.e y).symm ▸ hl)
    (Ix.length_elems_equiv (φ.e y').symm ▸ hl') hc' hc'')

theorem OneMulti.tiso_bwd (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y)
    (h : TIso φ g T T') (hc : OneMulti ag' G T') : OneMulti ag G T := by
  intro y y' hy hy' hl hl' hc' hc''
  rw [← h.countLabel_eq hf] at hc' hc''
  exact hf (hc (φ.f y) (φ.f y') ((hag y).symm ▸ hy) ((hag y').symm ▸ hy')
    ((Ix.length_elems_equiv (φ.e y).symm).symm ▸ hl)
    ((Ix.length_elems_equiv (φ.e y').symm).symm ▸ hl') hc' hc'')

theorem TwoG.tiso_fwd (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y)
    (h : TIso φ g T T') (hc : TwoG ag G T) : TwoG ag' G T' := by
  intro z hz hc'
  by_cases hex : ∃ y, φ.f y = z
  · obtain ⟨y, rfl⟩ := hex
    rw [h.countLabel_eq hf] at hc'
    rw [Ix.length_elems_equiv (φ.e y).symm]
    exact hc y (hag y ▸ hz) hc'
  · push_neg at hex
    exact absurd (h.countLabel_out hex) hc'

theorem TwoG.tiso_bwd (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y)
    (h : TIso φ g T T') (hc : TwoG ag' G T') : TwoG ag G T := by
  intro y hy hc'
  rw [← h.countLabel_eq hf] at hc'
  rw [← Ix.length_elems_equiv (φ.e y).symm]
  exact hc (φ.f y) ((hag y).symm ▸ hy) hc'

end isoM

/-! ### The number of the group's multi-action decisions on a path -/

section gmax
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

/-- the greatest number, along a path, of decision nodes of the group with two or more actions -/
def _root_.Responsibility.GTree.gmax : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child =>
      (if gnode ag G y then 1 else 0) + natMax ((S.act y).elems.map fun a => (child a).gmax)
  | .ambiguity ι child => natMax (ι.elems.map fun i => (child i).gmax)
  | .chance ι _ child => natMax (ι.elems.map fun i => (child i).gmax)

/-- a path sum of terms at most `1`, vanishing at single-action steps, is at most `gmax` -/
theorem pathSum_le_gmax : ∀ {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K),
    (∀ q s, Δ q s ≤ 1) → (∀ q s, (Step.all q.subtree).length ≤ 1 → Δ q s = 0) →
    ∀ p : Path T, pathSum ag G T Δ p ≤ (T.gmax ag G : K)
  | _, Δ, _, _, .here => by
      have : pathSum ag G _ Δ .here = 0 := rfl
      rw [this]; exact Nat.cast_nonneg _
  | .decision y child, Δ, hΔ, h1, .cons (.dec a) p => by
      rw [pathSum_cons_dec ag G Δ a p]
      have ih := pathSum_le_gmax (fun q s => Δ (.cons (.dec a) q) s) (fun q s => hΔ _ _)
        (fun q s h => h1 (.cons (.dec a) q) s h) p
      have hle : (child a).gmax ag G ≤ natMax ((S.act y).elems.map fun b => (child b).gmax ag G) :=
        le_natMax (List.mem_map_of_mem (Ix.mem_elems _ a))
      have hfirst : (if ag y ∈ G then Δ .here (.dec a) else 0) ≤
          ((if gnode ag G y then 1 else 0 : ℕ) : K) := by
        by_cases hy : ag y ∈ G
        · rw [if_pos hy]
          rcases le_or_gt (S.act y).elems.length 1 with hn | hn
          · rw [h1 .here (.dec a) (by simpa [Step.all] using hn)]
            exact Nat.cast_nonneg _
          · have hg : gnode ag G y = true := by
              simp only [gnode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hy, hn⟩
            rw [hg]; simpa using hΔ .here (.dec a)
        · rw [if_neg hy]; exact Nat.cast_nonneg _
      calc _ ≤ ((if gnode ag G y then 1 else 0 : ℕ) : K) + ((child a).gmax ag G : K) :=
            add_le_add hfirst ih
        _ ≤ ((GTree.decision y child).gmax ag G : K) := by
            show _ ≤ (((if gnode ag G y then 1 else 0) +
              natMax ((S.act y).elems.map fun b => (child b).gmax ag G) : ℕ) : K)
            push_cast
            exact add_le_add le_rfl (by exact_mod_cast hle)
  | .ambiguity κ child, Δ, hΔ, h1, .cons (.amb i) p => by
      rw [pathSum_cons_amb ag G Δ i p]
      have ih := pathSum_le_gmax (fun q s => Δ (.cons (.amb i) q) s) (fun q s => hΔ _ _)
        (fun q s h => h1 (.cons (.amb i) q) s h) p
      exact ih.trans (by exact_mod_cast le_natMax (List.mem_map_of_mem (f := fun j => (child j).gmax ag G)
        (Ix.mem_elems _ i)))
  | .chance κ pr child, Δ, hΔ, h1, .cons (.chn i) p => by
      rw [pathSum_cons_chn ag G Δ i p]
      have ih := pathSum_le_gmax (fun q s => Δ (.cons (.chn i) q) s) (fun q s => hΔ _ _)
        (fun q s h => h1 (.cons (.chn i) q) s h) p
      exact ih.trans (by exact_mod_cast le_natMax (List.mem_map_of_mem (f := fun j => (child j).gmax ag G)
        (Ix.mem_elems _ i)))

/-- variant 6 is at most the number of the group's multi-action decisions on a path -/
theorem Rb_odrsuw_le_gmax (ε : Event O) [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p ≤ (T.gmax ag G : K) :=
  pmax_le fun τ => rmax_le fun r => pathSum_le_gmax ag G _
    (fun q s => riskZ_odrsuw_le_one ag G ε ownerInfo hT τ r q s)
    (fun q s h => riskZ_odrsuw_eq_zero_of_single ownerInfo ag G ε τ r q s (Step.single_of_length s h)) p

variable {ag G}

theorem gmax_congr {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {G' : Group I'}
    (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') : ∀ t : GTree S O K, t.gmax ag G = t.gmax ag' G'
  | .outcome _ => rfl
  | .decision y child => by
      simp only [GTree.gmax, gnode_congr h y]
      congr 1
      exact natMax_map_congr fun a _ => gmax_congr h (child a)
  | .ambiguity ι child => by
      simp only [GTree.gmax]; exact natMax_map_congr fun a _ => gmax_congr h (child a)
  | .chance ι p child => by
      simp only [GTree.gmax]; exact natMax_map_congr fun a _ => gmax_congr h (child a)

theorem gmax_mono {H : Group I} (hGH : G ⊆ H) : ∀ t : GTree S O K, t.gmax ag G ≤ t.gmax ag H
  | .outcome _ => le_rfl
  | .decision y child => by
      simp only [GTree.gmax]
      have hgh : gnode ag G y = true → gnode ag H y = true := by
        simp only [gnode, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => ⟨hGH h.1, h.2⟩
      refine Nat.add_le_add ?_ (natMax_mono fun a _ => gmax_mono hGH (child a))
      cases hg : gnode ag G y
      · exact Nat.zero_le _
      · rw [hgh hg]
  | .ambiguity ι child => by
      simp only [GTree.gmax]; exact natMax_mono fun a _ => gmax_mono hGH (child a)
  | .chance ι p child => by
      simp only [GTree.gmax]; exact natMax_mono fun a _ => gmax_mono hGH (child a)

theorem gmax_relabel {ag' : OwnerMap S' I} (φ : SigHom S S') (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ t : GTree S O K, (t.relabel φ).gmax ag' G = t.gmax ag G
  | .outcome _ => rfl
  | .decision y child => by
      simp only [GTree.relabel, GTree.gmax, gnode_relabel φ hag y]
      congr 1
      rw [natMax_map_congr fun b _ => gmax_relabel φ hag _]
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).gmax ag G)
  | .ambiguity ι child => by
      simp only [GTree.relabel, GTree.gmax]
      exact natMax_map_congr fun i _ => gmax_relabel φ hag (child i)
  | .chance ι p child => by
      simp only [GTree.relabel, GTree.gmax]
      exact natMax_map_congr fun i _ => gmax_relabel φ hag (child i)

theorem _root_.Responsibility.TIso.gmax_eq {O' : Type} {φ : SigHom S S'} {g : O → O'} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.gmax ag' G = t.gmax ag G
  | _, _, .outcome _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h => by
      simp only [GTree.gmax, gnode_relabel φ hag y]
      congr 1
      rw [natMax_map_congr fun b _ => TIso.gmax_eq hag (h b)]
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).gmax ag G)
  | _, _, .ambiguity _ h => by
      simp only [GTree.gmax]; exact natMax_map_congr fun i _ => TIso.gmax_eq hag (h i)
  | _, _, .chance _ _ h => by
      simp only [GTree.gmax]; exact natMax_map_congr fun i _ => TIso.gmax_eq hag (h i)

section ctxG
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} {ag' : OwnerMap S' I}

theorem Ctx.gmax_eq (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t'.gmax ag' G = t.gmax ag G) →
      T'.gmax ag' G = T.gmax ag G
  | _, _, .outcome _, _ => rfl
  | _, _, .here l, hl => hl l List.mem_cons_self
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hl => by
      simp only [GTree.gmax, gnode_relabel φ hag y]
      congr 1
      rw [natMax_map_congr fun b _ => Ctx.gmax_eq hag (h b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩))]
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).gmax ag G)
  | _, _, .ambiguity _ h, hl => by
      simp only [GTree.gmax]
      exact natMax_map_congr fun i _ => Ctx.gmax_eq hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
  | _, _, .chance _ _ h, hl => by
      simp only [GTree.gmax]
      exact natMax_map_congr fun i _ => Ctx.gmax_eq hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))

end ctxG

/-! #### The local rewrites -/

theorem IND.gmax_eq {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    {ag : Option S.Y → I} (hag : ag none = ag (some y'))
    (hy : ag none ∈ G → (S.act y').elems.length ≤ 1) :
    t'.gmax (fun z : Option (Option S.Y) => z.elim (ag none) ag) G = t.gmax ag G := by
  cases l with
  | merge child' other =>
    have hr : ∀ u : GTree (S.addLabel (.opt ι)) O K,
        (u.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))).gmax
          (fun z : Option (Option S.Y) => z.elim (ag none) ag) G = u.gmax ag G :=
      fun u => gmax_relabel (ag' := fun z : Option (Option S.Y) => z.elim (ag none) ag)
        ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)) (fun _ => rfl) u
    have hg : gnode (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι))
        (fun z : Option (Option S.Y) => z.elim (ag none) ag) G none =
          gnode (S := S.addLabel (.opt ι)) ag G none := by
      show (decide (ag none ∈ G) && decide (2 ≤ (Ix.sum (S.act y') ι).elems.length)) =
        (decide (ag none ∈ G) && decide (2 ≤ (Ix.opt ι).elems.length))
      rw [decide_eq_true (Ix.two_le_sum_length _ _), decide_eq_true (Ix.two_le_opt_length _)]
    have hgi : gnode (S := S.addLabel (.opt ι)) ag G (some y') = false := by
      unfold gnode
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hn : ag none ∈ G
      · right; change ¬ 2 ≤ (S.act y').elems.length; have := hy hn; omega
      · left; exact hag ▸ hn
    simp only [GTree.gmax]
    rw [hg, natMax_sum, natMax_opt]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none, hr, GTree.gmax, hgi,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem IATdec.gmax_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t')
    {ag : Option S.Y → I} : t'.gmax ag G = t.gmax ag G := by
  cases l with
  | pull inner other =>
    simp only [GTree.gmax]
    rw [natMax_map_add _ _ (Ix.elems_ne_nil κ), natMax_opt]
    simp only [Option.elim, GTree.gmax]
    congr 1
    rw [← natMax_map_max _ _ (Ix.elems_ne_nil κ)]
    exact natMax_map_congr fun k _ => natMax_opt _

theorem IATchn.gmax_eq {t t'} (l : IATchn (S := S) (O := O) (K := K) t t') {ag : OwnerMap S I} :
    t'.gmax ag G = t.gmax ag G := by
  cases l with
  | pull ι κ p inner other =>
    simp only [GTree.gmax]
    rw [natMax_opt]
    simp only [Option.elim, GTree.gmax]
    rw [← natMax_map_max _ _ (Ix.elems_ne_nil κ)]
    exact natMax_map_congr fun k _ => natMax_opt _

theorem Reindex.gmax_eq {t t'} (l : Reindex (S := S) (K := K) (O := O) t t') {ag : OwnerMap S I} :
    t'.gmax ag G = t.gmax ag G := by
  cases l with
  | amb ι ι' e child =>
    simp only [GTree.gmax]; exact natMax_map_equiv e fun i => (child i).gmax ag G
  | chn ι ι' e p child =>
    simp only [GTree.gmax]; exact natMax_map_equiv e fun i => (child i).gmax ag G

theorem IST.gmax_eq {t t' : GTree S O K} (l : IST t t') {ag : OwnerMap S I} :
    t'.gmax ag G = t.gmax ag G := by
  cases l with
  | amb t => simp [GTree.gmax, Ix.elems, natMax]
  | chn p t => simp [GTree.gmax, Ix.elems, natMax]
  | dec y hy child =>
    have hg : gnode ag G y = false := by
      have := Ix.length_le_one_of_subsingleton hy
      simp only [gnode, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    simp only [GTree.gmax, hg, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Ix.elems_eq_of_subsingleton _ hy]
    simp [natMax]

theorem CAM.gmax_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') {ag : OwnerMap S I} {y : S.Y}
    (hy : CAM.label l = y) :
    t'.gmax (fun z : Option S.Y => z.elim (ag y) ag) G ≤ t.gmax ag G := by
  cases l with
  | remove y₀ e child =>
    simp only [CAM.label] at hy
    subst hy
    have hr : ∀ u : GTree S O K,
        (u.relabel (S.addLabelHom ι)).gmax (fun z : Option S.Y => z.elim (ag y₀) ag) G =
          u.gmax ag G :=
      fun u => gmax_relabel (ag' := fun z : Option S.Y => z.elim (ag y₀) ag)
        (S.addLabelHom ι) (fun _ => rfl) u
    simp only [GTree.gmax, hr]
    have hgg : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none = true →
        gnode ag G y₀ = true := by
      intro h
      unfold gnode at h ⊢
      simp only [Option.elim_none, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨of_decide_eq_true h.1, ?_⟩
      rw [Ix.length_elems_equiv e]; exact Ix.two_le_opt_length ι
    refine Nat.add_le_add ?_ (natMax_le fun x hx => ?_)
    · cases hg' : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none
      · exact Nat.zero_le _
      · rw [hgg hg']
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact le_natMax (List.mem_map_of_mem (f := fun a => (child a).gmax ag G) (Ix.mem_elems _ _))

theorem Ctx.gmax_le_cam {ι : Ix} {ag : OwnerMap S I} {y : S.Y} :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ l ∈ h.locals, CAM.label l.2.2 = y) →
        T'.gmax (fun z : Option S.Y => z.elim (ag y) ag) G ≤ T.gmax ag G
  | _, _, .outcome _, _ => le_rfl
  | _, _, .here l, hl => CAM.gmax_le l (hl ⟨_, _, l⟩ (List.mem_singleton_self _))
  | _, _, @Ctx.decision _ _ _ _ _ _ y' child _ h, hl => by
      simp only [GTree.gmax, gnode_relabel (ag' := fun z : Option S.Y => z.elim (ag y) ag)
        (S.addLabelHom ι) (fun _ => rfl) y']
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.gmax_le_cam (h b) (fun l hl' => hl l ?_)).trans
        (le_of_eq ?_)
      · exact List.mem_flatMap.2 ⟨b, Ix.mem_elems _ _, hl'⟩
      · exact natMax_map_equiv ((S.addLabelHom ι).e y').symm (fun a => (child a).gmax ag G)
  | _, _, .ambiguity _ h, hl => by
      simp only [GTree.gmax]
      exact natMax_mono fun i _ => Ctx.gmax_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩))
  | _, _, .chance _ _ h, hl => by
      simp only [GTree.gmax]
      exact natMax_mono fun i _ => Ctx.gmax_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩))

end gmax

/-! ### Occurrences along (IAT) -/

section occ
variable {I : Type} [DecidableEq I]

theorem IATdec.occ_iff {ι κ : Ix} {T T' : GTree (S.addLabel (.opt ι)) O K}
    (h : Ctx (SigHom.id _) (Responsibility.IATdec ι κ) T T') (ag : Option S.Y → I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (z : (S.addLabel (.opt ι)).Y) :
    T'.countLabel z ≠ 0 ↔ T.countLabel z ≠ 0 := by
  rw [← occ_iff_countLabel_ne_zero, ← occ_iff_countLabel_ne_zero]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, Ctx.back_label IATdec.bk h (fun l _ q' y hy =>
      (IATdec.localSpecIM (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hq⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, -, hq⟩ := Ctx.back_surj IATdec.bk (fun _ => True) h (fun l _ q y _ hy =>
      (IATdec.localSpecIM (K := K) ag G ε (fun _ => True)).surj l trivial q y trivial hy) p z trivial hp
    exact ⟨q, hq⟩

theorem IATchn.occ_iff {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IATchn T T')
    (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (z : S.Y) :
    T'.countLabel z ≠ 0 ↔ T.countLabel z ≠ 0 := by
  rw [← occ_iff_countLabel_ne_zero, ← occ_iff_countLabel_ne_zero]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, Ctx.back_label IATchn.bk h (fun l _ q' y hy =>
      (IATchn.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hq⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, -, hq⟩ := Ctx.back_surj IATchn.bk (fun _ => True) h (fun l _ q y _ hy =>
      (IATchn.localSpec (K := K) ag G ε (fun _ => True)).surj l trivial q y trivial hy) p z trivial hp
    exact ⟨q, hq⟩

theorem Reindex.occ_iff {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.Reindex T T')
    (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (z : S.Y) :
    T'.countLabel z ≠ 0 ↔ T.countLabel z ≠ 0 := by
  rw [← occ_iff_countLabel_ne_zero, ← occ_iff_countLabel_ne_zero]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, Ctx.back_label Reindex.bk h (fun l _ q' y hy =>
      (Reindex.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hq⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, -, hq⟩ := Ctx.back_surj Reindex.bk (fun _ => True) h (fun l _ q y _ hy =>
      (Reindex.localSpec (K := K) ag G ε (fun _ => True)).surj l trivial q y trivial hy) p z trivial hp
    exact ⟨q, hq⟩

end occ

/-! ### Deletions -/

section camM
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {G : Group I} {y₀ : S.Y}
  {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}

theorem CAM.multi_parts (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hl : h.locals.map (fun l => l.2.2.label) = [y₀]) (hq : h.localPositions = [q])
    (hy : ag y₀ ∈ G) (c1 : T.countLabel y₀ = 1) (hone : OneMulti ag G T) (htwo : TwoG ag G T) :
    OneMulti (CAM.ag' ag y₀) G T' ∧ TwoG (CAM.ag' ag y₀) G T' := by
  obtain ⟨e, child, e1, e2⟩ := CAM.setup h q hl hq
  have hlen : (S.act y₀).elems.length = ι.elems.length + 1 := by
    rw [Ix.length_elems_equiv e, OrbitB.Ix.opt_length]
  have hι : ι.elems.length ≤ 1 := by
    have := htwo y₀ hy (by rw [c1]; exact one_ne_zero); omega
  have hqlab : q.subtree.label? = some none := by rw [e1]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y₀ := by rw [e2]; rfl
  have hT0 : ∀ z, T'.countLabel (some z) ≠ 0 → T.countLabel z ≠ 0 := fun z hz h0 =>
    hz (Nat.le_zero.1 ((Ctx.count_le' z (some z) (fun y h => Option.some.inj h) h
      (fun l _ => CAM.count_some_le l z)).trans h0.le))
  refine ⟨?_, ?_⟩
  · have hmy : 2 ≤ (S.act y₀).elems.length := by have := Ix.one_le_length ι; omega
    have hns : ∀ z, ag z ∈ G → 2 ≤ (S.act z).elems.length → T'.countLabel (some z) ≠ 0 → False := by
      intro z hz hl' hc
      have := hone z y₀ hz hy hl' hmy (hT0 z hc) (by rw [c1]; exact one_ne_zero)
      subst this
      obtain ⟨p', hp'⟩ := (occ_iff_countLabel_ne_zero _ _).2 hc
      exact CAM.no_some h q hq hqlab hblab c1 p' hp'
    rintro (_ | z) (_ | z') hz hz' hl₁ hl₂ hc₁ hc₂
    · rfl
    · exact (hns z' hz' hl₂ hc₂).elim
    · exact (hns z hz hl₁ hc₁).elim
    · exact congrArg some (hone z z' hz hz' hl₁ hl₂ (hT0 z hc₁) (hT0 z' hc₂))
  · rintro (_ | z) hz hc
    · show ι.elems.length ≤ 2
      omega
    · exact htwo z hz (hT0 z hc)

end camM

/-! ### The class and the bound -/

/-- the class (semantic, so kept by renamings): well formed, the group owns at most one occurring
label with two or more actions, its occurring labels have at most two actions, and every path
passes at most `n` decision nodes of the group with two or more actions -/
structure InvG (c : Config K) (n : ℕ) : Prop where
  wf : c.T.WF
  one : OneMulti c.ag c.G c.T
  two : TwoG c.ag c.G c.T
  gm : c.T.gmax c.ag c.G ≤ n

section steps
variable {I : Type} [DecidableEq I]

/-- for (IND), the inner node of a merge of the group has one action -/
theorem IND.inner_single_fwd {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I}
    {T : GTree (S.addLabel (.opt ι)) O K} (hag : ag none = ag (some y'))
    (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1) (hone : OneMulti ag G T) :
    ag none ∈ G → (S.act y').elems.length ≤ 1 := fun hx => by
  by_contra hy
  have := hone none (some y') hx (hag ▸ hx) (Ix.two_le_opt_length ι)
    (by change 2 ≤ (S.act y').elems.length; omega)
    (by rw [c1]; exact one_ne_zero) (by rw [c2]; exact one_ne_zero)
  cases this

theorem IND.inner_single_bwd {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (c3 : T'.countLabel none = 1)
    (htwo : TwoG (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T') :
    ag none ∈ G → (S.act y').elems.length ≤ 1 := fun hx => by
  have := htwo none hx (by rw [c3]; exact one_ne_zero)
  change (Ix.sum (S.act y') ι).elems.length ≤ 2 at this
  rw [Ix.sum_length] at this
  have := Ix.one_le_length ι
  omega

theorem EqStep.invG_fwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : InvG c n) : InvG c' n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    exact ⟨hc.wf, OneMulti.congr hm hc.one, TwoG.congr hm hc.two, (gmax_congr hm T).symm ▸ hc.gm⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, OneMulti.congr hm hc.one, TwoG.congr hm hc.two, (gmax_congr hm T).symm ▸ hc.gm⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    obtain ⟨h1, h2⟩ := IND.multi_fwd h hag c1 c2 c4 c5 hc.one hc.two
    exact ⟨hT', h1, h2, (Ctx.gmax_eq (fun _ => rfl) h fun l _ =>
      IND.gmax_eq l hag (IND.inner_single_fwd hag c1 c2 hc.one)).symm ▸ hc.gm⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    obtain ⟨h1, h2⟩ := IND.multi_fwd h hag c1 c2 c4 c5 hc.one hc.two
    exact ⟨hT', h1, h2, (Ctx.gmax_eq (fun _ => rfl) h fun l _ =>
      IND.gmax_eq l hag (IND.inner_single_fwd hag c1 c2 hc.one)).symm ▸ hc.gm⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => IATdec.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATdec.gmax_eq l).symm ▸ hc.gm⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => IATdec.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATdec.gmax_eq l).symm ▸ hc.gm⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => IATchn.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATchn.gmax_eq l).symm ▸ hc.gm⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => Reindex.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => Reindex.gmax_eq l).symm ▸ hc.gm⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => IATchn.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATchn.gmax_eq l).symm ▸ hc.gm⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => Reindex.occ_iff h ag G ε z
    exact ⟨hT', e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => Reindex.gmax_eq l).symm ▸ hc.gm⟩
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z := fun z hl =>
      le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))
    exact ⟨hT', (countEq_onemulti e).1 hc.one, (countEq_onemulti e).2.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IST.gmax_eq l).symm ▸ hc.gm⟩
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z := fun z hl =>
      le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))
    exact ⟨hT', (countEq_onemulti e).1 hc.one, (countEq_onemulti e).2.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IST.gmax_eq l).symm ▸ hc.gm⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, OneMulti.tiso_fwd hf hag h hc.one, TwoG.tiso_fwd hf hag h hc.two,
      (TIso.gmax_eq hag h).symm ▸ hc.gm⟩

theorem EqStep.invG_bwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : InvG c' n) : InvG c n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    exact ⟨hc.wf, OneMulti.congr hm' hc.one, TwoG.congr hm' hc.two, (gmax_congr hm' T).symm ▸ hc.gm⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm' : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, OneMulti.congr hm' hc.one, TwoG.congr hm' hc.two, (gmax_congr hm' T).symm ▸ hc.gm⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    obtain ⟨h1, h2⟩ := IND.multi_bwd h hag c3 hc.one hc.two
    exact ⟨hT, h1, h2, (Ctx.gmax_eq (fun _ => rfl) h fun l _ =>
      IND.gmax_eq l hag (IND.inner_single_bwd c3 hc.two)) ▸ hc.gm⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    obtain ⟨h1, h2⟩ := IND.multi_bwd h hag c3 hc.one hc.two
    exact ⟨hT, h1, h2, (Ctx.gmax_eq (fun _ => rfl) h fun l _ =>
      IND.gmax_eq l hag (IND.inner_single_bwd c3 hc.two)) ▸ hc.gm⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (IATdec.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATdec.gmax_eq l) ▸ hc.gm⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (IATdec.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATdec.gmax_eq l) ▸ hc.gm⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (IATchn.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATchn.gmax_eq l) ▸ hc.gm⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (Reindex.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => Reindex.gmax_eq l) ▸ hc.gm⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (IATchn.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IATchn.gmax_eq l) ▸ hc.gm⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have e := occEq_onemulti (ag := ag) (G := G) fun z _ => (Reindex.occ_iff h ag G ε z).symm
    exact ⟨hT, e.1 hc.one, e.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => Reindex.gmax_eq l) ▸ hc.gm⟩
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z := fun z hl =>
      (le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))).symm
    exact ⟨hT, (countEq_onemulti e).1 hc.one, (countEq_onemulti e).2.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IST.gmax_eq l) ▸ hc.gm⟩
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z := fun z hl =>
      (le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))).symm
    exact ⟨hT, (countEq_onemulti e).1 hc.one, (countEq_onemulti e).2.2 hc.two,
      (Ctx.gmax_eq (ag := ag) (fun _ => rfl) h fun l _ => IST.gmax_eq l) ▸ hc.gm⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, OneMulti.tiso_bwd hf hag h hc.one, TwoG.tiso_bwd hf hag h hc.two,
      (TIso.gmax_eq hag h) ▸ hc.gm⟩

theorem OrbitStep.invG {c c' : Config K} (h : OrbitStep c c') {n : ℕ} (hc : InvG c n) :
    InvG c' n := by
  cases h with
  | eq h => exact EqStep.invG_fwd h hc
  | eq' h => exact EqStep.invG_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    exact ⟨hc.wf, fun y y' hy hy' => hc.one y y' (hH hy) (hH hy'), fun y hy => hc.two y (hH hy),
      (gmax_mono hH T).trans hc.gm⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    obtain ⟨h1, h2⟩ := CAM.multi_parts h q hl hq hy c1 hc.one hc.two
    have hloc : ∀ l ∈ h.locals, CAM.label l.2.2 = y := fun l hl' => by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hl'
      rw [hl, List.mem_singleton] at this; exact this
    exact ⟨hT', h1, h2, (Ctx.gmax_le_cam h hloc).trans hc.gm⟩
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    obtain ⟨h1, h2⟩ := CAM.multi_parts h q hl hq hy c1 hc.one hc.two
    have hloc : ∀ l ∈ h.locals, CAM.label l.2.2 = y := fun l hl' => by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hl'
      rw [hl, List.mem_singleton] at this; exact this
    exact ⟨hT', h1, h2, (Ctx.gmax_le_cam h hloc).trans hc.gm⟩

theorem Deriv.invG {c c' : Config K} (h : Deriv c c') {n : ℕ} (hc : InvG c n) : InvG c' n := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.invG hs ih

end steps

/-- **the bound by multi-action decisions**: when the group owns at most one occurring label with
two or more actions, and that label at most two, variant 10 is at most the number of the group's
multi-action decision nodes on a path -/
theorem odrsuw_h_Rb_le_gmax {I : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (hT : T.WF) (hone : OneMulti ag G T)
    (htwo : TwoG ag G T) (p : Path T) : (odrsuw_h K).Rb S ag T ε G p ≤ T.gmax ag G := by
  show (Config.mk S ag T ε G p false).val (odrsuw_h K) ≤ _
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax (Config.mk S ag T ε G p false)).1
  rw [hx]
  have hi := Deriv.invG hd (n := T.gmax ag G) ⟨hT, hone, htwo, le_rfl⟩
  have hf' : c'.fwd = false := Deriv.fwd_eq hd
  rcases c' with ⟨S', ag', T', ε', G', p', b'⟩
  subst hf'
  exact (Rb_odrsuw_le_gmax ag' G' ε' hi.wf p').trans (by exact_mod_cast hi.gm)

/-! ### Shooting -/

namespace ShootS

open Examples.Shoot

theorem one : OneMulti ag G T := by unfold OneMulti; decide
theorem two : TwoG ag G T := by unfold TwoG; decide
theorem gm : T.gmax ag G = 1 := by decide

theorem odrsuw_h_le (p : Path T) : (odrsuw_h ℚ).Rb Sg ag T ε G p ≤ 1 := by
  have := odrsuw_h_Rb_le_gmax Sg ag T ε G wf one two p
  rw [gm] at this; exact_mod_cast this

end ShootS

open Examples in
theorem odrsuw_h_CFR : (odrsuw_h ℚ).CFR :=
  le_antisymm (ShootS.odrsuw_h_le _) (le_of_eq_of_le odrsuw_CFR.symm
    (odrsuw_below_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v4 false)))

open Examples in
theorem odrsuw_h_UFR : (odrsuw_h ℚ).UFR :=
  le_antisymm (ShootS.odrsuw_h_le _) (le_of_eq_of_le odrsuw_UFR.symm
    (odrsuw_below_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v6 false)))

open Examples in
theorem odrspuw_h_CFR : (odrspuw_h ℚ).CFR :=
  le_antisymm ((odrspuw_h_le_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v4 false)
      Shoot.wf).trans (ShootS.odrsuw_h_le _))
    (le_of_eq_of_le odrspuw_CFR.symm
      (odrspuw_below_odrspuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v4 false)))

open Examples in
theorem odrspuw_h_UFR : (odrspuw_h ℚ).UFR :=
  le_antisymm ((odrspuw_h_le_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v6 false)
      Shoot.wf).trans (ShootS.odrsuw_h_le _))
    (le_of_eq_of_le odrspuw_UFR.symm
      (odrspuw_below_odrspuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v6 false)))

end OrbitA

end Responsibility
