import Responsibility.Results.NSRatom

/-!
# (IND) for the atom closure of variant 6

`odrsuw_t` (`Results/IGCminus.lean`) is the maximum of variant 6 over the fictitious groups owning
a union of *atoms* of the group (classes of a member's information sets under nesting).  An
(IND) merge joins two directly nested complete-information nodes of one agent; they lie in one
atom, and the nesting of all other labels is kept, so the unions of atoms before and after the
merge correspond, and variant 6's (IND) (`odrsuw_IND`) applies to each fictitious group.

The one technical point: the (IND) axiom gives the merged tree an assignment in which the two
old labels (which no longer occur) belong to the owner of the merged node, while a union of
atoms of the merged tree may or may not contain them.  Variant 6 depends on the assignment
only through membership at labels that occur in the tree (`RF.OccOnly`, `odrsuw_occOnly`; proved
by restricting the signature to the occurring labels, `Sig.restrict`, and transporting along
the tree isomorphism `TIso.restrictTo`).

* `RF.atomClosure_IND`: the atom closure of a function with (IND) and `RF.OccOnly` has (IND).
* `odrsuw_t_IND`: `odrsuw_t` has (IND); with `Results/NSRatom.lean`,
  `odrsuw_t_chain_GSM_IGCminus_IND_NSRdom`.
* `odrsuw_t_one_node`: in the one-node tree `{stop, (go, safe), (go, bad)}` of `one_node_two_safe`
  `odrsuw_t` charges the safe actions `0` and the bad action `1`, as variant 6 does; the forced
  values of `one_node_two_safe` need full (IGC).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Occurring labels -/

theorem GTree.exists_path_of_mem_decLabels : ∀ {t : GTree S O K} {z : S.Y}, z ∈ t.decLabels →
    ∃ q : Path t, q.subtree.label? = some z
  | .outcome _, _, h => by simp [GTree.decLabels] at h
  | .decision _ child, _, h => by
      rcases GTree.mem_decLabels_decision.1 h with rfl | ⟨a, ha⟩
      · exact ⟨.here, rfl⟩
      · obtain ⟨q, hq⟩ := GTree.exists_path_of_mem_decLabels (t := child a) ha
        exact ⟨.cons (.dec a) q, hq⟩
  | .ambiguity _ child, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 h
      obtain ⟨q, hq⟩ := GTree.exists_path_of_mem_decLabels (t := child i) hi
      exact ⟨.cons (.amb i) q, hq⟩
  | .chance _ _ child, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 h
      obtain ⟨q, hq⟩ := GTree.exists_path_of_mem_decLabels (t := child i) hi
      exact ⟨.cons (.chn i) q, hq⟩

theorem GTree.countLabel_ne_zero_of_mem_decLabels {t : GTree S O K} {z : S.Y}
    (h : z ∈ t.decLabels) : t.countLabel z ≠ 0 :=
  (occ_iff_countLabel_ne_zero z t).1 (GTree.exists_path_of_mem_decLabels h)

theorem GTree.mem_decLabels_of_nestPairs : ∀ {t : GTree S O K} {u v : S.Y}, (u, v) ∈ t.nestPairs →
    u ∈ t.decLabels ∧ v ∈ t.decLabels
  | .outcome _, _, _, h => by simp [GTree.nestPairs] at h
  | .decision _ child, _, _, h => by
      rcases GTree.mem_nestPairs_decision.1 h with ⟨a, ⟨rfl, hv⟩ | h'⟩
      · exact ⟨GTree.mem_decLabels_decision.2 (Or.inl rfl),
          GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hv⟩)⟩
      · obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs (t := child a) h'
        exact ⟨GTree.mem_decLabels_decision.2 (Or.inr ⟨a, h1⟩),
          GTree.mem_decLabels_decision.2 (Or.inr ⟨a, h2⟩)⟩
  | .ambiguity _ child, _, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 h
      obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs (t := child i) hi
      exact ⟨GTree.mem_decLabels_ambiguity.2 ⟨i, h1⟩, GTree.mem_decLabels_ambiguity.2 ⟨i, h2⟩⟩
  | .chance _ _ child, _, _, h => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 h
      obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs (t := child i) hi
      exact ⟨GTree.mem_decLabels_chance.2 ⟨i, h1⟩, GTree.mem_decLabels_chance.2 ⟨i, h2⟩⟩

/-! ### Restricting the signature to the occurring labels -/

/-- the signature of the labels in a list -/
@[reducible] def Sig.restrict (S : Sig) (L : List S.Y) : Sig where
  Y := {y : S.Y // y ∈ L}
  ys := L.attach
  mem_ys := L.mem_attach
  act := fun y => S.act y.1

/-- the inclusion of the restricted signature -/
def Sig.restrictHom (S : Sig) (L : List S.Y) : SigHom (S.restrict L) S :=
  ⟨Subtype.val, fun _ => Equiv.refl _⟩

/-- a tree all of whose labels lie in `L`, over the restricted signature -/
def GTree.restrictTo (L : List S.Y) : (t : GTree S O K) → (∀ z ∈ t.decLabels, z ∈ L) →
    GTree (S.restrict L) O K
  | .outcome o, _ => .outcome o
  | .decision y child, h =>
      .decision ⟨y, h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))⟩ fun a =>
        (child a).restrictTo L fun z hz => h z (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz⟩))
  | .ambiguity ι child, h =>
      .ambiguity ι fun i =>
        (child i).restrictTo L fun z hz => h z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)
  | .chance ι p child, h =>
      .chance ι p fun i =>
        (child i).restrictTo L fun z hz => h z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)

/-- the restricted tree is isomorphic to the tree -/
def TIso.restrictTo (L : List S.Y) : (t : GTree S O K) → (h : ∀ z ∈ t.decLabels, z ∈ L) →
    TIso (S.restrictHom L) id (t.restrictTo L h) t
  | .outcome o, _ => .outcome o
  | .decision y child, h =>
      .decision (φ := S.restrictHom L) ⟨y, h y (GTree.mem_decLabels_decision.2 (Or.inl rfl))⟩
        fun b => TIso.restrictTo L (child b) _
  | .ambiguity ι child, _ => .ambiguity ι fun i => TIso.restrictTo L (child i) _
  | .chance ι p child, _ => .chance ι p fun i => TIso.restrictTo L (child i) _

namespace RF

/-- the values depend on the assignment only through membership at the labels that occur in
the tree -/
def OccOnly (R : RF K) : Prop :=
  ∀ {I I' O : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I) (ag' : OwnerMap S I')
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (G' : Group I'),
    (∀ y ∈ T.decLabels, ag y ∈ G ↔ ag' y ∈ G') → ∀ p : Path T,
      R.Rb S ag T ε G p = R.Rb S ag' T ε G' p ∧ R.Rf S ag T ε G p = R.Rf S ag' T ε G' p

end RF

theorem odrsuw_occOnly : (odrsuw (ownerInfos K)).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have h := TIso.restrictTo T.decLabels T fun _ hz => hz
  have hf : Function.Injective (S.restrictHom T.decLabels).f := Subtype.val_injective
  have k := odrsuw_ownOnly (S.restrict T.decLabels) (ag ∘ Subtype.val) (ag' ∘ Subtype.val)
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' (fun y => hm y.1 y.2) (h.back p)
  refine ⟨?_, ?_⟩
  · show Rb_odrsuw ownerInfo ag G ε T p = Rb_odrsuw ownerInfo ag' G' ε T p
    rw [h.Rb_odrsuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rb_odrsuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.1
  · show Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p
    rw [h.Rf_odrsuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rf_odrsuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.2

/-! ### Nesting before and after an (IND) merge -/

namespace INDnest

/-- labels of the merged tree mapped back: the merged label `none` to the outer label `none`,
an old label `some x` to `x` -/
def gB : Option (Option S.Y) → Option S.Y := fun z => z.elim none id

/-- labels of the old tree mapped forward: the outer and the inner label to the merged label,
any other label `x` to `some x` -/
def hF (y' : S.Y) : Option S.Y → Option (Option S.Y) :=
  fun x => if x = none ∨ x = some y' then none else some x

theorem hF_of_ne {y' : S.Y} {x : Option S.Y} (h1 : x ≠ none) (h2 : x ≠ some y') :
    hF y' x = some x := by
  simp [hF, h1, h2]

theorem hF_none (y' : S.Y) : hF y' none = none := by simp [hF]
theorem hF_inner (y' : S.Y) : hF y' (some y') = none := by simp [hF]

variable {y' : S.Y} {ι : Ix} (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
  (other : ι.T → GTree (S.addLabel (.opt ι)) O K)

/-- the old local tree -/
abbrev Tl : GTree (S.addLabel (.opt ι)) O K :=
  .decision none fun a => Option.elim a (.decision (some y') child') other

/-- the merged local tree -/
abbrev Tl' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K :=
  .decision none fun j => Sum.elim
    (fun c => (child' c).relabel ((S.addLabel (.opt ι)).addLabelHom _))
    (fun i => (other i).relabel ((S.addLabel (.opt ι)).addLabelHom _)) j

theorem relabel_dec {κ : Ix} (t : GTree (S.addLabel (.opt ι)) O K) (z : Option (Option S.Y)) :
    z ∈ (t.relabel ((S.addLabel (.opt ι)).addLabelHom κ)).decLabels ↔
      ∃ w ∈ t.decLabels, z = some w := by
  exact (TIso.ofRelabel ((S.addLabel (.opt ι)).addLabelHom κ) t).mem_decLabels z

theorem relabel_nest {κ : Ix} (t : GTree (S.addLabel (.opt ι)) O K) (u v : Option (Option S.Y)) :
    (u, v) ∈ (t.relabel ((S.addLabel (.opt ι)).addLabelHom κ)).nestPairs ↔
      ∃ a b, (a, b) ∈ t.nestPairs ∧ u = some a ∧ v = some b := by
  exact (TIso.ofRelabel ((S.addLabel (.opt ι)).addLabelHom κ) t).mem_nestPairs u v

theorem Tl'_dec {z : Option (Option S.Y)} :
    z ∈ (Tl' child' other).decLabels ↔ z = none ∨ (∃ c, ∃ w ∈ (child' c).decLabels, z = some w) ∨
      ∃ i, ∃ w ∈ (other i).decLabels, z = some w := by
  rw [GTree.mem_decLabels_decision]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl h
    · cases j with
      | inl c => exact Or.inr (Or.inl ⟨c, (relabel_dec (child' c) z).1 hj⟩)
      | inr i => exact Or.inr (Or.inr ⟨i, (relabel_dec (other i) z).1 hj⟩)
  · rintro (h | ⟨c, hc⟩ | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨.inl c, (relabel_dec (child' c) z).2 hc⟩
    · exact Or.inr ⟨.inr i, (relabel_dec (other i) z).2 hi⟩

theorem Tl'_nest {u v : Option (Option S.Y)} :
    (u, v) ∈ (Tl' child' other).nestPairs ↔
      (u = none ∧ ((∃ c, ∃ w ∈ (child' c).decLabels, v = some w) ∨
        ∃ i, ∃ w ∈ (other i).decLabels, v = some w)) ∨
      (∃ c a b, (a, b) ∈ (child' c).nestPairs ∧ u = some a ∧ v = some b) ∨
      ∃ i a b, (a, b) ∈ (other i).nestPairs ∧ u = some a ∧ v = some b := by
  rw [GTree.mem_nestPairs_decision]
  constructor
  · rintro ⟨j, ⟨hu, hv⟩ | h⟩
    · cases j with
      | inl c => exact Or.inl ⟨hu, Or.inl ⟨c, (relabel_dec (child' c) v).1 hv⟩⟩
      | inr i => exact Or.inl ⟨hu, Or.inr ⟨i, (relabel_dec (other i) v).1 hv⟩⟩
    · cases j with
      | inl c => exact Or.inr (Or.inl ⟨c, (relabel_nest (child' c) u v).1 h⟩)
      | inr i => exact Or.inr (Or.inr ⟨i, (relabel_nest (other i) u v).1 h⟩)
  · rintro (⟨hu, ⟨c, hc⟩ | ⟨i, hi⟩⟩ | ⟨c, hc⟩ | ⟨i, hi⟩)
    · exact ⟨.inl c, Or.inl ⟨hu, (relabel_dec (child' c) v).2 hc⟩⟩
    · exact ⟨.inr i, Or.inl ⟨hu, (relabel_dec (other i) v).2 hi⟩⟩
    · exact ⟨.inl c, Or.inr ((relabel_nest (child' c) u v).2 hc)⟩
    · exact ⟨.inr i, Or.inr ((relabel_nest (other i) u v).2 hi)⟩

theorem Tl_dec {z : Option S.Y} :
    z ∈ (Tl child' other).decLabels ↔ z = none ∨ z = some y' ∨
      (∃ c, z ∈ (child' c).decLabels) ∨ ∃ i, z ∈ (other i).decLabels := by
  rw [GTree.mem_decLabels_optDec, GTree.mem_decLabels_decision]
  simp only [or_assoc]

theorem Tl_nest {u v : Option S.Y} :
    (u, v) ∈ (Tl child' other).nestPairs ↔
      (u = none ∧ ((v = some y' ∨ ∃ c, v ∈ (child' c).decLabels) ∨
        ∃ i, v ∈ (other i).decLabels)) ∨
      ((u = some y' ∧ ∃ c, v ∈ (child' c).decLabels) ∨ ∃ c, (u, v) ∈ (child' c).nestPairs) ∨
      ∃ i, (u, v) ∈ (other i).nestPairs := by
  rw [GTree.mem_nestPairs_optDec, GTree.mem_decLabels_decision, GTree.mem_nestPairs_decision]
  constructor
  · rintro (⟨hu, h⟩ | ⟨c, ⟨hu, hv⟩ | h⟩ | h)
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr (Or.inl (Or.inl ⟨hu, c, hv⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨c, h⟩))
    · exact Or.inr (Or.inr h)
  · rintro (⟨hu, h⟩ | (⟨hu, c, hv⟩ | ⟨c, h⟩) | h)
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr (Or.inl ⟨c, Or.inl ⟨hu, hv⟩⟩)
    · exact Or.inr (Or.inl ⟨c, Or.inr h⟩)
    · exact Or.inr (Or.inr h)

end INDnest

open INDnest in
/-- labels and nested pairs of the merged tree come from the old tree -/
theorem IND.nest_fwd {y' : S.Y} {ι : Ix} : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T'),
    (∀ z ∈ T'.decLabels, gB z ∈ T.decLabels ∧ (z = none → (none, some y') ∈ T.nestPairs)) ∧
      ∀ u v, (u, v) ∈ T'.nestPairs → (gB u, gB v) ∈ T.nestPairs
  | _, _, .outcome _ => by simp [GTree.decLabels, GTree.nestPairs]
  | _, _, .here l => by
      cases l with
      | merge child' other =>
        have hpair : ((none : Option S.Y), some y') ∈ (Tl child' other).nestPairs :=
          (Tl_nest child' other).2 (Or.inl ⟨rfl, Or.inl (Or.inl rfl)⟩)
        refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
        · rcases (Tl'_dec child' other).1 hz with rfl | ⟨c, w, hw, rfl⟩ | ⟨i, w, hw, rfl⟩
          · exact ⟨(Tl_dec child' other).2 (Or.inl rfl), fun _ => hpair⟩
          · exact ⟨(Tl_dec child' other).2 (Or.inr (Or.inr (Or.inl ⟨c, hw⟩))), fun h => by cases h⟩
          · exact ⟨(Tl_dec child' other).2 (Or.inr (Or.inr (Or.inr ⟨i, hw⟩))), fun h => by cases h⟩
        · rcases (Tl'_nest child' other).1 huv with
            ⟨rfl, ⟨c, w, hw, rfl⟩ | ⟨i, w, hw, rfl⟩⟩ | ⟨c, a, b, hab, rfl, rfl⟩ | ⟨i, a, b, hab, rfl, rfl⟩
          · exact (Tl_nest child' other).2 (Or.inl ⟨rfl, Or.inl (Or.inr ⟨c, hw⟩)⟩)
          · exact (Tl_nest child' other).2 (Or.inl ⟨rfl, Or.inr ⟨i, hw⟩⟩)
          · exact (Tl_nest child' other).2 (Or.inr (Or.inl (Or.inr ⟨c, hab⟩)))
          · exact (Tl_nest child' other).2 (Or.inr (Or.inr ⟨i, hab⟩))
  | .decision y child, _, .decision _ hc => by
      have ih := fun b => IND.nest_fwd (hc b)
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨b, hb⟩
        · exact ⟨GTree.mem_decLabels_decision.2 (Or.inl rfl), fun h => by cases h⟩
        · obtain ⟨h1, h2⟩ := (ih b).1 z hb
          exact ⟨GTree.mem_decLabels_decision.2 (Or.inr ⟨_, h1⟩),
            fun h => GTree.mem_nestPairs_decision.2 ⟨_, Or.inr (h2 h)⟩⟩
      · rcases GTree.mem_nestPairs_decision.1 huv with ⟨b, ⟨rfl, hv⟩ | h⟩
        · exact GTree.mem_nestPairs_decision.2 ⟨_, Or.inl ⟨rfl, ((ih b).1 v hv).1⟩⟩
        · exact GTree.mem_nestPairs_decision.2 ⟨_, Or.inr ((ih b).2 u v h)⟩
  | .ambiguity κ child, _, .ambiguity _ hc => by
      have ih := fun i => IND.nest_fwd (hc i)
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
        obtain ⟨h1, h2⟩ := (ih i).1 z hi
        exact ⟨GTree.mem_decLabels_ambiguity.2 ⟨i, h1⟩,
          fun h => GTree.mem_nestPairs_ambiguity.2 ⟨i, h2 h⟩⟩
      · obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 huv
        exact GTree.mem_nestPairs_ambiguity.2 ⟨i, (ih i).2 u v hi⟩
  | .chance κ p child, _, .chance _ _ hc => by
      have ih := fun i => IND.nest_fwd (hc i)
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
        obtain ⟨h1, h2⟩ := (ih i).1 z hi
        exact ⟨GTree.mem_decLabels_chance.2 ⟨i, h1⟩,
          fun h => GTree.mem_nestPairs_chance.2 ⟨i, h2 h⟩⟩
      · obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 huv
        exact GTree.mem_nestPairs_chance.2 ⟨i, (ih i).2 u v hi⟩

open INDnest in
/-- labels and nested pairs of the old tree go to the merged tree (the two merged labels to
the merged one), provided the old labels do not occur in the merged tree -/
theorem IND.nest_bwd {y' : S.Y} {ι : Ix} : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (_ : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T'),
    some none ∉ T'.decLabels → some (some y') ∉ T'.decLabels →
    (∀ z ∈ T.decLabels, hF y' z ∈ T'.decLabels) ∧
      ∀ u v, (u, v) ∈ T.nestPairs → hF y' u = hF y' v ∨ (hF y' u, hF y' v) ∈ T'.nestPairs
  | _, _, .outcome _, _, _ => by simp [GTree.decLabels, GTree.nestPairs]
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
        have rootT' : (none : Option (Option S.Y)) ∈ (Tl' child' other).decLabels :=
          (Tl'_dec child' other).2 (Or.inl rfl)
        refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
        · rcases (Tl_dec child' other).1 hz with rfl | rfl | ⟨c, hc⟩ | ⟨i, hi⟩
          · rw [hF_none]; exact rootT'
          · rw [hF_inner]; exact rootT'
          · rw [occ z (dc c z hc)]; exact dc c z hc
          · rw [occ z (do' i z hi)]; exact do' i z hi
        · rcases (Tl_nest child' other).1 huv with
            ⟨rfl, (rfl | ⟨c, hc⟩) | ⟨i, hi⟩⟩ | ((⟨rfl, c, hc⟩ | ⟨c, hc⟩) | ⟨i, hi⟩)
          · exact Or.inl (by rw [hF_none, hF_inner])
          · refine Or.inr ?_
            rw [hF_none, occ v (dc c v hc)]
            exact (Tl'_nest child' other).2 (Or.inl ⟨rfl, Or.inl ⟨c, v, hc, rfl⟩⟩)
          · refine Or.inr ?_
            rw [hF_none, occ v (do' i v hi)]
            exact (Tl'_nest child' other).2 (Or.inl ⟨rfl, Or.inr ⟨i, v, hi, rfl⟩⟩)
          · refine Or.inr ?_
            rw [hF_inner, occ v (dc c v hc)]
            exact (Tl'_nest child' other).2 (Or.inl ⟨rfl, Or.inl ⟨c, v, hc, rfl⟩⟩)
          · refine Or.inr ?_
            obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs hc
            rw [occ u (dc c u h1), occ v (dc c v h2)]
            exact (Tl'_nest child' other).2 (Or.inr (Or.inl ⟨c, u, v, hc, rfl, rfl⟩))
          · refine Or.inr ?_
            obtain ⟨h1, h2⟩ := GTree.mem_decLabels_of_nestPairs hi
            rw [occ u (do' i u h1), occ v (do' i v h2)]
            exact (Tl'_nest child' other).2 (Or.inr (Or.inr ⟨i, u, v, hi, rfl, rfl⟩))
  | .decision y child, _, .decision _ hc, H4, H5 => by
      have ih := fun b => IND.nest_bwd (hc b)
        (fun h => H4 (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, h⟩)))
        (fun h => H5 (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, h⟩)))
      have hy : hF y' y = some y := hF_of_ne
        (by rintro rfl; exact H4 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))
        (by rintro rfl; exact H5 (GTree.mem_decLabels_decision.2 (Or.inl rfl)))
      have ih' : ∀ a, (∀ z ∈ (child a).decLabels, _) ∧ _ := fun a => by
        have := ih (((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)).act a)
        rwa [SigHom.actBack_act] at this
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨a, ha⟩
        · rw [hy]; exact GTree.mem_decLabels_decision.2 (Or.inl rfl)
        · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨_, (ih' a).1 z ha⟩)
      · rcases GTree.mem_nestPairs_decision.1 huv with ⟨a, ⟨rfl, hv⟩ | h⟩
        · refine Or.inr ?_
          rw [hy]
          exact GTree.mem_nestPairs_decision.2 ⟨_, Or.inl ⟨rfl, (ih' a).1 v hv⟩⟩
        · rcases (ih' a).2 u v h with e | h'
          · exact Or.inl e
          · exact Or.inr (GTree.mem_nestPairs_decision.2 ⟨_, Or.inr h'⟩)
  | .ambiguity κ child, _, .ambiguity _ hc, H4, H5 => by
      have ih := fun i => IND.nest_bwd (hc i)
        (fun h => H4 (GTree.mem_decLabels_ambiguity.2 ⟨i, h⟩))
        (fun h => H5 (GTree.mem_decLabels_ambiguity.2 ⟨i, h⟩))
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
        exact GTree.mem_decLabels_ambiguity.2 ⟨i, (ih i).1 z hi⟩
      · obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 huv
        rcases (ih i).2 u v hi with e | h'
        · exact Or.inl e
        · exact Or.inr (GTree.mem_nestPairs_ambiguity.2 ⟨i, h'⟩)
  | .chance κ p child, _, .chance _ _ hc, H4, H5 => by
      have ih := fun i => IND.nest_bwd (hc i)
        (fun h => H4 (GTree.mem_decLabels_chance.2 ⟨i, h⟩))
        (fun h => H5 (GTree.mem_decLabels_chance.2 ⟨i, h⟩))
      refine ⟨fun z hz => ?_, fun u v huv => ?_⟩
      · obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
        exact GTree.mem_decLabels_chance.2 ⟨i, (ih i).1 z hi⟩
      · obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 huv
        rcases (ih i).2 u v hi with e | h'
        · exact Or.inl e
        · exact Or.inr (GTree.mem_nestPairs_chance.2 ⟨i, h'⟩)

/-! ### (IND) for the atom closure -/

theorem GTree.mem_decLabels_of_label : ∀ {t : GTree S O K} (q : Path t) {z : S.Y},
    q.subtree.label? = some z → z ∈ t.decLabels
  | .outcome _, .here, _, h => by cases h
  | .ambiguity _ _, .here, _, h => by cases h
  | .chance _ _ _, .here, _, h => by cases h
  | .decision _ _, .here, _, h => by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at h
      exact GTree.mem_decLabels_decision.2 (Or.inl h.symm)
  | .decision _ _, .cons (.dec a) q, _, h =>
      GTree.mem_decLabels_decision.2 (Or.inr ⟨a, GTree.mem_decLabels_of_label q h⟩)
  | .ambiguity _ _, .cons (.amb i) q, _, h =>
      GTree.mem_decLabels_ambiguity.2 ⟨i, GTree.mem_decLabels_of_label q h⟩
  | .chance _ _ _, .cons (.chn i) q, _, h =>
      GTree.mem_decLabels_chance.2 ⟨i, GTree.mem_decLabels_of_label q h⟩

namespace RF

open INDnest in
/-- the atom closure of a function with (IND) that depends on the assignment only through
membership at occurring labels has (IND) -/
theorem atomClosure_IND (R : RF K) (hO : R.OccOnly) (hR : R.IND) : R.atomClosure.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  set ag' : Option (Option S.Y) → I := fun z => z.elim (ag none) ag with hag'
  have H4 : some none ∉ T'.decLabels := fun hz => GTree.countLabel_ne_zero_of_mem_decLabels hz c4
  have H5 : some (some y') ∉ T'.decLabels := fun hz =>
    GTree.countLabel_ne_zero_of_mem_decLabels hz c5
  have hF' := IND.nest_fwd h
  have hB := IND.nest_bwd h H4 H5
  have hnone : (none : Option (Option S.Y)) ∈ T'.decLabels := by
    obtain ⟨q₀, hq₀⟩ := (occ_iff_countLabel_ne_zero _ T').2 (by rw [c3]; exact one_ne_zero)
    exact GTree.mem_decLabels_of_label q₀ hq₀
  have hpair := (hF'.1 none hnone).2 rfl
  have hboth : ∀ M ∈ atomSets ag T G, (none ∈ M ↔ some y' ∈ M) := fun M hM =>
    (mem_atomSets.1 hM).2 _ hpair hag
  have hag'g : ∀ z, ag' z = ag (gB z) := fun z => by cases z <;> rfl
  have hag'h : ∀ x, ag' (hF y' x) = ag x := fun x => by
    by_cases h1 : x = none
    · subst x; rw [hF_none]; rfl
    · by_cases h2 : x = some y'
      · subst x; rw [hF_inner]; exact hag
      · rw [hF_of_ne h1 h2]; rfl
  have hgh : ∀ z ∈ T'.decLabels, hF y' (gB z) = z := fun z hz => by
    cases z with
    | none => exact hF_none y'
    | some x =>
      refine hF_of_ne ?_ ?_
      · rintro rfl; exact H4 hz
      · rintro rfl; exact H5 hz
  let preA : Finset (Option S.Y) → Finset (Option (Option S.Y)) := fun M =>
    ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).ys.toFinset.filter fun z => gB z ∈ M
  let preB : Finset (Option (Option S.Y)) → Finset (Option S.Y) := fun M' =>
    (S.addLabel (.opt ι)).ys.toFinset.filter fun x => hF y' x ∈ M'
  have memA : ∀ M z, z ∈ preA M ↔ gB z ∈ M := fun M z =>
    Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.2
      (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).mem_ys z)))
  have memB : ∀ M' x, x ∈ preB M' ↔ hF y' x ∈ M' := fun M' x =>
    Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.2 ((S.addLabel (.opt ι)).mem_ys x)))
  have inA : ∀ M ∈ atomSets ag T G, preA M ∈ atomSets ag' T' G := by
    intro M hM
    obtain ⟨hsub, hcl⟩ := mem_atomSets.1 hM
    refine mem_atomSets.2 ⟨fun z hz => ?_, fun pr hpr he => ?_⟩
    · exact mem_labelsOf.2 ((hag'g z).symm ▸ mem_labelsOf.1 (hsub ((memA M z).1 hz)))
    · rcases pr with ⟨u, v⟩
      rw [memA, memA]
      exact hcl _ (hF'.2 u v hpr) ((hag'g u).symm.trans (he.trans (hag'g v)))
  have inB : ∀ M' ∈ atomSets ag' T' G, preB M' ∈ atomSets ag T G := by
    intro M' hM'
    obtain ⟨hsub, hcl⟩ := mem_atomSets.1 hM'
    refine mem_atomSets.2 ⟨fun x hx => ?_, fun pr hpr he => ?_⟩
    · exact mem_labelsOf.2 ((hag'h x) ▸ mem_labelsOf.1 (hsub ((memB M' x).1 hx)))
    · rcases pr with ⟨u, v⟩
      rw [memB, memB]
      rcases hB.2 u v hpr with e | h'
      · rw [e]
      · exact hcl _ h' ((hag'h u).trans (he.trans (hag'h v).symm))
  have hy : ∀ M ∈ atomSets ag T G, agFict ag M none = agFict ag M (some y') := by
    intro M hM
    unfold agFict
    by_cases h1 : none ∈ M
    · simp [h1, (hboth M hM).1 h1]
    · have h2 : some y' ∉ M := fun h2 => h1 ((hboth M hM).2 h2)
      simp [h1, h2, hag]
  have elim_mem : ∀ (M : Finset (Option S.Y)) (z : Option (Option S.Y)),
      z.elim (agFict (S := S.addLabel (.opt ι)) ag M none) (agFict (S := S.addLabel (.opt ι)) ag M)
        ∈ ({none} : Finset (Option I)) ↔ gB z ∈ M :=
    fun M z => by cases z <;> exact agFict_mem_iff (S := S.addLabel (.opt ι)) ag M _
  have key : ∀ M ∈ atomSets ag T G, ∀ M' : Finset (Option (Option S.Y)),
      (∀ z ∈ T'.decLabels, z ∈ M' ↔ gB z ∈ M) →
      (q.subtree.isOutcome = true → R.Rb _ (agFict ag' M') T' ε {none} q =
        R.Rb _ (agFict ag M) T ε {none} (h.back IND.bk q)) ∧
      (q.subtree.isDecision = true → q ∉ h.localPositions → R.Rf _ (agFict ag' M') T' ε {none} q =
        R.Rf _ (agFict ag M) T ε {none} (h.back IND.bk q)) := by
    intro M hM M' hM'
    have e := hR S y' ι (agFict ag M) hT hT' h ε {none} (hy M hM) c1 c2 c3 c4 c5 q
    have o := hO _ (agFict ag' M')
      (fun z : Option (Option S.Y) => z.elim (agFict (S := S.addLabel (.opt ι)) ag M none)
        (agFict (S := S.addLabel (.opt ι)) ag M)) T' ε {none} {none}
      (fun z hz => (agFict_mem_iff ag' M' z).trans ((hM' z hz).trans (elim_mem M z).symm)) q
    exact ⟨fun hq => o.1.trans (e.1 hq), fun hq hl => o.2.trans (e.2 hq hl)⟩
  have keyA : ∀ M ∈ atomSets ag T G, ∀ z ∈ T'.decLabels, z ∈ preA M ↔ gB z ∈ M :=
    fun M _ z _ => memA M z
  have keyB : ∀ M' : Finset (Option (Option S.Y)), ∀ z ∈ T'.decLabels, z ∈ M' ↔ gB z ∈ preB M' :=
    fun M' z hz => by rw [memB, hgh z hz]
  refine ⟨fun hq => le_antisymm ?_ ?_, fun hq hl => le_antisymm ?_ ?_⟩
  · refine R.atomClosure_Rb_le (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε fun M' hM' => ?_
    rw [(key _ (inB M' hM') M' (keyB M')).1 hq]
    exact R.le_atomClosure_Rb (S := S.addLabel (.opt ι)) ag T ε (inB M' hM') _
  · refine R.atomClosure_Rb_le (S := S.addLabel (.opt ι)) ag T ε fun M hM => ?_
    rw [← (key M hM (preA M) (keyA M hM)).1 hq]
    exact R.le_atomClosure_Rb (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε (inA M hM) q
  · refine R.atomClosure_Rf_le (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε fun M' hM' => ?_
    rw [(key _ (inB M' hM') M' (keyB M')).2 hq hl]
    exact R.le_atomClosure_Rf (S := S.addLabel (.opt ι)) ag T ε (inB M' hM') _
  · refine R.atomClosure_Rf_le (S := S.addLabel (.opt ι)) ag T ε fun M hM => ?_
    rw [← (key M hM (preA M) (keyA M hM)).2 hq hl]
    exact R.le_atomClosure_Rf (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε (inA M hM) q

end RF

/-- `odrsuw_t` (the atom closure of variant 6) satisfies (IND) -/
theorem odrsuw_t_IND : (odrsuw_t K).IND := RF.atomClosure_IND _ odrsuw_occOnly odrsuw_IND

/-- the chain, (GSM), (IGC⁻), (IND) and (NSR) version (b) together -/
theorem odrsuw_t_chain_GSM_IGCminus_IND_NSRdom :
    (odrsuw_t ℚ).Chain ∧ (odrsuw_t ℚ).GSM ∧ (odrsuw_t ℚ).IGCminus ∧ (odrsuw_t ℚ).IND ∧ (odrsuw_t ℚ).NSRdom :=
  ⟨odrsuw_t_chain, odrsuw_t_GSM, odrsuw_t_IGCminus, odrsuw_t_IND, odrsuw_t_NSRdom⟩

open GSMlimit Examples RF.ShootIAT in
/-- in the one-node tree `{stop, (go, safe), (go, bad)}` of `one_node_two_safe`, `odrsuw_t`
charges neither safe action and the bad one `1`: having the chain, (GSM) and (IND), it escapes
the theorem through (IGC) alone -/
theorem odrsuw_t_one_node : (odrsuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ vstop = 0 ∧
    (odrsuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ v = 0 ∧ (odrsuw_t ℚ).Rb SgH' agH' TH' ε' Finset.univ vbad = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Responsibility
