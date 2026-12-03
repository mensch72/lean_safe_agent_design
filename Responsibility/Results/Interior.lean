import Responsibility.Results.Separation

/-!
# The interiors: minima over larger groups

The subgroup closure `R.closure` (variant 7 = `odrsuw.g`) and the information-set closure
`R.labelClosure` (variant 8 = `odrsuw.i`) take a maximum over smaller groups.  Their duals take
a minimum over larger ones.

* The *interior* `R.interior`: the least value over the supergroups `G ∪ H`, where `H` ranges
  over the subsets of the agents owning a label of the signature (`allAgents ag S`), so that
  the minimum is finite:  `R°(G) = min { R(G ∪ H) : H ⊆ allAgents ag S }`.  Agents owning no
  label do not matter for a function with (OwnOnly), so under (OwnOnly) this is the minimum
  over all supergroups.
* The *label interior* `R.labelInterior`: the least value over the sets `M` of labels
  containing the group's labels, each given to a fictitious agent (`agFict ag M`):
  `R^l(G) = min { R(fictitious group owning M) : labelsOf ag G ⊆ M }`.

Both lie below `R` (the interior always, the label interior under (OwnOnly)) and satisfy
(GSM) (the interior under (OwnOnly), the label interior by construction).  The interior is the
greatest (GSM)-monotone function below `R` (`RF.interior_greatest`, `RF.interior_isGreatest`),
the label interior the greatest function below `R` that is monotone in the group's labels
(`RF.labelInterior_greatest`).  The fixed-group axioms transfer whenever their side condition
survives enlarging the group; the condition of (IOAci), that the converted node belongs to a
non-member, does not.

For variant 6 (`odrsuw_o`, `odrsuw_l`): both duals keep (GSM), (IGC), (Anon), (NSR), (NRV), (IAT),
(IST), (IZP′), (ICPs), (INA), (INP), (BIL), (AMF), (CAM), (FIU), (OCon), (Relabel), (ULI) and the
example axioms (Norm), (NWT), (NUT), (NFT), (NUD), (UFR), (MFR), (CFR), and fail (NUR), (IOA),
(PContJ), (GPA) (`odrsuw_o_not_IOA`, `odrsuw_o_not_PContJ`, `odrsuw_o_not_GPA`, at the end) and
(IOAci): on the hand-over tree `i` alone is charged `1` at
"hand over, `j` safe" when `j`'s node is an ambiguity node and `0` when it is `j`'s decision,
since the pair, a supergroup, played safely (`odrsuw_o_not_IOAci`); `no_GSM_NSR` forces this.  So
(IOAci) cannot be dropped from `no_GSM_NSR` (`no_GSM_NSR_sharp_IOAci`), and since the interior also
keeps (IND), not from `one_node_two_safe` either (`one_node_two_safe_sharp_IOAci`).  The label
interior also fails (IND) (`odrsuw_l_not_IND`): before two nested nodes of a non-member are
merged, a fictitious group may own exactly one of them, and after the merger it cannot; in the
two witnesses the minimum is attained by owning only the outer, resp. only the inner node.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Agents owning a label -/

section agents
variable {I : Type} [DecidableEq I] {S : Sig}

theorem mem_allAgents_iff {ag : OwnerMap S I} {x : I} : x ∈ allAgents ag S ↔ ∃ y, ag y = x := by
  simp only [allAgents, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, S.mem_ys y, h⟩⟩

/-- extending the agent assignment to a fresh label owned by an old owner adds no agent -/
theorem allAgents_elim (ag : OwnerMap S I) (y₀ : S.Y) (ι : Ix) :
    allAgents (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) (S.addLabel ι) =
      allAgents ag S := by
  ext x
  rw [mem_allAgents_iff, mem_allAgents_iff]
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | none => exact ⟨y₀, rfl⟩
    | some y => exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨some y, rfl⟩

/-- members of `H` outside `B` that lie in `G` can be dropped from `G ∪ H` -/
theorem Interior.union_filter_eq {G H B : Group I} (h : ∀ x ∈ H, x ∈ B ∨ x ∈ G) :
    G ∪ H.filter (· ∈ B) = G ∪ H := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hx | ⟨hx, -⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact (h x hx).elim (fun hb => Or.inr ⟨hx, hb⟩) Or.inl

/-- renaming the agents renames the agents owning a label -/
theorem allAgents_comp {I I' : Type} [DecidableEq I] [DecidableEq I'] {S : Sig} (ag : OwnerMap S I)
    (f : I → I') : allAgents (f ∘ ag) S = (allAgents ag S).image f := by
  ext x
  rw [mem_allAgents_iff, Finset.mem_image]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨ag y, mem_allAgents ag y, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, rfl⟩ := mem_allAgents_iff.1 ha
    exact ⟨y, rfl⟩

/-- along a label map compatible with the agents, every old owner is a new owner -/
theorem allAgents_hom {I : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'} {ag : OwnerMap S I}
    {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) : allAgents ag S ⊆ allAgents ag' S' :=
  fun x hx => by
    obtain ⟨y, rfl⟩ := mem_allAgents_iff.1 hx
    rw [← hag y]; exact mem_allAgents ag' (φ.f y)

/-- … and conversely, if the label map is onto -/
theorem allAgents_hom_eq {I : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'}
    (hφ : Function.Surjective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) : allAgents ag S = allAgents ag' S' := by
  refine Finset.Subset.antisymm (allAgents_hom hag) fun x hx => ?_
  obtain ⟨y', rfl⟩ := mem_allAgents_iff.1 hx
  obtain ⟨y, rfl⟩ := hφ y'
  rw [hag y]; exact mem_allAgents ag y

/-- with a single agent, a group containing it contains every owner -/
theorem allAgents_subset_unit {S : Sig} (ag : S.Y → Unit) {G : Finset Unit} (hG : () ∈ G) :
    allAgents ag S ⊆ G := fun _ _ => hG

/-- with a single agent, a group containing it contains everybody -/
theorem Interior.unit_mem {G : Finset Unit} (hG : () ∈ G) (x : Unit) : x ∈ G := hG

end agents

/-- the interior: the least value over the supergroups `G ∪ H`, `H` a set of agents owning a
label -/
def RF.interior {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) :
    RF K where
  Rb S ag T ε _ G p := (allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun H => R.Rb S ag T ε (G ∪ H) p
  Rf S ag T ε _ G p := (allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun H => R.Rf S ag T ε (G ∪ H) p

namespace RF

variable (R : RF K)

/-! ### Basic facts -/

section basic
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem interior_Rb_le {H : Group I} (hH : H ⊆ allAgents ag S) (p : Path T) :
    R.interior.Rb S ag T ε G p ≤ R.Rb S ag T ε (G ∪ H) p :=
  Finset.inf'_le (fun H => R.Rb S ag T ε (G ∪ H) p) (Finset.mem_powerset.mpr hH)

theorem interior_Rf_le {H : Group I} (hH : H ⊆ allAgents ag S) (p : Path T) :
    R.interior.Rf S ag T ε G p ≤ R.Rf S ag T ε (G ∪ H) p :=
  Finset.inf'_le (fun H => R.Rf S ag T ε (G ∪ H) p) (Finset.mem_powerset.mpr hH)

/-- the interior lies below `R` -/
theorem interior_Rb_le_self (p : Path T) : R.interior.Rb S ag T ε G p ≤ R.Rb S ag T ε G p := by
  have := R.interior_Rb_le ag T ε (G := G) (Finset.empty_subset _) p
  rwa [Finset.union_empty] at this

theorem interior_Rf_le_self (p : Path T) : R.interior.Rf S ag T ε G p ≤ R.Rf S ag T ε G p := by
  have := R.interior_Rf_le ag T ε (G := G) (Finset.empty_subset _) p
  rwa [Finset.union_empty] at this

theorem le_interior_Rb {p : Path T} {x : K} (h : ∀ H ⊆ allAgents ag S, x ≤ R.Rb S ag T ε (G ∪ H) p) :
    x ≤ R.interior.Rb S ag T ε G p :=
  Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ (fun H => R.Rb S ag T ε (G ∪ H) p)
    fun H hH => h H (Finset.mem_powerset.mp hH)

theorem le_interior_Rf {p : Path T} {x : K} (h : ∀ H ⊆ allAgents ag S, x ≤ R.Rf S ag T ε (G ∪ H) p) :
    x ≤ R.interior.Rf S ag T ε G p :=
  Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ (fun H => R.Rf S ag T ε (G ∪ H) p)
    fun H hH => h H (Finset.mem_powerset.mp hH)

theorem exists_interior_Rb_eq (p : Path T) :
    ∃ H ⊆ allAgents ag S, R.interior.Rb S ag T ε G p = R.Rb S ag T ε (G ∪ H) p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun H => R.Rb S ag T ε (G ∪ H) p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

theorem exists_interior_Rf_eq (p : Path T) :
    ∃ H ⊆ allAgents ag S, R.interior.Rf S ag T ε G p = R.Rf S ag T ε (G ∪ H) p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun H => R.Rf S ag T ε (G ∪ H) p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

/-- a group containing every agent owning a label is its own only supergroup -/
theorem interior_Rb_of_allAgents (hG : allAgents ag S ⊆ G) (p : Path T) :
    R.interior.Rb S ag T ε G p = R.Rb S ag T ε G p :=
  le_antisymm (R.interior_Rb_le_self ag T ε p) (R.le_interior_Rb ag T ε fun H hH => by
    rw [Finset.union_eq_left.mpr (hH.trans hG)])

theorem interior_Rf_of_allAgents (hG : allAgents ag S ⊆ G) (p : Path T) :
    R.interior.Rf S ag T ε G p = R.Rf S ag T ε G p :=
  le_antisymm (R.interior_Rf_le_self ag T ε p) (R.le_interior_Rf ag T ε fun H hH => by
    rw [Finset.union_eq_left.mpr (hH.trans hG)])

/-- under (OwnOnly) the interior is monotone in the group -/
theorem interior_Rb_mono (hO : R.OwnOnly) {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.interior.Rb S ag T ε G p ≤ R.interior.Rb S ag T ε G' p := by
  refine R.le_interior_Rb ag T ε fun H _ => ?_
  refine (R.interior_Rb_le ag T ε (H := (G' ∪ H) ∩ allAgents ag S) Finset.inter_subset_right p).trans
    (hO S ag ag T ε _ _ (fun y => ?_) p).1.le
  simp only [Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h => h.elim (fun h => Or.inl (hG h)) (fun h => h.1),
    fun h => (Classical.em (ag y ∈ G)).elim Or.inl fun _ => Or.inr ⟨h, mem_allAgents ag y⟩⟩

theorem interior_Rf_mono (hO : R.OwnOnly) {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.interior.Rf S ag T ε G p ≤ R.interior.Rf S ag T ε G' p := by
  refine R.le_interior_Rf ag T ε fun H _ => ?_
  refine (R.interior_Rf_le ag T ε (H := (G' ∪ H) ∩ allAgents ag S) Finset.inter_subset_right p).trans
    (hO S ag ag T ε _ _ (fun y => ?_) p).2.le
  simp only [Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h => h.elim (fun h => Or.inl (hG h)) (fun h => h.1),
    fun h => (Classical.em (ag y ∈ G)).elim Or.inl fun _ => Or.inr ⟨h, mem_allAgents ag y⟩⟩

end basic

/-! ### Transport -/

section transport
variable {I I' : Type} [DecidableEq I] [DecidableEq I'] {S S' : Sig} {O O' : Type} {ag : OwnerMap S I}
  {ag' : OwnerMap S' I'} {G : Group I} {G' : Group I'} {ε : Event O} [DecidablePred ε]
  {ε' : Event O'} [DecidablePred ε'] {T : GTree S O K} {T' : GTree S' O' K} {p : Path T}
  {p' : Path T'}

theorem interior_Rb_le_of (h : ∀ H' ⊆ allAgents ag' S', ∃ H ⊆ allAgents ag S,
    R.Rb S ag T ε (G ∪ H) p ≤ R.Rb S' ag' T' ε' (G' ∪ H') p') :
    R.interior.Rb S ag T ε G p ≤ R.interior.Rb S' ag' T' ε' G' p' :=
  R.le_interior_Rb ag' T' ε' fun H' hH' => by
    obtain ⟨H, hH, hle⟩ := h H' hH'
    exact (R.interior_Rb_le ag T ε hH p).trans hle

theorem interior_Rf_le_of (h : ∀ H' ⊆ allAgents ag' S', ∃ H ⊆ allAgents ag S,
    R.Rf S ag T ε (G ∪ H) p ≤ R.Rf S' ag' T' ε' (G' ∪ H') p') :
    R.interior.Rf S ag T ε G p ≤ R.interior.Rf S' ag' T' ε' G' p' :=
  R.le_interior_Rf ag' T' ε' fun H' hH' => by
    obtain ⟨H, hH, hle⟩ := h H' hH'
    exact (R.interior_Rf_le ag T ε hH p).trans hle

/-- equal agents owning labels, equal values on every supergroup: equal interiors -/
theorem interior_Rb_eq_of {ag' : OwnerMap S' I} (hA : allAgents ag S = allAgents ag' S')
    (h : ∀ H ⊆ allAgents ag S, R.Rb S ag T ε (G ∪ H) p = R.Rb S' ag' T' ε' (G ∪ H) p') :
    R.interior.Rb S ag T ε G p = R.interior.Rb S' ag' T' ε' G p' :=
  le_antisymm (R.interior_Rb_le_of fun H' hH' => ⟨H', hA ▸ hH', (h H' (hA ▸ hH')).le⟩)
    (R.interior_Rb_le_of fun H hH => ⟨H, hA ▸ hH, (h H hH).ge⟩)

theorem interior_Rf_eq_of {ag' : OwnerMap S' I} (hA : allAgents ag S = allAgents ag' S')
    (h : ∀ H ⊆ allAgents ag S, R.Rf S ag T ε (G ∪ H) p = R.Rf S' ag' T' ε' (G ∪ H) p') :
    R.interior.Rf S ag T ε G p = R.interior.Rf S' ag' T' ε' G p' :=
  le_antisymm (R.interior_Rf_le_of fun H' hH' => ⟨H', hA ▸ hH', (h H' (hA ▸ hH')).le⟩)
    (R.interior_Rf_le_of fun H hH => ⟨H, hA ▸ hH, (h H hH).ge⟩)

end transport

/-! ### (GSM), and the interior as the greatest (GSM)-monotone function below `R` -/

/-- the interior lies below `R` -/
theorem interior_le : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
    R.interior.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ R.interior.Rf S ag T ε G p ≤ R.Rf S ag T ε G p :=
  fun _ ag T ε _ _ p => ⟨R.interior_Rb_le_self ag T ε p, R.interior_Rf_le_self ag T ε p⟩

theorem interior_GSM (hO : R.OwnOnly) : R.interior.GSM :=
  fun _ ag T _ ε _ _ _ hG p => ⟨R.interior_Rb_mono ag T ε hO hG p, R.interior_Rf_mono ag T ε hO hG p⟩

/-- every (GSM)-monotone function below `R` lies below the interior (on well-formed trees,
where (GSM) applies) -/
theorem interior_greatest (R' : RF K) (hR' : R'.GSM)
    (hle : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R'.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ R'.Rf S ag T ε G p ≤ R.Rf S ag T ε G p) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R'.Rb S ag T ε G p ≤ R.interior.Rb S ag T ε G p ∧
        R'.Rf S ag T ε G p ≤ R.interior.Rf S ag T ε G p :=
  fun S ag T hT ε _ G p =>
    ⟨R.le_interior_Rb ag T ε fun H _ =>
        (hR' S ag T hT ε G (G ∪ H) Finset.subset_union_left p).1.trans (hle S ag T ε (G ∪ H) p).1,
      R.le_interior_Rf ag T ε fun H _ =>
        (hR' S ag T hT ε G (G ∪ H) Finset.subset_union_left p).2.trans (hle S ag T ε (G ∪ H) p).2⟩

/-- under (OwnOnly), the interior is the greatest (GSM)-monotone function below `R` -/
theorem interior_isGreatest (hO : R.OwnOnly) :
    R.interior.GSM ∧
      (∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
        [DecidablePred ε] (G : Group I) (p : Path T),
        R.interior.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ R.interior.Rf S ag T ε G p ≤ R.Rf S ag T ε G p) ∧
      ∀ R' : RF K, R'.GSM →
        (∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
          (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
          R'.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ R'.Rf S ag T ε G p ≤ R.Rf S ag T ε G p) →
        ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
          ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
          R'.Rb S ag T ε G p ≤ R.interior.Rb S ag T ε G p ∧
            R'.Rf S ag T ε G p ≤ R.interior.Rf S ag T ε G p :=
  ⟨R.interior_GSM hO, R.interior_le, fun R' hR' hle => R.interior_greatest R' hR' hle⟩

/-! ### Tameness -/

theorem interior_tame (hT : R.Tame) : R.interior.Tame where
  Rb_nonneg S ag T ε _ G p := by
    obtain ⟨H, -, h⟩ := R.exists_interior_Rb_eq ag T ε (G := G) p
    rw [h]; exact hT.Rb_nonneg S ag T ε _ p
  Rf_nonneg S ag T ε _ G p := by
    obtain ⟨H, -, h⟩ := R.exists_interior_Rf_eq ag T ε (G := G) p
    rw [h]; exact hT.Rf_nonneg S ag T ε _ p
  Rb_empty S ag T ε _ p := by
    obtain ⟨H, -, h⟩ := R.exists_interior_Rb_eq ag T ε (G := ∅) p
    exact le_antisymm ((R.interior_Rb_le_self ag T ε p).trans (hT.Rb_empty S ag T ε p).le)
      (h ▸ hT.Rb_nonneg S ag T ε _ p)
  Rf_empty S ag T ε _ p := by
    obtain ⟨H, -, h⟩ := R.exists_interior_Rf_eq ag T ε (G := ∅) p
    exact le_antisymm ((R.interior_Rf_le_self ag T ε p).trans (hT.Rf_empty S ag T ε p).le)
      (h ▸ hT.Rf_nonneg S ag T ε _ p)

theorem interior_rfNotMem (hT : R.Tame) (hN : R.RfNotMem) : R.interior.RfNotMem :=
  fun S ag T ε _ G p h => le_antisymm ((R.interior_Rf_le_self ag T ε p).trans (hN S ag T ε G p h).le)
    ((R.interior_tame hT).Rf_nonneg S ag T ε G p)

/-! ### Invariance axioms whose side condition survives enlarging the group -/

/-- invariance under a local rewrite transfers to the interior whenever the side condition is
monotone in the group -/
theorem interior_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G H : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T'), G ⊆ H →
      cond I O S ag G T T' h → cond I O S ag H T T' h)
    (hR : R.InvariantUnder L bk cond) : R.interior.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.interior_Rb_eq_of rfl fun H _ =>
      (hR S ag hT hT' h ε (G ∪ H) (hcond I O S ag G _ T T' h Finset.subset_union_left hc) q).1 hq,
    fun hq => R.interior_Rf_eq_of rfl fun H _ =>
      (hR S ag hT hT' h ε (G ∪ H) (hcond I O S ag G _ T T' h Finset.subset_union_left hc) q).2 hq⟩

theorem interior_IATchn (hR : R.IATchn) : R.interior.IATchn :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_Reindex (hR : R.Reindex) : R.interior.Reindex :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_IZP (hR : R.IZP) : R.interior.IZP :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_IZP' (hR : R.IZP') : R.interior.IZP' :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem interior_ICPs (hR : R.ICPs) : R.interior.ICPs :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_INA (hR : R.INA) : R.interior.INA :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_INP (hR : R.INP) : R.interior.INP :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem interior_IST (hR : R.IST) : R.interior.IST :=
  R.interior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem interior_IATdec (hR : R.IATdec) : R.interior.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.interior_Rb_eq_of rfl fun H _ => (hR S ι κ ag hT hT' h ε (G ∪ H) hc q).1 hq,
    fun hq => R.interior_Rf_eq_of rfl fun H _ => (hR S ι κ ag hT hT' h ε (G ∪ H) hc q).2 hq⟩

theorem interior_IAT (hR : R.IAT) : R.interior.IAT := ⟨R.interior_IATchn hR.1, R.interior_IATdec hR.2⟩

/-- (IND) transfers: the merged node keeps its owner, so the agents owning a label are the
same before and after the merger -/
theorem interior_IND (hR : R.IND) : R.interior.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  have hA := allAgents_elim (S := S.addLabel (.opt ι)) ag none (.sum (S.act y') ι)
  exact ⟨fun hq => R.interior_Rb_eq_of hA fun H _ =>
      (hR S y' ι ag hT hT' h ε (G ∪ H) hag c1 c2 c3 c4 c5 q).1 hq,
    fun hq hql => R.interior_Rf_eq_of hA fun H _ =>
      (hR S y' ι ag hT hT' h ε (G ∪ H) hag c1 c2 c3 c4 c5 q).2 hq hql⟩

theorem interior_BIL (hR : R.BIL) : R.interior.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact R.interior_Rb_eq_of rfl fun H _ => hR S ag T hT ε (G ∪ H) p q hp hq hpq

/-! ### Monotonicity axioms -/

theorem interior_AMF (hR : R.AMF) : R.interior.AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  exact R.interior_Rf_le_of fun H hH => ⟨H, hH, hR S ag hT hT' h ε (G ∪ H) q hq⟩

theorem interior_CAM (hR : R.CAM) : R.interior.CAM := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1
  exact R.interior_Rf_le_of fun H hH => ⟨H, (allAgents_elim ag y ι).symm ▸ hH,
    hR S ι ag y hwf hwf' h ε (G ∪ H) q hlab hloc (Finset.mem_union_left _ hy) hc1⟩

theorem interior_PAM (hR : R.PAM) : R.interior.PAM := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1 r hr
  exact R.interior_Rb_le_of fun H hH => ⟨H, (allAgents_elim ag y ι).symm ▸ hH,
    hR S ι ag y hwf hwf' h ε (G ∪ H) q hlab hloc (Finset.mem_union_left _ hy) hc1 r hr⟩

/-! ### Symmetry and renaming -/

theorem interior_IGC (hR : R.IGC) : R.interior.IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  have hm : ∀ H : Group I, i ∈ G ∪ H ∧ i' ∈ G ∪ H := fun H =>
    ⟨Finset.mem_union_left _ hi, Finset.mem_union_left _ hi'⟩
  -- an agent of the merged assignment is an old agent or `i ∈ G`, and conversely with `i'`
  have h1 : ∀ x ∈ allAgents (fun y => if ag y = i' then i else ag y) S,
      x ∈ allAgents ag S ∨ x ∈ G := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_allAgents_iff.1 hx
    by_cases hy : ag y = i'
    · simp only [hy, ite_true]; exact Or.inr hi
    · simp only [hy, ite_false]; exact Or.inl (mem_allAgents ag y)
  have h2 : ∀ x ∈ allAgents ag S, x ∈ allAgents (fun y => if ag y = i' then i else ag y) S ∨ x ∈ G := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_allAgents_iff.1 hx
    by_cases hy : ag y = i'
    · rw [hy]; exact Or.inr hi'
    · refine Or.inl (mem_allAgents_iff.2 ⟨y, ?_⟩)
      simp only [hy, ite_false]
  constructor
  · apply le_antisymm
    · refine R.interior_Rb_le_of fun H hH => ⟨H.filter (· ∈ allAgents (fun y => if ag y = i' then i else ag y) S),
        fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
      rw [Interior.union_filter_eq fun x hx => h2 x (hH hx),
        (hR S ag T hT ε (G ∪ H) i i' (hm H).1 (hm H).2 p).1]
    · refine R.interior_Rb_le_of fun H hH => ⟨H.filter (· ∈ allAgents ag S),
        fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
      rw [Interior.union_filter_eq fun x hx => h1 x (hH hx),
        (hR S ag T hT ε (G ∪ H) i i' (hm H).1 (hm H).2 p).1]
  · apply le_antisymm
    · refine R.interior_Rf_le_of fun H hH => ⟨H.filter (· ∈ allAgents (fun y => if ag y = i' then i else ag y) S),
        fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
      rw [Interior.union_filter_eq fun x hx => h2 x (hH hx),
        (hR S ag T hT ε (G ∪ H) i i' (hm H).1 (hm H).2 p).2]
    · refine R.interior_Rf_le_of fun H hH => ⟨H.filter (· ∈ allAgents ag S),
        fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
      rw [Interior.union_filter_eq fun x hx => h1 x (hH hx),
        (hR S ag T hT ε (G ∪ H) i i' (hm H).1 (hm H).2 p).2]

theorem interior_Anon (hR : R.Anon) : R.interior.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  have kb : ∀ K : Group I, R.Rb S (f ∘ ag) T ε (K.image f) p = R.Rb S ag T ε K p :=
    fun K => (hR S ag T hT ε K f hf p).1
  have kf : ∀ K : Group I, R.Rf S (f ∘ ag) T ε (K.image f) p = R.Rf S ag T ε K p :=
    fun K => (hR S ag T hT ε K f hf p).2
  have himg : ∀ H ⊆ allAgents ag S, H.image f ⊆ allAgents (f ∘ ag) S := fun H hH => by
    rw [allAgents_comp]; exact Finset.image_subset_image hH
  constructor
  · apply le_antisymm
    · refine R.interior_Rb_le_of fun H hH => ⟨H.image f, himg H hH, ?_⟩
      rw [← Finset.image_union, kb]
    · refine R.interior_Rb_le_of fun H' hH' => ?_
      rw [allAgents_comp] at hH'
      obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.mp hH'
      exact ⟨H, hH, by rw [← Finset.image_union, kb]⟩
  · apply le_antisymm
    · refine R.interior_Rf_le_of fun H hH => ⟨H.image f, himg H hH, ?_⟩
      rw [← Finset.image_union, kf]
    · refine R.interior_Rf_le_of fun H' hH' => ?_
      rw [allAgents_comp] at hH'
      obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.mp hH'
      exact ⟨H, hH, by rw [← Finset.image_union, kf]⟩

theorem interior_OCon (hR : R.OCon) : R.interior.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  exact ⟨R.interior_Rb_eq_of rfl fun H _ => (hR S ag T hT ε ε' g hg (G ∪ H) q).1,
    R.interior_Rf_eq_of rfl fun H _ => (hR S ag T hT ε ε' g hg (G ∪ H) q).2⟩

theorem interior_Relabel (hR : R.Relabel) : R.interior.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  have hA := (allAgents_hom_eq hφ.2 hag).symm
  exact ⟨R.interior_Rb_eq_of hA fun H _ => (hR S S' φ hφ ag ag' hag T hT ε (G ∪ H) q).1,
    R.interior_Rf_eq_of hA fun H _ => (hR S S' φ hφ ag ag' hag T hT ε (G ∪ H) q).2⟩

/-- along an injective label map, an agent owning a new label only matters through the labels
it owns: under (OwnOnly) the interiors agree as soon as `R` agrees on every group -/
theorem interior_eq_of_hom (hO : R.OwnOnly) {I O O' : Type} [DecidableEq I] {S S' : Sig}
    {φ : SigHom S S'} {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {T : GTree S O K} {T' : GTree S' O' K} {ε : Event O} [DecidablePred ε] {ε' : Event O'}
    [DecidablePred ε'] (G : Group I) (q : Path T') (q₀ : Path T)
    (hk : ∀ K : Group I, R.Rb S' ag' T' ε' K q = R.Rb S ag T ε K q₀ ∧
      R.Rf S' ag' T' ε' K q = R.Rf S ag T ε K q₀) :
    R.interior.Rb S' ag' T' ε' G q = R.interior.Rb S ag T ε G q₀ ∧
      R.interior.Rf S' ag' T' ε' G q = R.interior.Rf S ag T ε G q₀ := by
  have hown : ∀ H : Group I, ∀ y, ag y ∈ G ∪ H ∩ allAgents ag S ↔ ag y ∈ G ∪ H := fun H y => by
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => h.elim Or.inl fun h => Or.inr h.1,
      fun h => h.elim Or.inl fun h => Or.inr ⟨h, mem_allAgents ag y⟩⟩
  constructor
  · apply le_antisymm
    · exact R.interior_Rb_le_of fun H hH => ⟨H, hH.trans (allAgents_hom hag), (hk (G ∪ H)).1.le⟩
    · refine R.interior_Rb_le_of fun H' _ => ⟨H' ∩ allAgents ag S, Finset.inter_subset_right, ?_⟩
      rw [(hO S ag ag T ε _ _ (hown H') q₀).1, (hk (G ∪ H')).1]
  · apply le_antisymm
    · exact R.interior_Rf_le_of fun H hH => ⟨H, hH.trans (allAgents_hom hag), (hk (G ∪ H)).2.le⟩
    · refine R.interior_Rf_le_of fun H' _ => ⟨H' ∩ allAgents ag S, Finset.inter_subset_right, ?_⟩
      rw [(hO S ag ag T ε _ _ (hown H') q₀).2, (hk (G ∪ H')).2]

theorem interior_ULI (hO : R.OwnOnly) (hR : R.ULI) : R.interior.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  exact R.interior_eq_of_hom hO (φ := S.addLabelHom ι) hag G q _ fun K => hR S ι ag ag' hag T hT ε K q

theorem interior_IsoInv (hO : R.OwnOnly) (hR : R.IsoInv) : R.interior.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact R.interior_eq_of_hom hO hag G q _ fun K => hR S S' φ hf g ag ag' hag h hT ε ε' hε K q

/-! ### (NSR), (NUR), (NRV) -/

theorem interior_NSR (hT : R.Tame) (hR : R.NSR) : R.interior.NSR := by
  intro I O _ S ag T hwf ε _ G hci σ hsafe q hq hf
  exact le_antisymm ((R.interior_Rb_le_self ag T ε q).trans (hR S ag T hwf ε G hci σ hsafe q hq hf).le)
    ((R.interior_tame hT).Rb_nonneg S ag T ε G q)

theorem interior_NUR (hT : R.Tame) (hR : R.NUR) : R.interior.NUR := by
  intro I O _ S ag T hwf ε _ G
  obtain ⟨σ, hσ⟩ := hR S ag T hwf ε G
  exact ⟨σ, fun q hq hf => le_antisymm ((R.interior_Rb_le_self ag T ε q).trans (hσ q hq hf).le)
    ((R.interior_tame hT).Rb_nonneg S ag T ε G q)⟩

/-- (NRV) with the group of all agents owning a label as the responsible group -/
def NRVall : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε → 0 < R.Rb S ag T ε (allAgents ag S) q

theorem NRVall.NRV {R : RF K} (h : R.NRVall) : R.NRV := fun S ag T hT ε _ hnu hε q hq =>
  ⟨allAgents ag S, allAgents_nonempty ag ε hnu hε q hq, h S ag T hT ε hnu hε q hq⟩

/-- (NRV) transfers when the witness is the group of all agents: it is its own only supergroup -/
theorem interior_NRVall (hR : R.NRVall) : R.interior.NRVall := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  rw [R.interior_Rb_of_allAgents ag T ε subset_rfl]
  exact hR S ag T hT ε hnu hε q hq

theorem interior_NRV (hR : R.NRVall) : R.interior.NRV := NRVall.NRV (R.interior_NRVall hR)

/-! ### The example axioms of a single agent -/

theorem interior_Norm_iff : R.interior.Norm ↔ R.Norm := by
  unfold RF.Norm
  rw [R.interior_Rf_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide)),
    R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide)),
    R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide))]

theorem interior_NWT_iff : R.interior.NWT ↔ R.NWT := by
  unfold RF.NWT
  rw [R.interior_Rf_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide))]

theorem interior_NUT_iff : R.interior.NUT ↔ R.NUT := by
  unfold RF.NUT
  rw [R.interior_Rf_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide))]

theorem interior_UFR_iff : R.interior.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide))]

theorem interior_CFR_iff : R.interior.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit _ (by decide))]

theorem interior_OPR_iff : R.interior.OPR ↔ R.OPR := by
  unfold RF.OPR
  simp only [R.interior_Rf_of_allAgents _ _ _ (allAgents_subset_unit Examples.MinProb.ag
      (by decide : () ∈ Examples.MinProb.G)),
    R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit Examples.MinProb.ag
      (by decide : () ∈ Examples.MinProb.G))]

theorem interior_MAR_iff : R.interior.MAR ↔ R.MAR := by
  unfold RF.MAR
  simp only [R.interior_Rb_of_allAgents _ _ _ (allAgents_subset_unit Examples.Multiple.ag
      (by decide : () ∈ Examples.Multiple.G))]

end RF

end Responsibility

/-! ### The interior of variant 6 -/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- (NRV) for variant 6 with the group of all agents as the witness (the proof of `odrsuw_NRV`) -/
theorem odrsuw_NRVall : (odrsuw (ownerInfos K)).NRVall := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  show 0 < Rb_odrsuw ownerInfo ag (allAgents ag S) ε T q
  calc (0 : K) < 1 := by norm_num
    _ = Rb_lbods ag (allAgents ag S) ε T q := (Rb_lbods_allAgents ag ε hT hnu hε q hq).symm
    _ ≤ Rb_odrsuw ownerInfo ag (allAgents ag S) ε T q := Rb_lbods_le_Rb_odrsuw ag _ ε hT hnu (mem_allAgents ag) q

/-- the interior of variant 6 -/
def odrsuw_o : RF K := (odrsuw (ownerInfos K)).interior

theorem odrsuw_o_le_odrsuw : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
    odrsuw_o.Rb S ag T ε G p ≤ (odrsuw (ownerInfos K)).Rb S ag T ε G p ∧
      odrsuw_o.Rf S ag T ε G p ≤ (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  RF.interior_le _
theorem odrsuw_o_tame : (odrsuw_o.Tame (K := K)) := RF.interior_tame _ (odrsuw_tame _)
theorem odrsuw_o_GSM : (odrsuw_o.GSM (K := K)) := RF.interior_GSM _ odrsuw_ownOnly
theorem odrsuw_o_IGC : (odrsuw_o.IGC (K := K)) := RF.interior_IGC _ odrsuw_IGC
theorem odrsuw_o_Anon : (odrsuw_o.Anon (K := K)) := RF.interior_Anon _ odrsuw_Anon
theorem odrsuw_o_IND : (odrsuw_o.IND (K := K)) := RF.interior_IND _ odrsuw_IND
theorem odrsuw_o_IATchn : (odrsuw_o.IATchn (K := K)) := RF.interior_IATchn _ odrsuw_IATchn
theorem odrsuw_o_IATdec : (odrsuw_o.IATdec (K := K)) := RF.interior_IATdec _ odrsuw_IATdec
theorem odrsuw_o_IAT : (odrsuw_o.IAT (K := K)) := ⟨odrsuw_o_IATchn, odrsuw_o_IATdec⟩
theorem odrsuw_o_IST : (odrsuw_o.IST (K := K)) := RF.interior_IST _ odrsuw_IST
theorem odrsuw_o_IZP' : (odrsuw_o.IZP' (K := K)) := RF.interior_IZP' _ odrsuw_IZP'
theorem odrsuw_o_ICPs : (odrsuw_o.ICPs (K := K)) := RF.interior_ICPs _ odrsuw_ICPs
theorem odrsuw_o_INA : (odrsuw_o.INA (K := K)) := RF.interior_INA _ odrsuw_INA
theorem odrsuw_o_INP : (odrsuw_o.INP (K := K)) := RF.interior_INP _ odrsuw_INP
theorem odrsuw_o_BIL : (odrsuw_o.BIL (K := K)) := RF.interior_BIL _ (odrsuw_BIL _)
theorem odrsuw_o_AMF : (odrsuw_o.AMF (K := K)) := RF.interior_AMF _ odrsuw_AMF
theorem odrsuw_o_CAM : (odrsuw_o.CAM (K := K)) := RF.interior_CAM _ odrsuw_CAM
theorem odrsuw_o_OCon : (odrsuw_o.OCon (K := K)) := RF.interior_OCon _ odrsuw_OCon
theorem odrsuw_o_Relabel : (odrsuw_o.Relabel (K := K)) := RF.interior_Relabel _ odrsuw_Relabel
theorem odrsuw_o_ULI : (odrsuw_o.ULI (K := K)) := RF.interior_ULI _ odrsuw_ownOnly odrsuw_ULI
theorem odrsuw_o_IsoInv : (odrsuw_o.IsoInv (K := K)) := RF.interior_IsoInv _ odrsuw_ownOnly odrsuw_IsoInv
theorem odrsuw_o_NSR : (odrsuw_o.NSR (K := K)) := RF.interior_NSR _ (odrsuw_tame _) odrsuw_NSR
theorem odrsuw_o_NRV : (odrsuw_o.NRV (K := K)) := RF.interior_NRV _ odrsuw_NRVall
theorem odrsuw_o_Norm : (odrsuw_o.Norm (K := ℚ)) := (RF.interior_Norm_iff _).2 odrsuw_Norm
theorem odrsuw_o_NWT : (odrsuw_o.NWT (K := ℚ)) := (RF.interior_NWT_iff _).2 odrsuw_NWT
theorem odrsuw_o_NUT : (odrsuw_o.NUT (K := ℚ)) := (RF.interior_NUT_iff _).2 odrsuw_NUT
theorem odrsuw_o_UFR : (odrsuw_o.UFR (K := ℚ)) := (RF.interior_UFR_iff _).2 odrsuw_UFR
theorem odrsuw_o_CFR : (odrsuw_o.CFR (K := ℚ)) := (RF.interior_CFR_iff _).2 odrsuw_CFR

/-- (FIU): variant 6 gives every group the same forward responsibility at nodes with the
same label -/
theorem odrsuw_o_FIU : (odrsuw_o.FIU (K := K)) := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact (odrsuw (ownerInfos K)).interior_Rf_eq_of rfl fun H _ => Rf_odrsuw_ownerInfo_congr ag ({i} ∪ H) ε hp hq

/-! #### Rock throwing (Fig. 1(b)) -/

namespace Examples.Throw

/-- each thrower is charged `1` at "both threw", the pair `2` (as by variant 6: no supergroup
charges less) -/
theorem Rb_odrsuw_o_v6_i : odrsuw_o.Rb Sg ag T ε Gi v6 = 1 := by decide +kernel
theorem Rb_odrsuw_o_v6_j : odrsuw_o.Rb Sg ag T ε Gj v6 = 1 := by decide +kernel
theorem Rb_odrsuw_o_v6_ij : odrsuw_o.Rb Sg ag T ε Gij v6 = 2 := by decide +kernel
/-- forward responsibility: `1` for `i` at its two nodes, for `j` at the root, for the pair at
all three -/
theorem Rf_odrsuw_o_v1_i : odrsuw_o.Rf Sg ag T ε Gi v1 = 1 := by decide +kernel
theorem Rf_odrsuw_o_v2_i : odrsuw_o.Rf Sg ag T ε Gi v2 = 1 := by decide +kernel
theorem Rf_odrsuw_o_root_j : odrsuw_o.Rf Sg ag T ε Gj .here = 1 := by decide +kernel
theorem Rf_odrsuw_o_root_ij : odrsuw_o.Rf Sg ag T ε Gij .here = 1 := by decide +kernel
theorem Rf_odrsuw_o_v1_ij : odrsuw_o.Rf Sg ag T ε Gij v1 = 1 := by decide +kernel
theorem Rf_odrsuw_o_v2_ij : odrsuw_o.Rf Sg ag T ε Gij v2 = 1 := by decide +kernel

end Examples.Throw

theorem odrsuw_o_NFT : (odrsuw_o.NFT (K := ℚ)) := Examples.Throw.Rf_odrsuw_o_v1_i
theorem odrsuw_o_NUD : (odrsuw_o.NUD (K := ℚ)) := Examples.Throw.Rf_odrsuw_o_v2_i
theorem odrsuw_o_MFR : (odrsuw_o.MFR (K := ℚ)) := Examples.Throw.Rb_odrsuw_o_v6_i

/-- (NUR) fails as for variant 6: the climate example has a single agent -/
theorem odrsuw_o_not_NUR : ¬ (odrsuw_o.NUR (K := ℚ)) := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  refine climate_no_avoiding (fun q => odrsuw_o.Rb Examples.Climate.Sg Examples.Climate.ag
    Examples.Climate.T Examples.Climate.ε Examples.Climate.G q) ?_ ?_ σ hσ
  · show (odrsuw (ownerInfos ℚ)).interior.Rb _ _ _ _ _ _ = 1
    rw [RF.interior_Rb_of_allAgents _ _ _ _ (allAgents_subset_unit _ (by decide))]
    exact Examples.Climate.Rb_odrsuw_v10
  · show (odrsuw (ownerInfos ℚ)).interior.Rb _ _ _ _ _ _ = 1
    rw [RF.interior_Rb_of_allAgents _ _ _ _ (allAgents_subset_unit _ (by decide))]
    exact Examples.Climate.Rb_odrsuw_v11

/-! #### The hand-over tree: (IOAci) fails -/

namespace GSMlimit

open Examples RF.ShootIAT

/-- in the hand-over tree `V` the shooter `i` is not charged at "hand over, `j` safe": the pair
is a supergroup and played safely -/
theorem Rb_odrsuw_o_V_o1 : (odrsuw_o.Rb (K := ℚ)) S'' ag'' (V (K := ℚ)) ε' {false} o1 = 0 := by decide +kernel
theorem Rb_odrsuw_o_V_o1_pair : (odrsuw_o.Rb (K := ℚ)) S'' ag'' (V (K := ℚ)) ε' Finset.univ o1 = 0 := by decide +kernel
/-- after `j`'s node is turned into an ambiguity node (`W`), `j` owns no node, every
supergroup of `{i}` charges `1` -/
theorem Rb_odrsuw_o_W_w1 : (odrsuw_o.Rb (K := ℚ)) S'' ag'' (W (K := ℚ)) ε' {false} w1 = 1 := by decide +kernel

/-- the one-node tree with two safe actions: the single agent is charged `0` for each safe
action and `1` for the bad one, as by variant 6 (the agent is the only one) -/
theorem Rb_odrsuw_o_TH'_v : (odrsuw_o.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ v = 0 := by decide +kernel
theorem Rb_odrsuw_o_TH'_vstop : (odrsuw_o.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ vstop = 0 := by decide +kernel
theorem Rb_odrsuw_o_TH'_vbad : (odrsuw_o.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ vbad = 1 := by decide +kernel
theorem Rf_odrsuw_o_TH'_root : (odrsuw_o.Rf (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ .here = 1 := by decide +kernel

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- the interior of variant 6 fails (IOAci): turning `j`'s node of the hand-over tree into an
ambiguity node removes the pair's safe strategy from `i`'s supergroups (`1` against `0`) -/
theorem odrsuw_o_not_IOAci : ¬ (odrsuw_o.IOAci (K := ℚ)) := by
  intro h
  have := (h S'' ag'' wfV wfW hV ε' {false} cond w1).1 rfl
  rw [back_w1, Rb_odrsuw_o_W_w1, Rb_odrsuw_o_V_o1] at this
  norm_num at this

/-- the failure is forced: the interior of variant 6 has (GSM), (NSR) and every other
hypothesis of `no_GSM_NSR` -/
theorem odrsuw_o_not_IOAci_of_chain : ¬ (odrsuw_o.IOAci (K := ℚ)) := fun h =>
  no_GSM_NSR _ odrsuw_o_OCon odrsuw_o_Relabel odrsuw_o_IATdec odrsuw_o_CFR odrsuw_o_Anon odrsuw_o_ULI h
    odrsuw_o_GSM odrsuw_o_NSR

/-- (IOAci) cannot be dropped from `no_GSM_NSR`: the interior of variant 6 has every other
hypothesis -/
theorem no_GSM_NSR_sharp_IOAci :
    (odrsuw_o (K := ℚ)).OCon ∧ (odrsuw_o (K := ℚ)).Relabel ∧ (odrsuw_o (K := ℚ)).IATdec ∧ (odrsuw_o (K := ℚ)).CFR ∧ (odrsuw_o (K := ℚ)).Anon ∧ (odrsuw_o (K := ℚ)).ULI ∧
      (odrsuw_o (K := ℚ)).GSM ∧ (odrsuw_o (K := ℚ)).NSR ∧ ¬ (odrsuw_o (K := ℚ)).IOAci :=
  ⟨odrsuw_o_OCon, odrsuw_o_Relabel, odrsuw_o_IATdec, odrsuw_o_CFR, odrsuw_o_Anon, odrsuw_o_ULI, odrsuw_o_GSM,
    odrsuw_o_NSR, odrsuw_o_not_IOAci⟩

open GSMlimit RF.ShootIAT in
/-- nor from `one_node_two_safe`: the interior of variant 6 has (GSM), (IGC), (IND) and the
chain without (IOAci), and charges the safe action (go, safe) of the one-node tree `0` -/
theorem one_node_two_safe_sharp_IOAci :
    (odrsuw_o (K := ℚ)).OCon ∧ (odrsuw_o (K := ℚ)).Relabel ∧ (odrsuw_o (K := ℚ)).IATdec ∧ (odrsuw_o (K := ℚ)).CFR ∧ (odrsuw_o (K := ℚ)).Anon ∧ (odrsuw_o (K := ℚ)).ULI ∧
      (odrsuw_o (K := ℚ)).GSM ∧ (odrsuw_o (K := ℚ)).IGC ∧ (odrsuw_o (K := ℚ)).IND ∧ ¬ (odrsuw_o (K := ℚ)).IOAci ∧
      (odrsuw_o (K := ℚ)).Rb SgH' agH' TH' ε' Finset.univ v = 0 :=
  ⟨odrsuw_o_OCon, odrsuw_o_Relabel, odrsuw_o_IATdec, odrsuw_o_CFR, odrsuw_o_Anon, odrsuw_o_ULI, odrsuw_o_GSM,
    odrsuw_o_IGC, odrsuw_o_IND, odrsuw_o_not_IOAci, Rb_odrsuw_o_TH'_v⟩

end Responsibility

/-! ### The label interior -/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the label interior: the least value over the sets `M ⊇ labelsOf ag G` of labels, each given
to a fictitious agent (`M = labelsOf ag G ∪ N` for a set `N` of labels) -/
def RF.labelInterior {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) :
    RF K where
  Rb S ag T ε _ G p := S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun N => R.Rb S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p
  Rf S ag T ε _ G p := S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun N => R.Rf S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p

theorem labelsOf_agFict {I : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (M : Finset S.Y) :
    labelsOf (agFict ag M) ({none} : Finset (Option I)) = M :=
  Finset.ext fun y => by rw [mem_labelsOf, agFict_mem_iff]

namespace RF

variable (R : RF K)

/-! #### Basic facts -/

section basic
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem labelInterior_Rb_le {M : Finset S.Y} (hM : labelsOf ag G ⊆ M) (p : Path T) :
    R.labelInterior.Rb S ag T ε G p ≤ R.Rb S (agFict ag M) T ε {none} p := by
  have := Finset.inf'_le (fun N => R.Rb S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p)
    (Finset.mem_powerset.mpr fun y _ => List.mem_toFinset.2 (S.mem_ys y) : M ∈ S.ys.toFinset.powerset)
  rwa [Finset.union_eq_right.mpr hM] at this

theorem labelInterior_Rf_le {M : Finset S.Y} (hM : labelsOf ag G ⊆ M) (p : Path T) :
    R.labelInterior.Rf S ag T ε G p ≤ R.Rf S (agFict ag M) T ε {none} p := by
  have := Finset.inf'_le (fun N => R.Rf S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p)
    (Finset.mem_powerset.mpr fun y _ => List.mem_toFinset.2 (S.mem_ys y) : M ∈ S.ys.toFinset.powerset)
  rwa [Finset.union_eq_right.mpr hM] at this

theorem le_labelInterior_Rb {p : Path T} {x : K}
    (h : ∀ M, labelsOf ag G ⊆ M → x ≤ R.Rb S (agFict ag M) T ε {none} p) :
    x ≤ R.labelInterior.Rb S ag T ε G p :=
  Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ _ fun _ _ => h _ Finset.subset_union_left

theorem le_labelInterior_Rf {p : Path T} {x : K}
    (h : ∀ M, labelsOf ag G ⊆ M → x ≤ R.Rf S (agFict ag M) T ε {none} p) :
    x ≤ R.labelInterior.Rf S ag T ε G p :=
  Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ _ fun _ _ => h _ Finset.subset_union_left

theorem exists_labelInterior_Rb_eq (p : Path T) : ∃ M, labelsOf ag G ⊆ M ∧
    R.labelInterior.Rb S ag T ε G p = R.Rb S (agFict ag M) T ε {none} p := by
  obtain ⟨N, -, h⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun N => R.Rb S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p
  exact ⟨_, Finset.subset_union_left, h⟩

theorem exists_labelInterior_Rf_eq (p : Path T) : ∃ M, labelsOf ag G ⊆ M ∧
    R.labelInterior.Rf S ag T ε G p = R.Rf S (agFict ag M) T ε {none} p := by
  obtain ⟨N, -, h⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩
    fun N => R.Rf S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p
  exact ⟨_, Finset.subset_union_left, h⟩

/-- the label interior is monotone in the group, by construction -/
theorem labelInterior_Rb_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.labelInterior.Rb S ag T ε G p ≤ R.labelInterior.Rb S ag T ε G' p :=
  R.le_labelInterior_Rb ag T ε fun _ hM =>
    R.labelInterior_Rb_le ag T ε ((labelsOf_mono hG).trans hM) p

theorem labelInterior_Rf_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.labelInterior.Rf S ag T ε G p ≤ R.labelInterior.Rf S ag T ε G' p :=
  R.le_labelInterior_Rf ag T ε fun _ hM =>
    R.labelInterior_Rf_le ag T ε ((labelsOf_mono hG).trans hM) p

/-- under (OwnOnly) the group itself is one of the fictitious groups -/
theorem labelInterior_Rb_le_self (hO : R.OwnOnly) (p : Path T) :
    R.labelInterior.Rb S ag T ε G p ≤ R.Rb S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).1]
  exact R.labelInterior_Rb_le ag T ε subset_rfl p

theorem labelInterior_Rf_le_self (hO : R.OwnOnly) (p : Path T) :
    R.labelInterior.Rf S ag T ε G p ≤ R.Rf S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).2]
  exact R.labelInterior_Rf_le ag T ε subset_rfl p

/-- a group owning every label is its own only fictitious supergroup -/
theorem labelInterior_Rb_of_all (hO : R.OwnOnly) (hG : ∀ y, ag y ∈ G) (p : Path T) :
    R.labelInterior.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  refine le_antisymm (R.labelInterior_Rb_le_self ag T ε hO p) (R.le_labelInterior_Rb ag T ε fun M hM => ?_)
  rw [(hO S ag (agFict ag M) T ε G {none} (fun y => by
    rw [agFict_mem_iff]; exact ⟨fun _ => hM (mem_labelsOf.2 (hG y)), fun _ => hG y⟩) p).1]

theorem labelInterior_Rf_of_all (hO : R.OwnOnly) (hG : ∀ y, ag y ∈ G) (p : Path T) :
    R.labelInterior.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  refine le_antisymm (R.labelInterior_Rf_le_self ag T ε hO p) (R.le_labelInterior_Rf ag T ε fun M hM => ?_)
  rw [(hO S ag (agFict ag M) T ε G {none} (fun y => by
    rw [agFict_mem_iff]; exact ⟨fun _ => hM (mem_labelsOf.2 (hG y)), fun _ => hG y⟩) p).2]

/-- under (OwnOnly) the label interior lies below the interior: every supergroup is a
fictitious group owning its labels -/
theorem labelInterior_Rb_le_interior (hO : R.OwnOnly) (p : Path T) :
    R.labelInterior.Rb S ag T ε G p ≤ R.interior.Rb S ag T ε G p := by
  obtain ⟨H, -, h⟩ := R.exists_interior_Rb_eq ag T ε (G := G) p
  rw [h, (hO S ag (agFict ag (labelsOf ag (G ∪ H))) T ε (G ∪ H) {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).1]
  exact R.labelInterior_Rb_le ag T ε (labelsOf_mono Finset.subset_union_left) p

theorem labelInterior_Rf_le_interior (hO : R.OwnOnly) (p : Path T) :
    R.labelInterior.Rf S ag T ε G p ≤ R.interior.Rf S ag T ε G p := by
  obtain ⟨H, -, h⟩ := R.exists_interior_Rf_eq ag T ε (G := G) p
  rw [h, (hO S ag (agFict ag (labelsOf ag (G ∪ H))) T ε (G ∪ H) {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).2]
  exact R.labelInterior_Rf_le ag T ε (labelsOf_mono Finset.subset_union_left) p

end basic

/-! #### Transport -/

section transport
variable {I : Type} [DecidableEq I] {S : Sig} {O O' : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
  {T : GTree S O K} {T' : GTree S O' K} {p : Path T} {p' : Path T'}

theorem labelInterior_Rb_eq_of (h : ∀ M, labelsOf ag G ⊆ M →
    R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag M) T' ε' {none} p') :
    R.labelInterior.Rb S ag T ε G p = R.labelInterior.Rb S ag T' ε' G p' :=
  le_antisymm
    (R.le_labelInterior_Rb ag T' ε' fun M hM => (R.labelInterior_Rb_le ag T ε hM p).trans (h M hM).le)
    (R.le_labelInterior_Rb ag T ε fun M hM => (R.labelInterior_Rb_le ag T' ε' hM p').trans (h M hM).ge)

theorem labelInterior_Rf_eq_of (h : ∀ M, labelsOf ag G ⊆ M →
    R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag M) T' ε' {none} p') :
    R.labelInterior.Rf S ag T ε G p = R.labelInterior.Rf S ag T' ε' G p' :=
  le_antisymm
    (R.le_labelInterior_Rf ag T' ε' fun M hM => (R.labelInterior_Rf_le ag T ε hM p).trans (h M hM).le)
    (R.le_labelInterior_Rf ag T ε fun M hM => (R.labelInterior_Rf_le ag T' ε' hM p').trans (h M hM).ge)

theorem labelInterior_Rf_le_of (h : ∀ M, labelsOf ag G ⊆ M →
    R.Rf S (agFict ag M) T ε {none} p ≤ R.Rf S (agFict ag M) T' ε' {none} p') :
    R.labelInterior.Rf S ag T ε G p ≤ R.labelInterior.Rf S ag T' ε' G p' :=
  R.le_labelInterior_Rf ag T' ε' fun M hM => (R.labelInterior_Rf_le ag T ε hM p).trans (h M hM)

end transport

/-- under (OwnOnly) the label interior depends on the group only through its labels -/
theorem labelInterior_eq_of_labels (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I]
    [DecidableEq I'] {S : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] {G : Group I} {G' : Group I'} (h : labelsOf ag G = labelsOf ag' G')
    (p : Path T) : R.labelInterior.Rb S ag T ε G p = R.labelInterior.Rb S ag' T ε G' p ∧
      R.labelInterior.Rf S ag T ε G p = R.labelInterior.Rf S ag' T ε G' p := by
  have e : ∀ M, R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag' M) T ε {none} p ∧
      R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag' M) T ε {none} p := fun M =>
    hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact R.le_labelInterior_Rb ag' T ε fun M hM =>
      (R.labelInterior_Rb_le ag T ε (h ▸ hM) p).trans (e M).1.le
  · exact R.le_labelInterior_Rb ag T ε fun M hM =>
      (R.labelInterior_Rb_le ag' T ε (h ▸ hM) p).trans (e M).1.ge
  · exact R.le_labelInterior_Rf ag' T ε fun M hM =>
      (R.labelInterior_Rf_le ag T ε (h ▸ hM) p).trans (e M).2.le
  · exact R.le_labelInterior_Rf ag T ε fun M hM =>
      (R.labelInterior_Rf_le ag' T ε (h ▸ hM) p).trans (e M).2.ge

/-- the label interior of a renaming-invariant function, along an injective label map: the
supersets of the group's labels correspond (preimages one way, images together with the new
group labels the other way) -/
theorem labelInterior_eq_of_compat {I O O' : Type} [DecidableEq I] {S S' : Sig} {φ : SigHom S S'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) {T : GTree S O K} {T' : GTree S' O' K} (ε : Event O)
    [DecidablePred ε] (ε' : Event O') [DecidablePred ε'] (G : Group I) (q : Path T')
    (q₀ : Path T)
    (hk : ∀ (M : Finset S.Y) (M' : Finset S'.Y), (∀ y, φ.f y ∈ M' ↔ y ∈ M) →
      R.Rb S' (agFict ag' M') T' ε' {none} q = R.Rb S (agFict ag M) T ε {none} q₀ ∧
        R.Rf S' (agFict ag' M') T' ε' {none} q = R.Rf S (agFict ag M) T ε {none} q₀) :
    R.labelInterior.Rb S' ag' T' ε' G q = R.labelInterior.Rb S ag T ε G q₀ ∧
      R.labelInterior.Rf S' ag' T' ε' G q = R.labelInterior.Rf S ag T ε G q₀ := by
  have hpre : ∀ M' : Finset S'.Y, ∀ y, φ.f y ∈ M' ↔ y ∈ M'.preimage φ.f hf.injOn :=
    fun M' y => Finset.mem_preimage.symm
  have himg : ∀ M : Finset S.Y, labelsOf ag G ⊆ M →
      ∀ y, φ.f y ∈ M.image φ.f ∪ labelsOf ag' G ↔ y ∈ M := fun M hM y => by
    rw [Finset.mem_union, hf.mem_finset_image, mem_labelsOf, hag]
    exact ⟨fun h => h.elim id fun h => hM (mem_labelsOf.2 h), Or.inl⟩
  have sub1 : ∀ M', labelsOf ag' G ⊆ M' → labelsOf ag G ⊆ M'.preimage φ.f hf.injOn :=
    fun M' hM' y hy => Finset.mem_preimage.2 (hM' (mem_labelsOf.2 ((hag y).symm ▸ mem_labelsOf.1 hy)))
  constructor
  · apply le_antisymm
    · refine R.le_labelInterior_Rb ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M hM)).1]
      exact R.labelInterior_Rb_le ag' T' ε' Finset.subset_union_right q
    · refine R.le_labelInterior_Rb ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).1]
      exact R.labelInterior_Rb_le ag T ε (sub1 M' hM') q₀
  · apply le_antisymm
    · refine R.le_labelInterior_Rf ag T ε fun M hM => ?_
      rw [← (hk M _ (himg M hM)).2]
      exact R.labelInterior_Rf_le ag' T' ε' Finset.subset_union_right q
    · refine R.le_labelInterior_Rf ag' T' ε' fun M' hM' => ?_
      rw [(hk _ M' (hpre M')).2]
      exact R.labelInterior_Rf_le ag T ε (sub1 M' hM') q₀

/-! #### The axioms -/

theorem labelInterior_GSM : R.labelInterior.GSM :=
  fun _ ag T _ ε _ _ _ hG p =>
    ⟨R.labelInterior_Rb_mono ag T ε hG p, R.labelInterior_Rf_mono ag T ε hG p⟩

/-- under (OwnOnly) the label interior is the greatest function below `R` that is monotone in
the group's labels -/
theorem labelInterior_greatest (R' : RF K)
    (hR' : ∀ {I I' O : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I)
      (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
      (G' : Group I') (p : Path T), labelsOf ag G ⊆ labelsOf ag' G' →
      R'.Rb S ag T ε G p ≤ R'.Rb S ag' T ε G' p ∧ R'.Rf S ag T ε G p ≤ R'.Rf S ag' T ε G' p)
    (hle : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R'.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ R'.Rf S ag T ε G p ≤ R.Rf S ag T ε G p) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R'.Rb S ag T ε G p ≤ R.labelInterior.Rb S ag T ε G p ∧
        R'.Rf S ag T ε G p ≤ R.labelInterior.Rf S ag T ε G p :=
  fun S ag T ε _ G p =>
    ⟨R.le_labelInterior_Rb ag T ε fun M hM =>
        (hR' S ag (agFict ag M) T ε G {none} p ((labelsOf_agFict ag M).symm ▸ hM)).1.trans
          (hle S (agFict ag M) T ε {none} p).1,
      R.le_labelInterior_Rf ag T ε fun M hM =>
        (hR' S ag (agFict ag M) T ε G {none} p ((labelsOf_agFict ag M).symm ▸ hM)).2.trans
          (hle S (agFict ag M) T ε {none} p).2⟩

/-- the label interior itself is monotone in the group's labels (under (OwnOnly)) -/
theorem labelInterior_mono_labels (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I]
    [DecidableEq I'] (S : Sig) (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (G' : Group I') (p : Path T)
    (h : labelsOf ag G ⊆ labelsOf ag' G') :
    R.labelInterior.Rb S ag T ε G p ≤ R.labelInterior.Rb S ag' T ε G' p ∧
      R.labelInterior.Rf S ag T ε G p ≤ R.labelInterior.Rf S ag' T ε G' p := by
  have e : ∀ M, R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag' M) T ε {none} p ∧
      R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag' M) T ε {none} p := fun M =>
    hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p
  exact ⟨R.le_labelInterior_Rb ag' T ε fun M hM =>
      (R.labelInterior_Rb_le ag T ε (h.trans hM) p).trans (e M).1.le,
    R.le_labelInterior_Rf ag' T ε fun M hM =>
      (R.labelInterior_Rf_le ag T ε (h.trans hM) p).trans (e M).2.le⟩

theorem labelInterior_tame (hO : R.OwnOnly) (hT : R.Tame) : R.labelInterior.Tame where
  Rb_nonneg S ag T ε _ G p := by
    obtain ⟨M, -, h⟩ := R.exists_labelInterior_Rb_eq ag T ε (G := G) p
    rw [h]; exact hT.Rb_nonneg S _ T ε _ p
  Rf_nonneg S ag T ε _ G p := by
    obtain ⟨M, -, h⟩ := R.exists_labelInterior_Rf_eq ag T ε (G := G) p
    rw [h]; exact hT.Rf_nonneg S _ T ε _ p
  Rb_empty S ag T ε _ p := by
    obtain ⟨M, -, h⟩ := R.exists_labelInterior_Rb_eq ag T ε (G := ∅) p
    exact le_antisymm ((R.labelInterior_Rb_le_self ag T ε hO p).trans (hT.Rb_empty S ag T ε p).le)
      (h ▸ hT.Rb_nonneg S _ T ε _ p)
  Rf_empty S ag T ε _ p := by
    obtain ⟨M, -, h⟩ := R.exists_labelInterior_Rf_eq ag T ε (G := ∅) p
    exact le_antisymm ((R.labelInterior_Rf_le_self ag T ε hO p).trans (hT.Rf_empty S ag T ε p).le)
      (h ▸ hT.Rf_nonneg S _ T ε _ p)

theorem labelInterior_IGC (hO : R.OwnOnly) : R.labelInterior.IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  have := R.labelInterior_eq_of_labels hO ag (fun y => if ag y = i' then i else ag y) T ε
    (labelsOf_congr (own_iff_merge ag G hi hi')) p
  exact ⟨this.1.symm, this.2.symm⟩

theorem labelInterior_Anon (hO : R.OwnOnly) : R.labelInterior.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  have := R.labelInterior_eq_of_labels hO ag (f ∘ ag) T ε
    (labelsOf_congr (own_iff_image ag G f hf)) p
  exact ⟨this.1.symm, this.2.symm⟩

theorem labelInterior_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T') (M : Finset S.Y), labelsOf ag G ⊆ M →
      cond I O S ag G T T' h → cond (Option I) O S (agFict ag M) {none} T T' h)
    (hR : R.InvariantUnder L bk cond) : R.labelInterior.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.labelInterior_Rb_eq_of ag G ε ε fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none} (hcond I O S ag G T T' h M hM hc) q).1 hq,
    fun hq => R.labelInterior_Rf_eq_of ag G ε ε fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none} (hcond I O S ag G T T' h M hM hc) q).2 hq⟩

theorem labelInterior_IATchn (hR : R.IATchn) : R.labelInterior.IATchn :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_Reindex (hR : R.Reindex) : R.labelInterior.Reindex :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_IZP (hR : R.IZP) : R.labelInterior.IZP :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_IZP' (hR : R.IZP') : R.labelInterior.IZP' :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem labelInterior_ICPs (hR : R.ICPs) : R.labelInterior.ICPs :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_INA (hR : R.INA) : R.labelInterior.INA :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_INP (hR : R.INP) : R.labelInterior.INP :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelInterior_IST (hR : R.IST) : R.labelInterior.IST :=
  R.labelInterior_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem labelInterior_IATdec (hR : R.IATdec) : R.labelInterior.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · apply R.labelInterior_Rb_eq_of (S := S.addLabel (.opt ι)) ag G ε ε
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).1 hq
  · apply R.labelInterior_Rf_eq_of (S := S.addLabel (.opt ι)) ag G ε ε
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).2 hq

theorem labelInterior_IAT (hR : R.IAT) : R.labelInterior.IAT :=
  ⟨R.labelInterior_IATchn hR.1, R.labelInterior_IATdec hR.2⟩

theorem labelInterior_BIL (hR : R.BIL) : R.labelInterior.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact R.labelInterior_Rb_eq_of ag G ε ε fun M _ => hR S (agFict ag M) T hT ε {none} p q hp hq hpq

theorem labelInterior_AMF (hR : R.AMF) : R.labelInterior.AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  exact R.labelInterior_Rf_le_of ag G ε ε fun M _ => hR S (agFict ag M) hT hT' h ε {none} q hq

/-- the fictitious agent of the reduced node of (CAM), (PAM): the fresh label is in the set -/
theorem agFict_elim {I : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (y : S.Y) (ι : Ix)
    {M : Finset S.Y} (hy : y ∈ M) :
    (fun z : Option S.Y => z.elim (agFict ag M y) (agFict ag M)) =
      agFict (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y) ag) (insert none (M.image some)) := by
  funext z
  cases z with
  | none => simp [agFict, hy]
  | some w => simp [agFict]

theorem labelsOf_elim_subset {I : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (y : S.Y)
    (ι : Ix) {G : Group I} {M : Finset S.Y} (hM : labelsOf ag G ⊆ M) :
    labelsOf (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y) ag) G ⊆
      insert none (M.image some) := by
  intro z hz
  cases z with
  | none => exact Finset.mem_insert_self _ _
  | some w =>
    have hw : ag w ∈ G :=
      (mem_labelsOf (S := S.addLabel ι) (ag := fun z : Option S.Y => z.elim (ag y) ag)).1 hz
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hM (mem_labelsOf.2 hw)))

theorem labelInterior_CAM (hR : R.CAM) : R.labelInterior.CAM := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1
  refine R.le_labelInterior_Rf ag T ε fun M hM => ?_
  have hyM : y ∈ M := hM (mem_labelsOf.2 hy)
  refine (R.labelInterior_Rf_le _ T' ε (labelsOf_elim_subset ag y ι hM) q).trans ?_
  rw [← agFict_elim ag y ι hyM]
  exact hR S ι (agFict ag M) y hwf hwf' h ε {none} q hlab hloc
    ((agFict_mem_iff ag M y).2 hyM) hc1

theorem labelInterior_PAM (hR : R.PAM) : R.labelInterior.PAM := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1 r hr
  refine R.le_labelInterior_Rb ag T ε fun M hM => ?_
  have hyM : y ∈ M := hM (mem_labelsOf.2 hy)
  refine (R.labelInterior_Rb_le _ T' ε (labelsOf_elim_subset ag y ι hM) _).trans ?_
  rw [← agFict_elim ag y ι hyM]
  exact hR S ι (agFict ag M) y hwf hwf' h ε {none} q hlab hloc
    ((agFict_mem_iff ag M y).2 hyM) hc1 r hr

theorem labelInterior_OCon (hR : R.OCon) : R.labelInterior.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  exact ⟨R.labelInterior_Rb_eq_of ag G ε' ε fun M _ =>
      (hR S (agFict ag M) T hT ε ε' g hg {none} q).1,
    R.labelInterior_Rf_eq_of ag G ε' ε fun M _ => (hR S (agFict ag M) T hT ε ε' g hg {none} q).2⟩

theorem labelInterior_Relabel (hR : R.Relabel) : R.labelInterior.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  exact R.labelInterior_eq_of_compat hφ.1 hag ε ε G q _ fun M M' hM =>
    hR S S' φ hφ (agFict ag M) (agFict ag' M') (agFict_compat hag hM) T hT ε {none} q

theorem labelInterior_ULI (hR : R.ULI) : R.labelInterior.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  exact R.labelInterior_eq_of_compat (φ := S.addLabelHom ι) (Option.some_injective _) hag ε ε G q _
    fun M M' hM => hR S ι (agFict ag M) (agFict ag' M') (agFict_compat hag hM) T hT ε {none} q

theorem labelInterior_IsoInv (hR : R.IsoInv) : R.labelInterior.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact R.labelInterior_eq_of_compat hf hag ε ε' G q (h.back q) fun M M' hM =>
    hR S S' φ hf g (agFict ag M) (agFict ag' M') (agFict_compat hag hM) h hT ε ε' hε {none} q

theorem labelInterior_NSR (hO : R.OwnOnly) (hT : R.Tame) (hR : R.NSR) : R.labelInterior.NSR := by
  intro I O _ S ag T hwf ε _ G hci σ hsafe q hq hf
  exact le_antisymm ((R.labelInterior_Rb_le_self ag T ε hO q).trans
      (hR S ag T hwf ε G hci σ hsafe q hq hf).le)
    ((R.labelInterior_tame hO hT).Rb_nonneg S ag T ε G q)

theorem labelInterior_NUR (hO : R.OwnOnly) (hT : R.Tame) (hR : R.NUR) : R.labelInterior.NUR := by
  intro I O _ S ag T hwf ε _ G
  obtain ⟨σ, hσ⟩ := hR S ag T hwf ε G
  exact ⟨σ, fun q hq hf => le_antisymm ((R.labelInterior_Rb_le_self ag T ε hO q).trans (hσ q hq hf).le)
    ((R.labelInterior_tame hO hT).Rb_nonneg S ag T ε G q)⟩

theorem labelInterior_NRVall (hO : R.OwnOnly) (hR : R.NRVall) : R.labelInterior.NRVall := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  rw [R.labelInterior_Rb_of_all ag T ε hO (mem_allAgents ag)]
  exact hR S ag T hT ε hnu hε q hq

theorem labelInterior_NRV (hO : R.OwnOnly) (hR : R.NRVall) : R.labelInterior.NRV :=
  NRVall.NRV (R.labelInterior_NRVall hO hR)

/-! #### The example axioms of a single agent -/

section examples
variable (hO : R.OwnOnly)
include hO

theorem labelInterior_Norm_iff : R.labelInterior.Norm ↔ R.Norm := by
  unfold RF.Norm
  rw [R.labelInterior_Rf_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _),
    R.labelInterior_Rb_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _),
    R.labelInterior_Rb_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _)]

theorem labelInterior_NWT_iff : R.labelInterior.NWT ↔ R.NWT := by
  unfold RF.NWT
  rw [R.labelInterior_Rf_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _)]

theorem labelInterior_NUT_iff : R.labelInterior.NUT ↔ R.NUT := by
  unfold RF.NUT
  rw [R.labelInterior_Rf_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _)]

theorem labelInterior_UFR_iff : R.labelInterior.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.labelInterior_Rb_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _)]

theorem labelInterior_CFR_iff : R.labelInterior.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.labelInterior_Rb_of_all _ _ _ hO (fun _ => Interior.unit_mem (by decide) _)]

end examples

end RF

end Responsibility

/-! ### The label interior of variant 6 -/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the label interior of variant 6 -/
def odrsuw_l : RF K := (odrsuw (ownerInfos K)).labelInterior

theorem odrsuw_l_le_odrsuw_o : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
    odrsuw_l.Rb S ag T ε G p ≤ odrsuw_o.Rb S ag T ε G p ∧ odrsuw_l.Rf S ag T ε G p ≤ odrsuw_o.Rf S ag T ε G p :=
  fun _ ag T ε _ _ p => ⟨RF.labelInterior_Rb_le_interior _ ag T ε odrsuw_ownOnly p,
    RF.labelInterior_Rf_le_interior _ ag T ε odrsuw_ownOnly p⟩
theorem odrsuw_l_tame : (odrsuw_l.Tame (K := K)) := RF.labelInterior_tame _ odrsuw_ownOnly (odrsuw_tame _)
theorem odrsuw_l_GSM : (odrsuw_l.GSM (K := K)) := RF.labelInterior_GSM _
theorem odrsuw_l_IGC : (odrsuw_l.IGC (K := K)) := RF.labelInterior_IGC _ odrsuw_ownOnly
theorem odrsuw_l_Anon : (odrsuw_l.Anon (K := K)) := RF.labelInterior_Anon _ odrsuw_ownOnly
theorem odrsuw_l_IATchn : (odrsuw_l.IATchn (K := K)) := RF.labelInterior_IATchn _ odrsuw_IATchn
theorem odrsuw_l_IATdec : (odrsuw_l.IATdec (K := K)) := RF.labelInterior_IATdec _ odrsuw_IATdec
theorem odrsuw_l_IAT : (odrsuw_l.IAT (K := K)) := ⟨odrsuw_l_IATchn, odrsuw_l_IATdec⟩
theorem odrsuw_l_IST : (odrsuw_l.IST (K := K)) := RF.labelInterior_IST _ odrsuw_IST
theorem odrsuw_l_IZP' : (odrsuw_l.IZP' (K := K)) := RF.labelInterior_IZP' _ odrsuw_IZP'
theorem odrsuw_l_ICPs : (odrsuw_l.ICPs (K := K)) := RF.labelInterior_ICPs _ odrsuw_ICPs
theorem odrsuw_l_INA : (odrsuw_l.INA (K := K)) := RF.labelInterior_INA _ odrsuw_INA
theorem odrsuw_l_INP : (odrsuw_l.INP (K := K)) := RF.labelInterior_INP _ odrsuw_INP
theorem odrsuw_l_BIL : (odrsuw_l.BIL (K := K)) := RF.labelInterior_BIL _ (odrsuw_BIL _)
theorem odrsuw_l_AMF : (odrsuw_l.AMF (K := K)) := RF.labelInterior_AMF _ odrsuw_AMF
theorem odrsuw_l_CAM : (odrsuw_l.CAM (K := K)) := RF.labelInterior_CAM _ odrsuw_CAM
theorem odrsuw_l_OCon : (odrsuw_l.OCon (K := K)) := RF.labelInterior_OCon _ odrsuw_OCon
theorem odrsuw_l_Relabel : (odrsuw_l.Relabel (K := K)) := RF.labelInterior_Relabel _ odrsuw_Relabel
theorem odrsuw_l_ULI : (odrsuw_l.ULI (K := K)) := RF.labelInterior_ULI _ odrsuw_ULI
theorem odrsuw_l_IsoInv : (odrsuw_l.IsoInv (K := K)) := RF.labelInterior_IsoInv _ odrsuw_IsoInv
theorem odrsuw_l_NSR : (odrsuw_l.NSR (K := K)) := RF.labelInterior_NSR _ odrsuw_ownOnly (odrsuw_tame _) odrsuw_NSR
theorem odrsuw_l_NRV : (odrsuw_l.NRV (K := K)) := RF.labelInterior_NRV _ odrsuw_ownOnly odrsuw_NRVall
theorem odrsuw_l_Norm : (odrsuw_l.Norm (K := ℚ)) := (RF.labelInterior_Norm_iff _ odrsuw_ownOnly).2 odrsuw_Norm
theorem odrsuw_l_NWT : (odrsuw_l.NWT (K := ℚ)) := (RF.labelInterior_NWT_iff _ odrsuw_ownOnly).2 odrsuw_NWT
theorem odrsuw_l_NUT : (odrsuw_l.NUT (K := ℚ)) := (RF.labelInterior_NUT_iff _ odrsuw_ownOnly).2 odrsuw_NUT
theorem odrsuw_l_UFR : (odrsuw_l.UFR (K := ℚ)) := (RF.labelInterior_UFR_iff _ odrsuw_ownOnly).2 odrsuw_UFR
theorem odrsuw_l_CFR : (odrsuw_l.CFR (K := ℚ)) := (RF.labelInterior_CFR_iff _ odrsuw_ownOnly).2 odrsuw_CFR

theorem odrsuw_l_FIU : (odrsuw_l.FIU (K := K)) := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact (odrsuw (ownerInfos K)).labelInterior_Rf_eq_of ag {i} ε ε fun M _ =>
    Rf_odrsuw_ownerInfo_congr (agFict ag M) {none} ε hp hq

namespace Examples.Throw

theorem Rb_odrsuw_l_v6_i : odrsuw_l.Rb Sg ag T ε Gi v6 = 1 := by decide +kernel
theorem Rb_odrsuw_l_v6_j : odrsuw_l.Rb Sg ag T ε Gj v6 = 1 := by decide +kernel
theorem Rb_odrsuw_l_v6_ij : odrsuw_l.Rb Sg ag T ε Gij v6 = 2 := by decide +kernel
theorem Rf_odrsuw_l_v1_i : odrsuw_l.Rf Sg ag T ε Gi v1 = 1 := by decide +kernel
theorem Rf_odrsuw_l_v2_i : odrsuw_l.Rf Sg ag T ε Gi v2 = 1 := by decide +kernel
theorem Rf_odrsuw_l_root_j : odrsuw_l.Rf Sg ag T ε Gj .here = 1 := by decide +kernel
theorem Rf_odrsuw_l_root_ij : odrsuw_l.Rf Sg ag T ε Gij .here = 1 := by decide +kernel
theorem Rf_odrsuw_l_v1_ij : odrsuw_l.Rf Sg ag T ε Gij v1 = 1 := by decide +kernel
theorem Rf_odrsuw_l_v2_ij : odrsuw_l.Rf Sg ag T ε Gij v2 = 1 := by decide +kernel

end Examples.Throw

theorem odrsuw_l_NFT : (odrsuw_l.NFT (K := ℚ)) := Examples.Throw.Rf_odrsuw_l_v1_i
theorem odrsuw_l_NUD : (odrsuw_l.NUD (K := ℚ)) := Examples.Throw.Rf_odrsuw_l_v2_i
theorem odrsuw_l_MFR : (odrsuw_l.MFR (K := ℚ)) := Examples.Throw.Rb_odrsuw_l_v6_i

theorem odrsuw_l_not_NUR : ¬ (odrsuw_l.NUR (K := ℚ)) := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  refine climate_no_avoiding (fun q => odrsuw_l.Rb Examples.Climate.Sg Examples.Climate.ag
    Examples.Climate.T Examples.Climate.ε Examples.Climate.G q) ?_ ?_ σ hσ
  · show (odrsuw (ownerInfos ℚ)).labelInterior.Rb _ _ _ _ _ _ = 1
    rw [RF.labelInterior_Rb_of_all _ _ _ _ odrsuw_ownOnly (fun _ => Interior.unit_mem (by decide) _)]
    exact Examples.Climate.Rb_odrsuw_v10
  · show (odrsuw (ownerInfos ℚ)).labelInterior.Rb _ _ _ _ _ _ = 1
    rw [RF.labelInterior_Rb_of_all _ _ _ _ odrsuw_ownOnly (fun _ => Interior.unit_mem (by decide) _)]
    exact Examples.Climate.Rb_odrsuw_v11

namespace GSMlimit

open Examples RF.ShootIAT

theorem Rb_odrsuw_l_V_o1 : (odrsuw_l.Rb (K := ℚ)) S'' ag'' (V (K := ℚ)) ε' {false} o1 = 0 := by decide +kernel
theorem Rb_odrsuw_l_V_o1_pair : (odrsuw_l.Rb (K := ℚ)) S'' ag'' (V (K := ℚ)) ε' Finset.univ o1 = 0 := by decide +kernel
theorem Rb_odrsuw_l_W_w1 : (odrsuw_l.Rb (K := ℚ)) S'' ag'' (W (K := ℚ)) ε' {false} w1 = 1 := by decide +kernel
theorem Rb_odrsuw_l_TH'_v : (odrsuw_l.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ v = 0 := by decide +kernel
theorem Rb_odrsuw_l_TH'_vstop : (odrsuw_l.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ vstop = 0 := by decide +kernel
theorem Rb_odrsuw_l_TH'_vbad : (odrsuw_l.Rb (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ vbad = 1 := by decide +kernel
theorem Rf_odrsuw_l_TH'_root : (odrsuw_l.Rf (K := ℚ)) SgH' agH' (TH' (K := ℚ)) ε' Finset.univ .here = 1 := by decide +kernel

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- the label interior of variant 6 fails (IOAci) on the hand-over tree, as the interior does -/
theorem odrsuw_l_not_IOAci : ¬ (odrsuw_l.IOAci (K := ℚ)) := by
  intro h
  have := (h S'' ag'' wfV wfW hV ε' {false} cond w1).1 rfl
  rw [back_w1, Rb_odrsuw_l_W_w1, Rb_odrsuw_l_V_o1] at this
  norm_num at this

/-- the failure is forced by `no_GSM_NSR` -/
theorem odrsuw_l_not_IOAci_of_chain : ¬ (odrsuw_l.IOAci (K := ℚ)) := fun h =>
  no_GSM_NSR _ odrsuw_l_OCon odrsuw_l_Relabel odrsuw_l_IATdec odrsuw_l_CFR odrsuw_l_Anon odrsuw_l_ULI h
    odrsuw_l_GSM odrsuw_l_NSR

/-- (IOAci) cannot be dropped from `no_GSM_NSR` either way: the label interior of variant 6 also
has every other hypothesis -/
theorem no_GSM_NSR_sharp_IOAci_label :
    (odrsuw_l (K := ℚ)).OCon ∧ (odrsuw_l (K := ℚ)).Relabel ∧ (odrsuw_l (K := ℚ)).IATdec ∧ (odrsuw_l (K := ℚ)).CFR ∧ (odrsuw_l (K := ℚ)).Anon ∧ (odrsuw_l (K := ℚ)).ULI ∧
      (odrsuw_l (K := ℚ)).GSM ∧ (odrsuw_l (K := ℚ)).NSR ∧ ¬ (odrsuw_l (K := ℚ)).IOAci :=
  ⟨odrsuw_l_OCon, odrsuw_l_Relabel, odrsuw_l_IATdec, odrsuw_l_CFR, odrsuw_l_Anon, odrsuw_l_ULI,
    odrsuw_l_GSM, odrsuw_l_NSR, odrsuw_l_not_IOAci⟩

/-! #### The label interior of variant 6 fails (IND): two nested nodes of a non-member

The group's agent (`false`) stops (a fair lottery) or goes on to `k` (`true`), whose outer
node offers "out" (outcome `b`) or "on" to `k`'s inner node, which offers `x` (outcome `!b`) or
`y` (a fair lottery).  At the good outcome of "go, on, `y`" the label interior is `0` before
`k`'s two nodes are merged and `1/2` after.  For `b = true` ("out" is bad, `x` good) the
minimum before the merger is attained by the fictitious group owning the group's node and
`k`'s *outer* node (`Rb_odrsuw_outer`; by the prototype only by it): `k`'s inner choice is not
charged, and going on is no riskier than "out"; for `b = false` by the group's node and `k`'s
*inner* node (`Rb_odrsuw_inner`; again the only minimiser in the prototype): in the scenario in
which `k` opts out the group's inner node is unreachable, in the other one the group itself
picks the lottery.  After the merger every fictitious group owns `k`'s merged node or not, and
is charged `1/2` either way. -/

namespace Examples.NestedOther

/-- label `0`: `k`'s inner node (`0` = `x`, `1` = `y`); label `1`: the group's node (`0` =
stop, `1` = go) -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
/-- with `k`'s outer node `none` (`none` = on, `some 0` = out) -/
abbrev Sg₁ : Sig := Sg.addLabel (.opt (.fin 0))
/-- the signature of the merged tree -/
abbrev Sg₂ : Sig := Sg₁.addLabel (.sum (Sg.act 0) (.fin 0))

/-- `false` is the group's agent, `true` is `k` -/
def ag : Sg₁.Y → Bool := fun z => z.elim true fun y => decide (y = 0)

def ε (o : Bool) : Prop := o = true
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = true))

/-- a fair lottery between the bad and the good outcome -/
def fair : GTree Sg₁ Bool ℚ := .chance (.fin 1) ![1/2, 1/2] ![.outcome true, .outcome false]
/-- `k`'s inner node: `x` leads to `!b`, `y` to the fair lottery -/
def child' (b : Bool) : Fin 2 → GTree Sg₁ Bool ℚ := ![.outcome (!b), fair]
/-- `k`'s outer node: "out" leads to `b` -/
def other (b : Bool) : Fin 1 → GTree Sg₁ Bool ℚ := fun _ => .outcome b

abbrev T (b : Bool) : GTree Sg₁ Bool ℚ :=
  .decision (some 1) ![fair, .decision none fun a => Option.elim a (.decision (some 0) (child' b)) (other b)]
abbrev T' (b : Bool) : GTree Sg₂ Bool ℚ :=
  .decision (some (some 1)) ![fair.relabel (Sg₁.addLabelHom _), .decision none fun j => Sum.elim
    (fun c => (child' b c).relabel (Sg₁.addLabelHom _)) (fun i => (other b i).relabel (Sg₁.addLabelHom _)) j]

def h (b : Bool) : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) (T b) (T' b) :=
  @Ctx.decision Sg₁ Sg₂ Bool _ (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) (some 1) _ _
    fun (c : Fin 2) => match c with
    | 0 => (Ctx.ofRelabel _ _ fair : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) fair
        (fair.relabel (Sg₁.addLabelHom _)))
    | 1 => (Ctx.here (@IND.merge Sg Bool _ 0 (Ix.fin 0) (child' b) (other b)) :
        Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0))
          (.decision none fun a => Option.elim a (.decision (some 0) (child' b)) (other b))
          (.decision none fun j => Sum.elim (fun c => (child' b c).relabel (Sg₁.addLabelHom _))
            (fun i => (other b i).relabel (Sg₁.addLabelHom _)) j))

/-- the good outcome of "go, (on, `y`)" in the merged tree, and of "go, on, `y`" before -/
def v (b : Bool) : Path (T' b) := .cons (.dec 1) (.cons (.dec (.inl 1)) (.cons (.chn 1) .here))
def vT (b : Bool) : Path (T b) :=
  .cons (.dec 1) (.cons (.dec none) (.cons (.dec 1) (.cons (.chn 1) .here)))

theorem back_v (b : Bool) : (h b).back IND.bk (v b) = vT b := rfl

theorem wf (b : Bool) : (T b).WF := by cases b <;> decide +kernel
theorem wf' (b : Bool) : (T' b).WF := by cases b <;> decide +kernel
theorem count1 (b : Bool) : (T b).countLabel none = 1 := by cases b <;> decide
theorem count2 (b : Bool) : (T b).countLabel (some 0) = 1 := by cases b <;> decide
theorem count3 (b : Bool) : (T' b).countLabel none = 1 := by cases b <;> decide
theorem count4 (b : Bool) : (T' b).countLabel (some none) = 0 := by cases b <;> decide
theorem count5 (b : Bool) : (T' b).countLabel (some (some 0)) = 0 := by cases b <;> decide

/-- before the merger: `0` -/
theorem Rb_odrsuw_l_before (b : Bool) : odrsuw_l.Rb Sg₁ ag (T b) ε {false} (vT b) = 0 := by
  cases b <;> decide +kernel
/-! The merged tree uses only two of its four labels (the old labels of `k`'s nodes remain in
the signature); it is the renaming of a tree over a signature with exactly these two labels,
on which the label interior is cheaper to evaluate (`odrsuw_l_IsoInv`). -/

/-- the two labels of the merged tree: `false` = `k`'s merged node, `true` = the group's node -/
abbrev Sg₃ : Sig :=
  { Y := Bool, ys := [false, true], mem_ys := by decide,
    act := fun c => bif c then .fin 1 else .sum (.fin 1) (.fin 0) }

def φ₃ : SigHom Sg₃ Sg₂ where
  f := fun c => bif c then some (some 1) else none
  e := fun c => match c with
    | false => Equiv.refl _
    | true => Equiv.refl _

theorem φ₃_inj : Function.Injective φ₃.f := by decide

def fair₃ : GTree Sg₃ Bool ℚ := .chance (.fin 1) ![1/2, 1/2] ![.outcome true, .outcome false]

abbrev T₃ (b : Bool) : GTree Sg₃ Bool ℚ :=
  .decision true ![fair₃, .decision false fun j => Sum.elim ![.outcome (!b), fair₃] (fun _ => .outcome b) j]

def kfair : TIso φ₃ id fair₃ (fair.relabel (Sg₁.addLabelHom _)) :=
  TIso.chance (.fin 1) _ fun i => match i with
    | 0 => TIso.outcome true
    | 1 => TIso.outcome false

def k (b : Bool) : TIso φ₃ id (T₃ b) (T' b) :=
  @TIso.decision ℚ Sg₃ Sg₂ Bool Bool φ₃ id true _ _ fun (c : Fin 2) => match c with
    | 0 => kfair
    | 1 => (@TIso.decision ℚ Sg₃ Sg₂ Bool Bool φ₃ id false _ _ fun (j : Fin 2 ⊕ Fin 1) => match j with
        | Sum.inl 0 => TIso.outcome (!b)
        | Sum.inl 1 => kfair
        | Sum.inr 0 => TIso.outcome b :
          TIso φ₃ id (.decision false fun j => Sum.elim ![.outcome (!b), fair₃] (fun _ => .outcome b) j)
            (.decision none fun j => Sum.elim (fun c => (child' b c).relabel (Sg₁.addLabelHom _))
              (fun i => (other b i).relabel (Sg₁.addLabelHom _)) j))

theorem wf₃ (b : Bool) : (T₃ b).WF := by cases b <;> decide +kernel

/-- after the merger: `1/2` -/
theorem Rb_odrsuw_l_after (b : Bool) :
    odrsuw_l.Rb Sg₂ (fun z : Option Sg₁.Y => z.elim (ag none) ag) (T' b) ε {false} (v b) = 1/2 := by
  rw [(odrsuw_l_IsoInv Sg₃ Sg₂ φ₃ φ₃_inj id _ (fun z : Option Sg₁.Y => z.elim (ag none) ag)
    (fun _ => rfl) (k b) (wf₃ b) ε ε (fun _ => Iff.rfl) {false} (v b)).1]
  cases b <;> decide +kernel

/-- a minimiser before the merger: the group's node with `k`'s outer node (`b = true`), resp.
with `k`'s inner node (`b = false`) -/
theorem Rb_odrsuw_outer : Rb_odrsuw ownerInfo (agFict ag {some 1, none}) {none} ε (T true) (vT true) = 0 := by
  decide +kernel
theorem Rb_odrsuw_inner : Rb_odrsuw ownerInfo (agFict ag {some 1, some 0}) {none} ε (T false) (vT false) = 0 := by
  decide +kernel
/-- the plain interior is `1/2` before and after, as (IND) for the interior requires: `k`'s two
nodes are given to a supergroup together or not at all -/
theorem Rb_odrsuw_o_before (b : Bool) : odrsuw_o.Rb Sg₁ ag (T b) ε {false} (vT b) = 1/2 := by
  cases b <;> decide +kernel

end Examples.NestedOther

open Examples.NestedOther in
/-- the label interior of variant 6 fails (IND) -/
theorem odrsuw_l_not_IND : ¬ (odrsuw_l.IND (K := ℚ)) := by
  intro hax
  have e := (hax Sg 0 (.fin 0) ag (wf true) (wf' true) (h true) ε {false} rfl (count1 true)
    (count2 true) (count3 true) (count4 true) (count5 true) (v true)).1 rfl
  rw [back_v, Rb_odrsuw_l_after, Rb_odrsuw_l_before] at e
  norm_num at e

/-! ### Three entries that follow: (IOA), (PContJ), (GPA)

The printed (IOA) has a weaker side condition than (IOAci), so it fails with it.  The
(PContJ) counterexample of `Results/PCont_odrsuw.lean` has a single agent, on which both interiors
agree with variant 6.  (GPA) as printed, with `G = G'`, demands `2 R_b ≤ R_b`, against (UFR). -/

/-- the printed (IOA) implies (IOAci): its side condition is weaker -/
theorem RF.IOAci_of_IOA {R : RF K} (h : R.IOA) : R.IOAci := by
  intro I O _ S ag T T' hT hT' hh ε _ G hc q
  exact h S ag hT hT' hh ε G (fun l hl => (hc l hl).1) q

theorem odrsuw_o_not_IOA : ¬ (odrsuw_o.IOA (K := ℚ)) := fun h => odrsuw_o_not_IOAci (RF.IOAci_of_IOA h)
theorem odrsuw_l_not_IOA : ¬ (odrsuw_l.IOA (K := ℚ)) := fun h => odrsuw_l_not_IOAci (RF.IOAci_of_IOA h)

open Examples.ZeroProb in
/-- a function that agrees with variant 6 on the example of `odrsuw_not_PContJ` violates (PContJ) -/
theorem Interior.not_PContJ_of_zeroProb {R : RF ℚ}
    (e : ∀ p : ℚ, R.Rf Sg ag (Tp p) ε G (pu2 p) = (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p)) :
    ¬ R.PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, e, e, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

open Examples.ZeroProb in
/-- the interior of variant 6 violates (PContJ): the example has a single agent -/
theorem odrsuw_o_not_PContJ : ¬ (odrsuw_o.PContJ (K := ℚ)) :=
  Interior.not_PContJ_of_zeroProb fun p =>
    (odrsuw (ownerInfos ℚ)).interior_Rf_of_allAgents ag (Tp p) ε (by decide) (pu2 p)

open Examples.ZeroProb in
/-- … and so does the label interior -/
theorem odrsuw_l_not_PContJ : ¬ (odrsuw_l.PContJ (K := ℚ)) :=
  Interior.not_PContJ_of_zeroProb fun p =>
    (odrsuw (ownerInfos ℚ)).labelInterior_Rf_of_all ag (Tp p) ε odrsuw_ownOnly (by decide) (pu2 p)

/-- (GPA) as printed fails for every function with (UFR): for `G = G'` it demands
`2 R_b ≤ R_b` at "shot, loaded" -/
theorem Interior.not_GPA_of_UFR {R : RF K} (hU : R.UFR) : ¬ R.GPA := by
  intro h
  have h1 := (h Examples.Shoot.Sg Examples.Shoot.ag Examples.Shoot.TK Examples.Shoot.wfK
    Examples.Shoot.ε Examples.Shoot.G Examples.Shoot.G Examples.Shoot.v6K).1
  have hU' : R.Rb Examples.Shoot.Sg Examples.Shoot.ag Examples.Shoot.TK Examples.Shoot.ε
      Examples.Shoot.G Examples.Shoot.v6K = 1 := hU
  rw [Finset.union_self, hU'] at h1
  norm_num at h1

theorem odrsuw_o_not_GPA : ¬ (odrsuw_o.GPA (K := ℚ)) := Interior.not_GPA_of_UFR odrsuw_o_UFR
theorem odrsuw_l_not_GPA : ¬ (odrsuw_l.GPA (K := ℚ)) := Interior.not_GPA_of_UFR odrsuw_l_UFR

end Responsibility
