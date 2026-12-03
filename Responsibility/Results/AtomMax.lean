import Responsibility.Results.IND_odrsuw_t

set_option linter.unusedSectionVars false

/-!
# The atom maximum: (GSM), (IGC⁻), (IND), the chain and (NUR) together

With full (IGC), the chain, (GSM) and (IND) exclude (NUR) together with (UFR)
(`no_GSM_IGC_IND_UFR_NUR`, `Results/GSMlimit.lean`).  The proof merges the two agents of the
hand-over tree, a merge that (IGC⁻) does not admit.  This file shows that the impossibility
indeed needs full (IGC): with (IGC⁻) in its place all of them are consistent.

**The atom maximum.**  The *atom* of a label `y` of the group (`atomOf`) is the least union of
atoms (`atomSets`, `Results/IGCminus.lean`) containing `y`: the class of `y` among its owner's
information sets under nesting.  The atom maximum of `R` takes the maximum of `R` over the
fictitious agents owning a *single* atom (`RF.atomMax`), instead of a union of atoms as the
atom closure `RF.atomClosure` does.  A fictitious agent owning one atom never coordinates the
decisions of two members, so a strategy of the group that is free of responsibility for each
atom separately is free of it for all of them at once: (NUR) is inherited
(`RF.atomMax_NUR`), while the atom closure loses it.

**Results.**
* `RF.atomMax_GSM`, `RF.atomMax_IGCminus`, `RF.atomMax_Anon` by construction;
  `RF.atomMax_IND`, `RF.atomMax_IOAci`, `RF.atomMax_IATdec`, `RF.atomMax_IsoInv` (hence (OCon),
  (Relabel), (ULI)) inherited; `RF.atomMax_NUR` inherited; on groups with one information set
  the atom maximum agrees with `R` (`RF.atomMax_Rb_card`), so (CFR) and (UFR) are inherited.
* `odrsuw_ck := (odrsuw_c).atomMax`, the atom maximum of the (NUR)-corrected variant 6 (odrsuw.c;
  operator string of `odrsuw_ck`: odrsuw.ck, the correction before the single-atom maximum `.k`),
  and `odrsuw_ck_chain_GSM_IGCminus_IND_NUR_UFR`: a function with the chain, (GSM), (IGC⁻), (IND),
  (NUR) and (UFR).  It lies below `odrsuw_t` (`odrsuw_ck_le_odrsuw_t`), so it also has (NSR) version (b)
  (`odrsuw_ck_NSRdom`).  Hence (`odrsuw_ck_not_IGC`) it fails (IGC), and in the one-node tree of
  `one_node_two_safe` it charges the safe actions `0` (`odrsuw_ck_one_node`).  With the chain and
  (GSM) it fails (NSR) (`odrsuw_ck_not_NSR`, by `no_GSM_NSR`).

`odrsuw_ck` is a consistency witness, not a proposed measure: a group's value is the maximum over
single atoms, so no part spanning several members is ever charged.

Not settled here: (NRV) in place of (UFR).  The prototype (`prototype/ind7a.py`) finds that
`odrsuw_ck`, and already the corrected variant 6, fail (NRV): `i` chooses `x` or `y`, then `j`
chooses `x` or `y` without seeing `i`'s choice, and harm occurs iff both choose alike.  Variant
6 charges `1` at every outcome to every group (each of `i`, `j` takes a risk on what it cannot
see), so the correction removes all responsibility, also at the harmful outcomes.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Atoms -/

section atoms
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K) (G : Group I)

/-- the atom of `y`: the labels of the group lying in every union of atoms that contains `y` -/
def atomOf (y : S.Y) : Finset S.Y :=
  (labelsOf ag G).filter fun z => ∀ M ∈ atomSets ag T G, y ∈ M → z ∈ M

variable {ag T G}

theorem mem_atomOf {y z : S.Y} :
    z ∈ atomOf ag T G y ↔ z ∈ labelsOf ag G ∧ ∀ M ∈ atomSets ag T G, y ∈ M → z ∈ M :=
  Finset.mem_filter

theorem atomOf_mem_atomSets (y : S.Y) : atomOf ag T G y ∈ atomSets ag T G := by
  refine mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr hpr he => ?_⟩
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_atomOf.1 h
    exact mem_atomOf.2 ⟨mem_labelsOf.2 (he ▸ mem_labelsOf.1 h1),
      fun M hM hy => ((mem_atomSets.1 hM).2 pr hpr he).1 (h2 M hM hy)⟩
  · intro h
    obtain ⟨h1, h2⟩ := mem_atomOf.1 h
    exact mem_atomOf.2 ⟨mem_labelsOf.2 (he.symm ▸ mem_labelsOf.1 h1),
      fun M hM hy => ((mem_atomSets.1 hM).2 pr hpr he).2 (h2 M hM hy)⟩

theorem self_mem_atomOf {y : S.Y} (hy : y ∈ labelsOf ag G) : y ∈ atomOf ag T G y :=
  mem_atomOf.2 ⟨hy, fun _ _ h => h⟩

theorem atomOf_subset {y : S.Y} {M : Finset S.Y} (hM : M ∈ atomSets ag T G) (hy : y ∈ M) :
    atomOf ag T G y ⊆ M :=
  fun _ hz => (mem_atomOf.1 hz).2 M hM hy

theorem atomOf_subset_labelsOf (y : S.Y) : atomOf ag T G y ⊆ labelsOf ag G :=
  Finset.filter_subset _ _

/-- the complement of a union of atoms within the group's labels is a union of atoms -/
theorem sdiff_mem_atomSets {M : Finset S.Y} (hM : M ∈ atomSets ag T G) :
    labelsOf ag G \ M ∈ atomSets ag T G := by
  refine mem_atomSets.2 ⟨Finset.sdiff_subset, fun pr hpr he => ?_⟩
  simp only [Finset.mem_sdiff, mem_labelsOf]
  rw [he, (mem_atomSets.1 hM).2 pr hpr he]

/-- atoms are classes: a label in the atom of `y` has the same atom -/
theorem atomOf_eq_of_mem {y z : S.Y} (hy : y ∈ labelsOf ag G) (hz : z ∈ atomOf ag T G y) :
    atomOf ag T G z = atomOf ag T G y := by
  have hzL : z ∈ labelsOf ag G := atomOf_subset_labelsOf y hz
  have h1 : atomOf ag T G z ⊆ atomOf ag T G y := atomOf_subset (atomOf_mem_atomSets y) hz
  have hyz : y ∈ atomOf ag T G z := by
    by_contra hn
    have hc := sdiff_mem_atomSets (atomOf_mem_atomSets (T := T) (ag := ag) (G := G) z)
    have : atomOf ag T G y ⊆ labelsOf ag G \ atomOf ag T G z :=
      atomOf_subset hc (Finset.mem_sdiff.2 ⟨hy, hn⟩)
    exact (Finset.mem_sdiff.1 (this hz)).2 (self_mem_atomOf hzL)
  exact le_antisymm h1 (atomOf_subset (atomOf_mem_atomSets z) hyz)

/-- a label occurring in no nested pair is its own atom -/
theorem atomOf_subset_singleton {y : S.Y} (hy : ∀ pr ∈ T.nestPairs, pr.1 ≠ y ∧ pr.2 ≠ y)
    (hyL : y ∈ labelsOf ag G) : atomOf ag T G y ⊆ {y} := by
  refine atomOf_subset (mem_atomSets.2 ⟨Finset.singleton_subset_iff.2 hyL, fun pr hpr _ => ?_⟩)
    (Finset.mem_singleton_self y)
  simp only [Finset.mem_singleton]
  exact iff_of_false (hy pr hpr).1 (hy pr hpr).2

theorem atomOf_congr {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {T' : GTree S O K}
    {G' : Group I'} (hL : labelsOf ag G = labelsOf ag' G')
    (hS : atomSets ag T G = atomSets ag' T' G') (y : S.Y) :
    atomOf ag T G y = atomOf ag' T' G' y := by
  ext z
  rw [mem_atomOf, mem_atomOf, hL, hS]

/-- the atoms of a subgroup are atoms of the group -/
theorem atomOf_mono {G' : Group I} (hG : G ⊆ G') {y : S.Y} (hy : y ∈ labelsOf ag G) :
    atomOf ag T G' y = atomOf ag T G y := by
  have hA' : atomOf ag T G' y ∩ labelsOf ag G ∈ atomSets ag T G' := by
    refine mem_atomSets.2 ⟨Finset.inter_subset_left.trans (atomOf_subset_labelsOf y),
      fun pr hpr he => ?_⟩
    simp only [Finset.mem_inter, mem_labelsOf]
    rw [he, ((mem_atomSets.1 (atomOf_mem_atomSets (ag := ag) (T := T) (G := G') y)).2 pr hpr he)]
  have hyG' : y ∈ labelsOf ag G' := labelsOf_mono hG hy
  have hsub : atomOf ag T G' y ⊆ labelsOf ag G := fun z hz =>
    (Finset.mem_inter.1 (atomOf_subset hA' (Finset.mem_inter.2 ⟨self_mem_atomOf hyG', hy⟩) hz)).2
  have hmem : atomOf ag T G' y ∈ atomSets ag T G :=
    mem_atomSets.2 ⟨hsub, (mem_atomSets.1 (atomOf_mem_atomSets y)).2⟩
  exact le_antisymm
    (atomOf_subset (RF.atomSets_mono ag T hG (atomOf_mem_atomSets y)) (self_mem_atomOf hy))
    (atomOf_subset hmem (self_mem_atomOf hyG'))

variable (ag T G)

/-- the atoms of the group, and the empty set -/
def atomFam : Finset (Finset S.Y) := insert ∅ ((labelsOf ag G).image (atomOf ag T G))

variable {ag T G}

theorem empty_mem_atomFam : (∅ : Finset S.Y) ∈ atomFam ag T G := Finset.mem_insert_self _ _

theorem mem_atomFam {M : Finset S.Y} :
    M ∈ atomFam ag T G ↔ M = ∅ ∨ ∃ y ∈ labelsOf ag G, atomOf ag T G y = M := by
  rw [atomFam, Finset.mem_insert, Finset.mem_image]

theorem atomFam_subset_labelsOf {M : Finset S.Y} (hM : M ∈ atomFam ag T G) :
    M ⊆ labelsOf ag G := by
  rcases mem_atomFam.1 hM with rfl | ⟨y, _, rfl⟩
  · exact Finset.empty_subset _
  · exact atomOf_subset_labelsOf y

theorem atomFam_subset_atomSets {M : Finset S.Y} (hM : M ∈ atomFam ag T G) :
    M ∈ atomSets ag T G := by
  rcases mem_atomFam.1 hM with rfl | ⟨y, _, rfl⟩
  · exact empty_mem_atomSets ag T G
  · exact atomOf_mem_atomSets y

theorem atomFam_mono {G' : Group I} (hG : G ⊆ G') : atomFam ag T G ⊆ atomFam ag T G' := by
  intro M hM
  rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
  · exact empty_mem_atomFam
  · exact mem_atomFam.2 (Or.inr ⟨y, labelsOf_mono hG hy, atomOf_mono hG hy⟩)

theorem atomFam_congr {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {T' : GTree S O K}
    {G' : Group I'} (hL : labelsOf ag G = labelsOf ag' G')
    (hS : atomSets ag T G = atomSets ag' T' G') : atomFam ag T G = atomFam ag' T' G' := by
  unfold atomFam
  rw [hL]
  congr 1
  exact Finset.image_congr fun y _ => atomOf_congr hL hS y

end atoms

/-! ### Following a plan -/

/-- following a plan depends on the plan only at the group's labels -/
theorem Path.follows_congr_prof {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (σ σ' : Profile S) (h : ∀ y, ag y ∈ G → σ y = σ' y) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = q.follows ag G σ'
  | _, .here => rfl
  | .decision y _, .cons (.dec a) q => by
      simp only [Path.follows]
      rw [Path.follows_congr_prof ag G σ σ' h q]
      by_cases hy : ag y ∈ G
      · rw [h y hy]
      · simp [hy]
  | .ambiguity _ _, .cons (.amb _) q => Path.follows_congr_prof ag G σ σ' h q
  | .chance _ _ _, .cons (.chn _) q => Path.follows_congr_prof ag G σ σ' h q

/-! ### The atom maximum -/

namespace RF

variable (R : RF K)

/-- the atom maximum: the maximum of `R` over the fictitious agents owning one atom of the
group (or nothing) -/
def atomMax {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : RF K where
  Rb S ag T ε _ G p := (atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩
    fun M => R.Rb S (agFict ag M) T ε {none} p
  Rf S ag T ε _ G p := (atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩
    fun M => R.Rf S (agFict ag M) T ε {none} p

section basic
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem le_atomMax_Rb {M : Finset S.Y} (hM : M ∈ atomFam ag T G) (p : Path T) :
    R.Rb S (agFict ag M) T ε {none} p ≤ R.atomMax.Rb S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rb S (agFict ag M) T ε {none} p) hM

theorem le_atomMax_Rf {M : Finset S.Y} (hM : M ∈ atomFam ag T G) (p : Path T) :
    R.Rf S (agFict ag M) T ε {none} p ≤ R.atomMax.Rf S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rf S (agFict ag M) T ε {none} p) hM

theorem atomMax_Rb_le {p : Path T} {x : K}
    (h : ∀ M ∈ atomFam ag T G, R.Rb S (agFict ag M) T ε {none} p ≤ x) :
    R.atomMax.Rb S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, empty_mem_atomFam⟩ _ h

theorem atomMax_Rf_le {p : Path T} {x : K}
    (h : ∀ M ∈ atomFam ag T G, R.Rf S (agFict ag M) T ε {none} p ≤ x) :
    R.atomMax.Rf S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, empty_mem_atomFam⟩ _ h

end basic

theorem atomMax_GSM : R.atomMax.GSM :=
  fun _ ag T _ ε _ _ _ hG p =>
    ⟨R.atomMax_Rb_le ag T ε fun _ hM => R.le_atomMax_Rb ag T ε (atomFam_mono hG hM) p,
      R.atomMax_Rf_le ag T ε fun _ hM => R.le_atomMax_Rf ag T ε (atomFam_mono hG hM) p⟩

/-- the atom maximum depends on the assignment only through the group's labels and the unions
of atoms -/
theorem atomMax_eq_of (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I] [DecidableEq I']
    {S : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O) [DecidablePred ε]
    {G : Group I} {G' : Group I'} (hL : labelsOf ag G = labelsOf ag' G')
    (h : atomSets ag T G = atomSets ag' T G') (p : Path T) :
    R.atomMax.Rb S ag T ε G p = R.atomMax.Rb S ag' T ε G' p ∧
      R.atomMax.Rf S ag T ε G p = R.atomMax.Rf S ag' T ε G' p := by
  have hF := atomFam_congr (T := T) (T' := T) hL h
  have e : ∀ M, R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag' M) T ε {none} p ∧
      R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag' M) T ε {none} p := fun M =>
    hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact R.atomMax_Rb_le ag T ε fun M hM =>
      (e M).1.le.trans (R.le_atomMax_Rb ag' T ε (hF ▸ hM) p)
  · exact R.atomMax_Rb_le ag' T ε fun M hM =>
      (e M).1.ge.trans (R.le_atomMax_Rb ag T ε (hF ▸ hM) p)
  · exact R.atomMax_Rf_le ag T ε fun M hM =>
      (e M).2.le.trans (R.le_atomMax_Rf ag' T ε (hF ▸ hM) p)
  · exact R.atomMax_Rf_le ag' T ε fun M hM =>
      (e M).2.ge.trans (R.le_atomMax_Rf ag T ε (hF ▸ hM) p)

theorem atomMax_IGCminus (hO : R.OwnOnly) : R.atomMax.IGCminus := by
  intro I O _ S ag T _ ε _ G i i' hi hi' hn p
  have h := R.atomMax_eq_of hO ag (fun y => if ag y = i' then i else ag y) T ε (G := G)
    (G' := G) (labelsOf_congr (own_iff_merge ag G hi hi'))
    (atomSets_congr (own_iff_merge ag G hi hi') (merge_eq_iff_of_newNesting ag T i i' hn)) p
  exact ⟨h.1.symm, h.2.symm⟩

theorem atomMax_Anon (hO : R.OwnOnly) : R.atomMax.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  have h := R.atomMax_eq_of hO ag (f ∘ ag) T ε (G := G) (G' := G.image f)
    (labelsOf_congr (own_iff_image ag G f hf))
    (atomSets_congr (own_iff_image ag G f hf) fun pr _ => hf.eq_iff.symm) p
  exact ⟨h.1.symm, h.2.symm⟩

/-! #### Transfer along a correspondence of the atoms -/

section corr
variable {I O O' : Type} [DecidableEq I] {S S' : Sig} {ag : OwnerMap S I} {ag' : OwnerMap S' I}
  {T : GTree S O K} {T' : GTree S' O' K} {ε : Event O} [DecidablePred ε] {ε' : Event O'}
  [DecidablePred ε'] {G G' : Group I} (C : Finset S.Y → Finset S'.Y → Prop)
  (h1 : ∀ M' ∈ atomFam ag' T' G', ∃ M ∈ atomFam ag T G, C M M')
  (h2 : ∀ M ∈ atomFam ag T G, ∃ M' ∈ atomFam ag' T' G', C M M')
include h1 h2

theorem atomMax_Rb_eq_of_corr {q : Path T'} {q₀ : Path T}
    (hk : ∀ M M', C M M' → R.Rb S' (agFict ag' M') T' ε' {none} q = R.Rb S (agFict ag M) T ε {none} q₀) :
    R.atomMax.Rb S' ag' T' ε' G' q = R.atomMax.Rb S ag T ε G q₀ := by
  apply le_antisymm
  · refine R.atomMax_Rb_le ag' T' ε' fun M' hM' => ?_
    obtain ⟨M, hM, hC⟩ := h1 M' hM'
    rw [hk M M' hC]
    exact R.le_atomMax_Rb ag T ε hM q₀
  · refine R.atomMax_Rb_le ag T ε fun M hM => ?_
    obtain ⟨M', hM', hC⟩ := h2 M hM
    rw [← hk M M' hC]
    exact R.le_atomMax_Rb ag' T' ε' hM' q

theorem atomMax_Rf_eq_of_corr {q : Path T'} {q₀ : Path T}
    (hk : ∀ M M', C M M' → R.Rf S' (agFict ag' M') T' ε' {none} q = R.Rf S (agFict ag M) T ε {none} q₀) :
    R.atomMax.Rf S' ag' T' ε' G' q = R.atomMax.Rf S ag T ε G q₀ := by
  apply le_antisymm
  · refine R.atomMax_Rf_le ag' T' ε' fun M' hM' => ?_
    obtain ⟨M, hM, hC⟩ := h1 M' hM'
    rw [hk M M' hC]
    exact R.le_atomMax_Rf ag T ε hM q₀
  · refine R.atomMax_Rf_le ag T ε fun M hM => ?_
    obtain ⟨M', hM', hC⟩ := h2 M hM
    rw [← hk M M' hC]
    exact R.le_atomMax_Rf ag' T' ε' hM' q

end corr

/-! #### Local rewrites that keep the unions of atoms: (IOAci), (IATdec) -/

theorem atomMax_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T') (M : Finset S.Y), M ⊆ labelsOf ag G →
      cond I O S ag G T T' h → cond (Option I) O S (agFict ag M) {none} T T' h)
    (hA : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T'), cond I O S ag G T T' h →
      atomSets ag T G = atomSets ag T' G)
    (hR : R.InvariantUnder L bk cond) : R.atomMax.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  have hF : atomFam ag T' G = atomFam ag T G := (atomFam_congr rfl (hA I O S ag G T T' h hc)).symm
  have h1 : ∀ M' ∈ atomFam ag T' G, ∃ M ∈ atomFam ag T G, M = M' ∧ M ∈ atomFam ag T G :=
    fun M' hM' => ⟨M', hF ▸ hM', rfl, hF ▸ hM'⟩
  have h2 : ∀ M ∈ atomFam ag T G, ∃ M' ∈ atomFam ag T' G, M = M' ∧ M ∈ atomFam ag T G :=
    fun M hM => ⟨M, hF ▸ hM, rfl, hM⟩
  have hk := fun M (hM : M ∈ atomFam ag T G) => hR S (agFict ag M) hT hT' h ε {none}
    (hcond I O S ag G T T' h M (atomFam_subset_labelsOf hM) hc) q
  exact ⟨fun hq => R.atomMax_Rb_eq_of_corr _ h1 h2 fun M M' ⟨e, hM⟩ => e ▸ (hk M hM).1 hq,
    fun hq => R.atomMax_Rf_eq_of_corr _ h1 h2 fun M M' ⟨e, hM⟩ => e ▸ (hk M hM).2 hq⟩

theorem atomMax_IOAci (hR : R.IOAci) : R.atomMax.IOAci :=
  R.atomMax_InvariantUnder (fun _ _ _ _ ag _ _ _ _ M hM hc l hl =>
      ⟨fun hm => (hc l hl).1 (mem_labelsOf.1 (hM ((agFict_mem_iff ag M _).1 hm))), (hc l hl).2⟩)
    (fun _ _ _ _ _ _ _ _ h hc => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l hl => IOA.nestKeep l.2.2 (hc l hl).1)) hR

theorem atomMax_IATdec (hR : R.IATdec) : R.atomMax.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  have hS : atomSets ag T G = atomSets ag T' G :=
    atomSets_eq_of_nestKeep (Ctx.nestKeep _ h fun l _ => IATdec.nestKeep l.2.2)
  have hF : atomFam ag T' G = atomFam ag T G := (atomFam_congr rfl hS).symm
  have h1 : ∀ M' ∈ atomFam ag T' G, ∃ M ∈ atomFam ag T G, M = M' :=
    fun M' hM' => ⟨M', hF ▸ hM', rfl⟩
  have h2 : ∀ M ∈ atomFam ag T G, ∃ M' ∈ atomFam ag T' G, M = M' :=
    fun M hM => ⟨M, hF ▸ hM, rfl⟩
  have hk := fun M => hR S ι κ (agFict (S := S.addLabel (.opt ι)) ag M) hT hT' h ε {none} hc q
  exact ⟨fun hq => R.atomMax_Rb_eq_of_corr _ h1 h2 fun M M' e => e ▸ (hk M).1 hq,
    fun hq => R.atomMax_Rf_eq_of_corr _ h1 h2 fun M M' e => e ▸ (hk M).2 hq⟩

/-! #### Tree isomorphisms: (OCon), (Relabel), (ULI) -/

theorem atomMax_IsoInv (hR : R.IsoInv) : R.atomMax.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  have hk : ∀ (M : Finset S.Y) (M' : Finset S'.Y), (∀ y, φ.f y ∈ M' ↔ y ∈ M) →
      R.Rb S' (agFict ag' M') T' ε' {none} q = R.Rb S (agFict ag M) T ε {none} (h.back q) ∧
        R.Rf S' (agFict ag' M') T' ε' {none} q = R.Rf S (agFict ag M) T ε {none} (h.back q) :=
    fun M M' hM => hR S S' φ hf g (agFict ag M) (agFict ag' M') (agFict_compat hag hM) h hT ε ε'
      hε {none} q
  have hL : ∀ y, φ.f y ∈ labelsOf ag' G ↔ y ∈ labelsOf ag G := fun y => by
    rw [mem_labelsOf, mem_labelsOf, hag]
  have hcorr : ∀ y ∈ labelsOf ag G, ∀ y₀,
      φ.f y₀ ∈ atomOf ag' T' G (φ.f y) ↔ y₀ ∈ atomOf ag T G y := by
    intro y hy y₀
    constructor
    · intro hy₀
      have himg : (atomOf ag T G y).image φ.f ∈ atomSets ag' T' G := by
        refine mem_atomSets.2 ⟨fun y' hy' => ?_, (h.atomClosed_iff hag
          (fun y => hf.mem_finset_image)).1 (mem_atomSets.1 (atomOf_mem_atomSets y)).2⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy'
        exact (hL z).2 (atomOf_subset_labelsOf y hz)
      have := atomOf_subset himg (Finset.mem_image_of_mem φ.f (self_mem_atomOf hy)) hy₀
      exact hf.mem_finset_image.1 this
    · intro hy₀
      have hpre : (atomOf ag' T' G (φ.f y)).preimage φ.f hf.injOn ∈ atomSets ag T G := by
        refine mem_atomSets.2 ⟨fun z hz => ?_, (h.atomClosed_iff hag
          (fun y => Finset.mem_preimage.symm)).2 (mem_atomSets.1 (atomOf_mem_atomSets _)).2⟩
        exact (hL z).1 (atomOf_subset_labelsOf _ (Finset.mem_preimage.1 hz))
      have := atomOf_subset hpre (Finset.mem_preimage.2 (self_mem_atomOf ((hL y).2 hy))) hy₀
      exact Finset.mem_preimage.1 this
  have hnew : ∀ y' ∈ labelsOf ag' G, (∀ y, φ.f y ≠ y') → ∀ y₀,
      φ.f y₀ ∈ atomOf ag' T' G y' ↔ y₀ ∈ (∅ : Finset S.Y) := by
    intro y' hy' hne y₀
    refine iff_of_false (fun hm => ?_) (Finset.notMem_empty _)
    have hs := atomOf_subset_singleton (ag := ag') (G := G) (T := T') (y := y') (fun pr hpr => by
      obtain ⟨u, v, -, h1, h2⟩ := (h.mem_nestPairs pr.1 pr.2).1 hpr
      exact ⟨fun e => hne u (h1 ▸ e ▸ rfl), fun e => hne v (h2 ▸ e ▸ rfl)⟩) hy' hm
    exact hne y₀ (Finset.mem_singleton.1 hs)
  have h1 : ∀ M' ∈ atomFam ag' T' G, ∃ M ∈ atomFam ag T G, ∀ y, φ.f y ∈ M' ↔ y ∈ M := by
    intro M' hM'
    rcases mem_atomFam.1 hM' with rfl | ⟨y', hy', rfl⟩
    · exact ⟨∅, empty_mem_atomFam, fun y => by simp⟩
    · by_cases hex : ∃ y, φ.f y = y'
      · obtain ⟨y, rfl⟩ := hex
        exact ⟨atomOf ag T G y, mem_atomFam.2 (Or.inr ⟨y, (hL y).1 hy', rfl⟩),
          hcorr y ((hL y).1 hy')⟩
      · exact ⟨∅, empty_mem_atomFam, hnew y' hy' fun y e => hex ⟨y, e⟩⟩
  have h2 : ∀ M ∈ atomFam ag T G, ∃ M' ∈ atomFam ag' T' G, ∀ y, φ.f y ∈ M' ↔ y ∈ M := by
    intro M hM
    rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
    · exact ⟨∅, empty_mem_atomFam, fun y => by simp⟩
    · exact ⟨atomOf ag' T' G (φ.f y), mem_atomFam.2 (Or.inr ⟨φ.f y, (hL y).2 hy, rfl⟩),
        hcorr y hy⟩
  exact ⟨R.atomMax_Rb_eq_of_corr _ h1 h2 fun M M' hC => (hk M M' hC).1,
    R.atomMax_Rf_eq_of_corr _ h1 h2 fun M M' hC => (hk M M' hC).2⟩

/-! #### (NUR) -/

/-- (NUR) is inherited: combine the plans of the atoms, which own disjoint sets of labels -/
theorem atomMax_NUR (hN : R.NUR) : R.atomMax.NUR := by
  intro I O _ S ag T hT ε _ G
  let σA : Finset S.Y → Profile S := fun A => Classical.choose (hN S (agFict ag A) T hT ε {none})
  have hσA : ∀ A (q : Path T), q.subtree.isOutcome = true →
      q.follows (agFict ag A) {none} (σA A) = true → R.Rb S (agFict ag A) T ε {none} q = 0 :=
    fun A => Classical.choose_spec (hN S (agFict ag A) T hT ε {none})
  refine ⟨fun y => σA (atomOf ag T G y) y, fun q hq hf => ?_⟩
  have hfol : ∀ M ∈ atomFam ag T G, q.follows (agFict ag M) {none} (σA M) = true := by
    intro M hM
    have hsub := atomFam_subset_labelsOf hM
    have h1 := Path.follows_mono_mem ag (agFict ag M) (G := G) (H := {none})
      (fun y hy => mem_labelsOf.1 (hsub ((agFict_mem_iff ag M y).1 hy))) _ q hf
    rw [Path.follows_congr_prof (agFict ag M) {none} _ (σA M) (fun y hy => ?_)] at h1
    · exact h1
    · have hyM := (agFict_mem_iff ag M y).1 hy
      rcases mem_atomFam.1 hM with rfl | ⟨y₀, hy₀, rfl⟩
      · exact absurd hyM (Finset.notMem_empty y)
      · show σA (atomOf ag T G y) y = σA (atomOf ag T G y₀) y
        rw [atomOf_eq_of_mem hy₀ hyM]
  apply le_antisymm
  · exact R.atomMax_Rb_le ag T ε fun M hM => (hσA M q hq (hfol M hM)).le
  · exact (hσA ∅ q hq (hfol ∅ empty_mem_atomFam)).symm.le.trans
      (R.le_atomMax_Rb ag T ε empty_mem_atomFam q)

/-! #### (IND) -/

open INDnest in
/-- (IND) is inherited by the atom maximum of a function with (IND) that depends on the
assignment only through membership at occurring labels -/
theorem atomMax_IND (hO : R.OccOnly) (hR : R.IND) : R.atomMax.IND := by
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
  have corr : ∀ y ∈ labelsOf (S := S.addLabel (.opt ι)) ag G, ∀ z ∈ T'.decLabels,
      z ∈ atomOf ag' T' G (hF y' y) ↔ gB z ∈ atomOf ag T G y := by
    intro y hy z hz
    have hyA := atomOf_mem_atomSets (ag := ag) (T := T) (G := G) y
    have hy' : hF y' y ∈ labelsOf (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' G := mem_labelsOf.2 ((hag'h y).symm ▸ mem_labelsOf.1 hy)
    constructor
    · intro hzA
      have hself : hF y' y ∈ preA (atomOf ag T G y) := by
        rw [memA]
        by_cases h1 : y = none
        · subst y; rw [hF_none]; exact self_mem_atomOf hy
        · by_cases h2 : y = some y'
          · subst y; rw [hF_inner]
            exact (hboth _ hyA).2 (self_mem_atomOf hy)
          · rw [hF_of_ne h1 h2]; exact self_mem_atomOf hy
      exact (memA _ z).1 (atomOf_subset (inA _ hyA) hself hzA)
    · intro hzA
      have hself : y ∈ preB (atomOf ag' T' G (hF y' y)) := (memB _ y).2 (self_mem_atomOf hy')
      have := (memB _ _).1 (atomOf_subset (inB _ (atomOf_mem_atomSets _)) hself hzA)
      rwa [hgh z hz] at this
  let C : Finset (Option S.Y) → Finset (Option (Option S.Y)) → Prop := fun M M' =>
    M ∈ atomSets ag T G ∧ ∀ z ∈ T'.decLabels, z ∈ M' ↔ gB z ∈ M
  have h1 : ∀ M' ∈ atomFam (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' G, ∃ M ∈ atomFam (S := S.addLabel (.opt ι)) ag T G, C M M' := by
    intro M' hM'
    rcases (mem_atomFam (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι))).1 hM' with rfl | ⟨y'', hy'', rfl⟩
    · exact ⟨∅, empty_mem_atomFam (S := S.addLabel (.opt ι)), empty_mem_atomSets (S := S.addLabel (.opt ι)) ag T G,
        fun z _ => iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)⟩
    · by_cases hocc : y'' ∈ T'.decLabels
      · have hyL : gB y'' ∈ labelsOf (S := S.addLabel (.opt ι)) ag G :=
          mem_labelsOf.2 ((hag'g y'').symm ▸ mem_labelsOf.1 hy'')
        refine ⟨atomOf ag T G (gB y''), mem_atomFam (S := S.addLabel (.opt ι)) |>.2 (Or.inr ⟨_, hyL, rfl⟩),
          atomOf_mem_atomSets _, fun z hz => ?_⟩
        have := corr (gB y'') hyL z hz
        rwa [hgh y'' hocc] at this
      · refine ⟨∅, empty_mem_atomFam (S := S.addLabel (.opt ι)), empty_mem_atomSets (S := S.addLabel (.opt ι)) ag T G, fun z hz => ?_⟩
        refine iff_of_false (fun hm => ?_) (Finset.notMem_empty _)
        have hs := atomOf_subset_singleton (ag := ag') (G := G) (T := T') (y := y'')
          (fun pr hpr => ⟨fun e => hocc (e ▸ (GTree.mem_decLabels_of_nestPairs hpr).1),
            fun e => hocc (e ▸ (GTree.mem_decLabels_of_nestPairs hpr).2)⟩) hy'' hm
        exact hocc (Finset.mem_singleton.1 hs ▸ hz)
  have h2 : ∀ M ∈ atomFam (S := S.addLabel (.opt ι)) ag T G, ∃ M' ∈ atomFam (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' G, C M M' := by
    intro M hM
    rcases (mem_atomFam (S := S.addLabel (.opt ι))).1 hM with rfl | ⟨y, hy, rfl⟩
    · refine ⟨∅, ?_, ?_, ?_⟩
      · exact empty_mem_atomFam (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι))
      · exact empty_mem_atomSets (S := S.addLabel (.opt ι)) ag T G
      · exact fun z _ => iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)
    · have hy' : hF y' y ∈ labelsOf (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' G := mem_labelsOf.2 ((hag'h y).symm ▸ mem_labelsOf.1 hy)
      exact ⟨atomOf ag' T' G (hF y' y), mem_atomFam (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) |>.2 (Or.inr ⟨_, hy', rfl⟩),
        atomOf_mem_atomSets _, corr y hy⟩
  exact ⟨fun hq => R.atomMax_Rb_eq_of_corr (S := S.addLabel (.opt ι))
      (S' := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) C h1 h2
      fun M M' hC => (key M hC.1 M' hC.2).1 hq,
    fun hq hl => R.atomMax_Rf_eq_of_corr (S := S.addLabel (.opt ι))
      (S' := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) C h1 h2
      fun M M' hC => (key M hC.1 M' hC.2).2 hq hl⟩

/-! #### Groups with one information set: (CFR), (UFR) -/

/-- on groups with at most one information set the atom maximum agrees with `R` -/
theorem atomMax_Rb_card (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.atomMax.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  have hmem : labelsOf ag G ∈ atomFam ag T G := by
    rcases (labelsOf ag G).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · rw [he]; exact empty_mem_atomFam
    · refine mem_atomFam.2 (Or.inr ⟨y, hy, ?_⟩)
      exact Finset.Subset.antisymm (atomOf_subset_labelsOf y) fun b hb => by
        rw [Finset.card_le_one.mp hc b hb y hy]; exact self_mem_atomOf hy
  have e := hO S (agFict ag (labelsOf ag G)) ag T ε {none} G
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p
  refine le_antisymm (R.atomMax_Rb_le ag T ε fun M hM => ?_) ?_
  · exact (R.le_labelClosure_Rb ag T ε (atomFam_subset_labelsOf hM) p).trans
      (R.labelClosure_Rb_card hO hT ag T ε hc p).le
  · rw [← e.1]
    exact R.le_atomMax_Rb ag T ε hmem p

theorem atomMax_UFR_iff (hO : R.OwnOnly) (hT : R.Tame) : R.atomMax.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.atomMax_Rb_card hO hT _ _ _
    (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem atomMax_CFR_iff (hO : R.OwnOnly) (hT : R.Tame) : R.atomMax.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.atomMax_Rb_card hO hT _ _ _
    (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

end RF

/-! ### The corrected variant 6 -/

/-- variant 6 with the (NUR) correction (odrsuw.c) -/
abbrev odrsuw_c : RF K := (odrsuw (ownerInfos K)).nurCorrect

/-- variant 6 along the restriction to the occurring labels -/
theorem odrsuw_Rb_restrict {J O : Type} [DecidableEq J] (S : Sig) (b : S.Y → J) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (H : Finset J) (q : Path T) :
    (odrsuw (ownerInfos K)).Rb S b T ε H q = (odrsuw (ownerInfos K)).Rb (S.restrict T.decLabels)
      (b ∘ Subtype.val) (T.restrictTo T.decLabels fun _ hz => hz) ε H
      ((TIso.restrictTo T.decLabels T fun _ hz => hz).back q) := by
  show Rb_odrsuw ownerInfo b H ε T q = _
  rw [(TIso.restrictTo T.decLabels T fun _ hz => hz).Rb_odrsuw_eq (ag := b ∘ Subtype.val) H
    Subtype.val_injective (fun _ => rfl) (fun _ => Iff.rfl) q]
  rfl

theorem odrsuw_unavoidable_restrict {J O : Type} [DecidableEq J] (S : Sig) (b : S.Y → J)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (H : Finset J) :
    (odrsuw (ownerInfos K)).unavoidable b T ε H = (odrsuw (ownerInfos K)).unavoidable (b ∘ Subtype.val)
      (T.restrictTo T.decLabels fun _ hz => hz) ε H :=
  RF.unavoidable_eq_of_iso (odrsuw (ownerInfos K)) Subtype.val_injective (fun _ => rfl)
    (TIso.restrictTo T.decLabels T fun _ hz => hz) ε ε H (odrsuw_Rb_restrict S b T ε H)

theorem odrsuw_c_occOnly : (odrsuw_c (K := K)).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have e6 := odrsuw_occOnly S ag ag' T ε G G' hm p
  have hm' : ∀ y : (S.restrict T.decLabels).Y,
      (ag ∘ Subtype.val) y ∈ G ↔ (ag' ∘ Subtype.val) y ∈ G' := fun y => hm y.1 y.2
  have hc := RF.unavoidable_congr (odrsuw (ownerInfos K)) odrsuw_ownOnly _ _
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' hm'
  refine ⟨?_, e6.2⟩
  have k1 := RF.nurCorrect_Rb (odrsuw (ownerInfos K)) ag T ε G p
  have k2 := RF.nurCorrect_Rb (odrsuw (ownerInfos K)) ag' T ε G' p
  rw [k1, k2, e6.1, odrsuw_unavoidable_restrict S ag T ε G, odrsuw_unavoidable_restrict S ag' T ε G', hc]

theorem odrsuw_c_tame : (odrsuw_c (K := K)).Tame where
  Rb_nonneg S ag T ε _ G p := RF.nurCorrect_Rb_nonneg _ ag T ε G p
  Rf_nonneg S ag T ε _ G p := (odrsuw_tame (ownerInfos K)).Rf_nonneg S ag T ε G p
  Rb_empty S ag T ε _ p := by
    rw [RF.nurCorrect_Rb, (odrsuw_tame (ownerInfos K)).Rb_empty S ag T ε p]
    have hc : 0 ≤ (odrsuw (ownerInfos K)).unavoidable ag T ε ∅ :=
      le_pmin fun _ => lmax_nonneg' _ fun q _ => (odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε ∅ q
    exact max_eq_right (by linarith)
  Rf_empty S ag T ε _ p := (odrsuw_tame (ownerInfos K)).Rf_empty S ag T ε p

/-- in Load and shoot, passing is free of responsibility, so nothing is unavoidable -/
theorem Shoot.unavoidable_odrsuw :
    (odrsuw (ownerInfos ℚ)).unavoidable Examples.Shoot.ag Examples.Shoot.T Examples.Shoot.ε
      Examples.Shoot.G = 0 := by
  decide +kernel

theorem odrsuw_c_UFR : (odrsuw_c (K := ℚ)).UFR := by
  unfold RF.UFR
  have k := RF.nurCorrect_Rb (odrsuw (ownerInfos ℚ)) Examples.Shoot.ag Examples.Shoot.T Examples.Shoot.ε
    Examples.Shoot.G Examples.Shoot.v6
  have h6 : (odrsuw (ownerInfos ℚ)).Rb Examples.Shoot.Sg Examples.Shoot.ag Examples.Shoot.T
    Examples.Shoot.ε Examples.Shoot.G Examples.Shoot.v6 = 1 := odrsuw_UFR
  rw [k, Shoot.unavoidable_odrsuw, h6]
  norm_num

theorem odrsuw_c_CFR : (odrsuw_c (K := ℚ)).CFR := by
  unfold RF.CFR
  have k := RF.nurCorrect_Rb (odrsuw (ownerInfos ℚ)) Examples.Shoot.ag Examples.Shoot.T Examples.Shoot.ε
    Examples.Shoot.G Examples.Shoot.v4
  have h4 : (odrsuw (ownerInfos ℚ)).Rb Examples.Shoot.Sg Examples.Shoot.ag Examples.Shoot.T
    Examples.Shoot.ε Examples.Shoot.G Examples.Shoot.v4 = 1 := odrsuw_CFR
  rw [k, Shoot.unavoidable_odrsuw, h4]
  norm_num

/-! ### The atom maximum of the corrected variant 6 -/

/-- the atom maximum of the corrected variant 6 -/
def odrsuw_ck : RF K := odrsuw_c.atomMax

theorem odrsuw_ck_IsoInv : (odrsuw_ck.IsoInv (K := K)) := RF.atomMax_IsoInv _ (RF.nurCorrect_IsoInv odrsuw_IsoInv)

theorem odrsuw_ck_chain : (odrsuw_ck.Chain (K := ℚ)) :=
  ⟨odrsuw_ck_IsoInv.OCon, odrsuw_ck_IsoInv.Relabel, RF.atomMax_IATdec _ (RF.nurCorrect_IATdec _ odrsuw_IATdec),
    (RF.atomMax_CFR_iff _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly) odrsuw_c_tame).2 odrsuw_c_CFR,
    RF.atomMax_Anon _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly), odrsuw_ck_IsoInv.ULI,
    RF.atomMax_IOAci _ (RF.nurCorrect_IOAci _ odrsuw_IOAci)⟩

theorem odrsuw_ck_GSM : (odrsuw_ck.GSM (K := K)) := RF.atomMax_GSM _
theorem odrsuw_ck_IGCminus : (odrsuw_ck.IGCminus (K := K)) := RF.atomMax_IGCminus _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly)
theorem odrsuw_ck_IND : (odrsuw_ck.IND (K := K)) := RF.atomMax_IND _ odrsuw_c_occOnly (RF.nurCorrect_IND _ odrsuw_IND)
theorem odrsuw_ck_NUR : (odrsuw_ck.NUR (K := K)) := RF.atomMax_NUR _ (RF.nurCorrect_NUR _)
theorem odrsuw_ck_UFR : (odrsuw_ck.UFR (K := ℚ)) :=
  (RF.atomMax_UFR_iff _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly) odrsuw_c_tame).2 odrsuw_c_UFR

-- `odrsuw_ck_chain_GSM_IGCminus_IND_NUR_UFR`: stated over every ordered field in `Results/ClaimsK.lean`

theorem odrsuw_c_le_odrsuw {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T) :
    odrsuw_c.Rb S ag T ε G q ≤ (odrsuw (ownerInfos K)).Rb S ag T ε G q := by
  have k := RF.nurCorrect_Rb (odrsuw (ownerInfos K)) ag T ε G q
  have hc : 0 ≤ (odrsuw (ownerInfos K)).unavoidable ag T ε G :=
    le_pmin fun _ => lmax_nonneg' _ fun q _ => (odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε G q
  rw [k]
  exact max_le (by linarith) ((odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε G q)

/-- `odrsuw_ck` lies below `odrsuw_t` -/
theorem odrsuw_ck_le_odrsuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T) :
    odrsuw_ck.Rb S ag T ε G q ≤ (odrsuw_t K).Rb S ag T ε G q :=
  RF.atomMax_Rb_le _ ag T ε fun M hM => (odrsuw_c_le_odrsuw S (agFict ag M) T ε {none} q).trans
    (RF.le_atomClosure_Rb _ ag T ε (atomFam_subset_atomSets hM) q)

theorem odrsuw_ck_Rb_nonneg {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T) : 0 ≤ odrsuw_ck.Rb S ag T ε G q :=
  (odrsuw_c_tame.Rb_nonneg S (agFict ag ∅) T ε {none} q).trans
    (RF.le_atomMax_Rb _ ag T ε empty_mem_atomFam q)

/-- `odrsuw_ck` satisfies (NSR) version (b), since `odrsuw_t` does -/
theorem odrsuw_ck_NSRdom : (odrsuw_ck.NSRdom (K := K)) := by
  intro I O _ S ag T hT ε _ G hc σ q hq hf hd
  exact le_antisymm ((odrsuw_ck_le_odrsuw_t S ag T ε G q).trans
    (odrsuw_t_NSRdom S ag T hT ε G hc σ q hq hf hd).le) (odrsuw_ck_Rb_nonneg S ag T ε G q)

/-- with (NSR) version (b) as well -/
theorem odrsuw_ck_chain_GSM_IGCminus_IND_NUR_UFR_NSRdom :
    (odrsuw_ck.Chain (K := ℚ)) ∧ (odrsuw_ck.GSM (K := K)) ∧ (odrsuw_ck.IGCminus (K := ℚ)) ∧ (odrsuw_ck.IND (K := K)) ∧ (odrsuw_ck.NUR (K := K)) ∧ (odrsuw_ck.UFR (K := ℚ)) ∧ (odrsuw_ck.NSRdom (K := ℚ)) :=
  ⟨odrsuw_ck_chain, odrsuw_ck_GSM, odrsuw_ck_IGCminus, odrsuw_ck_IND, odrsuw_ck_NUR, odrsuw_ck_UFR, odrsuw_ck_NSRdom⟩

/-- `odrsuw_ck` fails (IGC), by `no_GSM_IGC_IND_UFR_NUR` -/
theorem odrsuw_ck_not_IGC : ¬ (odrsuw_ck.IGC (K := ℚ)) := fun h => by
  obtain ⟨hO, hRel, hI, hC, hA, hL, hIOAci⟩ := odrsuw_ck_chain
  exact no_GSM_IGC_IND_UFR_NUR odrsuw_ck hO hRel hI hC odrsuw_ck_UFR hA hL hIOAci odrsuw_ck_GSM h odrsuw_ck_IND
    odrsuw_ck_NUR

open GSMlimit Examples RF.ShootIAT in
/-- in the one-node tree `{stop, (go, safe), (go, bad)}` of `one_node_two_safe`, `odrsuw_ck`
charges neither safe action and the bad one `1` -/
theorem odrsuw_ck_one_node : (odrsuw_ck.Rb (K := ℚ)) SgH' agH' TH' ε' Finset.univ vstop = 0 ∧
    (odrsuw_ck.Rb (K := ℚ)) SgH' agH' TH' ε' Finset.univ v = 0 ∧ (odrsuw_ck.Rb (K := ℚ)) SgH' agH' TH' ε' Finset.univ vbad = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `odrsuw_ck` fails (NSR), by `no_GSM_NSR` -/
theorem odrsuw_ck_not_NSR : ¬ (odrsuw_ck.NSR (K := ℚ)) := fun h => by
  obtain ⟨hO, hRel, hI, hC, hA, hL, hIOAci⟩ := odrsuw_ck_chain
  exact no_GSM_NSR odrsuw_ck hO hRel hI hC hA hL hIOAci odrsuw_ck_GSM h

end Responsibility
