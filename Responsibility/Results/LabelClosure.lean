import Responsibility.Results.ClosureInstances
import Responsibility.Results.Prop2_odrsuw

set_option linter.unusedSectionVars false

/-!
# The information-set closure, and variant 8

The subgroup closure (`RF.closure`) fails (IGC): merging two members of the group into one
agent removes the subgroups.  The *information-set closure* ranges instead over all subsets
`M` of the information sets owned by the group, each considered as the information sets of
a fictitious group (`agFict ag M`, the fictitious agent `none` owns exactly `M`):

  `R^n(G) = max { R(fictitious group owning M) : M ⊆ labelsOf ag G }`.

Its value depends on the group only through the set of its information sets, so it
satisfies (IGC) and (Anon) whenever `R` depends on the agent assignment only through
membership (`RF.OwnOnly`), and (GSM) by construction.  Fixed-group axioms transfer as for
the subgroup closure.  What is lost is (IND): for two nested decision nodes of the *same*
agent the subset consisting of the outer node alone treats the inner node as an adversary,
and this value has no counterpart after the nodes are merged (`odrsuw_i_not_IND`).  Variant 8 is
the information-set closure of variant 6.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The information sets of a group, and fictitious groups -/

section labels
variable {I : Type} [DecidableEq I] {S : Sig}

/-- the information sets (labels) owned by the group -/
def labelsOf (ag : OwnerMap S I) (G : Group I) : Finset S.Y :=
  S.ys.toFinset.filter fun y => ag y ∈ G

theorem mem_labelsOf {ag : OwnerMap S I} {G : Group I} {y : S.Y} : y ∈ labelsOf ag G ↔ ag y ∈ G := by
  simp [labelsOf, S.mem_ys]

theorem labelsOf_mono {ag : OwnerMap S I} {G G' : Group I} (h : G ⊆ G') :
    labelsOf ag G ⊆ labelsOf ag G' :=
  fun y hy => mem_labelsOf.2 (h (mem_labelsOf.1 hy))

theorem labelsOf_congr {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
    {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') : labelsOf ag G = labelsOf ag' G' :=
  Finset.ext fun y => by rw [mem_labelsOf, mem_labelsOf, h y]

/-- the fictitious agent `none` owns exactly the labels in `M`; everybody else keeps theirs -/
def agFict (ag : OwnerMap S I) (M : Finset S.Y) : S.Y → Option I :=
  fun y => if y ∈ M then none else some (ag y)

omit [DecidableEq I] in
theorem agFict_mem_iff (ag : OwnerMap S I) (M : Finset S.Y) (y : S.Y) :
    agFict ag M y ∈ ({none} : Finset (Option I)) ↔ y ∈ M := by
  unfold agFict
  split_ifs with h <;> simp [h]

end labels

namespace RF

section gen
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- `R` depends on the agent assignment and the group only through membership -/
def OwnOnly : Prop :=
  ∀ {I I' O : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I) (ag' : OwnerMap S I')
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (G' : Group I'),
    (∀ y, ag y ∈ G ↔ ag' y ∈ G') → ∀ p : Path T,
      R.Rb S ag T ε G p = R.Rb S ag' T ε G' p ∧ R.Rf S ag T ε G p = R.Rf S ag' T ε G' p

/-- the information-set closure -/
def labelClosure : RF K where
  Rb S ag T ε _ G p := (labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun M => R.Rb S (agFict ag M) T ε {none} p
  Rf S ag T ε _ G p := (labelsOf ag G).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun M => R.Rf S (agFict ag M) T ε {none} p

/-! ### Basic facts -/

section basic
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem le_labelClosure_Rb {M : Finset S.Y} (hM : M ⊆ labelsOf ag G) (p : Path T) :
    R.Rb S (agFict ag M) T ε {none} p ≤ R.labelClosure.Rb S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rb S (agFict ag M) T ε {none} p) (Finset.mem_powerset.mpr hM)

theorem le_labelClosure_Rf {M : Finset S.Y} (hM : M ⊆ labelsOf ag G) (p : Path T) :
    R.Rf S (agFict ag M) T ε {none} p ≤ R.labelClosure.Rf S ag T ε G p :=
  Finset.le_sup' (fun M => R.Rf S (agFict ag M) T ε {none} p) (Finset.mem_powerset.mpr hM)

theorem labelClosure_Rb_le {p : Path T} {x : K}
    (h : ∀ M ⊆ labelsOf ag G, R.Rb S (agFict ag M) T ε {none} p ≤ x) :
    R.labelClosure.Rb S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => R.Rb S (agFict ag M) T ε {none} p)
    fun M hM => h M (Finset.mem_powerset.mp hM)

theorem labelClosure_Rf_le {p : Path T} {x : K}
    (h : ∀ M ⊆ labelsOf ag G, R.Rf S (agFict ag M) T ε {none} p ≤ x) :
    R.labelClosure.Rf S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset _⟩ (fun M => R.Rf S (agFict ag M) T ε {none} p)
    fun M hM => h M (Finset.mem_powerset.mp hM)

theorem exists_labelClosure_Rf_eq (p : Path T) :
    ∃ M ⊆ labelsOf ag G, R.labelClosure.Rf S ag T ε G p = R.Rf S (agFict ag M) T ε {none} p := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun M => R.Rf S (agFict ag M) T ε {none} p
  exact ⟨M, Finset.mem_powerset.mp hM, h⟩

theorem labelClosure_Rb_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.labelClosure.Rb S ag T ε G p ≤ R.labelClosure.Rb S ag T ε G' p :=
  R.labelClosure_Rb_le ag T ε fun _ hM => R.le_labelClosure_Rb ag T ε (hM.trans (labelsOf_mono hG)) p

theorem labelClosure_Rf_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.labelClosure.Rf S ag T ε G p ≤ R.labelClosure.Rf S ag T ε G' p :=
  R.labelClosure_Rf_le ag T ε fun _ hM => R.le_labelClosure_Rf ag T ε (hM.trans (labelsOf_mono hG)) p

/-- the group itself is one of the fictitious groups -/
theorem le_labelClosure_Rb_self (hO : R.OwnOnly) (p : Path T) :
    R.Rb S ag T ε G p ≤ R.labelClosure.Rb S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).1]
  exact R.le_labelClosure_Rb ag T ε subset_rfl p

theorem le_labelClosure_Rf_self (hO : R.OwnOnly) (p : Path T) :
    R.Rf S ag T ε G p ≤ R.labelClosure.Rf S ag T ε G p := by
  rw [(hO S ag (agFict ag (labelsOf ag G)) T ε G {none}
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).2]
  exact R.le_labelClosure_Rf ag T ε subset_rfl p

end basic

/-! ### Transport -/

section transport
variable {I : Type} [DecidableEq I] {S : Sig} {O O' : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
  {T : GTree S O K} {T' : GTree S O' K} {p : Path T} {p' : Path T'}

theorem labelClosure_Rb_le_of (h : ∀ M ⊆ labelsOf ag G,
    R.Rb S (agFict ag M) T ε {none} p ≤ R.Rb S (agFict ag M) T' ε' {none} p') :
    R.labelClosure.Rb S ag T ε G p ≤ R.labelClosure.Rb S ag T' ε' G p' :=
  R.labelClosure_Rb_le ag T ε fun M hM => (h M hM).trans (R.le_labelClosure_Rb ag T' ε' hM p')

theorem labelClosure_Rf_le_of (h : ∀ M ⊆ labelsOf ag G,
    R.Rf S (agFict ag M) T ε {none} p ≤ R.Rf S (agFict ag M) T' ε' {none} p') :
    R.labelClosure.Rf S ag T ε G p ≤ R.labelClosure.Rf S ag T' ε' G p' :=
  R.labelClosure_Rf_le ag T ε fun M hM => (h M hM).trans (R.le_labelClosure_Rf ag T' ε' hM p')

theorem labelClosure_Rb_eq_of (h : ∀ M ⊆ labelsOf ag G,
    R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag M) T' ε' {none} p') :
    R.labelClosure.Rb S ag T ε G p = R.labelClosure.Rb S ag T' ε' G p' :=
  le_antisymm (R.labelClosure_Rb_le_of ag G ε ε' fun M hM => (h M hM).le)
    (R.labelClosure_Rb_le_of ag G ε' ε fun M hM => (h M hM).ge)

theorem labelClosure_Rf_eq_of (h : ∀ M ⊆ labelsOf ag G,
    R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag M) T' ε' {none} p') :
    R.labelClosure.Rf S ag T ε G p = R.labelClosure.Rf S ag T' ε' G p' :=
  le_antisymm (R.labelClosure_Rf_le_of ag G ε ε' fun M hM => (h M hM).le)
    (R.labelClosure_Rf_le_of ag G ε' ε fun M hM => (h M hM).ge)

end transport

/-- the closure depends on the group only through its information sets -/
theorem labelClosure_Rb_eq_of_labels (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I]
    [DecidableEq I'] {S : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] {G : Group I} {G' : Group I'} (h : labelsOf ag G = labelsOf ag' G')
    (p : Path T) : R.labelClosure.Rb S ag T ε G p = R.labelClosure.Rb S ag' T ε G' p := by
  have e : ∀ M, R.Rb S (agFict ag M) T ε {none} p = R.Rb S (agFict ag' M) T ε {none} p := fun M =>
    (hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p).1
  apply le_antisymm
  · exact R.labelClosure_Rb_le ag T ε fun M hM => (e M).le.trans (R.le_labelClosure_Rb ag' T ε (h ▸ hM) p)
  · exact R.labelClosure_Rb_le ag' T ε fun M hM => (e M).ge.trans (R.le_labelClosure_Rb ag T ε (h ▸ hM) p)

theorem labelClosure_Rf_eq_of_labels (hO : R.OwnOnly) {I I' O : Type} [DecidableEq I]
    [DecidableEq I'] {S : Sig} (ag : OwnerMap S I) (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] {G : Group I} {G' : Group I'} (h : labelsOf ag G = labelsOf ag' G')
    (p : Path T) : R.labelClosure.Rf S ag T ε G p = R.labelClosure.Rf S ag' T ε G' p := by
  have e : ∀ M, R.Rf S (agFict ag M) T ε {none} p = R.Rf S (agFict ag' M) T ε {none} p := fun M =>
    (hO S (agFict ag M) (agFict ag' M) T ε {none} {none}
      (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p).2
  apply le_antisymm
  · exact R.labelClosure_Rf_le ag T ε fun M hM => (e M).le.trans (R.le_labelClosure_Rf ag' T ε (h ▸ hM) p)
  · exact R.labelClosure_Rf_le ag' T ε fun M hM => (e M).ge.trans (R.le_labelClosure_Rf ag T ε (h ▸ hM) p)

/-- on groups with at most one information set the closure agrees with `R` -/
theorem labelClosure_Rb_card (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.labelClosure.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  refine le_antisymm (R.labelClosure_Rb_le ag T ε fun M hM => ?_) (R.le_labelClosure_Rb_self ag T ε hO p)
  have h1 := Finset.card_le_one.mp hc
  by_cases hM0 : M = ∅
  · subst hM0
    rw [(hO S (agFict ag ∅) ag T ε {none} ∅ (fun y => by rw [agFict_mem_iff]; simp) p).1, hT.Rb_empty]
    exact hT.Rb_nonneg S ag T ε G p
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
    have hMG : M = labelsOf ag G := Finset.Subset.antisymm hM fun b hb => by
      rw [h1 b hb a (hM ha)]; exact ha
    rw [(hO S (agFict ag M) ag T ε {none} G
      (fun y => by rw [agFict_mem_iff, hMG, mem_labelsOf]) p).1]

theorem labelClosure_Rf_card (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.labelClosure.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  refine le_antisymm (R.labelClosure_Rf_le ag T ε fun M hM => ?_) (R.le_labelClosure_Rf_self ag T ε hO p)
  have h1 := Finset.card_le_one.mp hc
  by_cases hM0 : M = ∅
  · subst hM0
    rw [(hO S (agFict ag ∅) ag T ε {none} ∅ (fun y => by rw [agFict_mem_iff]; simp) p).2, hT.Rf_empty]
    exact hT.Rf_nonneg S ag T ε G p
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
    have hMG : M = labelsOf ag G := Finset.Subset.antisymm hM fun b hb => by
      rw [h1 b hb a (hM ha)]; exact ha
    rw [(hO S (agFict ag M) ag T ε {none} G
      (fun y => by rw [agFict_mem_iff, hMG, mem_labelsOf]) p).2]

/-! ### The axioms -/

theorem labelClosure_GSM : R.labelClosure.GSM :=
  fun _ ag T _ ε _ _ _ hG p =>
    ⟨R.labelClosure_Rb_mono ag T ε hG p, R.labelClosure_Rf_mono ag T ε hG p⟩

theorem labelClosure_IGC (hO : R.OwnOnly) : R.labelClosure.IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(R.labelClosure_Rb_eq_of_labels hO ag _ T ε (labelsOf_congr (own_iff_merge ag G hi hi')) p).symm,
    (R.labelClosure_Rf_eq_of_labels hO ag _ T ε (labelsOf_congr (own_iff_merge ag G hi hi')) p).symm⟩

theorem labelClosure_Anon (hO : R.OwnOnly) : R.labelClosure.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(R.labelClosure_Rb_eq_of_labels hO ag _ T ε (labelsOf_congr (own_iff_image ag G f hf)) p).symm,
    (R.labelClosure_Rf_eq_of_labels hO ag _ T ε (labelsOf_congr (own_iff_image ag G f hf)) p).symm⟩

theorem labelClosure_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T') (M : Finset S.Y), M ⊆ labelsOf ag G →
      cond I O S ag G T T' h → cond (Option I) O S (agFict ag M) {none} T T' h)
    (hR : R.InvariantUnder L bk cond) : R.labelClosure.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.labelClosure_Rb_eq_of ag G ε ε fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none} (hcond I O S ag G T T' h M hM hc) q).1 hq,
    fun hq => R.labelClosure_Rf_eq_of ag G ε ε fun M hM =>
      (hR S (agFict ag M) hT hT' h ε {none} (hcond I O S ag G T T' h M hM hc) q).2 hq⟩

theorem labelClosure_IOAci (hR : R.IOAci) : R.labelClosure.IOAci :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ ag G _ _ _ M hM hc l hl =>
    ⟨fun hm => (hc l hl).1 (mem_labelsOf.1 (hM ((agFict_mem_iff ag M _).1 hm))), (hc l hl).2⟩) hR

theorem labelClosure_IATchn (hR : R.IATchn) : R.labelClosure.IATchn :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_Reindex (hR : R.Reindex) : R.labelClosure.Reindex :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_IZP (hR : R.IZP) : R.labelClosure.IZP :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_IZP' (hR : R.IZP') : R.labelClosure.IZP' :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem labelClosure_ICPs (hR : R.ICPs) : R.labelClosure.ICPs :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_INA (hR : R.INA) : R.labelClosure.INA :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_INP (hR : R.INP) : R.labelClosure.INP :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem labelClosure_IST (hR : R.IST) : R.labelClosure.IST :=
  R.labelClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem labelClosure_IATdec (hR : R.IATdec) : R.labelClosure.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · apply R.labelClosure_Rb_eq_of (S := S.addLabel (.opt ι)) ag G ε ε
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).1 hq
  · apply R.labelClosure_Rf_eq_of (S := S.addLabel (.opt ι)) ag G ε ε
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc q).2 hq

theorem labelClosure_IAT (hR : R.IAT) : R.labelClosure.IAT :=
  ⟨R.labelClosure_IATchn hR.1, R.labelClosure_IATdec hR.2⟩

theorem labelClosure_BIL (hR : R.BIL) : R.labelClosure.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact R.labelClosure_Rb_eq_of ag G ε ε fun M _ => hR S (agFict ag M) T hT ε {none} p q hp hq hpq

theorem labelClosure_AMF (hR : R.AMF) : R.labelClosure.AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  exact R.labelClosure_Rf_le_of ag G ε ε fun M _ => hR S (agFict ag M) hT hT' h ε {none} q hq

theorem labelClosure_NRV (hO : R.OwnOnly) (hR : R.NRV) : R.labelClosure.NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := hR S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (R.le_labelClosure_Rb_self ag T ε hO q)⟩

theorem labelClosure_FIU (hN : R.RfNotMem) (hR : R.FIU) : R.labelClosure.FIU := by
  intro I O _ S ag T hT ε _ i y p q hp hq hi
  refine R.labelClosure_Rf_eq_of ag {i} ε ε fun M _ => ?_
  by_cases hy : y ∈ M
  · exact hR S (agFict ag M) T hT ε none y p q hp hq (by simp [agFict, hy])
  · rw [hN S (agFict ag M) T ε {none} p fun z hz => by
        rw [hp, Option.some.injEq] at hz; subst hz; rw [agFict_mem_iff]; exact hy,
      hN S (agFict ag M) T ε {none} q fun z hz => by
        rw [hq, Option.some.injEq] at hz; subst hz; rw [agFict_mem_iff]; exact hy]

/-! #### The example axioms: groups with one information set -/

section examples
variable (hO : R.OwnOnly) (hT : R.Tame)
include hO hT

theorem labelClosure_Norm_iff : R.labelClosure.Norm ↔ R.Norm := by
  unfold RF.Norm
  rw [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1)]

theorem labelClosure_NWT_iff : R.labelClosure.NWT ↔ R.NWT := by
  unfold RF.NWT
  rw [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem labelClosure_NUT_iff : R.labelClosure.NUT ↔ R.NUT := by
  unfold RF.NUT
  rw [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem labelClosure_NFT_iff : R.labelClosure.NFT ↔ R.NFT := by
  unfold RF.NFT
  rw [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem labelClosure_NUD_iff : R.labelClosure.NUD ↔ R.NUD := by
  unfold RF.NUD
  rw [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem labelClosure_UFR_iff : R.labelClosure.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem labelClosure_MFR_iff : R.labelClosure.MFR ↔ R.MFR := by
  unfold RF.MFR
  rw [R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Throw.ag Examples.Throw.Gi).card ≤ 1)]

theorem labelClosure_CFR_iff : R.labelClosure.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.Shoot.ag Examples.Shoot.G).card ≤ 1)]

theorem labelClosure_OPR_iff : R.labelClosure.OPR ↔ R.OPR := by
  unfold RF.OPR
  simp only [R.labelClosure_Rf_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1),
    R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf Examples.MinProb.ag Examples.MinProb.G).card ≤ 1)]

end examples

end gen

variable (R : RF ℚ)

section examples
variable (hO : R.OwnOnly) (hT : R.Tame)
include hO hT

open Examples.Climate in
theorem labelClosure_not_NUR (h10 : R.Rb Sg ag T ε G v10 = 1) (h11 : R.Rb Sg ag T ε G v11 = 1) :
    ¬ R.labelClosure.NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε G
  refine climate_no_avoiding (fun q => R.labelClosure.Rb Sg ag T ε G q) ?_ ?_ σ hσ
  · rw [R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf ag G).card ≤ 1)]; exact h10
  · rw [R.labelClosure_Rb_card hO hT _ _ _ (by decide : (labelsOf ag G).card ≤ 1)]; exact h11

end examples

/-- the pair of the (GSM) counterexample is held responsible at an outcome of its safe
strategy as soon as `R` holds the first agent responsible -/
theorem labelClosure_not_NSR (hO : R.OwnOnly) (h1 : 1 ≤ R.Rb Examples.GSMfail.Sg Examples.GSMfail.ag
    Examples.GSMfail.T Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.o1) :
    ¬ R.labelClosure.NSR := by
  intro h
  have hz := h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gij Examples.GSMfail.complete Examples.GSMfail.σsafe
    Examples.GSMfail.σsafe_safe Examples.GSMfail.o1 rfl (by decide +kernel)
  have h2 := h1.trans ((R.le_labelClosure_Rb_self _ _ _ hO _).trans
    (R.labelClosure_Rb_mono _ _ _ Examples.GSMfail.Gi_subset Examples.GSMfail.o1))
  rw [hz] at h2
  norm_num at h2

end RF

/-! ### Variant 8: the information-set closure of variant 6 -/

theorem odrsuw_ownOnly : (odrsuw (ownerInfos K)).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  exact ⟨Rb_odrsuw_congr_own h ε p, Rf_odrsuw_congr_own h ε p⟩

/-- variant 8 -/
def odrsuw_i (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrsuw (ownerInfos K)).labelClosure

theorem odrsuw_i_GSM : (odrsuw_i K).GSM := RF.labelClosure_GSM _
theorem odrsuw_i_IGC : (odrsuw_i K).IGC := RF.labelClosure_IGC _ odrsuw_ownOnly
theorem odrsuw_i_Anon : (odrsuw_i K).Anon := RF.labelClosure_Anon _ odrsuw_ownOnly
theorem odrsuw_i_IOAci : (odrsuw_i K).IOAci := RF.labelClosure_IOAci _ odrsuw_IOAci
theorem odrsuw_i_IATchn : (odrsuw_i K).IATchn := RF.labelClosure_IATchn _ odrsuw_IATchn
theorem odrsuw_i_IATdec : (odrsuw_i K).IATdec := RF.labelClosure_IATdec _ odrsuw_IATdec
theorem odrsuw_i_IAT : (odrsuw_i K).IAT := ⟨odrsuw_i_IATchn, odrsuw_i_IATdec⟩
theorem odrsuw_i_IST : (odrsuw_i K).IST := RF.labelClosure_IST _ odrsuw_IST
theorem odrsuw_i_IZP' : (odrsuw_i K).IZP' := RF.labelClosure_IZP' _ odrsuw_IZP'
theorem odrsuw_i_ICPs : (odrsuw_i K).ICPs := RF.labelClosure_ICPs _ odrsuw_ICPs
theorem odrsuw_i_INA : (odrsuw_i K).INA := RF.labelClosure_INA _ odrsuw_INA
theorem odrsuw_i_INP : (odrsuw_i K).INP := RF.labelClosure_INP _ odrsuw_INP
theorem odrsuw_i_BIL : (odrsuw_i K).BIL := RF.labelClosure_BIL _ (odrsuw_BIL _)
theorem odrsuw_i_AMF : (odrsuw_i K).AMF := RF.labelClosure_AMF _ odrsuw_AMF
theorem odrsuw_i_NRV : (odrsuw_i K).NRV := RF.labelClosure_NRV _ odrsuw_ownOnly odrsuw_NRV
theorem odrsuw_i_FIU : (odrsuw_i K).FIU := RF.labelClosure_FIU _ (odrsuw_rfNotMem _) odrsuw_FIU
theorem odrsuw_i_Norm : (odrsuw_i ℚ).Norm := (RF.labelClosure_Norm_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_Norm
theorem odrsuw_i_NWT : (odrsuw_i ℚ).NWT := (RF.labelClosure_NWT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NWT
theorem odrsuw_i_NUT : (odrsuw_i ℚ).NUT := (RF.labelClosure_NUT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NUT
theorem odrsuw_i_NFT : (odrsuw_i ℚ).NFT := (RF.labelClosure_NFT_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NFT
theorem odrsuw_i_NUD : (odrsuw_i ℚ).NUD := (RF.labelClosure_NUD_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_NUD
theorem odrsuw_i_UFR : (odrsuw_i ℚ).UFR := (RF.labelClosure_UFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_UFR
theorem odrsuw_i_MFR : (odrsuw_i ℚ).MFR := (RF.labelClosure_MFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_MFR
theorem odrsuw_i_CFR : (odrsuw_i ℚ).CFR := (RF.labelClosure_CFR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_CFR
theorem odrsuw_i_not_NUR : ¬ (odrsuw_i ℚ).NUR :=
  RF.labelClosure_not_NUR _ odrsuw_ownOnly (odrsuw_tame _) Examples.Climate.Rb_odrsuw_v10 Examples.Climate.Rb_odrsuw_v11
theorem odrsuw_i_not_NSR : ¬ (odrsuw_i ℚ).NSR :=
  RF.labelClosure_not_NSR _ odrsuw_ownOnly (by show (1 : ℚ) ≤ Rb_odrsuw ownerInfo _ _ _ _ _; rw [Examples.GSMfail.Rb_odrsuw_i])

/-- (MBF) for variant 8: the maximising fictitious group's witness path follows the strategy
at every node -/
theorem odrsuw_i_MBF : (odrsuw_i K).MBF := by
  intro I O _ S ag T hT ε _ G p hp
  obtain ⟨M, hM, hval⟩ := RF.exists_labelClosure_Rf_eq (odrsuw (ownerInfos K)) ag T ε (G := G) p
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_odrsuw ownerInfo (agFict ag M) {none} ε T p)
    (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  change (odrsuw_i K).Rf S ag T ε G p ≤ (odrsuw_i K).Rb S ag T ε G _
  rw [show (odrsuw_i K).Rf S ag T ε G p = (odrsuw (ownerInfos K)).labelClosure.Rf S ag T ε G p from rfl, hval]
  refine le_trans ?_ (RF.le_labelClosure_Rb (odrsuw (ownerInfos K)) ag T ε hM _)
  change Rf_odrsuw ownerInfo (agFict ag M) {none} ε T p ≤ Rb_odrsuw ownerInfo (agFict ag M) {none} ε T _
  by_cases hpM : p.subtree.isGdec (agFict ag M) {none} = true
  · unfold Rf_odrsuw stepMax
    rw [hmax]
    unfold rho_odrsuw
    obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
      riskZ_odrsuw ownerInfo (agFict ag M) {none} ε T τ r p s
    obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw ownerInfo (agFict ag M) {none} ε T τ r p s
    rw [hτ, hr]
    unfold Rb_odrsuw
    refine le_trans ?_ (le_pmax _ τ)
    refine le_trans ?_ (le_rmax _ r)
    exact le_pathSum_of_mem (agFict ag M) {none} _
      (fun q s _ => riskZ_odrsuw_nonneg ownerInfo (agFict ag M) {none} ε τ r q s) _
      (Path.mem_prefixes_append_cons p s _) hpM
  · rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo (agFict ag M) {none} ε p fun y hy hyM => hpM ?_]
    · exact Rb_odrsuw_nonneg ownerInfo (agFict ag M) {none} ε _
    · obtain ⟨y', child, hpy, -⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hp
      rw [hpy] at hy
      simp only [GTree.label?, Option.some.injEq] at hy
      subst hy
      rw [hpy]
      simpa [GTree.isGdec] using hyM

/-! #### Variant 8 fails (IND): the hand-over tree of a single agent -/

namespace Examples.Handover

/-- the inner label `0`: `0` = safe, `1` = bad -/
abbrev Sg : Sig := INDfail.Sg
abbrev Sg₁ : Sig := INDfail.Sg₁
abbrev Sg₂ : Sig := INDfail.Sg₂

def ag : Sg₁.Y → Unit := fun _ => ()
def ε (o : Fin 3) : Prop := o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2))

/-- below "go": the second decision of the same agent, safe (`1`) or bad (`2`) -/
def child' : Fin 2 → GTree Sg₁ (Fin 3) ℚ := ![.outcome 1, .outcome 2]
/-- "stop": outcome `0` -/
def other : Fin 1 → GTree Sg₁ (Fin 3) ℚ := fun _ => .outcome 0

abbrev T : GTree Sg₁ (Fin 3) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) child') other
abbrev T' : GTree Sg₂ (Fin 3) ℚ :=
  .decision none fun j => Sum.elim (fun c => (child' c).relabel (Sg₁.addLabelHom _))
    (fun i => (other i).relabel (Sg₁.addLabelHom _)) j

def l : IND (S := Sg) 0 (.fin 0) T T' := @IND.merge Sg (Fin 3) _ 0 (Ix.fin 0) child' other
def h : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) T T' := .here l

/-- "go, then safe" in the merged tree -/
def v : Path T' := .cons (.dec (.inl 0)) .here

theorem wf : T.WF := by decide
theorem wf' : T'.WF := by decide
theorem count1 : T.countLabel none = 1 := by decide
theorem count2 : T.countLabel (some 0) = 1 := by decide
theorem count3 : T'.countLabel none = 1 := by decide
theorem count4 : T'.countLabel (some none) = 0 := by decide
theorem count5 : T'.countLabel (some (some 0)) = 0 := by decide

/-- the fictitious group owning only the outer node takes the risk `1` by handing over -/
theorem Rb_odrsuw_outer :
    Rb_odrsuw ownerInfo (agFict ag {none}) {none} ε T (h.back IND.bk v) = 1 := by decide +kernel
theorem outer_mem : ({none} : Finset Sg₁.Y) ⊆ labelsOf ag {()} := by decide
/-- after merging the two nodes no fictitious group bears any responsibility -/
theorem Rb_odrsuw_merged_zero : ∀ M ⊆ labelsOf (fun z : Option Sg₁.Y => z.elim (ag none) ag) {()},
    Rb_odrsuw ownerInfo (agFict (fun z : Option Sg₁.Y => z.elim (ag none) ag) M) {none} ε T' v = 0 := by
  decide +kernel

end Examples.Handover

open Examples.Handover in
/-- variant 8 fails (IND): merging the two nested nodes of the hand-over tree removes the
fictitious group that owns only the outer node -/
theorem odrsuw_i_not_IND : ¬ (odrsuw_i ℚ).IND := by
  intro hax
  have e := (hax Sg 0 (.fin 0) ag wf wf' h ε {()} rfl count1 count2 count3 count4 count5 v).1 rfl
  have h1 : (1 : ℚ) ≤ (odrsuw_i ℚ).Rb Sg₁ ag T ε {()} (h.back IND.bk v) :=
    Rb_odrsuw_outer.symm.le.trans (RF.le_labelClosure_Rb (odrsuw (ownerInfos ℚ)) ag T ε outer_mem _)
  have h2 : (odrsuw_i ℚ).Rb Sg₂ (fun z : Option Sg₁.Y => z.elim (ag none) ag) T' ε {()} v ≤ 0 :=
    RF.labelClosure_Rb_le (odrsuw (ownerInfos ℚ)) _ T' ε fun M hM => (Rb_odrsuw_merged_zero M hM).le
  rw [← e] at h1
  exact absurd (h1.trans h2) (by norm_num)

end Responsibility
