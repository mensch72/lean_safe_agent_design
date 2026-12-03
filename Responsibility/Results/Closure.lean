import Responsibility.Results.Variant_odrsuw_g

set_option linter.unusedSectionVars false

/-!
# The (GSM) closure of a responsibility function

`R.closure` assigns to a group the largest value `R` assigns to any of its subgroups (the
empty subgroup included):  `R^c(G) = max { R(H) : H ⊆ G }`, for `R_b` and `R_f` alike.
Variant 7 is the closure of variant 6 (`odrsuw_g_eq_closure`).  The closure satisfies (GSM) by
construction and inherits every axiom that is stated for a fixed group and transported along
equalities or inequalities of values: the invariance axioms of the form `InvariantUnder`
with a condition that is antitone in the group ((IOAci), (IATchn), (Reindex), (IST), (IZP),
(ICPs), (INA), (INP)), (IND), (IATdec), (BIL), (AMF), (NRV), (Anon), (ULI).  For axioms about
single agents ((FIU), the example axioms) the closure agrees with `R` provided `R` is
nonnegative and vanishes for the empty group (`RF.Tame`); (CAM) also needs that `R_f`
vanishes at nodes of non-members (`RF.RfNotMem`).  (MBF), (NUR), (NSR), (IGC) do not
transfer in general; see `Results/ClosureInstances.lean` for the closures of variants 2–5.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the (GSM) closure: the largest value over the subgroups (the empty subgroup included) -/
def RF.closure {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) :
    RF K where
  Rb S ag T ε _ G p := G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => R.Rb S ag T ε H p
  Rf S ag T ε _ G p := G.powerset.sup' ⟨∅, Finset.empty_mem_powerset G⟩ fun H => R.Rf S ag T ε H p

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-! ### Basic facts -/

section basic
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] {G : Group I}

theorem le_closure_Rb {H : Group I} (hH : H ⊆ G) (p : Path T) :
    R.Rb S ag T ε H p ≤ R.closure.Rb S ag T ε G p :=
  Finset.le_sup' (fun H => R.Rb S ag T ε H p) (Finset.mem_powerset.mpr hH)

theorem le_closure_Rf {H : Group I} (hH : H ⊆ G) (p : Path T) :
    R.Rf S ag T ε H p ≤ R.closure.Rf S ag T ε G p :=
  Finset.le_sup' (fun H => R.Rf S ag T ε H p) (Finset.mem_powerset.mpr hH)

theorem closure_Rb_le {p : Path T} {x : K} (h : ∀ H ⊆ G, R.Rb S ag T ε H p ≤ x) :
    R.closure.Rb S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset G⟩ (fun H => R.Rb S ag T ε H p) fun H hH =>
    h H (Finset.mem_powerset.mp hH)

theorem closure_Rf_le {p : Path T} {x : K} (h : ∀ H ⊆ G, R.Rf S ag T ε H p ≤ x) :
    R.closure.Rf S ag T ε G p ≤ x :=
  Finset.sup'_le ⟨∅, Finset.empty_mem_powerset G⟩ (fun H => R.Rf S ag T ε H p) fun H hH =>
    h H (Finset.mem_powerset.mp hH)

theorem exists_closure_Rb_eq (p : Path T) :
    ∃ H ⊆ G, R.closure.Rb S ag T ε G p = R.Rb S ag T ε H p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset G⟩
    fun H => R.Rb S ag T ε H p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

theorem exists_closure_Rf_eq (p : Path T) :
    ∃ H ⊆ G, R.closure.Rf S ag T ε G p = R.Rf S ag T ε H p := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset G⟩
    fun H => R.Rf S ag T ε H p
  exact ⟨H, Finset.mem_powerset.mp hH, h⟩

theorem closure_Rb_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.closure.Rb S ag T ε G p ≤ R.closure.Rb S ag T ε G' p :=
  R.closure_Rb_le ag T ε fun _ hH => R.le_closure_Rb ag T ε (hH.trans hG) p

theorem closure_Rf_mono {G' : Group I} (hG : G ⊆ G') (p : Path T) :
    R.closure.Rf S ag T ε G p ≤ R.closure.Rf S ag T ε G' p :=
  R.closure_Rf_le ag T ε fun _ hH => R.le_closure_Rf ag T ε (hH.trans hG) p

/-- the closure is the least function dominating `R` that is monotone in the group -/
theorem closure_Rb_le_of_mono (p : Path T) (F : Finset I → K) (hF : ∀ H H', H ⊆ H' → F H ≤ F H')
    (hdom : ∀ H, R.Rb S ag T ε H p ≤ F H) : R.closure.Rb S ag T ε G p ≤ F G :=
  R.closure_Rb_le ag T ε fun H hH => (hdom H).trans (hF H G hH)

theorem closure_Rf_le_of_mono (p : Path T) (F : Finset I → K) (hF : ∀ H H', H ⊆ H' → F H ≤ F H')
    (hdom : ∀ H, R.Rf S ag T ε H p ≤ F H) : R.closure.Rf S ag T ε G p ≤ F G :=
  R.closure_Rf_le ag T ε fun H hH => (hdom H).trans (hF H G hH)

end basic

/-! ### Transport with a fixed group -/

section transport
variable {I : Type} [DecidableEq I] {S S' : Sig} {O O' : Type} (ag : OwnerMap S I) (ag' : OwnerMap S' I)
  (G : Group I) (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
  {T : GTree S O K} {T' : GTree S' O' K} {p : Path T} {p' : Path T'}

theorem closure_Rb_le_closure_Rb (h : ∀ H ⊆ G, R.Rb S ag T ε H p ≤ R.Rb S' ag' T' ε' H p') :
    R.closure.Rb S ag T ε G p ≤ R.closure.Rb S' ag' T' ε' G p' :=
  R.closure_Rb_le ag T ε fun H hH => (h H hH).trans (R.le_closure_Rb ag' T' ε' hH p')

theorem closure_Rf_le_closure_Rf (h : ∀ H ⊆ G, R.Rf S ag T ε H p ≤ R.Rf S' ag' T' ε' H p') :
    R.closure.Rf S ag T ε G p ≤ R.closure.Rf S' ag' T' ε' G p' :=
  R.closure_Rf_le ag T ε fun H hH => (h H hH).trans (R.le_closure_Rf ag' T' ε' hH p')

theorem closure_Rb_eq_closure_Rb (h : ∀ H ⊆ G, R.Rb S ag T ε H p = R.Rb S' ag' T' ε' H p') :
    R.closure.Rb S ag T ε G p = R.closure.Rb S' ag' T' ε' G p' :=
  le_antisymm (R.closure_Rb_le_closure_Rb ag ag' G ε ε' fun H hH => (h H hH).le)
    (R.closure_Rb_le_closure_Rb ag' ag G ε' ε fun H hH => (h H hH).ge)

theorem closure_Rf_eq_closure_Rf (h : ∀ H ⊆ G, R.Rf S ag T ε H p = R.Rf S' ag' T' ε' H p') :
    R.closure.Rf S ag T ε G p = R.closure.Rf S' ag' T' ε' G p' :=
  le_antisymm (R.closure_Rf_le_closure_Rf ag ag' G ε ε' fun H hH => (h H hH).le)
    (R.closure_Rf_le_closure_Rf ag' ag G ε' ε fun H hH => (h H hH).ge)

end transport


/-! ### Tameness: nonnegative, nothing for the empty group -/

/-- `R` is nonnegative and assigns `0` to the empty group -/
structure Tame (R : RF K) : Prop where
  Rb_nonneg : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rb S ag T ε G p
  Rf_nonneg : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rf S ag T ε G p
  Rb_empty : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (p : Path T), R.Rb S ag T ε ∅ p = 0
  Rf_empty : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (p : Path T), R.Rf S ag T ε ∅ p = 0

/-- forward responsibility vanishes at the nodes of non-members -/
def RfNotMem (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T),
    (∀ y, p.subtree.label? = some y → ag y ∉ G) → R.Rf S ag T ε G p = 0

section tame
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε]

/-- on groups of at most one agent the closure agrees with `R` -/
theorem closure_Rb_card (hT : R.Tame) {G : Group I} (hG : G.card ≤ 1) (p : Path T) :
    R.closure.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  refine le_antisymm (R.closure_Rb_le ag T ε fun H hH => ?_) (R.le_closure_Rb ag T ε subset_rfl p)
  have h := Finset.card_le_one.mp hG
  by_cases hH0 : H = ∅
  · subst hH0
    rw [hT.Rb_empty]
    exact hT.Rb_nonneg S ag T ε G p
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hH0
    have : H = G := Finset.Subset.antisymm hH fun b hb => by
      rw [h b hb a (hH ha)]; exact ha
    rw [this]

theorem closure_Rf_card (hT : R.Tame) {G : Group I} (hG : G.card ≤ 1) (p : Path T) :
    R.closure.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  refine le_antisymm (R.closure_Rf_le ag T ε fun H hH => ?_) (R.le_closure_Rf ag T ε subset_rfl p)
  have h := Finset.card_le_one.mp hG
  by_cases hH0 : H = ∅
  · subst hH0
    rw [hT.Rf_empty]
    exact hT.Rf_nonneg S ag T ε G p
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hH0
    have : H = G := Finset.Subset.antisymm hH fun b hb => by
      rw [h b hb a (hH ha)]; exact ha
    rw [this]

theorem closure_Rb_singleton (hT : R.Tame) (i : I) (p : Path T) :
    R.closure.Rb S ag T ε {i} p = R.Rb S ag T ε {i} p :=
  R.closure_Rb_card ag T ε hT (Finset.card_singleton i).le p

theorem closure_Rf_singleton (hT : R.Tame) (i : I) (p : Path T) :
    R.closure.Rf S ag T ε {i} p = R.Rf S ag T ε {i} p :=
  R.closure_Rf_card ag T ε hT (Finset.card_singleton i).le p

theorem closure_tame (hT : R.Tame) : R.closure.Tame where
  Rb_nonneg S ag T ε _ G p :=
    (hT.Rb_nonneg S ag T ε ∅ p).trans (R.le_closure_Rb ag T ε (Finset.empty_subset G) p)
  Rf_nonneg S ag T ε _ G p :=
    (hT.Rf_nonneg S ag T ε ∅ p).trans (R.le_closure_Rf ag T ε (Finset.empty_subset G) p)
  Rb_empty S ag T ε _ p := by rw [R.closure_Rb_card ag T ε hT (by simp) p, hT.Rb_empty]
  Rf_empty S ag T ε _ p := by rw [R.closure_Rf_card ag T ε hT (by simp) p, hT.Rf_empty]

end tame

/-! ### The axioms -/

theorem closure_GSM : R.closure.GSM :=
  fun _ ag T _ ε _ _ _ hG p => ⟨R.closure_Rb_mono ag T ε hG p, R.closure_Rf_mono ag T ε hG p⟩

/-- the closure is the least responsibility function dominating `R` that satisfies (GSM) -/
theorem closure_least (R' : RF K) (hR' : R'.GSM)
    (hdom : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
      (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p ∧ R.Rf S ag T ε G p ≤ R'.Rf S ag T ε G p) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.closure.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p ∧
        R.closure.Rf S ag T ε G p ≤ R'.Rf S ag T ε G p :=
  fun S ag T hT ε _ _ p =>
    ⟨R.closure_Rb_le_of_mono ag T ε p (fun H => R'.Rb S ag T ε H p)
        (fun H H' hH => (hR' S ag T hT ε H H' hH p).1) (fun H => (hdom S ag T ε H p).1),
      R.closure_Rf_le_of_mono ag T ε p (fun H => R'.Rf S ag T ε H p)
        (fun H H' hH => (hR' S ag T hT ε H H' hH p).2) (fun H => (hdom S ag T ε H p).2)⟩

/-- invariance under a local rewrite transfers to the closure whenever the side condition is
antitone in the group -/
theorem closure_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G H : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T'), H ⊆ G →
      cond I O S ag G T T' h → cond I O S ag H T T' h)
    (hR : R.InvariantUnder L bk cond) : R.closure.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H hH =>
      (hR S ag hT hT' h ε H (hcond I O S ag G H T T' h hH hc) q).1 hq,
    fun hq => R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H hH =>
      (hR S ag hT hT' h ε H (hcond I O S ag G H T T' h hH hc) q).2 hq⟩

theorem closure_IOAci (hR : R.IOAci) : R.closure.IOAci :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hH hc l hl =>
    ⟨fun hm => (hc l hl).1 (hH hm), (hc l hl).2⟩) hR

theorem closure_IOA (hR : R.IOA) : R.closure.IOA :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hH hc l hl hm => hc l hl (hH hm)) hR

theorem closure_IATchn (hR : R.IATchn) : R.closure.IATchn :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_Reindex (hR : R.Reindex) : R.closure.Reindex :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_IZP (hR : R.IZP) : R.closure.IZP :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_IZP' (hR : R.IZP') : R.closure.IZP' :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem closure_ICPs (hR : R.ICPs) : R.closure.ICPs :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_INA (hR : R.INA) : R.closure.INA :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_INP (hR : R.INP) : R.closure.INP :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hR

theorem closure_IST (hR : R.IST) : R.closure.IST :=
  R.closure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem closure_IND (hR : R.IND) : R.closure.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  exact ⟨fun hq => R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ =>
      (hR S y' ι ag hT hT' h ε H hag c1 c2 c3 c4 c5 q).1 hq,
    fun hq hql => R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ =>
      (hR S y' ι ag hT hT' h ε H hag c1 c2 c3 c4 c5 q).2 hq hql⟩

theorem closure_IATdec (hR : R.IATdec) : R.closure.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ =>
      (hR S ι κ ag hT hT' h ε H hc q).1 hq,
    fun hq => R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ => (hR S ι κ ag hT hT' h ε H hc q).2 hq⟩

theorem closure_IAT (hR : R.IAT) : R.closure.IAT := ⟨R.closure_IATchn hR.1, R.closure_IATdec hR.2⟩

theorem closure_BIL (hR : R.BIL) : R.closure.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  exact R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ => hR S ag T hT ε H p q hp hq hpq

theorem closure_AMF (hR : R.AMF) : R.closure.AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q hq
  exact R.closure_Rf_le_closure_Rf _ _ G _ _ fun H _ => hR S ag hT hT' h ε H q hq

theorem closure_NRV (hR : R.NRV) : R.closure.NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := hR S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (R.le_closure_Rb ag T ε subset_rfl q)⟩

theorem closure_ULI (hR : R.ULI) : R.closure.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  exact ⟨R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ => (hR S ι ag ag' hag T hT ε H q).1,
    R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ => (hR S ι ag ag' hag T hT ε H q).2⟩

theorem closure_Anon (hR : R.Anon) : R.closure.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  have kb : ∀ H : Group I, R.Rb S (f ∘ ag) T ε (H.image f) p = R.Rb S ag T ε H p :=
    fun H => (hR S ag T hT ε H f hf p).1
  have kf : ∀ H : Group I, R.Rf S (f ∘ ag) T ε (H.image f) p = R.Rf S ag T ε H p :=
    fun H => (hR S ag T hT ε H f hf p).2
  constructor
  · refine le_antisymm (R.closure_Rb_le _ _ _ fun H' hH' => ?_) (R.closure_Rb_le _ _ _ fun H hH => ?_)
    · obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.mp hH'
      rw [kb H]
      exact R.le_closure_Rb _ _ _ hH p
    · rw [← kb H]
      exact R.le_closure_Rb _ _ _ (Finset.image_subset_image hH) p
  · refine le_antisymm (R.closure_Rf_le _ _ _ fun H' hH' => ?_) (R.closure_Rf_le _ _ _ fun H hH => ?_)
    · obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.mp hH'
      rw [kf H]
      exact R.le_closure_Rf _ _ _ hH p
    · rw [← kf H]
      exact R.le_closure_Rf _ _ _ (Finset.image_subset_image hH) p

theorem closure_FIU (hT : R.Tame) (hR : R.FIU) : R.closure.FIU := by
  intro I O _ S ag T hwf ε _ i y p q hp hq hi
  rw [R.closure_Rf_singleton ag T ε hT, R.closure_Rf_singleton ag T ε hT]
  exact hR S ag T hwf ε i y p q hp hq hi

theorem closure_CAM (hT : R.Tame) (hN : R.RfNotMem) (hR : R.CAM) : R.closure.CAM := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1
  refine R.closure_Rf_le_closure_Rf _ _ G _ _ fun H hH => ?_
  by_cases hyH : ag y ∈ H
  · exact hR S ι ag y hwf hwf' h ε H q hlab hloc hyH hc1
  · rw [hN _ _ T' ε H q fun z hz => by
      rw [CAM.label_of_localPositions h q hloc, Option.some.injEq] at hz
      subst hz
      exact hyH]
    exact hT.Rf_nonneg S ag T ε H _

/-! ### The example axioms: the closure agrees with `R` on single agents -/

section examples
variable (hT : R.Tame)
include hT

theorem closure_Norm_iff : R.closure.Norm ↔ R.Norm := by
  unfold RF.Norm
  rw [R.closure_Rf_card _ _ _ hT (by decide : Examples.MinProb.G.card ≤ 1),
    R.closure_Rb_card _ _ _ hT (by decide : Examples.MinProb.G.card ≤ 1),
    R.closure_Rb_card _ _ _ hT (by decide : Examples.MinProb.G.card ≤ 1)]

theorem closure_NWT_iff : R.closure.NWT ↔ R.NWT := by
  unfold RF.NWT
  rw [R.closure_Rf_card _ _ _ hT (by decide : Examples.Shoot.G.card ≤ 1)]

theorem closure_NUT_iff : R.closure.NUT ↔ R.NUT := by
  unfold RF.NUT
  rw [R.closure_Rf_card _ _ _ hT (by decide : Examples.Shoot.G.card ≤ 1)]

theorem closure_NFT_iff : R.closure.NFT ↔ R.NFT := by
  unfold RF.NFT
  rw [R.closure_Rf_card _ _ _ hT (by decide : Examples.Throw.Gi.card ≤ 1)]

theorem closure_NUD_iff : R.closure.NUD ↔ R.NUD := by
  unfold RF.NUD
  rw [R.closure_Rf_card _ _ _ hT (by decide : Examples.Throw.Gi.card ≤ 1)]

theorem closure_UFR_iff : R.closure.UFR ↔ R.UFR := by
  unfold RF.UFR
  rw [R.closure_Rb_card _ _ _ hT (by decide : Examples.Shoot.G.card ≤ 1)]

theorem closure_MFR_iff : R.closure.MFR ↔ R.MFR := by
  unfold RF.MFR
  rw [R.closure_Rb_card _ _ _ hT (by decide : Examples.Throw.Gi.card ≤ 1)]

theorem closure_CFR_iff : R.closure.CFR ↔ R.CFR := by
  unfold RF.CFR
  rw [R.closure_Rb_card _ _ _ hT (by decide : Examples.Shoot.G.card ≤ 1)]

theorem closure_OPR_iff : R.closure.OPR ↔ R.OPR := by
  unfold RF.OPR
  simp only [R.closure_Rf_card _ _ _ hT (by decide : Examples.MinProb.G.card ≤ 1),
    R.closure_Rb_card _ _ _ hT (by decide : Examples.MinProb.G.card ≤ 1)]

theorem closure_MAR_iff : R.closure.MAR ↔ R.MAR := by
  unfold RF.MAR
  simp only [R.closure_Rb_card _ _ _ hT (by decide : Examples.Multiple.G.card ≤ 1)]

end examples

end RF

/-! ### Variant 7 is the closure of variant 6 -/

theorem odrsuw_g_eq_closure_Rb (IM : InfoModels K) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_g IM).Rb S ag T ε G p = (odrsuw IM).closure.Rb S ag T ε G p := rfl

theorem odrsuw_g_eq_closure_Rf (IM : InfoModels K) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_g IM).Rf S ag T ε G p = (odrsuw IM).closure.Rf S ag T ε G p := rfl

theorem odrsuw_tame (IM : InfoModels K) : (odrsuw IM).Tame where
  Rb_nonneg S ag T ε _ G p := Rb_odrsuw_nonneg (IM S _) ag G ε p
  Rf_nonneg S ag T ε _ G p := Rf_odrsuw_nonneg (IM S _) ag G ε p
  Rb_empty S ag T ε _ p := Rb_odrsuw_empty (IM S _) ag ε p
  Rf_empty S ag T ε _ p := Rf_odrsuw_empty (IM S _) ag ε p

theorem odrsuw_rfNotMem (IM : InfoModels K) : (odrsuw IM).RfNotMem :=
  fun S ag T ε _ G p h => Rf_odrsuw_eq_zero_of_not_mem (IM S _) ag G ε p h

end Responsibility
