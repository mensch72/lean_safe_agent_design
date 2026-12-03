import Responsibility.Results.Weighted

/-!
# eodpsuw and eodpsuw.t: the remaining invariance, monotonicity and example axioms

`eodpsuw` (eodpsuw) and its atom closure `eodpsuw_t` (eodpsuw.t) are defined in
`Results/Weighted.lean`.  This file adds:

* **Generic transfer through the atom closure.**  A local rewrite that keeps the labels and
  the nested pairs of the group's labels keeps the unions of atoms, so every invariance of the
  base under such rewrites carries over (`RF.atomClosure_InvariantUnder`): (ICPs), (INA),
  (INP), (Reindex) and (IST) for sure-thing chance and ambiguity nodes and for single-action
  decision nodes of outsiders (`RF.ISTout`; the decision-node form for a member's node is
  excluded: removing it can split an atom).  (BIL) and (MBF) transfer for every base
  (`RF.atomClosure_BIL`, `RF.atomClosure_MBF`, the latter with `RF.Tame` and
  `RF.RfNotMem`); (MAR) on Fig. 1(d) (`RF.atomClosure_MAR_iff`).
* **eodpsuw**: (Reindex) (`eodpsuw_Reindex`, scenario correspondence `Reindex.reachSpecE`);
  (AMF) (`eodpsuw_AMF`, one-sided correspondences `ReachSpecELe`); (CAM) (`eodpsuw_CAM`: at the
  current complete-information node the classes are singletons, where eodpsuw is variant 6);
  (OPR) (`eodpsuw_OPR`: forward responsibility at a root whose subtrees hold no node of the group
  is the maximum of the backward values below its actions, `rho_eodpsuw_Dec_root_eq_Rb_eodpsuw`, and
  (CALb⁰) gives those); (MAR) (`eodpsuw_MAR`, variant 6's on the complete-information tree of
  Fig. 1(d), from (CALb⁰) and (SEQ)).
* **eodpsuw.t**: (IST) uncertainty/outsider forms, (ICPs), (INA), (INP), (Reindex), (BIL),
  (MBF), (OPR), (MAR), and (CAM) (`eodpsuw_t_CAM`, via `Rf_odrsuw_le_of_below`: at a complete-information
  node variant 6 depends on the group only through the labels below the node and is
  antitone in them).
* **Failures of eodpsuw.t** (kernel computations, in `Results/WeightedInvIZP.lean`, `WeightedInvAMF.lean`,
  `WeightedInvPAM.lean`, kept apart
  because the kernel computations need much memory): (AMF) (`eodpsuw_t_not_AMF`) and (PAM)
  (`eodpsuw_t_not_PAM`): a removed possibility or action holding a node of `w` above one of `v`
  joins two atoms of `j`, and eodpsuw is not antitone in the group at an information set
  straddled by chance (a label above one node of the set and below another couples the
  scenario with the group's past), so the closure loses its best union; (IZP′)
  (`eodpsuw_t_not_IZP'`, also `odrsuw_t_not_IZP'` for odrsuw.t): two probability-`0` branches removed
  at once, each with a node of a fresh label of `i`, join two atoms of `i` in the same way.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ## The local rewrites of the uncertainty invariances keep the nesting -/

section nest

theorem nestKeep_of_iff {P : S.Y → Prop} {t t' : GTree S O K}
    (h1 : ∀ z, z ∈ t.decLabels ↔ z ∈ t'.decLabels)
    (h2 : ∀ u v, (u, v) ∈ t.nestPairs ↔ (u, v) ∈ t'.nestPairs) : NestKeep P t t' :=
  ⟨fun z _ => h1 z, fun u v _ _ => h2 u v⟩

/-- (ICPs) keeps all labels and nested pairs -/
theorem ICP.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : ICP t t') : NestKeep P t t' := by
  cases l with
  | clone ι child i =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_ambiguity, GTree.mem_decLabels_ambiguity]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨some k, hk⟩
      · rintro ⟨j, hj⟩
        cases j with
        | none => exact ⟨i, hj⟩
        | some k => exact ⟨k, hj⟩
    · rw [GTree.mem_nestPairs_ambiguity, GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨some k, hk⟩
      · rintro ⟨j, hj⟩
        cases j with
        | none => exact ⟨i, hj⟩
        | some k => exact ⟨k, hj⟩

/-- (INA) keeps all labels and nested pairs -/
theorem INA.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : INA t t') : NestKeep P t t' := by
  cases l with
  | flat ι κ inner other =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_ambiguity, GTree.mem_decLabels_ambiguity]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_decLabels_ambiguity.1 hj
          exact ⟨.inl k, hk⟩
        | some i => exact ⟨.inr i, hj⟩
      · rintro ⟨j, hj⟩
        cases j with
        | inl k => exact ⟨none, GTree.mem_decLabels_ambiguity.2 ⟨k, hj⟩⟩
        | inr i => exact ⟨some i, hj⟩
    · rw [GTree.mem_nestPairs_ambiguity, GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_nestPairs_ambiguity.1 hj
          exact ⟨.inl k, hk⟩
        | some i => exact ⟨.inr i, hj⟩
      · rintro ⟨j, hj⟩
        cases j with
        | inl k => exact ⟨none, GTree.mem_nestPairs_ambiguity.2 ⟨k, hj⟩⟩
        | inr i => exact ⟨some i, hj⟩

/-- (INP) keeps all labels and nested pairs -/
theorem INP.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : INP t t') : NestKeep P t t' := by
  cases l with
  | flat ι κ p p' inner other =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_chance, GTree.mem_decLabels_chance]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_decLabels_chance.1 hj
          exact ⟨.inl k, hk⟩
        | some i => exact ⟨.inr i, hj⟩
      · rintro ⟨j, hj⟩
        cases j with
        | inl k => exact ⟨none, GTree.mem_decLabels_chance.2 ⟨k, hj⟩⟩
        | inr i => exact ⟨some i, hj⟩
    · rw [GTree.mem_nestPairs_chance, GTree.mem_nestPairs_chance]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_nestPairs_chance.1 hj
          exact ⟨.inl k, hk⟩
        | some i => exact ⟨.inr i, hj⟩
      · rintro ⟨j, hj⟩
        cases j with
        | inl k => exact ⟨none, GTree.mem_nestPairs_chance.2 ⟨k, hj⟩⟩
        | inr i => exact ⟨some i, hj⟩

/-- (Reindex) keeps all labels and nested pairs -/
theorem Reindex.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : Reindex t t') :
    NestKeep P t t' := by
  cases l with
  | amb ι ι' e child =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_ambiguity, GTree.mem_decLabels_ambiguity]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩
      · rintro ⟨j, hj⟩; exact ⟨e j, hj⟩
    · rw [GTree.mem_nestPairs_ambiguity, GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩
      · rintro ⟨j, hj⟩; exact ⟨e j, hj⟩
  | chn ι ι' e p child =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_chance, GTree.mem_decLabels_chance]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩
      · rintro ⟨j, hj⟩; exact ⟨e j, hj⟩
    · rw [GTree.mem_nestPairs_chance, GTree.mem_nestPairs_chance]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩
      · rintro ⟨j, hj⟩; exact ⟨e j, hj⟩

/-- (IST) keeps the labels and nested pairs without property `P`, if the eliminated node (if
a decision node) has a label with `P` -/
theorem IST.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : IST t t')
    (hl : ∀ y ∈ l.label?, P y) : NestKeep P t t' := by
  cases l with
  | amb t₀ =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_ambiguity]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Ix.fin 0).default, h⟩⟩
    · rw [GTree.mem_nestPairs_ambiguity]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Ix.fin 0).default, h⟩⟩
  | chn p t₀ =>
    refine nestKeep_of_iff (fun z => ?_) (fun u v => ?_)
    · rw [GTree.mem_decLabels_chance]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Ix.fin 0).default, h⟩⟩
    · rw [GTree.mem_nestPairs_chance]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Ix.fin 0).default, h⟩⟩
  | dec y hy child =>
    have hP : P y := hl y rfl
    refine ⟨fun z hz => ?_, fun u v hu _ => ?_⟩
    · rw [GTree.mem_decLabels_decision]
      constructor
      · rintro (rfl | ⟨a, ha⟩)
        · exact absurd hP hz
        · rw [hy a (S.act y).default] at ha; exact ha
      · intro h; exact Or.inr ⟨_, h⟩
    · rw [GTree.mem_nestPairs_decision]
      constructor
      · rintro ⟨a, ⟨rfl, -⟩ | ha⟩
        · exact absurd hP hu
        · rw [hy a (S.act y).default] at ha; exact ha
      · intro h; exact ⟨_, Or.inr h⟩

end nest

/-! ## Generic transfers through the atom closure -/

namespace RF

variable (R : RF K)

/-- an invariance under a stronger condition -/
theorem invariantUnder_mono {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {c c' : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (h : R.InvariantUnder L bk c)
    (hc : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      (T T' : GTree S O K) (d : Ctx (SigHom.id S) L T T'), c' I O S ag G T T' d → c I O S ag G T T' d) :
    R.InvariantUnder L bk c' := by
  intro I O _ S ag T T' hT hT' d ε _ G hc' q
  exact h S ag hT hT' d ε G (hc I O S ag G T T' d hc') q

/-- (IST) for sure-thing chance and ambiguity nodes and for single-action decision nodes of
outsiders whose label does not occur in the new tree -/
def ISTout : Prop :=
  R.InvariantUnder Responsibility.IST IST.bk fun _ _ _ _ ag G _ T' h =>
    ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0 ∧ ag y ∉ G

theorem IST_ISTout (h : R.IST) : R.ISTout := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  exact h S ag hT hT' d ε G (fun l hl y hy => (hc l hl y hy).1) q

theorem atomClosure_ISTout (hR : R.ISTout) : R.atomClosure.ISTout :=
  R.atomClosure_InvariantUnder
    (fun _ _ _ _ ag _ _ _ _ M hM hc l hl y hy =>
      ⟨(hc l hl y hy).1, fun hm => (hc l hl y hy).2 (mem_labelsOf.1 (hM ((agFict_mem_iff ag M y).1 hm)))⟩)
    (fun _ _ _ _ _ _ _ _ h hc => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l hl => IST.nestKeep l.2.2 fun y hy => (hc l hl y hy).2)) hR

theorem atomClosure_ICPs (hR : R.ICPs) : R.atomClosure.ICPs :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => ICP.nestKeep l.2.2)) hR

theorem atomClosure_INA (hR : R.INA) : R.atomClosure.INA :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => INA.nestKeep l.2.2)) hR

theorem atomClosure_INP (hR : R.INP) : R.atomClosure.INP :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => INP.nestKeep l.2.2)) hR

theorem atomClosure_Reindex (hR : R.Reindex) : R.atomClosure.Reindex :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => Reindex.nestKeep l.2.2)) hR

/-- (BIL) transfers through the atom closure: every fictitious group satisfies it -/
theorem atomClosure_BIL (hR : R.BIL) : R.atomClosure.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => R.Rb S (agFict ag M) T ε {none} p) =
    (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩ (fun M => R.Rb S (agFict ag M) T ε {none} q)
  exact Finset.sup'_congr _ rfl fun M _ => hR S (agFict ag M) T hT ε {none} p q hp hq hpq

/-- (MBF) transfers through the atom closure: the fictitious group attaining the maximum
supplies the outcome (its strategy is completed to one of the group by the path's history),
and if the node is not one of that group, the value is `0` -/
theorem atomClosure_MBF (hT : R.Tame) (hN : R.RfNotMem) (hR : R.MBF) : R.atomClosure.MBF := by
  intro I O _ S ag T hT' ε _ G p hp
  obtain ⟨M, hM, hval⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_atomSets ag T G⟩
    (fun M => R.Rf S (agFict ag M) T ε {none} p)
  have hval' : R.atomClosure.Rf S ag T ε G p = R.Rf S (agFict ag M) T ε {none} p := hval
  by_cases hpM : p.subtree.isGdec (agFict ag M) {none} = true
  · obtain ⟨σ, q, hq, -, hle⟩ := hR S (agFict ag M) T hT' ε {none} p hpM
    refine ⟨q.histProfile σ, q, hq, Path.follows_histProfile ag G σ (hT'.subtree p) q, ?_⟩
    rw [hval']
    exact hle.trans (R.le_atomClosure_Rb ag T ε hM _)
  · have h0 : R.Rf S (agFict ag M) T ε {none} p = 0 := hN S (agFict ag M) T ε {none} p
      fun y hy hyM => hpM <| by
        obtain ⟨y', child, hpy, -⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hp
        rw [hpy] at hy ⊢
        simp only [GTree.label?, Option.some.injEq] at hy
        subst hy
        exact (GTree.isGdec_eq_true_iff (agFict ag M) {none} _).mpr ⟨y', child, rfl, hyM⟩
    refine ⟨S.defaultProfile, Path.followTo S.defaultProfile p.subtree,
      Path.followTo_isOutcome _ _, Path.followTo_follows ag G _ _, ?_⟩
    rw [hval', h0]
    exact (hT.Rb_nonneg S (agFict ag ∅) T ε {none} _).trans
      (R.le_atomClosure_Rb ag T ε (empty_mem_atomSets ag T G) _)

/-- if every union of atoms of the group is empty or all of its labels, the atom closure is
the function itself -/
theorem atomClosure_Rb_eq_of_atomSets (hO : R.OwnOnly) (hT : R.Tame) {I : Type} [DecidableEq I]
    (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (h : ∀ M ∈ atomSets ag T G, M = ∅ ∨ M = labelsOf ag G) (p : Path T) :
    R.atomClosure.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  refine le_antisymm (R.atomClosure_Rb_le ag T ε fun M hM => ?_) (R.le_atomClosure_Rb_self ag T ε hO p)
  rcases h M hM with rfl | rfl
  · rw [(hO S (agFict ag ∅) ag T ε {none} ∅ (fun y => by rw [agFict_mem_iff]; simp) p).1,
      hT.Rb_empty S ag T ε p]
    exact hT.Rb_nonneg S ag T ε G p
  · rw [(hO S (agFict ag (labelsOf ag G)) ag T ε {none} G
      (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p).1]

set_option maxHeartbeats 1000000 in
open Examples in
/-- on Fig. 1(d) both labels of the agent are nested, so the atom closure is the function -/
theorem atomClosure_MAR_iff (R : RF K) (hO : R.OwnOnly) (hT : R.Tame) : R.atomClosure.MAR ↔ R.MAR := by
  have hA : ∀ p : K, ∀ M ∈ atomSets Multiple.ag (Multiple.TK p) Multiple.G,
      M = ∅ ∨ M = labelsOf Multiple.ag Multiple.G := by
    intro p M hM
    obtain ⟨hsub, hcl⟩ := mem_atomSets.1 hM
    have hpair : ((0 : Fin 2), (1 : Fin 2)) ∈ (Multiple.TK p).nestPairs :=
      GTree.mem_nestPairs_decision.2 ⟨1, Or.inl ⟨rfl, GTree.mem_decLabels_chance.2
        ⟨0, GTree.mem_decLabels_decision.2 (Or.inl rfl)⟩⟩⟩
    have h01 := hcl _ hpair rfl
    have hL : labelsOf Multiple.ag Multiple.G = {0, 1} := by decide
    rw [hL] at hsub ⊢
    by_cases h0 : (0 : Fin 2) ∈ M
    · right
      refine le_antisymm hsub fun z hz => ?_
      fin_cases z
      · exact h0
      · exact h01.1 h0
    · left
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      fin_cases z
      · exact h0 hz
      · exact h0 (h01.2 hz)
  unfold RF.MAR
  simp only [R.atomClosure_Rb_eq_of_atomSets hO hT _ _ _ (hA _)]

end RF

/-! ## eodpsuw: (CAM), (OPR), (MAR) -/

section rf6e
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

/-- at a position whose class is the position alone, eodpsuw's forward responsibility is
variant 6's -/
theorem Rf_eodpsuw_eq_Rf_odrsuw_of_cls {T : GTree S O K} (hT : T.WF) (p : Path T)
    (hc : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) :
    Rf_eodpsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag G ε T p := by
  unfold Rf_eodpsuw Rf_odrsuw stepMax
  refine lmax_congr _ fun s _ => ?_
  unfold rho_eodpsuw rho_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rcases hs : s.actAt with _ | ⟨y', a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs]
  · rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r p s hs]
    exact riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single ownerInfo ag G ε hT τ r p
      (fun h => cell_single_of_cls_single ownerInfo ag G p hc τ h r) y' a

/-- at a root of the group whose subtrees contain no node of the group, the weighted risk of
an action is backward responsibility at any outcome below it -/
theorem rho_eodpsuw_Dec_root_eq_Rb_eodpsuw (IM : InfoModel I S O K) {y : S.Y} {child : S.Act y → GTree S O K}
    (hy : ag y ∈ G) (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G) (a : S.Act y)
    (q : Path (child a)) :
    rho_eodpsuw_Dec IM ag G ε (T := .decision y child) .here y a =
      Rb_eodpsuw IM ag G ε (.decision y child) (.cons (.dec a) q) := by
  unfold rho_eodpsuw_Dec Rb_eodpsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy,
    riskZ_eodpsuw_eq_dec IM ag G ε τ r .here (.dec a) rfl]

end rf6e

theorem eodpsuw_rfNotMem (IM : (InfoModels K)) : (eodpsuw IM).RfNotMem :=
  fun _ ag _ ε _ G p h => Rf_eodpsuw_eq_zero_of_not_mem (IM _ _) ag G ε p h

/-- eodpsuw satisfies (CAM): at the current complete-information node both classes are
singletons, where eodpsuw is variant 6 -/
theorem eodpsuw_CAM : (eodpsuw (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  have e1 := Rf_eodpsuw_eq_Rf_odrsuw_of_cls (CAM.ag' ag y) G ε hT' q (CAM.cls_new (y := y) ag G h q hloc hqlab)
  have e2 := Rf_eodpsuw_eq_Rf_odrsuw_of_cls ag G ε hT (h.back CAM.bk q) (ownerInfo_cls_single ag G hblab hc1.le)
  have h6 := odrsuw_CAM S ι ag y hT hT' h ε G q hlab hloc hy hc1
  calc Rf_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' q = Rf_odrsuw ownerInfo (CAM.ag' ag y) G ε T' q := e1
    _ ≤ Rf_odrsuw ownerInfo ag G ε T (h.back CAM.bk q) := h6
    _ = Rf_eodpsuw ownerInfo ag G ε T (h.back CAM.bk q) := e2.symm

open Examples in
/-- eodpsuw's forward responsibility at the root of Fig. 1(c) -/
theorem Rf_eodpsuw_minProb (p q : K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (eodpsuw (ownerInfos K)).Rf MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G
        (MinProb.v1K p q) = max (p - min q p) (q - min q p) := by
  have hG : MinProb.ag 0 ∈ MinProb.G := by simp [MinProb.G, MinProb.ag]
  have hno : ∀ c, ∀ z ∈ (![GTree.chance (S := MinProb.Sg) (O := Fin 6) (.fin 1) ![1 - p, p]
      ![.outcome 2, .outcome 3], GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] c).decLabels,
      MinProb.ag z ∉ MinProb.G := by
    intro c z hz
    rw [GTree.decLabels_of_isLottery (MinProb.isLottery_child p q c)] at hz
    simp at hz
  obtain ⟨h5, h2⟩ := RF.CALb0_minProb _ (RF.CALb_CALb0 _ eodpsuw_CALb) p q hp hp1 hq hq1
  show Rf_eodpsuw ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = _
  rw [Rf_eodpsuw_eq_lmax ownerInfo MinProb.ag MinProb.G MinProb.ε (T := MinProb.TK p q) .here
    (y := 0) rfl]
  have r0 := rho_eodpsuw_Dec_root_eq_Rb_eodpsuw MinProb.ag MinProb.G MinProb.ε ownerInfo hG hno 0
    (.cons (.chn 0) .here)
  have r1 := rho_eodpsuw_Dec_root_eq_Rb_eodpsuw MinProb.ag MinProb.G MinProb.ε ownerInfo hG hno 1
    (.cons (.chn 1) .here)
  have e0 : rho_eodpsuw_Dec ownerInfo MinProb.ag MinProb.G MinProb.ε (T := MinProb.TK p q) .here 0 0 =
      p - min q p := r0.trans h2
  have e1 : rho_eodpsuw_Dec ownerInfo MinProb.ag MinProb.G MinProb.ε (T := MinProb.TK p q) .here 0 1 =
      q - min q p := r1.trans h5
  show lmax _ [0, 1] = _
  simp only [lmax, List.foldr_cons, List.foldr_nil, e0, e1]
  exact max_comm _ _

open Examples in
/-- eodpsuw satisfies (OPR) -/
theorem eodpsuw_OPR : (eodpsuw (ownerInfos K)).OPR := by
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 ∧ p' < q' := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨?_, RF.CALb0_oprB _ (RF.CALb_CALb0 _ eodpsuw_CALb) p q p' q' hp hpq hq1 hc⟩
  rw [Rf_eodpsuw_minProb p q hp (by linarith) (by linarith) hq1,
    Rf_eodpsuw_minProb p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1,
    min_eq_right hpq.le, min_eq_right hp'.2.2.2.2.le, sub_self, sub_self,
    max_eq_right (by linarith), max_eq_right (by linarith [hp'.2.2.2.2])]
  rcases hc with ⟨h1, -, rfl⟩ | ⟨-, h2, rfl⟩ <;> linarith

/-- variant 6 satisfies (MAR): (CALb⁰) and (SEQ) -/
theorem odrsuw_MAR' : (odrsuw (ownerInfos K)).MAR :=
  RF.CALb0_SEQ_MAR _ (RF.CALb_CALb0 _ odrsuw_CALb) odrsuw_SEQ

open Examples in
/-- eodpsuw satisfies (MAR): Fig. 1(d) has complete information, where eodpsuw is variant 6 -/
theorem eodpsuw_MAR : (eodpsuw (ownerInfos K)).MAR := by
  intro p hp0 hp1
  have hT := Multiple.wfT p hp0.le hp1
  have hci : ∀ y, Multiple.ag y ∈ Multiple.G → (Multiple.TK p).countLabel y ≤ 1 := by
    intro y _
    fin_cases y <;> simp [Multiple.TK, Multiple.TK, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange] <;>
      first | exact ⟨rfl, rfl⟩ | exact Nat.le_of_eq rfl
  rw [(eodpsuw_eq_odrsuw_of_ci _ _ _ hT _ _ hci _).1, (eodpsuw_eq_odrsuw_of_ci _ _ _ hT _ _ hci _).1]
  exact odrsuw_MAR' p hp0 hp1

/-! ## The instances -/

theorem eodpsuw_ISTout : (eodpsuw (ownerInfos K)).ISTout := RF.IST_ISTout _ eodpsuw_IST

theorem eodpsuw_t_ISTout : (eodpsuw_t K).ISTout := RF.atomClosure_ISTout _ eodpsuw_ISTout
theorem eodpsuw_t_ICPs : (eodpsuw_t K).ICPs := RF.atomClosure_ICPs _ eodpsuw_ICPs
theorem eodpsuw_t_INA : (eodpsuw_t K).INA := RF.atomClosure_INA _ eodpsuw_INA
theorem eodpsuw_t_INP : (eodpsuw_t K).INP := RF.atomClosure_INP _ eodpsuw_INP
theorem eodpsuw_t_BIL : (eodpsuw_t K).BIL := RF.atomClosure_BIL _ (eodpsuw_BIL _)
theorem eodpsuw_t_MBF : (eodpsuw_t K).MBF :=
  RF.atomClosure_MBF _ (eodpsuw_tame _) (eodpsuw_rfNotMem _) (eodpsuw_MBF _)
theorem eodpsuw_t_OPR : (eodpsuw_t K).OPR := (RF.atomClosure_OPR_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_OPR
theorem eodpsuw_t_MAR : (eodpsuw_t K).MAR := (RF.atomClosure_MAR_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_MAR

/-! ## (Reindex) for eodpsuw -/

section reindex
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the scenario relation of (Reindex): the same branch is selected and resolved alike -/
def Reindex.Rel : ∀ {t t' : GTree S O K}, Reindex t t' → Res t → Res t' → Prop
  | _, _, .amb _ _ e _, (i, f), (j, g) => i = e j ∧ g j = f (e j)
  | _, _, .chn _ _ e _ _, f, g => ∀ j, g j = f (e j)

theorem Reindex.castT_family {κ : Type} (c : κ → GTree S O K) (g : ∀ k, Res (c k)) {k₁ k₂ : κ}
    (hk : k₁ = k₂) (h : c k₁ = c k₂) : Res.castT h (g k₁) = g k₂ := by
  subst hk; rfl

theorem Reindex.like_rel {t t' : GTree S O K} (l : Reindex t t') {r : Res t} {r' : Res t'}
    (hrel : Reindex.Rel l r r') (σ τ : Profile S) :
    like ag G ε σ τ t' r' = like ag G ε σ τ t r := by
  cases l with
  | amb ι ι' e child =>
    obtain ⟨i, f⟩ := r
    obtain ⟨j, g⟩ := r'
    obtain ⟨rfl, h2⟩ := hrel
    show like ag G ε σ τ (child (e j)) (g j) = like ag G ε σ τ (child (e j)) (f (e j))
    rw [h2]
  | chn ι ι' e p child =>
    replace hrel : ∀ j, r' j = r (e j) := hrel
    show (ι'.elems.map fun j => p (e j) * like ag G ε σ τ (child (e j)) (r' j)).sum =
      (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
    simp only [hrel]
    exact Ix.sum_map_equiv e fun i => p i * like ag G ε σ τ (child i) (r i)

theorem Reindex.bk_prob : ∀ {t t' : GTree S O K} (l : Reindex t t') (q' : Path t'),
    (Reindex.bk l q').prob = q'.prob
  | _, _, .amb _ _ _ _, .here => rfl
  | _, _, .amb _ _ _ _, .cons (.amb _) _ => rfl
  | _, _, .chn _ _ _ _ _, .here => rfl
  | _, _, .chn _ _ _ _ _, .cons (.chn _) _ => rfl

theorem Reindex.bk_inj : ∀ {t t' : GTree S O K} (l : Reindex t t') (x₁ x₂ : Path t'),
    Reindex.bk l x₁ = Reindex.bk l x₂ → x₁ = x₂
  | _, _, .amb _ _ _ _, .here, .here, _ => rfl
  | _, _, .amb _ _ _ _, .here, .cons (.amb _) _, h => by cases h
  | _, _, .amb _ _ _ _, .cons (.amb _) _, .here, h => by cases h
  | _, _, .amb ι ι' e child, .cons (.amb j₁) q₁, .cons (.amb j₂) q₂, h => by
      have h' : Path.cons (t := .ambiguity ι child) (Step.amb (e j₁)) q₁ =
          Path.cons (t := .ambiguity ι child) (Step.amb (e j₂)) q₂ := h
      obtain ⟨e1, e2⟩ := Path.cons.inj h'
      injection e1 with _ _ e3
      obtain rfl := e.injective e3
      exact congrArg _ (eq_of_heq e2)
  | _, _, .chn _ _ _ _ _, .here, .here, _ => rfl
  | _, _, .chn _ _ _ _ _, .here, .cons (.chn _) _, h => by cases h
  | _, _, .chn _ _ _ _ _, .cons (.chn _) _, .here, h => by cases h
  | _, _, .chn ι ι' e p child, .cons (.chn j₁) q₁, .cons (.chn j₂) q₂, h => by
      have h' : Path.cons (t := .chance ι p child) (Step.chn (e j₁)) q₁ =
          Path.cons (t := .chance ι p child) (Step.chn (e j₂)) q₂ := h
      obtain ⟨e1, e2⟩ := Path.cons.inj h'
      injection e1 with _ _ _ e3
      obtain rfl := e.injective e3
      exact congrArg _ (eq_of_heq e2)

theorem Reindex.surjP_local : ∀ {t t' : GTree S O K} (l : Reindex t t') {r : Res t} {r' : Res t'},
    Reindex.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', Reindex.bk l q' = q ∧ q'.subtree.label? = some y ∧
      Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | amb ι ι' e child =>
    obtain ⟨i, f⟩ := r
    obtain ⟨j, g⟩ := r'
    obtain ⟨rfl, h2⟩ := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb i₀ =>
        obtain ⟨hi, hq⟩ := (Bool.and_eq_true _ _).mp hq
        obtain rfl : e j = i₀ := of_decide_eq_true hi
        exact ⟨.cons (.amb j) q₀, rfl, hy,
          (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩⟩
  | chn ι ι' e p child =>
    replace hrel : ∀ j, r' j = r (e j) := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn i₀ =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
        obtain ⟨j, rfl⟩ := e.surjective i₀
        exact ⟨.cons (.chn j) q₀, rfl, hy,
          (Bool.and_eq_true _ _).mpr ⟨h1, by rw [hrel j]; exact h2⟩⟩

theorem Reindex.reachSpecE :
    ReachSpecE (K := K) ag G ε Reindex.bk (fun _ => True) (fun _ => True) Reindex.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | amb ι ι' e child =>
      obtain ⟨j, g⟩ := r'
      refine ⟨(e j, Function.update (fun i => Res.default (child i)) (e j) (g j)), rfl, ?_⟩
      rw [Function.update_self]
    | chn ι ι' e p child =>
      refine ⟨fun i => Res.castT (congrArg child (e.apply_symm_apply i)) (r' (e.symm i)),
        fun j => ?_⟩
      exact (Reindex.castT_family (fun j => child (e j)) r' (e.symm_apply_apply j) _).symm
  ex' := by
    intro t t' l _ _ r
    cases l with
    | amb ι ι' e child =>
      obtain ⟨i, f⟩ := r
      exact ⟨(e.symm i, fun j => f (e j)), (e.apply_symm_apply i).symm, rfl⟩
    | chn ι ι' e p child =>
      exact ⟨fun j => r (e j), fun j => rfl⟩
  root l _ _ _ _ hrel σ τ := Reindex.like_rel ag G ε l hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' hq'
    cases l with
    | amb ι ι' e child =>
      obtain ⟨i, f⟩ := r
      obtain ⟨j, g⟩ := r'
      cases q' with
      | here => exact Reindex.like_rel ag G ε (.amb ι ι' e child) hrel σ τ
      | cons s q =>
        obtain ⟨rfl, h2⟩ := hrel
        cases s with
        | amb j' =>
          obtain ⟨hj, -⟩ := (Bool.and_eq_true _ _).mp hq'
          obtain rfl : j = j' := of_decide_eq_true hj
          show likeAt ag G ε σ τ (child (e j)) (g j) q = likeAt ag G ε σ τ (child (e j)) (f (e j)) q
          rw [h2]
    | chn ι ι' e p child =>
      cases q' with
      | here => exact Reindex.like_rel ag G ε (.chn ι ι' e p child) hrel σ τ
      | cons s q =>
        replace hrel : ∀ j, r' j = r (e j) := hrel
        cases s with
        | chn j =>
          show likeAt ag G ε σ τ (child (e j)) (r' j) q = likeAt ag G ε σ τ (child (e j)) (r (e j)) q
          rw [hrel j]
  reachP := by
    intro t t' l _ _ r r' hrel π q' hq'
    cases l with
    | amb ι ι' e child =>
      obtain ⟨i, f⟩ := r
      obtain ⟨j, g⟩ := r'
      obtain ⟨rfl, h2⟩ := hrel
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | amb j' =>
          obtain ⟨hj, hq⟩ := (Bool.and_eq_true _ _).mp hq'
          obtain rfl : j = j' := of_decide_eq_true hj
          exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq⟩
    | chn ι ι' e p child =>
      replace hrel : ∀ j, r' j = r (e j) := hrel
      cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | chn j =>
          obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq'
          exact (Bool.and_eq_true _ _).mpr ⟨h1, by rw [← hrel j]; exact h2⟩
  surjP l _ _ _ _ hrel π q y _ hy hq := Reindex.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := Reindex.surjP_local l hrel π x y hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => Reindex.bk_inj l x₁ x₂ e)
      (fun x' _ => Reindex.bk_prob l x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

end reindex

/-- eodpsuw satisfies (Reindex) -/
theorem eodpsuw_Reindex : (eodpsuw (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (Reindex.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q',
    fun hd => (Reindex.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q' hd⟩

theorem eodpsuw_t_Reindex : (eodpsuw_t K).Reindex := RF.atomClosure_Reindex _ eodpsuw_Reindex

/-! ## (AMF) for eodpsuw: one-sided scenario correspondences

Removing a possibility of an ambiguity node: every scenario of the new tree corresponds to
the scenario of the old tree resolving the node alike, but not conversely.  The one-sided
versions of the lemmas of `Results/Weighted.lean` (forward part only) give
`Rf_eodpsuw T' q ≤ Rf_eodpsuw T (h.back q)`. -/

section wcorrLe
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} {f : Path T' → Path T} {P : S.Y → Prop}
variable (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
    (f q').subtree.label? = some y) (hP : ∀ y, Occ y T' → P y)
include hlab hP

theorem ScenCorrE.cell_sum_eq' {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (g : Path T → K) :
    ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * g (f x')).sum =
      ((cellE ownerInfo ag G T τ h r (f q')).map fun x => x.prob * g x).sum := by
  have hPy : P y := hP y ⟨q', hq'⟩
  set π := combine ag G h τ
  rw [((cellE_perm_reachLab hq' τ h r').map _).sum_eq,
    ((cellE_perm_reachLab (hlab q' y hq') τ h r).map _).sum_eq]
  rw [sum_fiberwise_list _ f (reachLab_nodup π y r') (reachLab_nodup π y r) fun x' hx' => by
    obtain ⟨h1, h2⟩ := mem_reachLab.1 hx'
    exact mem_reachLab.2 ⟨hlab x' y h1, hc.reachP π x' h2⟩]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_reachLab.1 hx
  have e : ((reachLab π y r').filter fun x' => decide (f x' = x)).map (fun x' => x'.prob * g (f x')) =
      ((reachLab π y r').filter fun x' => decide (f x' = x)).map fun x' => x'.prob * g x :=
    List.map_congr_left fun x' hx' => by
      have e' : f x' = x := of_decide_eq_true (List.mem_filter.1 hx').2
      rw [e']
  rw [e, List.sum_map_mul_right]
  exact congrArg (· * g x) (hc.fiber π y x hPy h1 h2)

theorem ScenCorrE.cellE_eq_nil_iff' {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) :
    cellE ownerInfo ag G T' τ h r' q' = [] ↔ cellE ownerInfo ag G T τ h r (f q') = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro H x hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hl := (ownerInfo_mem_cls ag G (hlab q' y hq') x).1 h1
    obtain ⟨x', -, hl', hr'⟩ := hc.surjP _ x y (hP y ⟨q', hq'⟩) hl h2
    exact H x' ((mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hl', hr'⟩)
  · intro H x' hx'
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hl := (ownerInfo_mem_cls ag G hq' x').1 h1
    exact H (f x') ((mem_cellE ownerInfo ag G).2
      ⟨(ownerInfo_mem_cls ag G (hlab q' y hq') _).2 (hlab x' y hl), hc.reachP _ x' h2⟩)

theorem ScenCorrE.cellLike_eq' {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ h r' q' σ = cellLike ownerInfo ag G ε T τ h r (f q') σ := by
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T' r' x').sum =
      ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T r (f x')).sum :=
    congrArg List.sum (List.map_congr_left fun x' hx' => by
      rw [hc.pos σ x' (Path.reachable_of_reachP ag G τ h r' x' ((mem_cellE ownerInfo ag G).1 hx').2)])
  have e3 := hc.cell_sum_eq' hlab hP q' hq' h (fun _ => 1)
  simp only [mul_one] at e3
  rw [e1, hc.cell_sum_eq' hlab hP q' hq' h, e3]

theorem ScenCorrE.pastsE_eq' {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y) :
    pastsE ownerInfo ag G T' τ r' q' = pastsE ownerInfo ag G T τ r (f q') := by
  unfold pastsE
  refine List.filter_congr fun h _ => ?_
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hc.cellE_eq_nil_iff' hlab hP q' hq' h]

theorem ScenCorrE.riskZ_eodpsuw_Dec_eq' {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodpsuw_Dec
  rw [hc.pastsE_eq' hlab hP q' hq']
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => hc.cellLike_eq' hlab hP q' hq' h _,
      pmin_congr fun σ => hc.cellLike_eq' hlab hP q' hq' h σ]

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrE ag G ε f P τ r r')
include H1

theorem rho_eodpsuw_Dec_le_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (y : S.Y) (a : S.Act y) :
    rho_eodpsuw_Dec ownerInfo ag G ε q' y a ≤ rho_eodpsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_eodpsuw_Dec
  refine pmax_le fun τ => rmax_le fun r' => ?_
  obtain ⟨r, hc⟩ := H1 τ r'
  rw [hc.riskZ_eodpsuw_Dec_eq' hlab hP q' hq' y a]
  exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r

/-- forward responsibility of eodpsuw does not increase if every scenario of the new tree has
a corresponding scenario of the old tree -/
theorem Rf_eodpsuw_le_of_corr (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' ≤ Rf_eodpsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (f q') (hlab q' z hz)]
  refine lmax_le _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act z).default)) fun a ha => ?_
  exact (rho_eodpsuw_Dec_le_of_corr hlab hP H1 q' hz z a).trans (le_lmax _ ha)

end wcorrLe

section wspecLe
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type}
variable (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
variable (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) (P : S.Y → Prop)

/-- the one-sided local data: `ReachSpecE` without the converse existence of scenarios -/
structure ReachSpecELe (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop where
  ex : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r' : Res t', ∃ r, Rel l r r'
  root : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ σ τ : Profile S, like ag G ε σ τ t' r' = like ag G ε σ τ t r
  pos : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (σ τ : Profile S) (q' : Path t'), Path.reachable ag G τ r' q' = true →
    likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t r (bk l q')
  reachP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q' : Path t'), Path.reachP π r' q' = true →
    Path.reachP π r (bk l q') = true
  surjP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q : Path t) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  fiber : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (y : S.Y) (x : Path t), P y → x.subtree.label? = some y →
    Path.reachP π r x = true → fiberMass (bk l) π y r' x = x.prob

variable {ag G ε bk Good P} {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}

namespace ReachSpecELe

variable (hR : ReachSpecELe ag G ε bk Good P Rel)
include hR

theorem relRes_ex : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r' : Res T', ∃ r : Res T, Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r' => hR.ex l hwf (hg _ List.mem_cons_self) r'
  | _, _, .decision _ hc, hwf, hg, r' =>
      have ih := fun a => relRes_ex (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r' a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r') =>
      have ih := fun j => relRes_ex (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r' =>
      have ih := fun j => relRes_ex (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem like_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ σ τ : Profile S, like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ => hR.root l hwf (hg _ List.mem_cons_self) hrel σ τ
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.decision y _) r' = like ag G ε σ τ (.decision y _) r
      simp only [like]
      exact like_rel (hc _) (hwf.decision _)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hx⟩)) (r _) (r' _) (hrel _) σ τ
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact like_rel (hc i) (hwf.ambiguity i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) (r i) (r' i) (hrel i) σ τ
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' = like ag G ε σ τ (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ =>
        congrArg (p j * ·) (like_rel (hc j) (hwf.chance.2.2 j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j) σ τ)

theorem likeAt_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (σ τ : Profile S) (q' : Path T'),
      Path.reachable ag G τ r' q' = true →
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ, q', hq' =>
      hR.pos l hwf (hg _ List.mem_cons_self) hrel σ τ q' hq'
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.decision y hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .cons (.dec b) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        σ τ q' hq'.2
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ (.ambiguity κ _) (i', r')).trans
        ((hR.like_rel (.ambiguity κ hc) hwf hg (i, r) (i', r') hrel σ τ).trans
          (likeAt_here ag G ε σ τ (.ambiguity κ _) (i, r)).symm)
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.chance κ p hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .cons (.chn j) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2

theorem reachP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q' : Path T'),
      Path.reachP π r' q' = true → Path.reachP π r (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, π, q', hq' =>
      hR.reachP l hwf (hg _ List.mem_cons_self) hrel π q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      have ih := reachP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q' hq'.2
      exact (Bool.and_eq_true _ _).mpr ⟨hq'.1, ih⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (i = j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (0 < p j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩

theorem surjP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q : Path T) (y : S.Y), P y →
      q.subtree.label? = some y → Path.reachP π r q = true →
      ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y ∧
        Path.reachP π r' q' = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, q, y, hP, hy, hq =>
      hR.surjP l hwf (hg _ List.mem_cons_self) hrel π q y hP hy hq
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _, _, hy, _ => ⟨.here, rfl, hy, rfl⟩
  | _, _, .decision y₀ hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q y hP hy hq.2
      refine ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, ?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, hq'r⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q, y, hP, hy, hq => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (i = j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (0 < p j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩

theorem fiber_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (y : S.Y) (x : Path T), P y →
      x.subtree.label? = some y → Path.reachP π r x = true →
      fiberMass (h.back bk) π y r' x = x.prob
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, y, x, hP, hy, hx =>
      hR.fiber l hwf (hg _ List.mem_cons_self) hrel π y x hP hy hx
  | _, _, .decision z hc, _, _, _, _, _, π, y, .here, _, hy, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact fiberMass_here_of _ π z _ rfl (fun s q e => by cases s; cases e) rfl
  | _, _, .decision z hc, hwf, hg, r, r', hrel, π, y, .cons (.dec b) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_dec ((Ctx.decision z hc).back bk) (fun b q => (hc b).back bk q) rfl
        (fun _ _ => rfl) π y r' b x₀ hx.1).trans (fiber_rel (hc b) (hwf.decision b)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
          π y x₀ hP hy hx.2)
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, _, .here, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, y, .cons (.amb j) x₀, hP, hy, hx => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_amb ((Ctx.ambiguity κ hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y (i, r') j x₀ hx.1).trans (fiber_rel (hc j) (hwf.ambiguity j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
          π y x₀ hP hy hx.2)
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, y, .cons (.chn j) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_chn ((Ctx.chance κ p hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y r' j x₀ hx.1).trans (congrArg (p j * ·) (fiber_rel (hc j)
          (hwf.chance.2.2 j) (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩))
          (r j) (r' j) (hrel j) π y x₀ hP hy hx.2))

theorem scenCorrE {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelRes Rel h r r') (τ : Profile S) :
    ScenCorrE ag G ε (h.back bk) P τ r r' where
  pos σ q' hq' := hR.likeAt_rel h hwf hg r r' hrel σ τ q' hq'
  reachP π q' hq' := hR.reachP_rel h hwf hg r r' hrel π q' hq'
  surjP π q y hP hy hq := hR.surjP_rel h hwf hg r r' hrel π q y hP hy hq
  fiber π y x hP hy hx := hR.fiber_rel h hwf hg r r' hrel π y x hP hy hx

theorem Rf_eodpsuw_le {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2)
    (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
      (h.back bk q').subtree.label? = some y) (hP : ∀ y, Occ y T' → P y)
    (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' ≤ Rf_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodpsuw_le_of_corr hlab hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩) q' hd

end ReachSpecELe

end wspecLe

section amf
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem AMF.bk_prob' : ∀ {t t' : GTree S O K} (l : AMF t t') (q' : Path t'),
    (AMF.bk l q').prob = q'.prob
  | _, _, .remove _ _, .here => rfl
  | _, _, .remove _ _, .cons (.amb _) _ => rfl

theorem AMF.bk_inj' : ∀ {t t' : GTree S O K} (l : AMF t t') (x₁ x₂ : Path t'),
    AMF.bk l x₁ = AMF.bk l x₂ → x₁ = x₂
  | _, _, .remove _ _, .here, .here, _ => rfl
  | _, _, .remove _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .remove _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .remove ι child, .cons (.amb i₁) q₁, .cons (.amb i₂) q₂, e => by
      have e' : Path.cons (t := .ambiguity (.opt ι) child) (Step.amb (some i₁)) q₁ =
          Path.cons (t := .ambiguity (.opt ι) child) (Step.amb (some i₂)) q₂ := e
      obtain ⟨e1, e2⟩ := Path.cons.inj e'
      cases e1
      exact congrArg _ (eq_of_heq e2)

theorem AMF.reachP_bk : ∀ {t t' : GTree S O K} (l : AMF t t') (r' : Res t') (π : Profile S)
    (q' : Path t'), Path.reachP π r' q' = true → Path.reachP π (AMF.bkRes l r') (AMF.bk l q') = true
  | _, _, .remove _ _, (_, _), _, .here, _ => rfl
  | _, _, .remove _ _, (i, r'), π, .cons (.amb j) q, hq' => by
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq'
      obtain rfl : i = j := of_decide_eq_true h1
      exact (Bool.and_eq_true _ _).mpr ⟨by simp, h2⟩

theorem AMF.surjP_bk : ∀ {t t' : GTree S O K} (l : AMF t t') (r' : Res t') (π : Profile S)
    (q : Path t) (y : S.Y), q.subtree.label? = some y → Path.reachP π (AMF.bkRes l r') q = true →
    ∃ q' : Path t', AMF.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  | _, _, .remove _ _, (_, _), _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .remove _ _, (i, r'), π, .cons (.amb j) q₀, y, hy, hq => by
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
      obtain rfl : some i = j := of_decide_eq_true h1
      exact ⟨.cons (.amb i) q₀, rfl, hy, (Bool.and_eq_true _ _).mpr ⟨by simp, h2⟩⟩

theorem AMF.reachSpecELe :
    ReachSpecELe (K := K) ag G ε AMF.bk (fun _ => True) (fun _ => True) AMF.Rel where
  ex l _ _ r' := ⟨AMF.bkRes l r', rfl⟩
  root := (AMF.reachSpecLe (K := K) ag G ε).root
  pos := (AMF.reachSpecLe (K := K) ag G ε).pos
  reachP := by
    intro t t' l _ _ r r' hrel π q' hq'
    subst hrel
    exact AMF.reachP_bk l r' π q' hq'
  surjP := by
    intro t t' l _ _ r r' hrel π q y _ hy hq
    subst hrel
    exact AMF.surjP_bk l r' π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    subst hrel
    obtain ⟨q', hb, hq'y, hq'r⟩ := AMF.surjP_bk l r' π x y hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => AMF.bk_inj' l x₁ x₂ e)
      (fun x' _ => AMF.bk_prob' l x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

end amf

/-- eodpsuw satisfies (AMF) -/
theorem eodpsuw_AMF : (eodpsuw (ownerInfos K)).AMF := by
  intro I O _ S ag T T' hT _ h ε _ G q hq
  exact (AMF.reachSpecELe ag G ε).Rf_eodpsuw_le h hT (fun _ _ => trivial)
    (Ctx.back_label AMF.bk h fun l _ => AMF.lab l) (fun _ _ => trivial) q hq

/-! ## (CAM) for eodpsuw.t

At the current complete-information node `q` (label `x`) variant 6's forward responsibility
depends on the group only through the labels below `q`, and is antitone in them: a label
below `q` taken out of the group becomes part of the scenario, whose maximum can reproduce
the group's optimal choice there (`Rf_odrsuw_le_of_below`).  For a union of atoms `M'` of the new
tree containing the node, the atom of the node's label in the old tree has, below the node,
only labels of the same agent, which are nested below the node and so lie in `M'`; eodpsuw's
(CAM) for that atom then bounds the value (`eodpsuw_t_CAM`). -/

section below
variable {I₁ I₂ : Type} [DecidableEq I₁] [DecidableEq I₂]

/-- with an empty group the likelihood depends only on the scenario -/
theorem like_empty (ag₁ : OwnerMap S I₁) (ag₂ : OwnerMap S I₂) (ε : Event O) [DecidablePred ε]
    (σ₁ σ₂ π : Profile S) : ∀ (t : GTree S O K) (r : Res t),
    like ag₁ ∅ ε σ₁ π t r = like ag₂ ∅ ε σ₂ π t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      simp only [like, Finset.notMem_empty, ite_false]
      exact like_empty ag₁ ag₂ ε σ₁ σ₂ π (child _) (r _)
  | .ambiguity ι child, (i, r) => by
      simp only [like]
      exact like_empty ag₁ ag₂ ε σ₁ σ₂ π (child i) (r i)
  | .chance ι p child, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [like_empty ag₁ ag₂ ε σ₁ σ₂ π (child i) (r i)]

/-- likelihoods at a position agree if the combined profiles agree on the labels below it -/
theorem likeAt_eq_of_combine (ag₁ : OwnerMap S I₁) (G₁ : Group I₁) (ag₂ : OwnerMap S I₂) (G₂ : Group I₂)
    (ε : Event O) [DecidablePred ε] {T : GTree S O K} (r : Res T) (q : Path T)
    {σ₁ τ₁ σ₂ τ₂ : Profile S}
    (h : ∀ z, Occ z q.subtree → combine ag₁ G₁ σ₁ τ₁ z = combine ag₂ G₂ σ₂ τ₂ z) :
    likeAt ag₁ G₁ ε σ₁ τ₁ T r q = likeAt ag₂ G₂ ε σ₂ τ₂ T r q := by
  unfold likeAt
  rw [like_combine ag₁ G₁ ε σ₁ τ₁, like_combine ag₂ G₂ ε σ₂ τ₂,
    like_empty ag₁ ag₂ ε σ₁ σ₂ _ q.subtree]
  exact like_congr_labels ag₂ ∅ ε q.subtree (fun z hz => ⟨rfl, h z hz⟩) _

/-- reachability only needs the scenario to play the actions of the path at its decisions
(and the same resolution) -/
theorem Path.reachable_of_hist (ag₁ : OwnerMap S I₁) (G₁ : Group I₁) (ag₂ : OwnerMap S I₂)
    (G₂ : Group I₂) (τ τ₂ : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path t), Path.reachable ag₁ G₁ τ r q = true →
      (∀ x ∈ q.prefixes, ∀ {y : S.Y} {a : S.Act y}, x.2.actAt = some ⟨y, a⟩ → τ₂ y = a) →
      Path.reachable ag₂ G₂ τ₂ r q = true
  | _, _, .here, _, _ => rfl
  | .decision y child, r, .cons (.dec a) q, h, hh => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      refine ⟨by simp [hh ⟨.here, .dec a⟩ List.mem_cons_self rfl], ?_⟩
      exact Path.reachable_of_hist ag₁ G₁ ag₂ G₂ τ τ₂ (r a) q h.2 fun x hx y a' hs =>
        hh ⟨.cons (.dec a) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hs
  | .ambiguity _ _, (i, r), .cons (.amb j) q, h, hh => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_of_hist ag₁ G₁ ag₂ G₂ τ τ₂ (r j) q h.2 fun x hx y a' hs =>
        hh ⟨.cons (.amb j) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hs⟩
  | .chance _ _ _, r, .cons (.chn j) q, h, hh => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_of_hist ag₁ G₁ ag₂ G₂ τ τ₂ (r j) q h.2 fun x hx y a' hs =>
        hh ⟨.cons (.chn j) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hs⟩

/-- the labels of the decisions above a position do not occur below it -/
theorem Path.prefix_label_not_occ : ∀ {t : GTree S O K}, t.WF → ∀ (q : Path t),
    ∀ x ∈ q.prefixes, ∀ {y : S.Y} {a : S.Act y}, x.2.actAt = some ⟨y, a⟩ → ¬ Occ y q.subtree
  | _, _, .here, _, hx, _, _, _ => by simp [Path.prefixes] at hx
  | .decision y₀ child, hT, .cons (.dec a₀) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · have e : (⟨y₀, a₀⟩ : Σ y : S.Y, S.Act y) = ⟨y, a⟩ := Option.some.inj hs
        cases e
        intro ho
        exact (occ_iff_countLabel_ne_zero _ _).1 (Occ.of_path q ho) (hT.countLabel_child a₀)
      · exact Path.prefix_label_not_occ (hT.decision a₀) q x' hx' hs
  | .ambiguity _ _, hT, .cons (.amb i) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hs
      · exact Path.prefix_label_not_occ (hT.ambiguity i) q x' hx' hs
  | .chance _ _ _, hT, .cons (.chn i) q, x, hx, y, a, hs => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · simp [Step.actAt] at hs
      · exact Path.prefix_label_not_occ (hT.chance.2.2 i) q x' hx' hs

/-- **Locality and antitonicity of variant 6 at a complete-information node.**  If the node's
label `x` belongs to both groups and every label below the node in the second group is in the
first, the first group's forward responsibility there is at most the second's -/
theorem Rf_odrsuw_le_of_below (ag₁ : OwnerMap S I₁) (G₁ : Group I₁) (ag₂ : OwnerMap S I₂) (G₂ : Group I₂)
    (ε : Event O) [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (q : Path T) {x : S.Y}
    (hx : q.subtree.label? = some x) (hci : ∀ q' : Path T, q'.subtree.label? = some x → q' = q)
    (hx₁ : ag₁ x ∈ G₁) (hx₂ : ag₂ x ∈ G₂)
    (hsub : ∀ z, Occ z q.subtree → ag₂ z ∈ G₂ → ag₁ z ∈ G₁) :
    Rf_odrsuw ownerInfo ag₁ G₁ ε T q ≤ Rf_odrsuw ownerInfo ag₂ G₂ ε T q := by
  have hs₁ : ∀ q' ∈ (ownerInfo : InfoModel I₁ S O K).cls T ag₁ G₁ q, q' = q :=
    fun q' hq' => hci q' ((ownerInfo_mem_cls ag₁ G₁ hx q').1 hq')
  have hs₂ : ∀ q' ∈ (ownerInfo : InfoModel I₂ S O K).cls T ag₂ G₂ q, q' = q :=
    fun q' hq' => hci q' ((ownerInfo_mem_cls ag₂ G₂ hx q').1 hq')
  rw [Rf_odrsuw_eq_lmax ownerInfo ag₁ G₁ ε q hx, Rf_odrsuw_eq_lmax ownerInfo ag₂ G₂ ε q hx]
  refine lmax_le _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act x).default)) fun a ha =>
    le_trans ?_ (le_lmax _ ha)
  unfold rho_odrsuw_Dec
  refine pmax_le fun τ => rmax_le fun r => ?_
  have hR := le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag₂ G₂ ε τ r q x a)
  unfold riskZ_odrsuw_Dec
  rw [lmax_filter_singleton _ _ hs₁ ((ownerInfo : InfoModel I₁ S O K).self_mem T ag₁ G₁ q)]
  split_ifs with hr
  · obtain ⟨σ₂, hσ₂⟩ := exists_pmin_eq fun σ => likeAt ag₁ G₁ ε σ τ T r q
    obtain ⟨τ₂, hτ₂, hpath⟩ : ∃ τ₂ : Profile S, (∀ z, Occ z q.subtree → τ₂ z = combine ag₁ G₁ σ₂ τ z) ∧
        ∀ w ∈ q.prefixes, ∀ {y : S.Y} {a' : S.Act y}, w.2.actAt = some ⟨y, a'⟩ → τ₂ y = a' := by
      refine ⟨fun z => if q.subtree.countLabel z = 0 then q.histProfile τ z
        else combine ag₁ G₁ σ₂ τ z, fun z hz => ?_, fun w hw y a' hs => ?_⟩
      · exact if_neg ((occ_iff_countLabel_ne_zero _ _).1 hz)
      · have hno := Path.prefix_label_not_occ hT q w hw hs
        exact (if_pos (by_contra fun h => hno ((occ_iff_countLabel_ne_zero _ _).2 h))).trans
          (Path.histProfile_at τ hT q w hw hs)
    have hreach : Path.reachable ag₂ G₂ τ₂ r q = true :=
      Path.reachable_of_hist ag₁ G₁ ag₂ G₂ τ τ₂ r q hr hpath
    refine le_trans ?_ (hR τ₂ r)
    show _ ≤ lmax (fun q' => (pmin fun σ => likeAt ag₂ G₂ ε (Function.update σ x a) τ₂ T r q') -
        (pmin fun σ => likeAt ag₂ G₂ ε σ τ₂ T r q'))
      (((ownerInfo : InfoModel I₂ S O K).cls T ag₂ G₂ q).filter fun q' => Path.reachable ag₂ G₂ τ₂ r q')
    rw [lmax_filter_singleton _ _ hs₂ ((ownerInfo : InfoModel I₂ S O K).self_mem T ag₂ G₂ q),
      if_pos hreach]
    refine sub_le_sub (le_pmin fun σ => ?_) ?_
    · -- the first group plays `σ` where the second does, and `σ₂` at its other labels
      refine le_trans (pmin_le _ (fun z => if ag₂ z ∈ G₂ then Function.update σ x a z else σ₂ z))
        (le_of_eq (likeAt_eq_of_combine ag₁ G₁ ag₂ G₂ ε r q fun z hz => ?_))
      have e := hτ₂ z hz
      unfold combine at e ⊢
      rw [e]
      by_cases hzx : z = x
      · subst hzx
        simp [combine, hx₁, hx₂]
      · by_cases h2 : ag₂ z ∈ G₂
        · simp [combine, hsub z hz h2, h2, hzx]
        · by_cases h1 : ag₁ z ∈ G₁
          · simp [combine, h1, h2, hzx]
          · simp [combine, h1, h2]
    · -- the second group can play the first group's optimum
      refine le_trans (pmin_le _ τ₂) (le_of_eq ?_)
      rw [hσ₂]
      exact likeAt_eq_of_combine ag₂ G₂ ag₁ G₁ ε r q fun z hz => by
        rw [show combine ag₂ G₂ τ₂ τ₂ z = τ₂ z by simp only [combine, ite_self], hτ₂ z hz]
  · exact le_trans (lmax_nonneg' _ fun q' _ =>
      sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ => likeAt ag₂ G₂ ε σ S.defaultProfile T
        (Res.default T) q') _)) (hR S.defaultProfile (Res.default T))

end below

theorem ag_eq_of_mem_atomOf' {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K)
    {G : Group I} {y z : S.Y} (hy : ag y ∈ G) (hz : z ∈ atomOf ag T G y) : ag z = ag y := by
  have hM : (labelsOf ag G).filter (fun w => ag w = ag y) ∈ atomSets ag T G :=
    mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr _ he => by
      simp only [Finset.mem_filter, mem_labelsOf, he]⟩
  exact (Finset.mem_filter.1 ((Finset.mem_filter.1 hz).2 _ hM
    (Finset.mem_filter.2 ⟨mem_labelsOf.2 hy, rfl⟩))).2

/-- eodpsuw.t satisfies (CAM) -/
theorem eodpsuw_t_CAM : (eodpsuw_t K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hci : ∀ q' : Path T', q'.subtree.label? = some none → q' = q := fun q' hq' =>
    CAM.cls_new (y := y) ag G h q hloc hqlab q' ((ownerInfo_mem_cls _ G hqlab q').2 hq')
  show (eodpsuw (ownerInfos K)).atomClosure.Rf (S.addLabel ι) (fun z : Option S.Y => z.elim (ag y) ag) T' ε G q ≤
    (eodpsuw (ownerInfos K)).atomClosure.Rf S ag T ε G (h.back CAM.bk q)
  refine RF.atomClosure_Rf_le (eodpsuw (ownerInfos K)) (S := S.addLabel ι)
    (fun z : Option S.Y => z.elim (ag y) ag) T' ε (G := G) (p := q) fun M' hM' => ?_
  by_cases hnone : (none : Option S.Y) ∈ M'
  · obtain ⟨M, hM, hyM, hMag⟩ : ∃ M ∈ atomSets ag T G, y ∈ M ∧ ∀ z ∈ M, ag z = ag y :=
      ⟨atomOf ag T G y, atomOf_mem_atomSets y, self_mem_atomOf (mem_labelsOf.2 hy),
        fun z hz => ag_eq_of_mem_atomOf' ag T hy hz⟩
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : Finset (Option S.Y), ∀ z, z ∈ M₂ ↔ z.elim True (· ∈ M) := by
      refine ⟨insert none (M.map ⟨some, Option.some_injective _⟩), fun z => ?_⟩
      cases z with
      | none => simp
      | some w => simp
    -- below `q`, the atom of `y` lies in `M'`
    have hsub : ∀ z, Occ z q.subtree →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂ z ∈ ({none} : Finset (Option I)) →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M' z ∈ ({none} : Finset (Option I)) := by
      intro z hz hz2
      rw [agFict_mem_iff] at hz2 ⊢
      cases z with
      | none => exact hnone
      | some w =>
        have hwM : w ∈ M := by simpa using (hM₂ (some w)).1 hz2
        have hag : ag w = ag y := hMag w hwM
        rcases GTree.mem_decLabels_label hqlab (let ⟨q', hq'⟩ := hz; GTree.mem_decLabels_of_label q' hq') with
          hzn | hpair
        · cases hzn
        · have hpair' := GTree.nestPairs_subtree q hpair
          exact ((mem_atomSets.1 hM').2 _ hpair' (by simp [hag])).1 hnone
    have hcls : ∀ {J : Type} [DecidableEq J] (ag₀ : Option S.Y → J) (G₀ : Finset J),
        ∀ q' ∈ (ownerInfo : InfoModel J (S.addLabel ι) O K).cls T' ag₀ G₀ q, q' = q :=
      fun ag₀ G₀ q' hq' => hci q' ((ownerInfo_mem_cls ag₀ G₀ hqlab q').1 hq')
    have e1 := Rf_eodpsuw_eq_Rf_odrsuw_of_cls (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') {none} ε hT' q
      (hcls _ _)
    have e2 := Rf_eodpsuw_eq_Rf_odrsuw_of_cls (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂) {none} ε hT' q
      (hcls _ _)
    have hle := Rf_odrsuw_le_of_below (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') {none}
      (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂) {none} ε hT' q hqlab hci
      ((agFict_mem_iff _ _ _).2 hnone) ((agFict_mem_iff _ _ _).2 ((hM₂ none).2 trivial)) hsub
    have hown := (eodpsuw_ownOnly _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂)
      (fun z : Option S.Y => z.elim (agFict ag M y) (agFict ag M))
      T' ε {none} {none} (fun z => by
        rw [agFict_mem_iff, hM₂]
        cases z with
        | none => simp [agFict, hyM]
        | some w => simp [agFict]) q).2
    have hcam := eodpsuw_CAM S ι (agFict ag M) y hT hT' h ε {none} q hlab hloc
      ((agFict_mem_iff _ _ _).2 hyM) hc1
    have hcl := (eodpsuw (ownerInfos K)).le_atomClosure_Rf ag T ε hM (h.back CAM.bk q)
    exact (e1.trans_le (hle.trans_eq e2.symm)).trans (hown.trans_le (hcam.trans hcl))
  · have h0 : (eodpsuw (ownerInfos K)).Rf _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') T' ε
        {none} q = 0 :=
      eodpsuw_rfNotMem _ _ _ T' ε {none} q fun z hz hzM => by
        rw [hqlab] at hz
        cases hz
        exact hnone ((agFict_mem_iff _ _ _).1 hzM)
    rw [h0]
    exact (Rf_eodpsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      ((eodpsuw (ownerInfos K)).le_atomClosure_Rf ag T ε (empty_mem_atomSets ag T G) _)

end Responsibility
