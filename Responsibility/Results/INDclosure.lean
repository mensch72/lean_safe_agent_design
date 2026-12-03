import Responsibility.Results.JFR

/-!
# The (IND) closure of a base, and the (IND) closure of odrspuw.t

odrspuw.t (`odrspuw_t`, `Results/Atom_odrspuw.lean`) has the chain, (GSM), (IGC⁻), (ASM), (NSR) version
(b), the example axioms and (JFR), but not (IND) (`odrspuw_t_not_IND`).  The prototype candidate
`indmax7h` of `prototype/lp_jfr.py` (mode `cand`) takes the maximum of odrspuw.t over the
(IND) class of the tree.  This file formalises it.

**The (IND) closure of a base `B`** (`RF.indClosure B`): the greatest value of `B` on the
configurations reachable, the group fixed, by three kinds of moves in both directions:
(IND) merges; changes of the owners of labels that do not occur in the tree; renamings (labels
along an injective map, actions bijectively, outcomes with the event compatibly: the moves of
`RF.IsoInv`).  The last two make the orbit independent of the presentation (an (IND) merge is
stated for trees whose signature has the shape `S.addLabel …`).  No (IGC) moves (they would bring
`no_chain_GSM_IGC_NSRdom` back), no (GSM), (PAM), (CAM) or (IST) moves.

* `NConf`: a configuration without group; `NStep`: one move (`ind`, `indf`: the two parts of
  (IND); `junk`; `iso`); `NDeriv`: finitely many moves.  The orbit values of a grid-bounded base
  are finite (`indOrbit_finite`, via the bounds of `Results/HasMax.lean`, kept by renamings,
  `TIso.CD_iff` …).
* `RF.indClosure_IND`, `RF.indClosure_AgOcc` (`RF.AgOcc`: absent owners are irrelevant),
  `RF.indClosure_IsoInv` (so (OCon), (Relabel), (ULI)), `RF.le_indClosure`,
  `RF.indClosure_least` (the least function above `B` on well-formed trees with (IND),
  `RF.AgOcc` and `RF.IsoInv`), `RF.indClosure_mono`, and the transfers `RF.indClosure_GSM`,
  `RF.indClosure_Anon`, `RF.indClosure_IGCminus` (without new nesting a renaming of members maps
  the orbits onto each other up to absent owners, `back_sim`).

**Merges with a single-action inner node** (`RF.INDb1`): such a merge is an (IST) step followed
by a renaming (`IND1.ist`, `IND1.iso`, `IND1.back_eq`), so variant 6h is invariant under it
(`odrspuw_INDb1`), and so is its atom closure (`odrspuw_t_INDb1`).

**The candidate** `odrspuw_tm := odrspuw_t.indClosure` (the order of the prototype: odrspuw.t first, then
the maximum over the (IND) class; the other order, the atom closure of the (IND) closure of 6h,
gave the same values on 400 random trees, `prototype/ind_closure_order.py`).
* Order: `odrspuw_t ≤ odrspuw_tm ≤ odrsuw_t` (odrsuw.t has (IND), `RF.AgOcc`, `RF.IsoInv` and lies above
  odrspuw.t).  Forward responsibility is odrsuw.t's (`odrspuw_tm_Rf_eq`), and so is backward
  responsibility under complete information for the group (`odrspuw_tm_Rb_eq_odrsuw_t_of_complete`).
* `odrspuw_tm_OCon_Relabel_CFR_Anon_ULI_GSM_IGCminus_IND_NSRdom_JFR`: (OCon), (Relabel), (CFR),
  (Anon), (ULI) (the chain without (IATdec) and (IOAci)), (GSM), (IGC⁻), (IND), (NSR) version (b),
  (JFR); and the eight example axioms (`odrspuw_tm_examples`).  (JFR): in the orbit of Rock throwing
  at most one complete-information label has more than one action (`SAInv`, kept by every move),
  so every merge or split there has a single-action inner node and odrspuw.t is constant on the
  orbit (`odrspuw_t_orbit_const`).
* Values: the `odrspuw_not_IND` witness keeps odrsuw.t's sum `3/2` before and after the merger
  (`Examples.IND_odrspuw_Fail.odrspuw_tm_T`, `odrspuw_tm_T'`; odrspuw.t: `3/2`, `1`), Rock throwing `1`
  (odrsuw.t: `2`), `odrspuw_tm_ne`.

**Open.** (ASM): a merge of members that creates nesting creates new (IND) redexes in the orbit,
whose values are not compared with the old orbit.  (IATdec), (IOAci): they would need the
commutation of those rewrites with (IND) merges.
-/

namespace Responsibility

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-! ### Owners of labels that do not occur -/

namespace RF

/-- the owners of labels that do not occur in the tree are irrelevant -/
def AgOcc (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag ag' : OwnerMap S I) (T : GTree S O K),
    (∀ y, Occ y T → ag y = ag' y) → ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.Rb S ag T ε G p = R.Rb S ag' T ε G p ∧ R.Rf S ag T ε G p = R.Rf S ag' T ε G p

theorem occ_iff_mem_decLabels {S : Sig} {O : Type} {y : S.Y} {T : GTree S O K} :
    Occ y T ↔ y ∈ T.decLabels :=
  ⟨fun ⟨q, hq⟩ => GTree.mem_decLabels_of_label q hq, GTree.exists_path_of_mem_decLabels⟩

theorem atomClosure_le_of_agree (R : RF K) (hO : R.OccOnly) {I O : Type} [DecidableEq I] {S : Sig}
    (ag ag' : OwnerMap S I) (T : GTree S O K) (hag : ∀ y, Occ y T → ag y = ag' y) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T) :
    R.atomClosure.Rb S ag T ε G p ≤ R.atomClosure.Rb S ag' T ε G p ∧
      R.atomClosure.Rf S ag T ε G p ≤ R.atomClosure.Rf S ag' T ε G p := by
  have key : ∀ M ∈ atomSets ag T G, (M.filter fun y => y ∈ T.decLabels) ∈ atomSets ag' T G ∧
      R.Rb S (agFict ag M) T ε {none} p =
        R.Rb S (agFict ag' (M.filter fun y => y ∈ T.decLabels)) T ε {none} p ∧
      R.Rf S (agFict ag M) T ε {none} p =
        R.Rf S (agFict ag' (M.filter fun y => y ∈ T.decLabels)) T ε {none} p := by
    intro M hM
    obtain ⟨hsub, hcl⟩ := mem_atomSets.1 hM
    refine ⟨mem_atomSets.2 ⟨fun y hy => ?_, fun pr hpr he => ?_⟩, ?_⟩
    · obtain ⟨hyM, hyT⟩ := Finset.mem_filter.1 hy
      rw [mem_labelsOf, ← hag y (occ_iff_mem_decLabels.2 hyT)]
      exact mem_labelsOf.1 (hsub hyM)
    · have h1 := GTree.mem_decLabels_of_nestPairs hpr
      rw [← hag _ (occ_iff_mem_decLabels.2 h1.1), ← hag _ (occ_iff_mem_decLabels.2 h1.2)] at he
      simp only [Finset.mem_filter, h1.1, h1.2, and_true]
      exact hcl pr hpr he
    · refine hO S (agFict ag M) (agFict ag' (M.filter fun y => y ∈ T.decLabels)) T ε {none} {none}
        (fun y hy => ?_) p
      rw [agFict_mem_iff, agFict_mem_iff, Finset.mem_filter]
      exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
  refine ⟨R.atomClosure_Rb_le ag T ε fun M hM => ?_, R.atomClosure_Rf_le ag T ε fun M hM => ?_⟩
  · rw [(key M hM).2.1]
    exact R.le_atomClosure_Rb ag' T ε (key M hM).1 p
  · rw [(key M hM).2.2]
    exact R.le_atomClosure_Rf ag' T ε (key M hM).1 p

theorem atomClosure_agOcc (R : RF K) (hO : R.OccOnly) : R.atomClosure.AgOcc := by
  intro I O _ S ag ag' T hag ε _ G p
  have h1 := R.atomClosure_le_of_agree hO ag ag' T hag ε G p
  have h2 := R.atomClosure_le_of_agree hO ag' ag T (fun y hy => (hag y hy).symm) ε G p
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

end RF

theorem odrsuw_t_agOcc : (odrsuw_t K).AgOcc := RF.atomClosure_agOcc _ odrsuw_occOnly


section tiso2
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

/-- occurrences correspond -/
theorem TIso.occ_of {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') {z : S'.Y}
    (hz : Occ z t') : ∃ y, φ.f y = z ∧ Occ y t := by
  obtain ⟨q, hq⟩ := hz
  have e := (h.atPos q).label_eq
  rw [hq] at e
  cases hb : (h.back q).subtree.label? with
  | none => rw [hb] at e; cases e
  | some y =>
    rw [hb] at e
    exact ⟨y, (Option.some_injective _ e).symm, h.back q, hb⟩

theorem TIso.occ_map {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') {y : S.Y}
    (hy : Occ y t) : Occ (φ.f y) t' := by
  obtain ⟨q, hq⟩ := hy
  obtain ⟨q', rfl⟩ := h.back_surj q
  refine ⟨q', ?_⟩
  rw [(h.atPos q').label_eq, hq]
  rfl

theorem TIso.mem_decLabels_map {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') {y : S.Y}
    (hy : y ∈ t.decLabels) : φ.f y ∈ t'.decLabels :=
  RF.occ_iff_mem_decLabels.1 (h.occ_map (RF.occ_iff_mem_decLabels.2 hy))

theorem TIso.mem_decLabels_of {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') {z : S'.Y}
    (hz : z ∈ t'.decLabels) : ∃ y, φ.f y = z ∧ y ∈ t.decLabels := by
  obtain ⟨y, e, hy⟩ := h.occ_of (RF.occ_iff_mem_decLabels.2 hz)
  exact ⟨y, e, RF.occ_iff_mem_decLabels.1 hy⟩

/-- nested pairs correspond -/
theorem TIso.nest_map : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') {u v : S.Y},
    (u, v) ∈ t.nestPairs → (φ.f u, φ.f v) ∈ t'.nestPairs
  | _, _, .outcome _, _, _, hp => by simp [GTree.nestPairs] at hp
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, u, v, hp => by
      rcases GTree.mem_nestPairs_decision.1 hp with ⟨a, ⟨rfl, hv⟩ | hp'⟩
      · have hh := h (φ.act a)
        rw [φ.actBack_act] at hh
        exact GTree.mem_nestPairs_decision.2 ⟨φ.act a, Or.inl ⟨rfl, hh.mem_decLabels_map hv⟩⟩
      · have hh := h (φ.act a)
        rw [φ.actBack_act] at hh
        exact GTree.mem_nestPairs_decision.2 ⟨φ.act a, Or.inr (TIso.nest_map hh hp')⟩
  | _, _, .ambiguity _ h, u, v, hp => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hp
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, TIso.nest_map (h i) hi⟩
  | _, _, .chance _ _ h, u, v, hp => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hp
      exact GTree.mem_nestPairs_chance.2 ⟨i, TIso.nest_map (h i) hi⟩

theorem TIso.nest_of : ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') {u' v' : S'.Y},
    (u', v') ∈ t'.nestPairs → ∃ u v, (u, v) ∈ t.nestPairs ∧ φ.f u = u' ∧ φ.f v = v'
  | _, _, .outcome _, _, _, hp => by simp [GTree.nestPairs] at hp
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, u', v', hp => by
      rcases GTree.mem_nestPairs_decision.1 hp with ⟨b, ⟨rfl, hv⟩ | hp'⟩
      · obtain ⟨v, e, hv'⟩ := (h b).mem_decLabels_of hv
        exact ⟨y, v, GTree.mem_nestPairs_decision.2 ⟨φ.actBack b, Or.inl ⟨rfl, hv'⟩⟩, rfl, e⟩
      · obtain ⟨u, v, huv, e1, e2⟩ := TIso.nest_of (h b) hp'
        exact ⟨u, v, GTree.mem_nestPairs_decision.2 ⟨φ.actBack b, Or.inr huv⟩, e1, e2⟩
  | _, _, .ambiguity _ h, u', v', hp => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hp
      obtain ⟨u, v, huv, e1, e2⟩ := TIso.nest_of (h i) hi
      exact ⟨u, v, GTree.mem_nestPairs_ambiguity.2 ⟨i, huv⟩, e1, e2⟩
  | _, _, .chance _ _ h, u', v', hp => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hp
      obtain ⟨u, v, huv, e1, e2⟩ := TIso.nest_of (h i) hi
      exact ⟨u, v, GTree.mem_nestPairs_chance.2 ⟨i, huv⟩, e1, e2⟩

end tiso2

/-! ### Configurations without group, and the moves of the orbit -/

/-- a configuration without group: signature, assignment, tree, event, position, and the kind
of value (`fwd = true`: forward) -/
structure NConf (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (I : Type) where
  {O : Type}
  (S : Sig)
  (ag : OwnerMap S I)
  (T : GTree S O K)
  (ε : Event O)
  [instε : DecidablePred ε]
  (p : Path T)
  (fwd : Bool)

attribute [instance] NConf.instε

/-- one move: an (IND) merge, as in the axiom (backward values at outcomes, forward values at
decision nodes other than the merged one); a change of the owners of labels that do not occur in
the tree; or a renaming (of labels along an injective map, of actions and of outcomes, the event
compatibly) -/
inductive NStep {I : Type} [DecidableEq I] : NConf K I → NConf K I → Prop
  | ind (S : Sig) (y' : S.Y) (ι : Ix) {O : Type} (ag : Option S.Y → I)
      (T : GTree (S.addLabel (.opt ι)) O K)
      (T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
      (ε : Event O) [DecidablePred ε]
      (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
      (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
      (c5 : T'.countLabel (some (some y')) = 0) (q : Path T') (hq : q.subtree.isOutcome = true) :
      NStep (NConf.mk _ ag T ε (h.back IND.bk q) false)
        (NConf.mk _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε q false)
  | indf (S : Sig) (y' : S.Y) (ι : Ix) {O : Type} (ag : Option S.Y → I)
      (T : GTree (S.addLabel (.opt ι)) O K)
      (T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
      (ε : Event O) [DecidablePred ε]
      (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
      (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
      (c5 : T'.countLabel (some (some y')) = 0) (q : Path T') (hq : q.subtree.isDecision = true)
      (hql : q ∉ h.localPositions) :
      NStep (NConf.mk _ ag T ε (h.back IND.bk q) true)
        (NConf.mk _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε q true)
  | junk (S : Sig) {O : Type} (ag ag' : OwnerMap S I) (T : GTree S O K) (hag : ∀ y, Occ y T → ag y = ag' y)
      (ε : Event O) [DecidablePred ε] (p : Path T) (b : Bool) :
      NStep (NConf.mk S ag T ε p b) (NConf.mk S ag' T ε p b)
  | iso (S S' : Sig) {O O' : Type} (φ : SigHom S S') (hf : Function.Injective φ.f) (g : O → O')
      (ag : OwnerMap S I) (ag' : OwnerMap S' I) (hag : ∀ y, ag' (φ.f y) = ag y) (T : GTree S O K)
      (T' : GTree S' O' K) (h : TIso φ g T T') (hT : T.WF) (ε : Event O) [DecidablePred ε]
      (ε' : Event O') [DecidablePred ε'] (hε : ∀ o, ε' (g o) ↔ ε o) (q : Path T') (b : Bool) :
      NStep (NConf.mk S ag T ε (h.back q) b) (NConf.mk S' ag' T' ε' q b)

/-- finitely many moves in both directions -/
def NDeriv {I : Type} [DecidableEq I] : NConf K I → NConf K I → Prop :=
  Relation.ReflTransGen fun c d => NStep c d ∨ NStep d c

namespace NConf

variable {I : Type} [DecidableEq I]

/-- the value of a responsibility function at a configuration, for a group -/
def val (R : RF K) (G : Group I) (c : NConf K I) : K :=
  cond c.fwd (R.Rf c.S c.ag c.T c.ε G c.p) (R.Rb c.S c.ag c.T c.ε G c.p)

/-- the configuration of `Results/Subself.lean` -/
def toConfig (G : Group I) (c : NConf K I) : Config K :=
  Config.mk c.S c.ag c.T c.ε G c.p c.fwd

theorem val_toConfig (R : RF K) (G : Group I) (c : NConf K I) :
    (c.toConfig G).val R = c.val R G := rfl

end NConf

namespace NStep

variable {I : Type} [DecidableEq I]

theorem bounds_fwd (G : Group I) {c d : NConf K I} (h : NStep c d) {Kn D : ℕ} {M : K} {B : ℕ}
    (hb : Bounds (c.toConfig G) Kn D M B) : Bounds (d.toConfig G) Kn D M B := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq).bounds_fwd hb
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql).bounds_fwd hb
  | junk S ag ag' T hag ε p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact ⟨(h.CD_iff Kn).2 hb.cd, (h.PD_iff D).2 hb.pd, (h.MB_iff M).2 hb.mb,
      h.psi_eq.le.trans hb.psi⟩

theorem bounds_bwd (G : Group I) {c d : NConf K I} (h : NStep c d) {Kn D : ℕ} {M : K} {B : ℕ}
    (hM1 : 1 ≤ M) (hb : Bounds (d.toConfig G) Kn D M B) : Bounds (c.toConfig G) Kn D M B := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq).bounds_bwd hM1 hb
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql).bounds_bwd hM1 hb
  | junk S ag ag' T hag ε p b => exact ⟨hb.cd, hb.pd, hb.mb, hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact ⟨(h.CD_iff Kn).1 hb.cd, (h.PD_iff D).1 hb.pd, (h.MB_iff M).1 hb.mb,
      h.psi_eq.ge.trans hb.psi⟩

theorem boundsF_fwd (G : Group I) {c d : NConf K I} (h : NStep c d) {Kn : ℕ} {V : Set K} {N B : ℕ}
    (hb : BoundsF (c.toConfig G) Kn V N B) : BoundsF (d.toConfig G) Kn V N B := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq).boundsF_fwd hb
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql).boundsF_fwd hb
  | junk S ag ag' T hag ε p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact ⟨(h.CD_iff Kn).2 hb.cd, (h.FB_iff V N).2 hb.fb, h.psi_eq.le.trans hb.psi⟩

theorem boundsF_bwd (G : Group I) {c d : NConf K I} (h : NStep c d) {Kn : ℕ} {V : Set K} {N B : ℕ}
    (hV1 : (1 : K) ∈ V) (hN1 : 1 ≤ N) (hb : BoundsF (d.toConfig G) Kn V N B) :
    BoundsF (c.toConfig G) Kn V N B := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq).boundsF_bwd hV1 hN1 hb
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql).boundsF_bwd hV1 hN1 hb
  | junk S ag ag' T hag ε p b => exact ⟨hb.cd, hb.fb, hb.psi⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact ⟨(h.CD_iff Kn).1 hb.cd, (h.FB_iff V N).1 hb.fb, h.psi_eq.ge.trans hb.psi⟩

theorem wf {c d : NConf K I} (h : NStep c d) (hc : c.T.WF) : d.T.WF := by
  cases h with
  | ind => assumption
  | indf => assumption
  | junk => exact hc
  | iso S S' φ hf g ag ag' hag T T' h hT => exact h.wf_fwd hf hT

theorem wf' {c d : NConf K I} (h : NStep c d) (hd : d.T.WF) : c.T.WF := by
  cases h with
  | ind => assumption
  | indf => assumption
  | junk => exact hd
  | iso => assumption

/-- a function with (IND), `RF.AgOcc` and `RF.IsoInv` takes the same value before and after a
move -/
theorem val_eq (R : RF K) (hR : R.IND) (hJ : R.AgOcc) (hS : R.IsoInv) (G : Group I)
    {c d : NConf K I} (h : NStep c d) : d.val R G = c.val R G := by
  rw [← NConf.val_toConfig, ← NConf.val_toConfig]
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact (hR S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).1 hq
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact (hR S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql
  | junk S ag ag' T hag ε p b =>
    cases b
    · exact (hJ S ag ag' T hag ε G p).1.symm
    · exact (hJ S ag ag' T hag ε G p).2.symm
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    cases b
    · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
    · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).2

end NStep

namespace NDeriv

variable {I : Type} [DecidableEq I]

theorem refl (c : NConf K I) : NDeriv c c := Relation.ReflTransGen.refl

theorem trans {a b c : NConf K I} (h₁ : NDeriv a b) (h₂ : NDeriv b c) : NDeriv a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem fwd {c d : NConf K I} (h : NStep c d) : NDeriv c d :=
  Relation.ReflTransGen.single (Or.inl h)

theorem bwd {c d : NConf K I} (h : NStep c d) : NDeriv d c :=
  Relation.ReflTransGen.single (Or.inr h)

theorem symm {c d : NConf K I} (h : NDeriv c d) : NDeriv d c := by
  induction h with
  | refl => exact refl _
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact (bwd hs).trans ih
    · exact (fwd hs).trans ih

theorem bounds (G : Group I) {c d : NConf K I} (h : NDeriv c d) {Kn D : ℕ} {M : K} {B : ℕ}
    (hM1 : 1 ≤ M) (hb : Bounds (c.toConfig G) Kn D M B) : Bounds (d.toConfig G) Kn D M B := by
  induction h with
  | refl => exact hb
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact hs.bounds_fwd G ih
    · exact hs.bounds_bwd G hM1 ih

theorem boundsF (G : Group I) {c d : NConf K I} (h : NDeriv c d) {Kn : ℕ} {V : Set K} {N B : ℕ}
    (hV1 : (1 : K) ∈ V) (hN1 : 1 ≤ N) (hb : BoundsF (c.toConfig G) Kn V N B) :
    BoundsF (d.toConfig G) Kn V N B := by
  induction h with
  | refl => exact hb
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact hs.boundsF_fwd G ih
    · exact hs.boundsF_bwd G hV1 hN1 ih

theorem wf {c d : NConf K I} (h : NDeriv c d) (hc : c.T.WF) : d.T.WF := by
  induction h with
  | refl => exact hc
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact hs.wf ih
    · exact hs.wf' ih

/-- such a function is constant on the orbit -/
theorem val_eq (R : RF K) (hR : R.IND) (hJ : R.AgOcc) (hS : R.IsoInv) (G : Group I)
    {c d : NConf K I} (h : NDeriv c d) : d.val R G = c.val R G := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact (hs.val_eq R hR hJ hS G).trans ih
    · exact (hs.val_eq R hR hJ hS G).symm.trans ih

end NDeriv

/-! ### Orbit values and their maximum -/

section orbit

variable {I : Type} [DecidableEq I]

/-- the values of `B` on the orbit of a configuration -/
def indOrbit (B : RF K) (G : Group I) (c : NConf K I) : Set K :=
  {x | ∃ d, NDeriv c d ∧ x = d.val B G}

theorem self_mem_indOrbit (B : RF K) (G : Group I) (c : NConf K I) : c.val B G ∈ indOrbit B G c :=
  ⟨c, NDeriv.refl c, rfl⟩

theorem NDeriv.indOrbit_subset (B : RF K) (G : Group I) {c d : NConf K I} (h : NDeriv c d) :
    indOrbit B G d ⊆ indOrbit B G c :=
  fun _ ⟨e, he, hx⟩ => ⟨e, h.trans he, hx⟩

theorem NDeriv.indOrbit_eq (B : RF K) (G : Group I) {c d : NConf K I} (h : NDeriv c d) :
    indOrbit B G d = indOrbit B G c :=
  (h.indOrbit_subset B G).antisymm (h.symm.indOrbit_subset B G)

/-- the values of a grid-bounded base on an orbit form a finite set (as `orbitOf_finite`) -/
theorem indOrbit_finite {B : RF ℚ} (hB : GridBounded B) (G : Group I) (c : NConf ℚ I) :
    (indOrbit B G c).Finite := by
  obtain ⟨K, hK⟩ := c.T.exists_CD
  obtain ⟨D, hD0, hD⟩ := c.T.exists_PD
  obtain ⟨M, hM1, hM⟩ := c.T.exists_MB
  have hN0 : (0 : ℚ) < ((D ^ K : ℕ) : ℚ) := by exact_mod_cast pow_pos hD0 K
  have hM0 : (0 : ℚ) ≤ 2 * M ^ K := by
    have := pow_nonneg (show (0 : ℚ) ≤ M by linarith) K; linarith
  set Bd : ℚ := ((c.T.psi : ℚ) + 1) * (2 * M ^ K) with hBd
  set Z : ℤ := ⌈Bd * ((D ^ K : ℕ) : ℚ)⌉ with hZ
  refine ((Finset.Icc (-Z) Z).image fun z : ℤ => (z : ℚ) / ((D ^ K : ℕ) : ℚ)).finite_toSet.subset ?_
  rintro x ⟨d, hd, rfl⟩
  have hb := hd.bounds G hM1 (⟨hK, hD, hM, le_rfl⟩ : Bounds (c.toConfig G) K D M c.T.psi)
  obtain ⟨⟨z, hz⟩, habs⟩ := hB (d.toConfig G) hM1 hb.cd hb.pd hb.mb
  have hpsi : (d.T.psi : ℚ) + 1 ≤ (c.T.psi : ℚ) + 1 := by
    have := hb.psi
    have : (d.T.psi : ℚ) ≤ c.T.psi := by exact_mod_cast this
    linarith
  have habs' : |(d.toConfig G).val B| ≤ Bd :=
    habs.trans (mul_le_mul_of_nonneg_right hpsi hM0)
  have hz' : |(z : ℚ)| ≤ Bd * ((D ^ K : ℕ) : ℚ) := by
    rw [← hz, abs_mul, abs_of_pos hN0, mul_comm]
    exact mul_le_mul_of_nonneg_right habs' hN0.le
  rw [Finset.coe_image]
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_Icc]
    have h1 := (abs_le.1 hz').1
    have h2 := (abs_le.1 hz').2
    have hceil := Int.le_ceil (Bd * ((D ^ K : ℕ) : ℚ))
    constructor
    · have : ((-Z : ℤ) : ℚ) ≤ (z : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : (z : ℚ) ≤ (Z : ℚ) := by linarith
      exact_mod_cast this
  · show (z : ℚ) / ((D ^ K : ℕ) : ℚ) = d.val B G
    rw [← NConf.val_toConfig, ← hz]
    field_simp

/-- the values of a finitely bounded base on an orbit form a finite set, over every ordered field
(as `FinBounded.orbitOf_finite`) -/
theorem FinBounded.indOrbit_finite {B : RF K} (hB : FinBounded B) (G : Group I) (c : NConf K I) :
    (indOrbit B G c).Finite := by
  obtain ⟨Kn, hK⟩ := c.T.exists_CD
  set V : Set K := {x | x ∈ c.T.probs} ∪ {1} with hVdef
  set N : ℕ := max 1 c.T.maxBranch with hNdef
  have hV1 : (1 : K) ∈ V := Or.inr rfl
  have hN1 : 1 ≤ N := le_max_left _ _
  have hF : c.T.FB V N := c.T.FB_probs.mono Set.subset_union_left (le_max_right _ _)
  refine (valSet_finite (c.T.probs.finite_toSet.union (Set.finite_singleton 1)) N Kn c.T.psi).subset ?_
  rintro x ⟨d, hd, rfl⟩
  have hb := hd.boundsF G hV1 hN1 (⟨hK, hF, le_rfl⟩ : BoundsF (c.toConfig G) Kn V N c.T.psi)
  rw [← NConf.val_toConfig]
  exact valSet_mono hb.psi (hB (d.toConfig G) hb.cd hb.fb)

end orbit

/-- every orbit's value set has a greatest element -/
def INDHasMax (B : RF K) : Prop :=
  ∀ {I : Type} [DecidableEq I] (G : Group I) (c : NConf K I), ∃ m, IsGreatest (indOrbit B G c) m

theorem GridBounded.indHasMax {B : RF ℚ} (hB : GridBounded B) : INDHasMax B := by
  intro I _ G c
  have hfin := indOrbit_finite hB G c
  have hne : hfin.toFinset.Nonempty := ⟨_, hfin.mem_toFinset.2 (self_mem_indOrbit B G c)⟩
  refine ⟨hfin.toFinset.max' hne, hfin.mem_toFinset.1 (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ _ (hfin.mem_toFinset.2 hx)

theorem FinBounded.indHasMax {B : RF K} (hB : FinBounded B) : INDHasMax B := by
  intro I _ G c
  have hfin := hB.indOrbit_finite G c
  have hne : hfin.toFinset.Nonempty := ⟨_, hfin.mem_toFinset.2 (self_mem_indOrbit B G c)⟩
  refine ⟨hfin.toFinset.max' hne, hfin.mem_toFinset.1 (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ _ (hfin.mem_toFinset.2 hx)

section max

variable {I : Type} [DecidableEq I]

open Classical in
/-- the greatest orbit value (`0` if there is none) -/
noncomputable def indMax (B : RF K) (G : Group I) (c : NConf K I) : K :=
  if h : ∃ m, IsGreatest (indOrbit B G c) m then h.choose else 0

variable {B : RF K} (G : Group I)

theorem indMax_spec (hmax : INDHasMax B) (c : NConf K I) :
    IsGreatest (indOrbit B G c) (indMax B G c) := by
  unfold indMax
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (hmax G c) h

theorem le_indMax (hmax : INDHasMax B) {c : NConf K I} {x : K} (hx : x ∈ indOrbit B G c) :
    x ≤ indMax B G c :=
  (indMax_spec G hmax c).2 hx

theorem indMax_eq_of_deriv (hmax : INDHasMax B) {c d : NConf K I} (h : NDeriv c d) :
    indMax B G d = indMax B G c := by
  have e := h.indOrbit_eq B G
  exact le_antisymm (le_indMax G hmax (e ▸ (indMax_spec G hmax d).1))
    (le_indMax G hmax (e.symm ▸ (indMax_spec G hmax c).1))

end max

/-! ### The closure -/

namespace RF

/-- the (IND) closure of a base `B`: the greatest value of `B` on the orbit -/
noncomputable def indClosure (B : RF K) : RF K where
  Rb S ag T ε _ G p := indMax B G (NConf.mk S ag T ε p false)
  Rf S ag T ε _ G p := indMax B G (NConf.mk S ag T ε p true)

/-- `B ≤ R` on well-formed trees -/
def LeWF (B R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      B.Rb S ag T ε G p ≤ R.Rb S ag T ε G p ∧ B.Rf S ag T ε G p ≤ R.Rf S ag T ε G p

theorem LeWF.val {B R : RF K} (h : B.LeWF R) {I : Type} [DecidableEq I] (G : Group I)
    (c : NConf K I) (hc : c.T.WF) : c.val B G ≤ c.val R G := by
  rcases c with ⟨S, ag, T, ε, p, b⟩
  cases b
  · exact (h S ag T hc ε G p).1
  · exact (h S ag T hc ε G p).2

theorem LeWF.of_val {B R : RF K}
    (h : ∀ {I : Type} [DecidableEq I] (G : Group I) (c : NConf K I), c.T.WF →
      c.val B G ≤ c.val R G) : B.LeWF R :=
  fun S ag T hT ε _ G p => ⟨h G (NConf.mk S ag T ε p false) hT, h G (NConf.mk S ag T ε p true) hT⟩

theorem LeWF.trans {A B C : RF K} (h₁ : A.LeWF B) (h₂ : B.LeWF C) : A.LeWF C :=
  fun S ag T hT ε _ G p => ⟨(h₁ S ag T hT ε G p).1.trans (h₂ S ag T hT ε G p).1,
    (h₁ S ag T hT ε G p).2.trans (h₂ S ag T hT ε G p).2⟩

variable {B : RF K}

theorem indClosure_val (B : RF K) {I : Type} [DecidableEq I] (G : Group I) (c : NConf K I) :
    c.val B.indClosure G = indMax B G c := by
  rcases c with ⟨S, ag, T, ε, p, b⟩
  cases b <;> rfl

/-- the closure has (IND) -/
theorem indClosure_IND (hmax : INDHasMax B) : B.indClosure.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  exact ⟨fun hq => indMax_eq_of_deriv G hmax
      (NDeriv.fwd (NStep.ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq)),
    fun hq hql => indMax_eq_of_deriv G hmax
      (NDeriv.fwd (NStep.indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql))⟩

/-- the closure ignores the owners of absent labels -/
theorem indClosure_AgOcc (hmax : INDHasMax B) : B.indClosure.AgOcc := by
  intro I O _ S ag ag' T hag ε _ G p
  exact ⟨(indMax_eq_of_deriv G hmax (NDeriv.fwd (NStep.junk S ag ag' T hag ε p false))).symm,
    (indMax_eq_of_deriv G hmax (NDeriv.fwd (NStep.junk S ag ag' T hag ε p true))).symm⟩

/-- the closure is invariant under renaming, hence has (OCon), (Relabel) and (ULI) -/
theorem indClosure_IsoInv (hmax : INDHasMax B) : B.indClosure.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact ⟨indMax_eq_of_deriv G hmax
      (NDeriv.fwd (NStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q false)),
    indMax_eq_of_deriv G hmax
      (NDeriv.fwd (NStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q true))⟩

/-- the closure lies above its base -/
theorem le_indClosure_val (hmax : INDHasMax B) {I : Type} [DecidableEq I] (G : Group I)
    (c : NConf K I) : c.val B G ≤ c.val B.indClosure G := by
  rw [indClosure_val]
  exact le_indMax G hmax (self_mem_indOrbit B G c)

theorem le_indClosure (hmax : INDHasMax B) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    B.Rb S ag T ε G p ≤ B.indClosure.Rb S ag T ε G p ∧
      B.Rf S ag T ε G p ≤ B.indClosure.Rf S ag T ε G p :=
  ⟨le_indClosure_val hmax G (NConf.mk S ag T ε p false),
    le_indClosure_val hmax G (NConf.mk S ag T ε p true)⟩

/-- the closure value is attained on the orbit -/
theorem indClosure_attained (hmax : INDHasMax B) {I : Type} [DecidableEq I] (G : Group I)
    (c : NConf K I) : ∃ d, NDeriv c d ∧ c.val B.indClosure G = d.val B G := by
  rw [indClosure_val]
  exact (indMax_spec G hmax c).1

/-- the closure value is at most any bound of the base on the orbit -/
theorem indClosure_le_of (hmax : INDHasMax B) {I : Type} [DecidableEq I] (G : Group I)
    (c : NConf K I) {x : K} (hx : ∀ d, NDeriv c d → d.val B G ≤ x) : c.val B.indClosure G ≤ x := by
  obtain ⟨d, hd, e⟩ := indClosure_attained hmax G c
  rw [e]
  exact hx d hd

/-- the closure is the least function above its base (on well-formed trees) with (IND),
`RF.AgOcc` and `RF.IsoInv` -/
theorem indClosure_least (hmax : INDHasMax B) (R : RF K) (hN : R.IND) (hJ : R.AgOcc)
    (hS : R.IsoInv) (hle : B.LeWF R) : B.indClosure.LeWF R := by
  refine LeWF.of_val fun G c hc => indClosure_le_of hmax G c fun d hd => ?_
  rw [← hd.val_eq R hN hJ hS G]
  exact hle.val G d (hd.wf hc)

/-- a function with these axioms is its own closure (on well-formed trees) -/
theorem indClosure_eq_self (hmax : INDHasMax B) (hN : B.IND) (hJ : B.AgOcc) (hS : B.IsoInv)
    {I : Type} [DecidableEq I] (G : Group I) (c : NConf K I) (hc : c.T.WF) :
    c.val B.indClosure G = c.val B G :=
  le_antisymm (LeWF.val (indClosure_least hmax B hN hJ hS fun _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    G c hc) (le_indClosure_val hmax G c)

/-- a smaller base has a smaller closure (on well-formed trees) -/
theorem indClosure_mono {B' : RF K} (hmax : INDHasMax B) (hmax' : INDHasMax B') (hle : B.LeWF B') :
    B.indClosure.LeWF B'.indClosure := by
  refine LeWF.of_val fun G c hc => indClosure_le_of hmax G c fun d hd => ?_
  refine (hle.val G d (hd.wf hc)).trans ?_
  rw [indClosure_val]
  exact le_indMax G hmax' ⟨d, hd, rfl⟩

/-- (GSM) transfers: the orbit does not depend on the group -/
theorem indClosure_GSM (hmax : INDHasMax B) (hG : B.GSM) : B.indClosure.GSM := by
  intro I O _ S ag T hT ε _ G G' hGG' p
  have key : ∀ c : NConf K I, c.T.WF → c.val B.indClosure G ≤ c.val B.indClosure G' := by
    intro c hc
    refine indClosure_le_of hmax G c fun d hd => ?_
    refine le_trans ?_ (le_indClosure_val hmax G' d |>.trans
      (le_of_eq (by rw [indClosure_val, indClosure_val, indMax_eq_of_deriv G' hmax hd])))
    rcases d with ⟨S₁, ag₁, T₁, ε₁, p₁, b⟩
    have hT₁ : T₁.WF := hd.wf hc
    cases b
    · exact (hG S₁ ag₁ T₁ hT₁ ε₁ G G' hGG' p₁).1
    · exact (hG S₁ ag₁ T₁ hT₁ ε₁ G G' hGG' p₁).2
  exact ⟨key (NConf.mk S ag T ε p false) hT, key (NConf.mk S ag T ε p true) hT⟩

end RF

/-! ### (IND) merges with a single-action inner node -/



/-- the identity derivation -/
def ctxRefl {S : Sig} {O : Type} {L : GTree S O K → GTree S O K → Type} :
    (t : GTree S O K) → Ctx (SigHom.id S) L t t
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => ctxRefl (child b)
  | .ambiguity κ child => .ambiguity κ fun i => ctxRefl (child i)
  | .chance κ p child => .chance κ p fun i => ctxRefl (child i)

theorem ctxRefl_back {S : Sig} {O : Type} {L : GTree S O K → GTree S O K → Type}
    (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t) :
    ∀ {t : GTree S O K} (q : Path t), (ctxRefl (L := L) t).back bk q = q
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec b) q => congrArg (Path.cons (.dec b)) (ctxRefl_back bk q)
  | .ambiguity _ _, .cons (.amb i) q => congrArg (Path.cons (.amb i)) (ctxRefl_back bk q)
  | .chance _ _ _, .cons (.chn i) q => congrArg (Path.cons (.chn i)) (ctxRefl_back bk q)

theorem ctxRefl_locals {S : Sig} {O : Type} {L : GTree S O K → GTree S O K → Type} :
    ∀ (t : GTree S O K), (ctxRefl (L := L) t).locals = []
  | .outcome _ => rfl
  | .decision y child => by
      simp only [ctxRefl, Ctx.locals]
      exact List.flatMap_eq_nil_iff.2 fun b _ => ctxRefl_locals (child b)
  | .ambiguity κ child => by
      simp only [ctxRefl, Ctx.locals]
      exact List.flatMap_eq_nil_iff.2 fun i _ => ctxRefl_locals (child i)
  | .chance κ p child => by
      simp only [ctxRefl, Ctx.locals]
      exact List.flatMap_eq_nil_iff.2 fun i _ => ctxRefl_locals (child i)

namespace IND1

variable {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}

/-- the label map from the old tree (inner node removed) to the merged tree: the outer label
to the merged label, every other label `some y` to `some (some y)` -/
def ψ (hsub : ∀ a b : S.Act y', a = b) :
    SigHom (S.addLabel (.opt ι)) ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) where
  f := fun x => x.elim none fun y => some (some y)
  e := fun x => match x with
    | none =>
      { toFun := fun a => match a with
          | none => Sum.inl (S.act y').default
          | some i => Sum.inr i
        invFun := fun b => match b with
          | Sum.inl _ => none
          | Sum.inr i => some i
        left_inv := fun a => by cases a <;> rfl
        right_inv := fun b => by
          cases b with
          | inl c => exact congrArg Sum.inl (hsub _ _)
          | inr i => rfl }
    | some _ => Equiv.refl _

theorem ψ_injective (hsub : ∀ a b : S.Act y', a = b) : Function.Injective (ψ (ι := ι) hsub).f := by
  intro x x' e
  cases x <;> cases x' <;> simp_all [ψ]

/-- relabelling a tree without the outer label is a renaming along `ψ` -/
def isoRel (hsub : ∀ a b : S.Act y', a = b) :
    (t : GTree (S.addLabel (.opt ι)) O K) → (∀ z, Occ z t → z ≠ none) →
      TIso (ψ hsub) id t (t.relabel (IND.φ y' ι))
  | .outcome o, _ => .outcome o
  | .decision none _, hF => absurd rfl (hF none Occ.decision_self)
  | .decision (some x) child, hF =>
      @TIso.decision _ _ _ _ _ (ψ hsub) id (some x) child (fun b => (child b).relabel (IND.φ y' ι))
        fun b => isoRel hsub (child b) fun z hz => hF z (Occ.of_step (Step.dec (child := child) b) hz)
  | .ambiguity κ child, hF =>
      .ambiguity κ fun i => isoRel hsub (child i) fun z hz => hF z (Occ.of_step (.amb i) hz)
  | .chance κ p child, hF =>
      .chance κ p fun i => isoRel hsub (child i) fun z hz => hF z (Occ.of_step (.chn i) hz)

theorem isoRel_back (hsub : ∀ a b : S.Act y', a = b) :
    ∀ (t : GTree (S.addLabel (.opt ι)) O K) (hF : ∀ z, Occ z t → z ≠ none)
      (q : Path (t.relabel (IND.φ y' ι))), (isoRel hsub t hF).back q = q.relabelBack (IND.φ y' ι)
  | .outcome _, _, .here => rfl
  | .decision none _, hF, _ => absurd rfl (hF none Occ.decision_self)
  | .decision (some _) _, _, .here => rfl
  | .decision (some _) child, _, .cons (.dec b) q =>
      congrArg (Path.cons (Step.dec (child := child) b)) (isoRel_back hsub (child b) _ q)
  | .ambiguity _ _, _, .here => rfl
  | .ambiguity _ child, _, .cons (.amb i) q =>
      congrArg (Path.cons (.amb i)) (isoRel_back hsub (child i) _ q)
  | .chance _ _ _, _, .here => rfl
  | .chance _ _ child, _, .cons (.chn i) q =>
      congrArg (Path.cons (.chn i)) (isoRel_back hsub (child i) _ q)

/-- the old tree with the inner node of the merge removed -/
def T0 : {T : GTree (S.addLabel (.opt ι)) O K} →
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    Ctx (IND.φ y' ι) (IND y' ι) T T' → GTree (S.addLabel (.opt ι)) O K
  | _, _, .outcome o => .outcome o
  | _, _, .here (.merge child' other) =>
      .decision none fun a => Option.elim a (child' (S.act y').default) other
  | _, _, .decision y h => .decision y fun a => T0 (h a)
  | _, _, .ambiguity κ h => .ambiguity κ fun i => T0 (h i)
  | _, _, .chance κ p h => .chance κ p fun i => T0 (h i)

/-- the local part of `ist` -/
def istLocal (hsub : ∀ a b : S.Act y', a = b) (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
    (b : Option ι.T) → Ctx (SigHom.id (S.addLabel (.opt ι))) Responsibility.IST
      (Option.elim b (.decision (some y') child') other)
      (Option.elim b (child' (S.act y').default) other)
  | none => .here (@Responsibility.IST.dec (S.addLabel (.opt ι)) O _ (some y') hsub child')
  | some i => ctxRefl (other i)

/-- removing the inner node is an (IST) step -/
def ist (hsub : ∀ a b : S.Act y', a = b) : {T : GTree (S.addLabel (.opt ι)) O K} →
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T') → Ctx (SigHom.id _) Responsibility.IST T (T0 h)
  | _, _, .outcome o => .outcome o
  | _, _, .here (.merge child' other) =>
      @Ctx.decision _ _ _ _ (SigHom.id _) Responsibility.IST (none : (S.addLabel (.opt ι)).Y)
        (fun a => Option.elim a (.decision (some y') child') other)
        (fun a => Option.elim a (child' (S.act y').default) other) (istLocal hsub child' other)
  | _, _, .decision y h => .decision y fun b => ist hsub (h b)
  | _, _, .ambiguity κ h => .ambiguity κ fun i => ist hsub (h i)
  | _, _, .chance κ p h => .chance κ p fun i => ist hsub (h i)

/-- no decision node outside the merges carries the outer label -/
def NoNoneDec : {T : GTree (S.addLabel (.opt ι)) O K} →
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    Ctx (IND.φ y' ι) (IND y' ι) T T' → Prop
  | _, _, .outcome _ => True
  | _, _, .here _ => True
  | _, _, .decision y h => y ≠ none ∧ ∀ b, NoNoneDec (h b)
  | _, _, .ambiguity _ h => ∀ i, NoNoneDec (h i)
  | _, _, .chance _ _ h => ∀ i, NoNoneDec (h i)

/-- transport the target of a renaming along an equality -/
def castT {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'} {t : GTree S O K}
    {t₁ t₂ : GTree S' O' K} (e : t₁ = t₂) (h : TIso φ g t t₁) : TIso φ g t t₂ := e ▸ h

/-- the local part of `iso` -/
def isoLocal (hsub : ∀ a b : S.Act y', a = b) (child' : S.Act y' → GTree (S.addLabel (.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (.opt ι)) O K) (hF : IND.Fresh y' ι child' other) :
    (b : (S.act y').T ⊕ ι.T) → TIso (ψ hsub) id
      (Option.elim (SigHom.actBack (ψ (ι := ι) hsub) (y := (none : (S.addLabel (.opt ι)).Y)) b)
        (child' (S.act y').default) other)
      (Sum.elim (fun c => (child' c).relabel (IND.φ y' ι)) (fun i => (other i).relabel (IND.φ y' ι)) b)
  | .inl c => castT (congrArg (fun c => (child' c).relabel (IND.φ y' ι)) (hsub _ c))
      (isoRel hsub (child' (S.act y').default) fun z hz => (hF.1 _ z hz).1)
  | .inr i => isoRel hsub (other i) fun z hz => (hF.2 i z hz).1

/-- the tree without the inner node, renamed, is the merged tree -/
def iso (hsub : ∀ a b : S.Act y', a = b) : {T : GTree (S.addLabel (.opt ι)) O K} →
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} →
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T') → NoNoneDec h → UniqM (IND.M y' ι) T →
      TIso (ψ hsub) id (T0 h) T'
  | _, _, .outcome o, _, _ => .outcome o
  | _, _, .here (.merge child' other), _, hU =>
      @TIso.decision _ _ _ _ _ (ψ hsub) id (none : (S.addLabel (.opt ι)).Y)
        (fun a => Option.elim a (child' (S.act y').default) other)
        (fun j => Sum.elim (fun c => (child' c).relabel (IND.φ y' ι))
          (fun i => (other i).relabel (IND.φ y' ι)) j)
        (isoLocal hsub child' other (IND.fresh_of_uniq hU))
  | _, _, .decision none _, hN, _ => absurd rfl hN.1
  | _, _, .decision (some x) h, hN, hU => by
      refine TIso.decision (φ := ψ hsub) (g := id) (some x) fun b => ?_
      exact iso hsub (h b) (hN.2 b) (hU.step (.dec b))
  | _, _, .ambiguity κ h, hN, hU =>
      .ambiguity κ fun i => iso hsub (h i) (hN i) (hU.step (.amb i))
  | _, _, .chance κ p h, hN, hU =>
      .chance κ p fun i => iso hsub (h i) (hN i) (hU.step (.chn i))

theorem back_eq (hsub : ∀ a b : S.Act y', a = b) : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (hN : NoNoneDec h) (hU : UniqM (IND.M y' ι) T)
    (q : Path T'), (ist hsub h).back Responsibility.IST.bk ((iso hsub h hN hU).back q) =
      h.back IND.bk q
  | _, _, .outcome _, _, _, .here => rfl
  | _, _, .here (.merge child' other), _, _, .here => rfl
  | _, _, .here (.merge child' other), _, hU, .cons (.dec (.inl c)) q => by
      have hc := hsub c (S.act y').default
      subst hc
      exact congrArg (fun r => Path.cons
        (@Step.dec (S.addLabel (.opt ι)) O _ none
          (fun a => Option.elim a (.decision (some y') child') other) (none : Option ι.T))
        (Path.cons (@Step.dec (S.addLabel (.opt ι)) O _ (some y') child' (S.act y').default) r))
        (isoRel_back hsub _ _ q)
  | _, _, .here (.merge child' other), _, hU, .cons (.dec (.inr i)) q =>
      congrArg (Path.cons (@Step.dec (S.addLabel (.opt ι)) O _ none
        (fun a => Option.elim a (.decision (some y') child') other) (some i)))
        ((ctxRefl_back (L := Responsibility.IST) Responsibility.IST.bk
          ((isoRel hsub (other i) fun z hz => ((IND.fresh_of_uniq hU).2 i z hz).1).back q)).trans
          (isoRel_back hsub (other i) _ q))
  | _, _, .decision none _, hN, _, _ => absurd rfl hN.1
  | _, _, .decision (some _) _, _, _, .here => rfl
  | _, _, @Ctx.decision _ _ _ _ _ _ (some x) child _ h, hN, hU, .cons (.dec b) q =>
      congrArg (Path.cons (Step.dec (child := child) b))
        (back_eq hsub (h b) (hN.2 b) (hU.step (.dec b)) q)
  | _, _, .ambiguity _ _, _, _, .here => rfl
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ _ child _ h, hN, hU, .cons (.amb i) q =>
      congrArg (Path.cons (Step.amb (child := child) i))
        (back_eq hsub (h i) (hN i) (hU.step (.amb i)) q)
  | _, _, .chance _ _ _, _, _, .here => rfl
  | _, _, @Ctx.chance _ _ _ _ _ _ _ p child _ h, hN, hU, .cons (.chn i) q =>
      congrArg (Path.cons (Step.chn (p := p) (child := child) i))
        (back_eq hsub (h i) (hN i) (hU.step (.chn i)) q)

/-- the only (IST) steps remove inner nodes -/
theorem ist_locals (hsub : ∀ a b : S.Act y', a = b) : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T'), ∀ l ∈ (ist hsub h).locals, ∀ z ∈ l.2.2.label?,
      z = some y'
  | _, _, .outcome _, l, hl, _, _ => by simp [ist, Ctx.locals] at hl
  | _, _, .here (.merge child' other), l, hl, z, hz => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hl
      cases b with
      | none =>
        simp only [istLocal, Ctx.locals, List.mem_singleton] at hb
        subst hb
        simp only [Responsibility.IST.label?, Option.mem_def, Option.some.injEq] at hz
        exact hz.symm
      | some i =>
        have e : (istLocal hsub child' other (some i)).locals = [] := ctxRefl_locals _
        have hb' : l ∈ ([] : List _) := e ▸ hb
        exact absurd hb' List.not_mem_nil
  | _, _, .decision y h, l, hl, z, hz => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hl
      exact ist_locals hsub (h b) l hb z hz
  | _, _, .ambiguity κ h, l, hl, z, hz => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hl
      exact ist_locals hsub (h i) l hi z hz
  | _, _, .chance κ p h, l, hl, z, hz => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hl
      exact ist_locals hsub (h i) l hi z hz

/-! #### Label counts along a merge -/

theorem cnt_relabel_none : ∀ (t : GTree (S.addLabel (.opt ι)) O K),
    (t.relabel (IND.φ y' ι)).countLabel none = 0
  | .outcome _ => rfl
  | .decision y child => by
      rw [show (GTree.decision y child).relabel (IND.φ y' ι) = GTree.decision (some y)
        (fun b => (child b).relabel (IND.φ y' ι)) from rfl, cnt_decision]
      simp only [reduceCtorEq, ite_false, zero_add]
      exact List.sum_eq_zero fun n hn => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
        exact cnt_relabel_none (child a)
  | .ambiguity κ child => by
      rw [show (GTree.ambiguity κ child).relabel (IND.φ y' ι) = GTree.ambiguity κ
        (fun i => (child i).relabel (IND.φ y' ι)) from rfl, cnt_ambiguity]
      exact List.sum_eq_zero fun n hn => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
        exact cnt_relabel_none (child a)
  | .chance κ p child => by
      rw [show (GTree.chance κ p child).relabel (IND.φ y' ι) = GTree.chance κ p
        (fun i => (child i).relabel (IND.φ y' ι)) from rfl, cnt_chance]
      exact List.sum_eq_zero fun n hn => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
        exact cnt_relabel_none (child a)

theorem cnt_relabel_some (t : GTree (S.addLabel (.opt ι)) O K) (x : Option S.Y) :
    (t.relabel (IND.φ y' ι)).countLabel (some x) = t.countLabel x :=
  TIso.countLabel_eq (φ := IND.φ y' ι) (Option.some_injective _) x (TIso.ofRelabel _ t)

/-- the outer label is used no more often after the merge, and strictly less often if a
decision node outside the merges carries it -/
theorem cnt_none : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T'),
    T'.countLabel none ≤ T.countLabel none ∧ (¬ NoNoneDec h → T'.countLabel none < T.countLabel none)
  | _, _, .outcome _ => ⟨le_rfl, fun h => absurd trivial h⟩
  | _, _, .here (.merge child' other) => by
      refine ⟨?_, fun h => absurd trivial h⟩
      rw [cnt_decision, cnt_decision]
      simp only [ite_true]
      have : (((S.act y').sum ι).elems.map fun j => (Sum.elim (fun c => (child' c).relabel (IND.φ y' ι))
          (fun i => (other i).relabel (IND.φ y' ι)) j).countLabel none).sum = 0 :=
        List.sum_eq_zero fun n hn => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
          cases j <;> exact cnt_relabel_none _
      rw [this]
      omega
  | _, _, @Ctx.decision _ _ _ _ _ _ y child child' h => by
      have ih := fun b => cnt_none (h b)
      have e1 : (GTree.decision ((IND.φ y' ι).f y) child').countLabel none =
          (((S.addLabel (.opt ι)).act y).elems.map fun b => (child' b).countLabel none).sum := by
        rw [cnt_decision, ite_eq_right_of_eq_false _ _ (eq_false (by simp [IND.φ, Sig.addLabelHom])), zero_add]
        rfl
      have e2 : (GTree.decision y child).countLabel none = (if y = none then 1 else 0) +
          (((S.addLabel (.opt ι)).act y).elems.map fun a => (child a).countLabel none).sum :=
        cnt_decision _ _ _
      have hle : (((S.addLabel (.opt ι)).act y).elems.map fun b => (child' b).countLabel none).sum ≤
          (((S.addLabel (.opt ι)).act y).elems.map fun a => (child a).countLabel none).sum :=
        List.sum_le_sum fun b _ => (ih b).1
      rw [e1, e2]
      refine ⟨le_trans hle (Nat.le_add_left _ _), fun hn => ?_⟩
      by_cases hy : y = none
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
        omega
      · have : ∃ b, ¬ NoNoneDec (h b) := by
          by_contra hc
          push Not at hc
          exact hn ⟨hy, hc⟩
        obtain ⟨b, hb⟩ := this
        have := list_sum_lt_sum (l := ((S.addLabel (.opt ι)).act y).elems)
          (f := fun b => (child' b).countLabel none) (g := fun a => (child a).countLabel none)
          (fun b _ => (ih b).1) ⟨b, Ix.mem_elems _ _, (ih b).2 hb⟩
        exact lt_of_lt_of_le this (Nat.le_add_left _ _)
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' h => by
      have ih := fun i => cnt_none (h i)
      rw [cnt_ambiguity, cnt_ambiguity]
      refine ⟨List.sum_le_sum fun i _ => (ih i).1, fun hn => ?_⟩
      have : ∃ i, ¬ NoNoneDec (h i) := by
        by_contra hc
        push Not at hc
        exact hn hc
      obtain ⟨i, hi⟩ := this
      exact list_sum_lt_sum (fun i _ => (ih i).1) ⟨i, Ix.mem_elems _ _, (ih i).2 hi⟩
  | _, _, @Ctx.chance _ _ _ _ _ _ κ p child child' h => by
      have ih := fun i => cnt_none (h i)
      rw [cnt_chance, cnt_chance]
      refine ⟨List.sum_le_sum fun i _ => (ih i).1, fun hn => ?_⟩
      have : ∃ i, ¬ NoNoneDec (h i) := by
        by_contra hc
        push Not at hc
        exact hn hc
      obtain ⟨i, hi⟩ := this
      exact list_sum_lt_sum (fun i _ => (ih i).1) ⟨i, Ix.mem_elems _ _, (ih i).2 hi⟩

theorem noNoneDec_of_count {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (c1 : T.countLabel none = 1)
    (c3 : T'.countLabel none = 1) : NoNoneDec h := by
  by_contra hn
  have := (cnt_none h).2 hn
  omega

/-- every other label is used equally often before and after the merge -/
theorem cnt_other (x : Option S.Y) (hx1 : x ≠ none) (hx2 : x ≠ some y') :
    ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (_ : Ctx (IND.φ y' ι) (IND y' ι) T T'), T'.countLabel (some x) = T.countLabel x
  | _, _, .outcome _ => rfl
  | _, _, .here (.merge child' other) => by
      rw [cnt_decision, cnt_decision]
      simp only [reduceCtorEq, ite_false, zero_add, Ne.symm hx1, Ix.elems, List.map_append,
        List.map_map, List.sum_append, List.map_cons, List.sum_cons]
      show ((S.act y').elems.map fun c => ((child' c).relabel (IND.φ y' ι)).countLabel (some x)).sum +
          (ι.elems.map fun i => ((other i).relabel (IND.φ y' ι)).countLabel (some x)).sum =
        (GTree.decision (S := S.addLabel (.opt ι)) (some y') child').countLabel x +
          (ι.elems.map fun i => (other i).countLabel x).sum
      rw [cnt_decision]
      simp only [cnt_relabel_some, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hx2)), zero_add]
  | _, _, @Ctx.decision _ _ _ _ _ _ y child child' h => by
      rw [cnt_decision, cnt_decision]
      congr 1
      · by_cases e : y = x
        · subst e; simp [IND.φ, Sig.addLabelHom]
        · have e' : (IND.φ y' ι).f y ≠ some x := fun e' => e (Option.some_injective _ e')
          simp only [e, e', ite_false]
      · exact congrArg List.sum (List.map_congr_left fun b _ => cnt_other x hx1 hx2 (h b))
  | _, _, .ambiguity _ h => by
      rw [cnt_ambiguity, cnt_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => cnt_other x hx1 hx2 (h i))
  | _, _, .chance _ _ h => by
      rw [cnt_chance, cnt_chance]
      exact congrArg List.sum (List.map_congr_left fun i _ => cnt_other x hx1 hx2 (h i))

/-! #### The invariant: at most one complete-information label with more than one action -/

theorem sub_of_len_one {κ : Ix} (h : κ.elems.length = 1) : ∀ a b : κ.T, a = b := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
  intro a b
  have ha := Ix.mem_elems κ a
  have hb := Ix.mem_elems κ b
  rw [hx, List.mem_singleton] at ha hb
  rw [ha, hb]

theorem len_opt (κ : Ix) : (Ix.opt κ).elems.length = κ.elems.length + 1 := by
  simp [Ix.elems]

theorem len_sum (κ κ' : Ix) : (Ix.sum κ κ').elems.length = κ.elems.length + κ'.elems.length := by
  simp [Ix.elems]

end IND1

/-- at most one complete-information label has more than one action, and none has more than
two -/
def SAInv {S : Sig} {O : Type} (T : GTree S O K) : Prop :=
  (∀ y, T.countLabel y = 1 → (S.act y).elems.length ≤ 2) ∧
    ∀ y z, T.countLabel y = 1 → T.countLabel z = 1 → 2 ≤ (S.act y).elems.length →
      2 ≤ (S.act z).elems.length → y = z

namespace IND1

variable {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}
  {T : GTree (S.addLabel (.opt ι)) O K}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}

theorem len1_of_inv (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (hI : SAInv T) : (S.act y').elems.length = 1 := by
  have h1 := Ix.one_le_length (S.act y')
  by_contra hne
  have e := hI.2 none (some y') c1 c2 (by
    show 2 ≤ (Ix.opt ι).elems.length
    rw [len_opt]; have := Ix.one_le_length ι; omega) (by
    show 2 ≤ (S.act y').elems.length
    omega)
  exact absurd e (by simp)

theorem len1_of_inv' (c3 : T'.countLabel none = 1) (hI : SAInv T') :
    (S.act y').elems.length = 1 := by
  have h := hI.1 none c3
  have h1 := Ix.one_le_length (S.act y')
  have h2 := Ix.one_le_length ι
  change (Ix.sum (S.act y') ι).elems.length ≤ 2 at h
  rw [len_sum] at h
  omega

theorem inv_fwd (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (c1 : T.countLabel none = 1)
    (c2 : T.countLabel (some y') = 1) (c3 : T'.countLabel none = 1)
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    (hI : SAInv T) : SAInv T' := by
  have hl := len1_of_inv c1 c2 hI
  have hnone : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none = Ix.sum (S.act y') ι := rfl
  -- the labels of `T'` used once and their counterparts in `T`
  have key : ∀ z, T'.countLabel z = 1 → z = none ∨ ∃ x, z = some (some x) ∧ x ≠ y' ∧
      T.countLabel (some x) = 1 := by
    intro z hz
    rcases z with _ | _ | x
    · exact Or.inl rfl
    · rw [c4] at hz; exact absurd hz (by decide)
    · by_cases hx : x = y'
      · subst hx; rw [c5] at hz; exact absurd hz (by decide)
      · refine Or.inr ⟨x, rfl, hx, ?_⟩
        rw [← cnt_other (some x) (by simp) (by simpa using hx) h]
        exact hz
  have lnone : (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none).elems.length =
      ((S.addLabel (.opt ι)).act none).elems.length := by
    rw [hnone, len_sum, hl]
    show 1 + ι.elems.length = (Ix.opt ι).elems.length
    rw [len_opt]; omega
  refine ⟨fun z hz => ?_, fun z w hz hw hz2 hw2 => ?_⟩
  · rcases key z hz with rfl | ⟨x, rfl, -, hx⟩
    · rw [lnone]; exact hI.1 none c1
    · exact hI.1 (some x) hx
  · rcases key z hz with rfl | ⟨x, rfl, -, hx⟩ <;> rcases key w hw with rfl | ⟨x', rfl, -, hx'⟩
    · rfl
    · rw [lnone] at hz2
      exact absurd (hI.2 none (some x') c1 hx' hz2 hw2) (by simp)
    · rw [lnone] at hw2
      exact absurd (hI.2 (some x) none hx c1 hz2 hw2) (by simp)
    · have := hI.2 (some x) (some x') hx hx' hz2 hw2
      rw [Option.some_injective _ this]

theorem inv_bwd (h : Ctx (IND.φ y' ι) (IND y' ι) T T')
    (c3 : T'.countLabel none = 1) (hI : SAInv T') : SAInv T := by
  have hl := len1_of_inv' c3 hI
  have hnone : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none = Ix.sum (S.act y') ι := rfl
  have lnone : (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none).elems.length =
      ((S.addLabel (.opt ι)).act none).elems.length := by
    rw [hnone, len_sum, hl]
    show 1 + ι.elems.length = (Ix.opt ι).elems.length
    rw [len_opt]; omega
  have key : ∀ x, T.countLabel x = 1 → 2 ≤ ((S.addLabel (.opt ι)).act x).elems.length →
      x = none ∨ ∃ v, x = some v ∧ T'.countLabel (some (some v)) = 1 := by
    intro x hx hx2
    rcases x with _ | v
    · exact Or.inl rfl
    · by_cases hv : v = y'
      · subst hv
        change 2 ≤ (S.act v).elems.length at hx2
        omega
      · refine Or.inr ⟨v, rfl, ?_⟩
        rw [cnt_other (some v) (by simp) (by simpa using hv) h]
        exact hx
  refine ⟨fun x hx => ?_, fun x w hx hw hx2 hw2 => ?_⟩
  · rcases x with _ | v
    · rw [← lnone]; exact hI.1 none c3
    · by_cases hv : v = y'
      · subst hv
        change (S.act v).elems.length ≤ 2
        omega
      · have := hI.1 (some (some v)) (by rw [cnt_other (some v) (by simp) (by simpa using hv) h]; exact hx)
        exact this
  · rcases key x hx hx2 with rfl | ⟨v, rfl, hv⟩ <;> rcases key w hw hw2 with rfl | ⟨v', rfl, hv'⟩
    · rfl
    · rw [← lnone] at hx2
      exact absurd (hI.2 none (some (some v')) c3 hv' hx2 hw2) (by simp)
    · rw [← lnone] at hw2
      exact absurd (hI.2 (some (some v)) none hv c3 hx2 hw2) (by simp)
    · have := hI.2 (some (some v)) (some (some v')) hv hv' hx2 hw2
      simp only [Option.some.injEq] at this
      rw [this]

end IND1


section sainv_tiso
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem occ_of_count {S : Sig} {O : Type} {y : S.Y} {T : GTree S O K} (h : T.countLabel y = 1) :
    Occ y T :=
  (occ_iff_countLabel_ne_zero y T).2 (by rw [h]; exact one_ne_zero)

theorem SAInv.of_tiso_fwd {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t')
    (hf : Function.Injective φ.f) (hI : SAInv t) : SAInv t' := by
  have key : ∀ z, t'.countLabel z = 1 → ∃ y, φ.f y = z ∧ t.countLabel y = 1 ∧
      (S'.act z).elems.length = (S.act y).elems.length := by
    intro z hz
    obtain ⟨y, rfl, -⟩ := h.occ_of (occ_of_count hz)
    exact ⟨y, rfl, (TIso.countLabel_eq hf y h).symm.trans hz,
      Ix.length_elems_equiv (φ.e y).symm⟩
  refine ⟨fun z hz => ?_, fun z w hz hw hz2 hw2 => ?_⟩
  · obtain ⟨y, rfl, hy, hl⟩ := key z hz
    rw [hl]; exact hI.1 y hy
  · obtain ⟨y, rfl, hy, hl⟩ := key z hz
    obtain ⟨v, rfl, hv, hl'⟩ := key w hw
    rw [hl] at hz2; rw [hl'] at hw2
    rw [hI.2 y v hy hv hz2 hw2]

theorem SAInv.of_tiso_bwd {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t')
    (hf : Function.Injective φ.f) (hI : SAInv t') : SAInv t := by
  have key : ∀ y, t.countLabel y = 1 → t'.countLabel (φ.f y) = 1 ∧
      (S'.act (φ.f y)).elems.length = (S.act y).elems.length := fun y hy =>
    ⟨(TIso.countLabel_eq hf y h).trans hy, Ix.length_elems_equiv (φ.e y).symm⟩
  refine ⟨fun y hy => ?_, fun y v hy hv hy2 hv2 => ?_⟩
  · rw [← (key y hy).2]; exact hI.1 _ (key y hy).1
  · refine hf (hI.2 _ _ (key y hy).1 (key v hv).1 ?_ ?_)
    · rw [(key y hy).2]; exact hy2
    · rw [(key v hv).2]; exact hv2

end sainv_tiso

/-! #### Variant 6h and odrspuw.t are invariant under merges with a single-action inner node -/

namespace RF

/-- (IND) for backward responsibility, restricted to merges whose inner node has one action -/
def INDb1 (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (y' : S.Y) (ι : Ix) (ag : Option S.Y → I)
    {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}, T.WF → T'.WF →
    ∀ (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I),
    ag none = ag (some y') → T.countLabel none = 1 → T.countLabel (some y') = 1 →
    T'.countLabel none = 1 → T'.countLabel (some none) = 0 → T'.countLabel (some (some y')) = 0 →
    (∀ a b : S.Act y', a = b) → ∀ q : Path T', q.subtree.isOutcome = true →
      R.Rb _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q =
        R.Rb _ ag T ε G (h.back IND.bk q)

end RF

/-- variant 6h: such a merge is an (IST) step followed by a renaming -/
theorem odrspuw_INDb1 : (odrspuw (ownerInfos K)).INDb1 := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G _ c1 c2 c3 c4 c5 hsub q hq
  have hN := IND1.noNoneDec_of_count h c1 c3
  have hU : UniqM (IND.M y' ι) T := IND.uniqM c1 c2
  have hf := IND1.ψ_injective (ι := ι) hsub
  have hT0 : (IND1.T0 h).WF := TIso.wf_of hf (IND1.iso hsub h hN hU) hT'
  have e1 : Rb_odrspuw ownerInfo (fun z : Option (Option S.Y) => z.elim (ag none) ag) G ε T' q =
      Rb_odrspuw ownerInfo ag G ε (IND1.T0 h) ((IND1.iso hsub h hN hU).back q) :=
    TIso.Rb_odrspuw_eq G hf (fun y => by cases y <;> rfl) (fun _ => Iff.rfl) (IND1.iso hsub h hN hU) q
  have hq0 : ((IND1.iso hsub h hN hU).back q).subtree.isOutcome = true := by
    rw [← ((IND1.iso hsub h hN hU).atPos q).isOutcome_eq]; exact hq
  have cond : ∀ l ∈ (IND1.ist hsub h).locals, ∀ y ∈ l.2.2.label?, (IND1.T0 h).countLabel y = 0 := by
    intro l hl y hy
    rw [IND1.ist_locals hsub h l hl y hy, ← TIso.countLabel_eq hf (some y') (IND1.iso hsub h hN hU)]
    exact c5
  have e2 := (odrspuw_IST _ ag hT hT0 (IND1.ist hsub h) ε G cond ((IND1.iso hsub h hN hU).back q)).1 hq0
  show Rb_odrspuw ownerInfo (fun z : Option (Option S.Y) => z.elim (ag none) ag) G ε T' q =
    Rb_odrspuw ownerInfo ag G ε T (h.back IND.bk q)
  rw [e1, ← IND1.back_eq hsub h hN hU q]
  exact e2

/-- variant 6h depends on the assignment only through membership at occurring labels -/
theorem odrspuw_occOnly : (odrspuw (ownerInfos K)).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have h := TIso.restrictTo T.decLabels T fun _ hz => hz
  have hf : Function.Injective (S.restrictHom T.decLabels).f := Subtype.val_injective
  have k := odrspuw_ownOnly (S.restrict T.decLabels) (ag ∘ Subtype.val) (ag' ∘ Subtype.val)
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' (fun y => hm y.1 y.2) (h.back p)
  refine ⟨?_, ?_⟩
  · show Rb_odrspuw ownerInfo ag G ε T p = Rb_odrspuw ownerInfo ag' G' ε T p
    rw [h.Rb_odrspuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rb_odrspuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.1
  · show Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p
    rw [h.Rf_odrsuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rf_odrsuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.2

theorem odrspuw_t_agOcc : (odrspuw_t K).AgOcc := RF.atomClosure_agOcc _ odrspuw_occOnly

namespace RF

open INDnest in
/-- the atom closure keeps `INDb1` (the proof of `atomClosure_IND`, backward part) -/
theorem atomClosure_INDb1 (R : RF K) (hO : R.OccOnly) (hR : R.INDb1) : R.atomClosure.INDb1 := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 hsub q hq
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
    obtain ⟨hsub', hcl⟩ := mem_atomSets.1 hM
    refine mem_atomSets.2 ⟨fun z hz => ?_, fun pr hpr he => ?_⟩
    · exact mem_labelsOf.2 ((hag'g z).symm ▸ mem_labelsOf.1 (hsub' ((memA M z).1 hz)))
    · rcases pr with ⟨u, v⟩
      rw [memA, memA]
      exact hcl _ (hF'.2 u v hpr) ((hag'g u).symm.trans (he.trans (hag'g v)))
  have inB : ∀ M' ∈ atomSets ag' T' G, preB M' ∈ atomSets ag T G := by
    intro M' hM'
    obtain ⟨hsub', hcl⟩ := mem_atomSets.1 hM'
    refine mem_atomSets.2 ⟨fun x hx => ?_, fun pr hpr he => ?_⟩
    · exact mem_labelsOf.2 ((hag'h x) ▸ mem_labelsOf.1 (hsub' ((memB M' x).1 hx)))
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
      R.Rb _ (agFict ag' M') T' ε {none} q = R.Rb _ (agFict ag M) T ε {none} (h.back IND.bk q) := by
    intro M hM M' hM'
    have e := hR S y' ι (agFict ag M) hT hT' h ε {none} (hy M hM) c1 c2 c3 c4 c5 hsub q hq
    have o := hO _ (agFict ag' M')
      (fun z : Option (Option S.Y) => z.elim (agFict (S := S.addLabel (.opt ι)) ag M none)
        (agFict (S := S.addLabel (.opt ι)) ag M)) T' ε {none} {none}
      (fun z hz => (agFict_mem_iff ag' M' z).trans ((hM' z hz).trans (elim_mem M z).symm)) q
    exact o.1.trans e
  have keyA : ∀ M ∈ atomSets ag T G, ∀ z ∈ T'.decLabels, z ∈ preA M ↔ gB z ∈ M :=
    fun M _ z _ => memA M z
  have keyB : ∀ M' : Finset (Option (Option S.Y)), ∀ z ∈ T'.decLabels, z ∈ M' ↔ gB z ∈ preB M' :=
    fun M' z hz => by rw [memB, hgh z hz]
  refine le_antisymm ?_ ?_
  · refine R.atomClosure_Rb_le (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε
      fun M' hM' => ?_
    rw [key _ (inB M' hM') M' (keyB M')]
    exact R.le_atomClosure_Rb (S := S.addLabel (.opt ι)) ag T ε (inB M' hM') _
  · refine R.atomClosure_Rb_le (S := S.addLabel (.opt ι)) ag T ε fun M hM => ?_
    rw [← key M hM (preA M) (keyA M hM)]
    exact R.le_atomClosure_Rb (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) ag' T' ε
      (inA M hM) q

end RF

/-- odrspuw.t is invariant under (IND) merges whose inner node has a single action -/
theorem odrspuw_t_INDb1 : (odrspuw_t K).INDb1 := RF.atomClosure_INDb1 _ odrspuw_occOnly odrspuw_INDb1

/-! ### The candidate: the (IND) closure of odrspuw.t -/

/-- odrspuw.t is grid-bounded: each value is one of variant 6h's values -/
theorem odrspuw_t_gridBounded : GridBounded (odrspuw_t ℚ) := by
  intro c K D M hM hK hD hMB
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · obtain ⟨N, -, e⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun N => (odrspuw (ownerInfos ℚ)).Rb S (agFict ag N) T ε {none} p)
    have h := odrspuw_gridBounded (Config.mk S (agFict ag N) T ε {none} p false) hM hK hD hMB
    have e' : (Config.mk S ag T ε G p false).val (odrspuw_t ℚ) =
        (Config.mk S (agFict ag N) T ε {none} p false).val (odrspuw (ownerInfos ℚ)) := e
    rw [e']
    exact h
  · obtain ⟨N, -, e⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun N => (odrspuw (ownerInfos ℚ)).Rf S (agFict ag N) T ε {none} p)
    have h := odrspuw_gridBounded (Config.mk S (agFict ag N) T ε {none} p true) hM hK hD hMB
    have e' : (Config.mk S ag T ε G p true).val (odrspuw_t ℚ) =
        (Config.mk S (agFict ag N) T ε {none} p true).val (odrspuw (ownerInfos ℚ)) := e
    rw [e']
    exact h

/-- the atom closure of a finitely bounded base is finitely bounded: each value is one of the
base's values on the same tree -/
theorem FinBounded.atomClosure {B : RF K} (hB : FinBounded B) : FinBounded B.atomClosure := by
  intro c Kn N V hK hF
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · obtain ⟨M, -, e⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => B.Rb S (agFict ag M) T ε {none} p)
    have e' : (Config.mk S ag T ε G p false).val B.atomClosure =
        (Config.mk S (agFict ag M) T ε {none} p false).val B := e
    rw [e']
    exact hB _ hK hF
  · obtain ⟨M, -, e⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => B.Rf S (agFict ag M) T ε {none} p)
    have e' : (Config.mk S ag T ε G p true).val B.atomClosure =
        (Config.mk S (agFict ag M) T ε {none} p true).val B := e
    rw [e']
    exact hB _ hK hF

/-- odrspuw.t is finitely bounded, over every ordered field -/
theorem odrspuw_t_finBounded : FinBounded (odrspuw_t K) := odrspuw_finBounded.atomClosure

theorem odrspuw_t_indHasMax : INDHasMax (odrspuw_t K) := odrspuw_t_finBounded.indHasMax

/-- the candidate: the maximum of odrspuw.t over the (IND) orbit -/
noncomputable def odrspuw_tm (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrspuw_t K).indClosure

theorem odrspuw_t_le_odrspuw_tm {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrspuw_t K).Rb S ag T ε G p ≤ (odrspuw_tm K).Rb S ag T ε G p ∧ (odrspuw_t K).Rf S ag T ε G p ≤ (odrspuw_tm K).Rf S ag T ε G p :=
  RF.le_indClosure odrspuw_t_indHasMax S ag T ε G p

theorem odrspuw_t_leWF_odrsuw_t : (odrspuw_t K).LeWF (odrsuw_t K) :=
  fun S ag T _ ε _ G p => ⟨odrspuw_t_Rb_le_odrsuw_t S ag T ε G p, (odrspuw_t_Rf_eq_odrsuw_t S ag T ε G p).le⟩

/-- odrsuw.t has (IND) and lies above odrspuw.t, so it lies above the candidate -/
theorem odrspuw_tm_le_odrsuw_t : (odrspuw_tm K).LeWF (odrsuw_t K) :=
  RF.indClosure_least odrspuw_t_indHasMax (odrsuw_t K) odrsuw_t_IND odrsuw_t_agOcc odrsuw_t_IsoInv odrspuw_t_leWF_odrsuw_t

theorem odrspuw_tm_IND : (odrspuw_tm K).IND := RF.indClosure_IND odrspuw_t_indHasMax

theorem odrspuw_tm_GSM : (odrspuw_tm K).GSM := RF.indClosure_GSM odrspuw_t_indHasMax odrspuw_t_GSM

/-- the candidate is the least function above odrspuw.t with (IND), `RF.AgOcc` and `RF.IsoInv`
(on well-formed trees) -/
theorem odrspuw_tm_least (R : RF K) (hN : R.IND) (hJ : R.AgOcc) (hS : R.IsoInv) (hle : (odrspuw_t K).LeWF R) :
    (odrspuw_tm K).LeWF R :=
  RF.indClosure_least odrspuw_t_indHasMax R hN hJ hS hle

theorem odrspuw_tm_AgOcc : (odrspuw_tm K).AgOcc := RF.indClosure_AgOcc odrspuw_t_indHasMax

theorem odrspuw_tm_IsoInv : (odrspuw_tm K).IsoInv := RF.indClosure_IsoInv odrspuw_t_indHasMax
theorem odrspuw_tm_OCon : (odrspuw_tm K).OCon := odrspuw_tm_IsoInv.OCon
theorem odrspuw_tm_Relabel : (odrspuw_tm K).Relabel := odrspuw_tm_IsoInv.Relabel
theorem odrspuw_tm_ULI : (odrspuw_tm K).ULI := odrspuw_tm_IsoInv.ULI

section sandwich
variable {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {T : GTree S O K} (hT : T.WF)
  {ε : Event O} [DecidablePred ε] {G : Group I} {p : Path T}
include hT

/-- where odrspuw.t and odrsuw.t agree, the candidate agrees with both (backward) -/
theorem odrspuw_tm_Rb_eq_of {v : K} (h1 : (odrspuw_t K).Rb S ag T ε G p = v) (h2 : (odrsuw_t K).Rb S ag T ε G p = v) :
    (odrspuw_tm K).Rb S ag T ε G p = v :=
  le_antisymm (h2 ▸ (odrspuw_tm_le_odrsuw_t S ag T hT ε G p).1) (h1 ▸ (odrspuw_t_le_odrspuw_tm S ag T ε G p).1)

theorem odrspuw_tm_Rf_eq_of {v : K} (h1 : (odrspuw_t K).Rf S ag T ε G p = v) (h2 : (odrsuw_t K).Rf S ag T ε G p = v) :
    (odrspuw_tm K).Rf S ag T ε G p = v :=
  le_antisymm (h2 ▸ (odrspuw_tm_le_odrsuw_t S ag T hT ε G p).2) (h1 ▸ (odrspuw_t_le_odrspuw_tm S ag T ε G p).2)

/-- forward responsibility is odrsuw.t's (and odrspuw.t's) -/
theorem odrspuw_tm_Rf_eq : (odrspuw_tm K).Rf S ag T ε G p = (odrsuw_t K).Rf S ag T ε G p :=
  odrspuw_tm_Rf_eq_of hT (odrspuw_t_Rf_eq_odrsuw_t S ag T ε G p) rfl

/-- under complete information for the group, backward responsibility is odrsuw.t's -/
theorem odrspuw_tm_Rb_eq_odrsuw_t_of_complete (hc : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) :
    (odrspuw_tm K).Rb S ag T ε G p = (odrsuw_t K).Rb S ag T ε G p :=
  odrspuw_tm_Rb_eq_of hT (odrspuw_t_Rb_eq_odrsuw_t_of_complete S ag T ε G p hT hc) rfl

end sandwich

theorem odrspuw_t_Rb_nonneg {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) : 0 ≤ (odrspuw_t K).Rb S ag T ε G p :=
  (Rb_odrspuw_nonneg ownerInfo ag G ε p).trans (odrspuw_le_odrspuw_t S ag T ε G p).1

/-- (NSR) version (b): odrsuw.t charges `0` and the candidate lies between `0` and odrsuw.t -/
theorem odrspuw_tm_NSRdom : (odrspuw_tm K).NSRdom := by
  intro I O _ S ag T hT ε _ G hc σ q hq hf hd
  refine le_antisymm ?_ ((odrspuw_t_Rb_nonneg S ag T ε G q).trans (odrspuw_t_le_odrspuw_tm S ag T ε G q).1)
  have := (odrspuw_tm_le_odrsuw_t S ag T hT ε G q).1
  rwa [odrsuw_t_NSRdom S ag T hT ε G hc σ q hq hf hd] at this

/-! ### The example axioms -/

open Examples in
theorem MinProb_wf01 : (MinProb.T 0 1).WF := by decide +kernel

open Examples in
theorem odrspuw_tm_Norm : (odrspuw_tm ℚ).Norm := by
  obtain ⟨a1, a2, a3⟩ := odrspuw_t_Norm
  obtain ⟨b1, b2, b3⟩ := odrsuw_t_Norm
  exact ⟨odrspuw_tm_Rf_eq_of MinProb_wf01 a1 b1, odrspuw_tm_Rb_eq_of MinProb_wf01 a2 b2,
    odrspuw_tm_Rb_eq_of MinProb_wf01 a3 b3⟩

open Examples in
theorem odrspuw_tm_NWT : (odrspuw_tm ℚ).NWT := odrspuw_tm_Rf_eq_of Shoot.wf odrspuw_t_NWT odrsuw_t_NWT
open Examples in
theorem odrspuw_tm_NUT : (odrspuw_tm ℚ).NUT := odrspuw_tm_Rf_eq_of Shoot.wf odrspuw_t_NUT odrsuw_t_NUT
open Examples in
theorem odrspuw_tm_NFT : (odrspuw_tm ℚ).NFT := odrspuw_tm_Rf_eq_of Throw.wf odrspuw_t_NFT odrsuw_t_NFT
open Examples in
theorem odrspuw_tm_NUD : (odrspuw_tm ℚ).NUD := odrspuw_tm_Rf_eq_of Throw.wf odrspuw_t_NUD odrsuw_t_NUD
open Examples in
theorem odrspuw_tm_UFR : (odrspuw_tm ℚ).UFR := odrspuw_tm_Rb_eq_of Shoot.wf odrspuw_t_UFR odrsuw_t_UFR
open Examples in
theorem odrspuw_tm_MFR : (odrspuw_tm ℚ).MFR := odrspuw_tm_Rb_eq_of Throw.wf odrspuw_t_MFR odrsuw_t_MFR
open Examples in
theorem odrspuw_tm_CFR : (odrspuw_tm ℚ).CFR := odrspuw_tm_Rb_eq_of Shoot.wf odrspuw_t_CFR odrsuw_t_CFR

theorem odrspuw_tm_examples :
    (odrspuw_tm ℚ).Norm ∧ (odrspuw_tm ℚ).NWT ∧ (odrspuw_tm ℚ).NUT ∧ (odrspuw_tm ℚ).NFT ∧ (odrspuw_tm ℚ).NUD ∧ (odrspuw_tm ℚ).UFR ∧ (odrspuw_tm ℚ).MFR ∧
      (odrspuw_tm ℚ).CFR :=
  ⟨odrspuw_tm_Norm, odrspuw_tm_NWT, odrspuw_tm_NUT, odrspuw_tm_NFT, odrspuw_tm_NUD, odrspuw_tm_UFR, odrspuw_tm_MFR, odrspuw_tm_CFR⟩

/-! ### (JFR): the orbit of Rock throwing -/

/-- along the orbit of a well-formed tree in which at most one complete-information label has
more than one action (and none more than two), every merge or split has a single-action inner
node, so odrspuw.t is constant on the orbit -/
theorem odrspuw_t_orbit_const {I : Type} [DecidableEq I] (G : Group I) (c : NConf ℚ I) (hc : c.T.WF)
    (hI : SAInv c.T) :
    ∀ d, NDeriv c d → d.T.WF ∧ SAInv d.T ∧ d.val (odrspuw_t ℚ) G = c.val (odrspuw_t ℚ) G := by
  intro d hd
  induction hd with
  | refl => exact ⟨hc, hI, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hw, hi, hv⟩ := ih
    rcases hs with hs | hs
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (IND1.len1_of_inv c1 c2 hi)
        refine ⟨hT', IND1.inv_fwd h c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT', IND1.inv_fwd h c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact (odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1.symm
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2.symm
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨h.wf_fwd hf hT, SAInv.of_tiso_fwd h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (IND1.len1_of_inv' c3 hi)
        refine ⟨hT, IND1.inv_bwd h c3 hi, ?_⟩
        rw [← hv]
        exact (odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq).symm
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT, IND1.inv_bwd h c3 hi, ?_⟩
        rw [← hv]
        exact ((odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql).symm
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨hT, SAInv.of_tiso_bwd h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1.symm
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2.symm

open Examples in
theorem Throw_SAInv : SAInv Throw.T := by
  unfold SAInv
  decide +kernel

open Examples in
/-- (JFR): in Rock throwing the pair has `1`: odrspuw.t charges `1` and is constant on the
orbit of the tree -/
theorem odrspuw_tm_JFR : (odrspuw_tm ℚ).JFR := by
  let c0 : NConf ℚ (Fin 2) := NConf.mk Throw.Sg Throw.ag Throw.T Throw.ε Throw.v6 false
  refine le_antisymm ?_ ?_
  · refine RF.indClosure_le_of odrspuw_t_indHasMax Throw.Gij c0 fun d hd => ?_
    rw [(odrspuw_t_orbit_const Throw.Gij c0 Throw.wf Throw_SAInv d hd).2.2]
    exact Throw.odrspuw_t_throw_pair.le
  · have := (odrspuw_t_le_odrspuw_tm Throw.Sg Throw.ag Throw.T Throw.ε Throw.Gij Throw.v6).1
    rw [Throw.odrspuw_t_throw_pair] at this
    exact this

/-! ### Renaming members: (Anon) and (IGC⁻) -/

namespace NConf

/-- the configuration with the owners mapped along `m` -/
def mapAg {I I' : Type} (m : I → I') (c : NConf K I) : NConf K I' :=
  NConf.mk c.S (m ∘ c.ag) c.T c.ε c.p c.fwd

end NConf

/-- `d` differs from `c` at most in the owners of absent labels -/
def JEq {I : Type} (c d : NConf K I) : Prop :=
  ∃ (O : Type) (S : Sig) (ag ag' : OwnerMap S I) (T : GTree S O K) (ε : Event O) (_ : DecidablePred ε)
    (p : Path T) (b : Bool), c = NConf.mk S ag T ε p b ∧ d = NConf.mk S ag' T ε p b ∧
      ∀ y, Occ y T → ag y = ag' y

theorem JEq.val_eq {I : Type} [DecidableEq I] {B : RF K} (hJ : B.AgOcc) (G : Group I)
    {c d : NConf K I} (h : JEq c d) : d.val B G = c.val B G := by
  obtain ⟨O, S, ag, ag', T, ε, _, p, b, rfl, rfl, h⟩ := h
  cases b
  · exact (hJ S ag ag' T h ε G p).1.symm
  · exact (hJ S ag ag' T h ε G p).2.symm

/-- the members' map `m` does not identify the owners of two nested decision nodes with
different owners -/
def Compat {I I' : Type} (m : I → I') (c : NConf K I) : Prop :=
  ∀ pr ∈ c.T.nestPairs, m (c.ag pr.1) = m (c.ag pr.2) → c.ag pr.1 = c.ag pr.2

section sim
variable {I I' : Type} [DecidableEq I] [DecidableEq I']

theorem NStep.mapAg (m : I → I') {c d : NConf K I} (h : NStep c d) :
    NStep (c.mapAg m) (d.mapAg m) := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    have e : (fun z : Option (Option S.Y) => m (z.elim (ag none) ag)) =
        fun z => z.elim ((m ∘ ag) none) (m ∘ ag) := by
      funext z; cases z <;> rfl
    show NStep (NConf.mk _ (m ∘ ag) T ε (h.back IND.bk q) false)
      (NConf.mk _ (fun z : Option (Option S.Y) => m (z.elim (ag none) ag)) T' ε q false)
    rw [e]
    exact NStep.ind S y' ι (m ∘ ag) T T' hT hT' h ε (congrArg m hag) c1 c2 c3 c4 c5 q hq
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    have e : (fun z : Option (Option S.Y) => m (z.elim (ag none) ag)) =
        fun z => z.elim ((m ∘ ag) none) (m ∘ ag) := by
      funext z; cases z <;> rfl
    show NStep (NConf.mk _ (m ∘ ag) T ε (h.back IND.bk q) true)
      (NConf.mk _ (fun z : Option (Option S.Y) => m (z.elim (ag none) ag)) T' ε q true)
    rw [e]
    exact NStep.indf S y' ι (m ∘ ag) T T' hT hT' h ε (congrArg m hag) c1 c2 c3 c4 c5 q hq hql
  | junk S ag ag' T hag ε p b =>
    exact NStep.junk S (m ∘ ag) (m ∘ ag') T (fun y hy => congrArg m (hag y hy)) ε p b
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact NStep.iso S S' φ hf g (m ∘ ag) (m ∘ ag') (fun y => congrArg m (hag y)) T T' h hT ε ε'
      hε q b

theorem NDeriv.mapAg (m : I → I') {c d : NConf K I} (h : NDeriv c d) :
    NDeriv (c.mapAg m) (d.mapAg m) := by
  induction h with
  | refl => exact NDeriv.refl _
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact ih.trans (NDeriv.fwd (hs.mapAg m))
    · exact ih.trans (NDeriv.bwd (hs.mapAg m))

/-- an absent label of the merged tree other than the two old ones is absent before -/
theorem occ_back {S : Sig} {O : Type} {y' : S.Y} {ι : Ix} {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    {x : Option S.Y} (hx : Occ (some x) T') : x ≠ none ∧ x ≠ some y' ∧ Occ x T := by
  have hx1 : x ≠ none := by
    rintro rfl; exact (occ_iff_countLabel_ne_zero _ _).1 hx c4
  have hx2 : x ≠ some y' := by
    rintro rfl; exact (occ_iff_countLabel_ne_zero _ _).1 hx c5
  refine ⟨hx1, hx2, (occ_iff_countLabel_ne_zero _ _).2 ?_⟩
  rw [← IND1.cnt_other x hx1 hx2 h]
  exact (occ_iff_countLabel_ne_zero _ _).1 hx

theorem occ_fwd {S : Sig} {O : Type} {y' : S.Y} {ι : Ix} {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    {x : Option S.Y} (hx1 : x ≠ none) (hx2 : x ≠ some y') (hx : Occ x T) : Occ (some x) T' := by
  refine (occ_iff_countLabel_ne_zero _ _).2 ?_
  rw [IND1.cnt_other x hx1 hx2 h]
  exact (occ_iff_countLabel_ne_zero _ _).1 hx

/-- the merged pair is nested -/
theorem pair_mem {S : Sig} {O : Type} {y' : S.Y} {ι : Ix} {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (c3 : T'.countLabel none = 1) : (none, some y') ∈ T.nestPairs := by
  have hnone : (none : Option (Option S.Y)) ∈ T'.decLabels :=
    RF.occ_iff_mem_decLabels.1 (occ_of_count c3)
  exact ((IND.nest_fwd h).1 none hnone).2 rfl

/-- configurations reachable from a renamed one are, up to absent owners, renamed reachable
configurations, as long as the renaming creates no new nesting along the orbit -/
theorem back_sim [Nonempty I] (m : I → I') (c : NConf K I) (hcomp : ∀ e, NDeriv c e → Compat m e) :
    ∀ e, NDeriv (c.mapAg m) e → ∃ e', NDeriv c e' ∧ JEq (e'.mapAg m) e := by
  intro e he
  induction he with
  | refl => exact ⟨c, NDeriv.refl c, ⟨_, c.S, m ∘ c.ag, m ∘ c.ag, c.T, c.ε, inferInstance, c.p,
      c.fwd, rfl, rfl, fun _ _ => rfl⟩⟩
  | tail _ hs ih =>
    obtain ⟨e', he', hJ⟩ := ih
    obtain ⟨O, S, ag, ag', T, ε, _, p, b, h1, rfl, hagr⟩ := hJ
    rcases e' with ⟨S0, ag0, T0, ε0, p0, b0⟩
    change NConf.mk S0 (m ∘ ag0) T0 ε0 p0 b0 = NConf.mk S ag T ε p b at h1
    cases h1
    rcases hs with hs | hs
    · cases hs with
      | ind S₁ y' ι ag₁ T₁ T₁' hT hT' h ε₁ hag c1 c2 c3 c4 c5 q hq =>
        have hag0 : ag0 none = ag0 (some y') := hcomp _ he' _ (pair_mem h c3) (by
          exact (hagr none (occ_of_count c1)).trans
            (hag.trans (hagr (some y') (occ_of_count c2)).symm))
        refine ⟨NConf.mk _ (fun z : Option (Option S₁.Y) => z.elim (ag0 none) ag0) T₁' ε q false,
          he'.trans (NDeriv.fwd (NStep.ind S₁ y' ι ag0 T₁ T₁' hT hT' h ε hag0 c1 c2 c3 c4 c5 q hq)),
          ⟨_, _, _, _, T₁', ε, inferInstance, q, false, rfl, rfl, fun z hz => ?_⟩⟩
        cases z with
        | none => exact hagr none (occ_of_count c1)
        | some x => exact hagr x (occ_back h c4 c5 hz).2.2
      | indf S₁ y' ι ag₁ T₁ T₁' hT hT' h ε₁ hag c1 c2 c3 c4 c5 q hq hql =>
        have hag0 : ag0 none = ag0 (some y') := hcomp _ he' _ (pair_mem h c3) (by
          exact (hagr none (occ_of_count c1)).trans
            (hag.trans (hagr (some y') (occ_of_count c2)).symm))
        refine ⟨NConf.mk _ (fun z : Option (Option S₁.Y) => z.elim (ag0 none) ag0) T₁' ε q true,
          he'.trans (NDeriv.fwd (NStep.indf S₁ y' ι ag0 T₁ T₁' hT hT' h ε hag0 c1 c2 c3 c4 c5 q hq
            hql)),
          ⟨_, _, _, _, T₁', ε, inferInstance, q, true, rfl, rfl, fun z hz => ?_⟩⟩
        cases z with
        | none => exact hagr none (occ_of_count c1)
        | some x => exact hagr x (occ_back h c4 c5 hz).2.2
      | junk S₁ ag₁ ag₂ T₁ hag ε₁ p₁ b₁ =>
        exact ⟨_, he', ⟨_, _, _, _, _, _, inferInstance, _, _, rfl, rfl,
          fun y hy => (hagr y hy).trans (hag y hy)⟩⟩
      | iso S₁ S₁' φ hf g ag₁ ag₁' hag T₁ T₁' h hT ε₁ ε₁' hε q b₁ =>
        let ag0' : S₁'.Y → I := Function.extend φ.f ag0 fun _ => Classical.arbitrary I
        have hag0' : ∀ y, ag0' (φ.f y) = ag0 y := fun y => hf.extend_apply ag0 _ y
        refine ⟨NConf.mk S₁' ag0' T₁' ε₁' q b,
          he'.trans (NDeriv.fwd (NStep.iso S S₁' φ hf g ag0 ag0' hag0' T T₁' h hT ε ε₁' hε q b)),
          ⟨_, _, _, _, T₁', ε₁', inferInstance, q, b, rfl, rfl, fun z hz => ?_⟩⟩
        obtain ⟨y, rfl, hy⟩ := h.occ_of hz
        show m (ag0' (φ.f y)) = ag₁' (φ.f y)
        rw [hag0' y, hag y]
        exact hagr y hy
    · cases hs with
      | ind S₁ y' ι ag₁ T₁ T₁' hT hT' h ε₁ hag c1 c2 c3 c4 c5 q hq =>
        let ag1 : Option S₁.Y → I := fun x => ag0 (INDnest.hF y' x)
        have hj : ∀ y, Occ y T₁' →
            ag0 y = (fun z : Option (Option S₁.Y) => z.elim (ag1 none) ag1) y := by
          intro y hy
          cases y with
          | none => show ag0 none = ag0 (INDnest.hF y' none); rw [INDnest.hF_none]
          | some x =>
            obtain ⟨hx1, hx2, -⟩ := occ_back h c4 c5 hy
            show ag0 (some x) = ag0 (INDnest.hF y' x)
            rw [INDnest.hF_of_ne hx1 hx2]
        have hag1 : ag1 none = ag1 (some y') := by
          show ag0 (INDnest.hF y' none) = ag0 (INDnest.hF y' (some y'))
          rw [INDnest.hF_none, INDnest.hF_inner]
        refine ⟨NConf.mk _ ag1 T₁ ε (h.back IND.bk q) false,
          (he'.trans (NDeriv.fwd (NStep.junk _ ag0 _ T₁' hj ε q false))).trans
            (NDeriv.bwd (NStep.ind S₁ y' ι ag1 T₁ T₁' hT hT' h ε hag1 c1 c2 c3 c4 c5 q hq)),
          ⟨_, _, _, _, T₁, ε, inferInstance, h.back IND.bk q, false, rfl, rfl, fun x hx => ?_⟩⟩
        show m (ag0 (INDnest.hF y' x)) = ag₁ x
        by_cases hx1 : x = none
        · subst hx1
          rw [INDnest.hF_none]
          exact hagr none (occ_of_count c3)
        · by_cases hx2 : x = some y'
          · subst hx2
            rw [INDnest.hF_inner, ← hag]
            exact hagr none (occ_of_count c3)
          · rw [INDnest.hF_of_ne hx1 hx2]
            exact hagr (some x) (occ_fwd h hx1 hx2 hx)
      | indf S₁ y' ι ag₁ T₁ T₁' hT hT' h ε₁ hag c1 c2 c3 c4 c5 q hq hql =>
        let ag1 : Option S₁.Y → I := fun x => ag0 (INDnest.hF y' x)
        have hj : ∀ y, Occ y T₁' →
            ag0 y = (fun z : Option (Option S₁.Y) => z.elim (ag1 none) ag1) y := by
          intro y hy
          cases y with
          | none => show ag0 none = ag0 (INDnest.hF y' none); rw [INDnest.hF_none]
          | some x =>
            obtain ⟨hx1, hx2, -⟩ := occ_back h c4 c5 hy
            show ag0 (some x) = ag0 (INDnest.hF y' x)
            rw [INDnest.hF_of_ne hx1 hx2]
        have hag1 : ag1 none = ag1 (some y') := by
          show ag0 (INDnest.hF y' none) = ag0 (INDnest.hF y' (some y'))
          rw [INDnest.hF_none, INDnest.hF_inner]
        refine ⟨NConf.mk _ ag1 T₁ ε (h.back IND.bk q) true,
          (he'.trans (NDeriv.fwd (NStep.junk _ ag0 _ T₁' hj ε q true))).trans
            (NDeriv.bwd (NStep.indf S₁ y' ι ag1 T₁ T₁' hT hT' h ε hag1 c1 c2 c3 c4 c5 q hq hql)),
          ⟨_, _, _, _, T₁, ε, inferInstance, h.back IND.bk q, true, rfl, rfl, fun x hx => ?_⟩⟩
        show m (ag0 (INDnest.hF y' x)) = ag₁ x
        by_cases hx1 : x = none
        · subst hx1
          rw [INDnest.hF_none]
          exact hagr none (occ_of_count c3)
        · by_cases hx2 : x = some y'
          · subst hx2
            rw [INDnest.hF_inner, ← hag]
            exact hagr none (occ_of_count c3)
          · rw [INDnest.hF_of_ne hx1 hx2]
            exact hagr (some x) (occ_fwd h hx1 hx2 hx)
      | junk S₁ ag₁ ag₂ T₁ hag ε₁ p₁ b₁ =>
        exact ⟨_, he', ⟨_, _, _, _, _, _, inferInstance, _, _, rfl, rfl,
          fun y hy => (hagr y hy).trans (hag y hy).symm⟩⟩
      | iso S₁ S₁' φ hf g ag₁ ag₁' hag T₁ T₁' h hT ε₁ ε₁' hε q b₁ =>
        refine ⟨NConf.mk S₁ (ag0 ∘ φ.f) T₁ ε₁ (h.back p) b,
          he'.trans (NDeriv.bwd (NStep.iso S₁ S φ hf g (ag0 ∘ φ.f) ag0 (fun _ => rfl) T₁ T h hT
            ε₁ ε hε p b)),
          ⟨_, _, _, _, T₁, ε₁, inferInstance, h.back p, b, rfl, rfl, fun y hy => ?_⟩⟩
        show m (ag0 (φ.f y)) = ag₁ y
        rw [← hag y]
        exact hagr (φ.f y) (h.occ_map hy)

/-- the closure values of a renamed configuration, under the hypotheses of `back_sim` -/
theorem indClosure_map_eq [Nonempty I] {B : RF K} (hmax : INDHasMax B) (hJ : B.AgOcc) (m : I → I')
    (G : Group I) (G' : Group I') (c : NConf K I) (hcomp : ∀ e, NDeriv c e → Compat m e)
    (hval : ∀ e, NDeriv c e → (e.mapAg m).val B G' = e.val B G) :
    (c.mapAg m).val B.indClosure G' = c.val B.indClosure G := by
  refine le_antisymm ?_ ?_
  · refine RF.indClosure_le_of hmax G' (c.mapAg m) fun e he => ?_
    obtain ⟨e', he', hJE⟩ := back_sim m c hcomp e he
    rw [hJE.val_eq hJ G', hval e' he', RF.indClosure_val]
    exact le_indMax G hmax ⟨e', he', rfl⟩
  · refine RF.indClosure_le_of hmax G c fun e he => ?_
    rw [← hval e he, RF.indClosure_val]
    exact le_indMax G' hmax ⟨e.mapAg m, he.mapAg m, rfl⟩

/-- on an orbit of trees without decision nodes only renamings and changes of absent owners
apply -/
theorem orbit_const_of_noDec {B : RF K} (hJ : B.AgOcc) (hS : B.IsoInv) (G : Group I)
    (c : NConf K I) (hc : c.T.WF) (hn : ∀ y, ¬ Occ y c.T) :
    ∀ d, NDeriv c d → d.T.WF ∧ (∀ y, ¬ Occ y d.T) ∧ d.val B G = c.val B G := by
  intro d hd
  induction hd with
  | refl => exact ⟨hc, hn, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hw, hn', hv⟩ := ih
    rcases hs with hs | hs
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 => exact absurd (occ_of_count c1) (hn' none)
      | indf S y' ι ag T T' hT hT' h ε hag c1 => exact absurd (occ_of_count c1) (hn' none)
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, hn', ?_⟩
        rw [← hv]
        cases b
        · exact (hJ S ag ag' T hag ε G p).1.symm
        · exact (hJ S ag ag' T hag ε G p).2.symm
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨h.wf_fwd hf hT, fun z hz => ?_, ?_⟩
        · obtain ⟨y, -, hy⟩ := h.occ_of hz
          exact hn' y hy
        · rw [← hv]
          cases b
          · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
          · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).2
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 => exact absurd (occ_of_count c3) (hn' none)
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 => exact absurd (occ_of_count c3) (hn' none)
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, hn', ?_⟩
        rw [← hv]
        cases b
        · exact (hJ S ag ag' T hag ε G p).1
        · exact (hJ S ag ag' T hag ε G p).2
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨hT, fun y hy => hn' _ (h.occ_map hy), ?_⟩
        rw [← hv]
        cases b
        · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).1.symm
        · exact (hS S S' φ hf g ag ag' hag h hT ε ε' hε G q).2.symm

/-- (Anon) transfers -/
theorem RF.indClosure_Anon {B : RF K} (hmax : INDHasMax B) (hJ : B.AgOcc) (hS : B.IsoInv)
    (hA : B.Anon) : B.indClosure.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  have hval : ∀ e : NConf K I, e.T.WF → (e.mapAg f).val B (G.image f) = e.val B G := by
    intro e he
    rcases e with ⟨S₁, ag₁, T₁, ε₁, p₁, b₁⟩
    cases b₁
    · exact (hA S₁ ag₁ T₁ he ε₁ G f hf p₁).1
    · exact (hA S₁ ag₁ T₁ he ε₁ G f hf p₁).2
  have key : ∀ b, (NConf.mapAg f (NConf.mk S ag T ε p b)).val B.indClosure (G.image f) =
      (NConf.mk S ag T ε p b : NConf K I).val B.indClosure G := fun b => by
    rcases isEmpty_or_nonempty I with hI | hI
    · -- no members: no decision nodes, the orbits are renamings
      have hn : ∀ y, ¬ Occ y T := fun y _ => hI.false (ag y)
      have k1 := orbit_const_of_noDec hJ hS (G.image f) (NConf.mapAg f (NConf.mk S ag T ε p b)) hT hn
      have k2 := orbit_const_of_noDec hJ hS G (NConf.mk S ag T ε p b) hT hn
      have e1 : (NConf.mapAg f (NConf.mk S ag T ε p b)).val B.indClosure (G.image f) =
          (NConf.mapAg f (NConf.mk S ag T ε p b)).val B (G.image f) :=
        le_antisymm (RF.indClosure_le_of hmax _ _ fun d hd => (k1 d hd).2.2.le)
          (RF.le_indClosure_val hmax _ _)
      have e2 : (NConf.mk S ag T ε p b : NConf K I).val B.indClosure G =
          (NConf.mk S ag T ε p b : NConf K I).val B G :=
        le_antisymm (RF.indClosure_le_of hmax _ _ fun d hd => (k2 d hd).2.2.le)
          (RF.le_indClosure_val hmax _ _)
      rw [e1, e2]
      exact hval _ hT
    · exact indClosure_map_eq hmax hJ f G (G.image f) _ (fun e _ pr _ h => hf h)
        (fun e he => hval e (he.wf hT))
  exact ⟨key false, key true⟩

end sim

theorem compat_of_newNesting {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (i i' : I)
    (T : GTree S O K) :
    T.newNesting ag (fun y => if ag y = i' then i else ag y) = false ↔
      ∀ pr ∈ T.nestPairs, (fun a => if a = i' then i else a) (ag pr.1) =
        (fun a => if a = i' then i else a) (ag pr.2) → ag pr.1 = ag pr.2 := by
  unfold GTree.newNesting
  rw [List.any_eq_false]
  refine forall_congr' fun pr => imp_congr_right fun _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, not_not]

/-- `Compat` is kept by every move -/
theorem compat_step {I I' : Type} [DecidableEq I] (m : I → I') {c d : NConf K I}
    (h : NStep c d) : Compat m c ↔ Compat m d := by
  cases h with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    have H4 : some none ∉ T'.decLabels := fun hz => GTree.countLabel_ne_zero_of_mem_decLabels hz c4
    have H5 : some (some y') ∉ T'.decLabels := fun hz =>
      GTree.countLabel_ne_zero_of_mem_decLabels hz c5
    have hg : ∀ z : Option (Option S.Y), z.elim (ag none) ag = ag (INDnest.gB z) := fun z => by
      cases z <;> rfl
    have hh : ∀ x, (fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' x) = ag x := by
      intro x
      by_cases h1 : x = none
      · subst x; rw [INDnest.hF_none]; rfl
      · by_cases h2 : x = some y'
        · subst x; rw [INDnest.hF_inner]; exact hag
        · rw [INDnest.hF_of_ne h1 h2]; rfl
    constructor
    · intro hc pr hpr he
      rcases pr with ⟨u, v⟩
      show (u.elim (ag none) ag) = (v.elim (ag none) ag)
      have he' : m (ag (INDnest.gB u)) = m (ag (INDnest.gB v)) := by
        rw [← hg u, ← hg v]; exact he
      rw [hg u, hg v]
      exact hc _ ((IND.nest_fwd h).2 u v hpr) he'
    · intro hc pr hpr he
      rcases pr with ⟨u, v⟩
      show ag u = ag v
      rw [← hh u, ← hh v]
      rcases (IND.nest_bwd h H4 H5).2 u v hpr with e | h'
      · rw [e]
      · refine hc _ h' ?_
        show m ((fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' u)) =
          m ((fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' v))
        rw [hh u, hh v]; exact he
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    have H4 : some none ∉ T'.decLabels := fun hz => GTree.countLabel_ne_zero_of_mem_decLabels hz c4
    have H5 : some (some y') ∉ T'.decLabels := fun hz =>
      GTree.countLabel_ne_zero_of_mem_decLabels hz c5
    have hg : ∀ z : Option (Option S.Y), z.elim (ag none) ag = ag (INDnest.gB z) := fun z => by
      cases z <;> rfl
    have hh : ∀ x, (fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' x) = ag x := by
      intro x
      by_cases h1 : x = none
      · subst x; rw [INDnest.hF_none]; rfl
      · by_cases h2 : x = some y'
        · subst x; rw [INDnest.hF_inner]; exact hag
        · rw [INDnest.hF_of_ne h1 h2]; rfl
    constructor
    · intro hc pr hpr he
      rcases pr with ⟨u, v⟩
      show (u.elim (ag none) ag) = (v.elim (ag none) ag)
      have he' : m (ag (INDnest.gB u)) = m (ag (INDnest.gB v)) := by
        rw [← hg u, ← hg v]; exact he
      rw [hg u, hg v]
      exact hc _ ((IND.nest_fwd h).2 u v hpr) he'
    · intro hc pr hpr he
      rcases pr with ⟨u, v⟩
      show ag u = ag v
      rw [← hh u, ← hh v]
      rcases (IND.nest_bwd h H4 H5).2 u v hpr with e | h'
      · rw [e]
      · refine hc _ h' ?_
        show m ((fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' u)) =
          m ((fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' v))
        rw [hh u, hh v]; exact he
  | junk S ag ag' T hag ε p b =>
    have k : ∀ pr ∈ T.nestPairs, ag pr.1 = ag' pr.1 ∧ ag pr.2 = ag' pr.2 := fun pr hpr =>
      ⟨hag _ (RF.occ_iff_mem_decLabels.2 (GTree.mem_decLabels_of_nestPairs hpr).1),
        hag _ (RF.occ_iff_mem_decLabels.2 (GTree.mem_decLabels_of_nestPairs hpr).2)⟩
    constructor
    · intro hc pr hpr he
      replace he : m (ag' pr.1) = m (ag' pr.2) := he
      show ag' pr.1 = ag' pr.2
      rw [← (k pr hpr).1, ← (k pr hpr).2] at he ⊢
      exact hc pr hpr he
    · intro hc pr hpr he
      replace he : m (ag pr.1) = m (ag pr.2) := he
      show ag pr.1 = ag pr.2
      rw [(k pr hpr).1, (k pr hpr).2] at he ⊢
      exact hc pr hpr he
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    constructor
    · intro hc pr hpr he
      rcases pr with ⟨u', v'⟩
      obtain ⟨u, v, huv, rfl, rfl⟩ := h.nest_of hpr
      replace he : m (ag' (φ.f u)) = m (ag' (φ.f v)) := he
      show ag' (φ.f u) = ag' (φ.f v)
      rw [hag, hag] at he ⊢
      exact hc (u, v) huv he
    · intro hc pr hpr he
      rcases pr with ⟨u, v⟩
      replace he : m (ag u) = m (ag v) := he
      show ag u = ag v
      rw [← hag, ← hag] at he ⊢
      exact hc (φ.f u, φ.f v) (h.nest_map hpr) he

theorem compat_deriv {I I' : Type} [DecidableEq I] (m : I → I') {c d : NConf K I}
    (h : NDeriv c d) (hc : Compat m c) : Compat m d := by
  induction h with
  | refl => exact hc
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact (compat_step m hs).1 ih
    · exact (compat_step m hs).2 ih

/-- (IGC⁻) transfers: without new nesting the orbits correspond -/
theorem RF.indClosure_IGCminus {B : RF K} (hmax : INDHasMax B) (hJ : B.AgOcc) (hI : B.IGCminus) :
    B.indClosure.IGCminus := by
  intro I O _ S ag T hT ε _ G i i' hi hi' hn p
  have : Nonempty I := ⟨i⟩
  let m : I → I := fun a => if a = i' then i else a
  have key : ∀ b, (NConf.mapAg m (NConf.mk S ag T ε p b)).val B.indClosure G =
      (NConf.mk S ag T ε p b : NConf K I).val B.indClosure G := fun b => by
    have hc0 : Compat m (NConf.mk S ag T ε p b : NConf K I) := (compat_of_newNesting ag i i' T).1 hn
    refine indClosure_map_eq hmax hJ m G G _ (fun e he => compat_deriv m he hc0) fun e he => ?_
    rcases e with ⟨S₁, ag₁, T₁, ε₁, p₁, b₁⟩
    have hT₁ : T₁.WF := he.wf hT
    have hn₁ : T₁.newNesting ag₁ (fun y => if ag₁ y = i' then i else ag₁ y) = false :=
      (compat_of_newNesting ag₁ i i' T₁).2 (compat_deriv m he hc0)
    cases b₁
    · exact (hI S₁ ag₁ T₁ hT₁ ε₁ G i i' hi hi' hn₁ p₁).1
    · exact (hI S₁ ag₁ T₁ hT₁ ε₁ G i i' hi hi' hn₁ p₁).2
  exact ⟨key false, key true⟩

theorem odrspuw_tm_Anon : (odrspuw_tm K).Anon :=
  RF.indClosure_Anon odrspuw_t_indHasMax odrspuw_t_agOcc odrspuw_t_IsoInv odrspuw_t_Anon

theorem odrspuw_tm_IGCminus : (odrspuw_tm K).IGCminus :=
  RF.indClosure_IGCminus odrspuw_t_indHasMax odrspuw_t_agOcc odrspuw_t_IGCminus

/-! ### Values -/

namespace Examples.IND_odrspuw_Fail

/-- odrsuw.t charges the pair `3/2` before the merger -/
theorem odrsuw_t_T : (odrsuw_t ℚ).Rb Sg₁ ag T ε G (h.back IND.bk q') = 3 / 2 := by decide +kernel

/-- the candidate keeps the sum `3/2` before and after the merger (odrspuw.t: `3/2` and `1`) -/
theorem odrspuw_tm_T : (odrspuw_tm ℚ).Rb Sg₁ ag T ε G (h.back IND.bk q') = 3 / 2 :=
  odrspuw_tm_Rb_eq_of wf odrspuw_t_T odrsuw_t_T

theorem odrspuw_tm_T' : (odrspuw_tm ℚ).Rb Sg₂ ag' T' ε G q' = 3 / 2 :=
  ((odrspuw_tm_IND Sg 0 (.fin 0) ag wf wf' h ε G rfl count1 count2 count3 count4 count5 q').1 rfl).trans
    odrspuw_tm_T

end Examples.IND_odrspuw_Fail

/-- the candidate differs from odrspuw.t (after the merger of the `odrspuw_not_IND` witness) and
from odrsuw.t (Rock throwing) -/
theorem odrspuw_tm_ne : (odrspuw_tm ℚ).Rb Examples.IND_odrspuw_Fail.Sg₂ Examples.IND_odrspuw_Fail.ag' Examples.IND_odrspuw_Fail.T'
      Examples.IND_odrspuw_Fail.ε Examples.IND_odrspuw_Fail.G Examples.IND_odrspuw_Fail.q' ≠
      (odrspuw_t ℚ).Rb Examples.IND_odrspuw_Fail.Sg₂ Examples.IND_odrspuw_Fail.ag' Examples.IND_odrspuw_Fail.T'
        Examples.IND_odrspuw_Fail.ε Examples.IND_odrspuw_Fail.G Examples.IND_odrspuw_Fail.q' ∧
    (odrspuw_tm ℚ).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.ε
      Examples.Throw.Gij Examples.Throw.v6 ≠
      (odrsuw_t ℚ).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.ε
        Examples.Throw.Gij Examples.Throw.v6 := by
  refine ⟨?_, ?_⟩
  · rw [Examples.IND_odrspuw_Fail.odrspuw_tm_T', Examples.IND_odrspuw_Fail.odrspuw_t_T']; norm_num
  · have h1 : (odrspuw_tm ℚ).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.ε
        Examples.Throw.Gij Examples.Throw.v6 = 1 := odrspuw_tm_JFR
    rw [h1, Examples.Throw.odrsuw_t_throw_pair]; norm_num

/-- the candidate: (OCon), (Relabel), (CFR), (Anon), (ULI) (the chain without (IATdec) and
(IOAci)), (GSM), (IGC⁻), (IND), (NSR) version (b) and (JFR); the eight example axioms are
`odrspuw_tm_examples` -/
theorem odrspuw_tm_OCon_Relabel_CFR_Anon_ULI_GSM_IGCminus_IND_NSRdom_JFR :
    (odrspuw_tm ℚ).OCon ∧ (odrspuw_tm ℚ).Relabel ∧ (odrspuw_tm ℚ).CFR ∧ (odrspuw_tm ℚ).Anon ∧ (odrspuw_tm ℚ).ULI ∧ (odrspuw_tm ℚ).GSM ∧
      (odrspuw_tm ℚ).IGCminus ∧ (odrspuw_tm ℚ).IND ∧ (odrspuw_tm ℚ).NSRdom ∧ (odrspuw_tm ℚ).JFR :=
  ⟨odrspuw_tm_OCon, odrspuw_tm_Relabel, odrspuw_tm_CFR, odrspuw_tm_Anon, odrspuw_tm_ULI, odrspuw_tm_GSM, odrspuw_tm_IGCminus,
    odrspuw_tm_IND, odrspuw_tm_NSRdom, odrspuw_tm_JFR⟩

end Responsibility
