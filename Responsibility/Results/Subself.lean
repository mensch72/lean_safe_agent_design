import Responsibility.Results.TIsoBase
import Responsibility.Results.LabelClosure
import Responsibility.Results.IND_odrsuw
import Responsibility.Results.IAT_odrsuw
import Responsibility.Results.CAM_odrsuw

/-!
# The sub-self closure (variant 10) as the least majorant of variant 6

Variant 10 of the prototype (`prototype/variant10.py`) maximises variant 6 over all
"sub-selves" of a group: over re-nestings of the group's own decisions (the (IND) merger
and its converse, across members by (IGC)), over hand-overs of parts of the group's options
to a hypothetical opponent (a subgroup in the sense of (GSM), after the re-nesting), over
ambiguity nodes pulled or pushed past the group's nodes ((IAT)), and over deletions of the
group's actions ((PAM)/(CAM)).  Every such step is an instance of the transformation of the
corresponding axiom, so for every responsibility function `R` with these axioms the value at
the transformed configuration is at most the value at the original one.

This file formalises the closure semantically, as the maximum of variant 6 over the
*orbit* of a configuration under these steps:

* `Config` bundles everything a responsibility function is applied to, together with the
  kind of value (backward at a position, or forward);
* `EqStep` and `OrbitStep` are the one-step relations given by the transformations of the axioms
  (OwnOnly), (IGC), (IND), (IAT) (both parts), (IST) (equalities, used in both directions) and
  (GSM), (PAM), (CAM) (inequalities, one direction), and renamings (`EqStep.iso`: labels along
  an injective map, actions bijectively, outcomes compatibly with the event, the relation `TIso`
  of `Results/TIsoBase.lean`; used in both directions), and re-indexings (`EqStep.reidx`,
  `EqStep.reidxf`: the successors of an ambiguity or chance node anywhere in the tree re-indexed
  along a bijection, the rewrite `Reindex` of (Reindex); used in both directions); `Deriv` is their
  reflexive-transitive closure.  The renaming move makes the orbit independent of the presentation: (IND) and
  (IATdec) are stated for signatures of the form `S.addLabel (.opt ι)`, and after a renaming they
  apply to every tree with the right shape, whatever its labels are called.  Hence variant 10 is
  invariant under renaming (`odrsuw_h_IsoInv`: (OCon), (Relabel), (ULI)).  The re-indexing move does
  the same for index shapes: (IATchn) is stated for chance nodes of shape `.opt _` and (IST) for
  nodes of shape `.fin 0`, and after a re-indexing they apply to every node with the right number
  of successors; hence variant 10 is invariant under re-indexing (`odrsuw_h_Reindex`);  (IST) is in the orbit so that variant 10 does not depend on nodes with a single
  successor: under the convention of `Results/Convention.lean` such nodes are contracted, and a
  node with one action between two nodes of the group would otherwise block their (IND) merger;
* `OrbitStep.le`/`Deriv.le`: for `R` with the axioms, values never increase along `Deriv`;
* `orbit c` is the set of values of variant 6 on the orbit of `c`, `orbitMax c` its greatest
  element when there is one, and `odrsuw_h` the responsibility function built from `orbitMax`.

Under the hypothesis `HasMax` (every orbit's value set has a greatest element — the
prototype enumerates it as a finite set of configured trees, which is not formalised),
`odrsuw_h` satisfies (OwnOnly), (GSM), (IGC), (IND), (IAT), (IST), (PAM), (CAM), is invariant under
renaming and re-indexing, lies above variant 6 and is the least such function (`odrsuw_h_least`; the
majorant must be invariant under renaming, `R.IsoInv`, and re-indexing, `R.Reindex`).  `HasMax` follows from the finiteness of the
value sets (`HasMax.of_finite`), and it holds: `hasMax` in `Results/HasMax.lean`.  Whether the prototype's finite enumeration exhausts the
orbit values (confluence of its normal form) is the open link between the two.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- a configuration: a tree with its agents, event, group and position, and the kind of value
(`fwd = true`: forward responsibility at the position; `false`: backward responsibility) -/
structure Config (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  {I : Type}
  {O : Type}
  [instI : DecidableEq I]
  (S : Sig)
  (ag : OwnerMap S I)
  (T : GTree S O K)
  (ε : Event O)
  [instε : DecidablePred ε]
  (G : Group I)
  (p : Path T)
  (fwd : Bool)

attribute [instance] Config.instI Config.instε

namespace Config

/-- the value of a responsibility function at a configuration -/
def val (R : RF K) (c : Config K) : K :=
  cond c.fwd (R.Rf c.S c.ag c.T c.ε c.G c.p) (R.Rb c.S c.ag c.T c.ε c.G c.p)

@[simp] theorem val_mk_true {I O : Type} [DecidableEq I] (R : RF K) (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    val R (Config.mk S ag T ε G p true) = R.Rf S ag T ε G p := rfl

@[simp] theorem val_mk_false {I O : Type} [DecidableEq I] (R : RF K) (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    val R (Config.mk S ag T ε G p false) = R.Rb S ag T ε G p := rfl

end Config

/-- the one-step transformations that leave the value of every responsibility function with
the corresponding axiom unchanged: (OwnOnly), (IGC), (IND), (IATdec), (IATchn), (IST),
re-indexings (`RF.Reindex`) and renamings (`RF.IsoInv`) -/
inductive EqStep : Config K → Config K → Prop
  | own {I I' O : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I)
      (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O) [DecidablePred ε]
      (G : Group I) (G' : Group I') (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) (b : Bool) :
      EqStep (Config.mk S ag T ε G p b) (Config.mk S ag' T ε G' p b)
  | igc {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF)
      (ε : Event O) [DecidablePred ε] (G : Group I) (i i' : I) (hi : i ∈ G) (hi' : i' ∈ G)
      (p : Path T) (b : Bool) :
      EqStep (Config.mk S ag T ε G p b)
        (Config.mk S (fun y => if ag y = i' then i else ag y) T ε G p b)
  | ind {I O : Type} [DecidableEq I] (S : Sig) (y' : S.Y) (ι : Ix) (ag : Option S.Y → I)
      (T : GTree (S.addLabel (.opt ι)) O K)
      (T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
      (ε : Event O) [DecidablePred ε] (G : Group I)
      (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
      (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
      (c5 : T'.countLabel (some (some y')) = 0) (q : Path T') (hq : q.subtree.isOutcome = true) :
      EqStep (Config.mk _ ag T ε G (h.back IND.bk q) false)
        (Config.mk _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q false)
  | indf {I O : Type} [DecidableEq I] (S : Sig) (y' : S.Y) (ι : Ix) (ag : Option S.Y → I)
      (T : GTree (S.addLabel (.opt ι)) O K)
      (T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
      (ε : Event O) [DecidablePred ε] (G : Group I)
      (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
      (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
      (c5 : T'.countLabel (some (some y')) = 0) (q : Path T') (hq : q.subtree.isDecision = true)
      (hql : q ∉ h.localPositions) :
      EqStep (Config.mk _ ag T ε G (h.back IND.bk q) true)
        (Config.mk _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q true)
  | iat {I O : Type} [DecidableEq I] (S : Sig) (ι κ : Ix) (ag : Option S.Y → I)
      (T T' : GTree (S.addLabel (.opt ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx (SigHom.id _) (Responsibility.IATdec ι κ) T T') (ε : Event O) [DecidablePred ε]
      (G : Group I) (c1 : T.countLabel none = 1) (q : Path T') (hq : q.subtree.isOutcome = true) :
      EqStep (Config.mk _ ag T ε G (h.back IATdec.bk q) false) (Config.mk _ ag T' ε G q false)
  | iatf {I O : Type} [DecidableEq I] (S : Sig) (ι κ : Ix) (ag : Option S.Y → I)
      (T T' : GTree (S.addLabel (.opt ι)) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx (SigHom.id _) (Responsibility.IATdec ι κ) T T') (ε : Event O) [DecidablePred ε]
      (G : Group I) (c1 : T.countLabel none = 1) (q : Path T') (hq : q.subtree.isDecision = true) :
      EqStep (Config.mk _ ag T ε G (h.back IATdec.bk q) true) (Config.mk _ ag T' ε G q true)
  | iatc {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.IATchn T T') (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isOutcome = true) :
      EqStep (Config.mk S ag T ε G (h.back IATchn.bk q) false) (Config.mk S ag T' ε G q false)
  | iatcf {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.IATchn T T') (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isDecision = true) :
      EqStep (Config.mk S ag T ε G (h.back IATchn.bk q) true) (Config.mk S ag T' ε G q true)
  | ist {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.IST T T')
      (hc : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isOutcome = true) :
      EqStep (Config.mk S ag T ε G (h.back IST.bk q) false) (Config.mk S ag T' ε G q false)
  | istf {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.IST T T')
      (hc : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isDecision = true) :
      EqStep (Config.mk S ag T ε G (h.back IST.bk q) true) (Config.mk S ag T' ε G q true)
  | reidx {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.Reindex T T') (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isOutcome = true) :
      EqStep (Config.mk S ag T ε G (h.back Reindex.bk q) false) (Config.mk S ag T' ε G q false)
  | reidxf {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T T' : GTree S O K) (hT : T.WF)
      (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.Reindex T T') (ε : Event O)
      [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isDecision = true) :
      EqStep (Config.mk S ag T ε G (h.back Reindex.bk q) true) (Config.mk S ag T' ε G q true)
  | iso {I O O' : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S') (hf : Function.Injective φ.f)
      (g : O → O') (ag : OwnerMap S I) (ag' : OwnerMap S' I) (hag : ∀ y, ag' (φ.f y) = ag y) (T : GTree S O K)
      (T' : GTree S' O' K) (h : TIso φ g T T') (hT : T.WF) (ε : Event O) [DecidablePred ε]
      (ε' : Event O') [DecidablePred ε'] (hε : ∀ o, ε' (g o) ↔ ε o) (G : Group I) (q : Path T')
      (b : Bool) :
      EqStep (Config.mk S ag T ε G (h.back q) b) (Config.mk S' ag' T' ε' G q b)

/-- the one-step transformations along which the value of every responsibility function with
the corresponding axioms does not increase: the equalities in both directions, and (GSM)
(subgroups), (PAM) and (CAM) (deletions) -/
inductive OrbitStep : Config K → Config K → Prop
  | eq {c c' : Config K} (h : EqStep c c') : OrbitStep c c'
  | eq' {c c' : Config K} (h : EqStep c c') : OrbitStep c' c
  | sub {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF)
      (ε : Event O) [DecidablePred ε] (G H : Group I) (hH : H ⊆ G) (p : Path T) (b : Bool) :
      OrbitStep (Config.mk S ag T ε G p b) (Config.mk S ag T ε H p b)
  | pam {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
      (T : GTree S O K) (T' : GTree (S.addLabel ι) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
      (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T')
      (hl : h.locals.map (fun l => l.2.2.label) = [y]) (hq : h.localPositions = [q])
      (hy : ag y ∈ G) (c1 : T.countLabel y = 1) (r : Path q.subtree) (hr : r.subtree.isOutcome = true) :
      OrbitStep (Config.mk S ag T ε G (h.back CAM.bk (q.append r)) false)
        (Config.mk _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) false)
  | cam {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
      (T : GTree S O K) (T' : GTree (S.addLabel ι) O K) (hT : T.WF) (hT' : T'.WF)
      (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
      (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T')
      (hl : h.locals.map (fun l => l.2.2.label) = [y]) (hq : h.localPositions = [q])
      (hy : ag y ∈ G) (c1 : T.countLabel y = 1) :
      OrbitStep (Config.mk S ag T ε G (h.back CAM.bk q) true)
        (Config.mk _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G q true)

/-- derivations: finitely many steps -/
def Deriv : Config K → Config K → Prop := Relation.ReflTransGen OrbitStep

namespace EqStep

theorem eq (R : RF K) (hO : R.OwnOnly) (hI : R.IGC) (hN : R.IND) (hA : R.IATdec)
    (hAc : R.IATchn) (hS : R.IST) (hR : R.IsoInv) (hX : R.Reindex) {c c' : Config K} (h : EqStep c c') :
    c'.val R = c.val R := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    cases b
    · exact ((hO S ag ag' T ε G G' hm p).1).symm
    · exact ((hO S ag ag' T ε G G' hm p).2).symm
  | igc S ag T hT ε G i i' hi hi' p b =>
    cases b
    · exact (hI S ag T hT ε G i i' hi hi' p).1
    · exact (hI S ag T hT ε G i i' hi hi' p).2
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact (hN S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).1 hq
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact (hN S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact (hA S ι κ ag hT hT' h ε G c1 q).1 hq
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact (hA S ι κ ag hT hT' h ε G c1 q).2 hq
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact (hAc S ag hT hT' h ε G trivial q).1 hq
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact (hAc S ag hT hT' h ε G trivial q).2 hq
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact (hS S ag hT hT' h ε G hc q).1 hq
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact (hS S ag hT hT' h ε G hc q).2 hq
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact (hX S ag hT hT' h ε G trivial q).1 hq
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact (hX S ag hT hT' h ε G trivial q).2 hq
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    cases b
    · exact (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
    · exact (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).2

theorem wf {c c' : Config K} (h : EqStep c c') (hc : c.T.WF) : c'.T.WF := by
  cases h with
  | iso S S' φ hf g ag ag' hag T T' h hT => exact h.wf_fwd hf hT
  | _ => assumption

theorem wf' {c c' : Config K} (h : EqStep c c') (hc : c'.T.WF) : c.T.WF := by
  cases h <;> assumption

end EqStep

namespace OrbitStep

theorem le (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC) (hN : R.IND) (hA : R.IATdec)
    (hAc : R.IATchn) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv) (hX : R.Reindex)
    {c c' : Config K}
    (h : OrbitStep c c') :
    c'.val R ≤ c.val R := by
  cases h with
  | eq h => exact (h.eq R hO hI hN hA hAc hS hR hX).le
  | eq' h => exact (h.eq R hO hI hN hA hAc hS hR hX).ge
  | sub S ag T hT ε G H hH p b =>
    cases b
    · exact (hG S ag T hT ε H G hH p).1
    · exact (hG S ag T hT ε H G hH p).2
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exact hP S ι ag y hT hT' h ε G q hl hq hy c1 r hr
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exact hC S ι ag y hT hT' h ε G q hl hq hy c1

theorem wf {c c' : Config K} (h : OrbitStep c c') (hc : c.T.WF) : c'.T.WF := by
  cases h with
  | eq h => exact h.wf hc
  | eq' h => exact h.wf' hc
  | sub => exact hc
  | pam => assumption
  | cam => assumption

end OrbitStep

namespace Deriv

theorem refl (c : Config K) : Deriv c c := Relation.ReflTransGen.refl

theorem single {c c' : Config K} (h : OrbitStep c c') : Deriv c c' := Relation.ReflTransGen.single h

theorem trans {a b c : Config K} (h₁ : Deriv a b) (h₂ : Deriv b c) : Deriv a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem le (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC) (hN : R.IND) (hA : R.IATdec)
    (hAc : R.IATchn) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv) (hX : R.Reindex)
    {c c' : Config K}
    (h : Deriv c c') :
    c'.val R ≤ c.val R := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (hs.le R hO hG hI hN hA hAc hS hP hC hR hX).trans ih

theorem wf {c c' : Config K} (h : Deriv c c') (hc : c.T.WF) : c'.T.WF := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact hs.wf ih

end Deriv

/-! ### The orbit of a configuration and its maximum -/

/-- the values of variant 6 on the orbit of a configuration -/
def orbit (c : Config K) : Set K := {x | ∃ c', Deriv c c' ∧ x = c'.val (odrsuw (ownerInfos K))}

theorem self_mem_orbit (c : Config K) : c.val (odrsuw (ownerInfos K)) ∈ orbit c := ⟨c, Deriv.refl c, rfl⟩

theorem Deriv.orbit_subset {c c' : Config K} (h : Deriv c c') : orbit c' ⊆ orbit c :=
  fun _ ⟨d, hd, hx⟩ => ⟨d, h.trans hd, hx⟩

/-- the hypothesis under which the closure is defined: every orbit's value set has a greatest
element (the prototype enumerates the orbit values as a finite set) -/
def HasMax (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ c : Config K, ∃ m, IsGreatest (orbit c) m

theorem HasMax.of_finite (hfin : ∀ c : Config K, (orbit c).Finite) : HasMax K := by
  intro c
  have hne : (hfin c).toFinset.Nonempty := ⟨_, (hfin c).mem_toFinset.2 (self_mem_orbit c)⟩
  refine ⟨(hfin c).toFinset.max' hne, (hfin c).mem_toFinset.1 (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ _ ((hfin c).mem_toFinset.2 hx)

open Classical in
/-- the greatest orbit value (`0` if there is none) -/
noncomputable def orbitMax (c : Config K) : K :=
  if h : ∃ m, IsGreatest (orbit c) m then h.choose else 0

theorem orbitMax_spec (hmax : HasMax K) (c : Config K) : IsGreatest (orbit c) (orbitMax c) := by
  unfold orbitMax
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (hmax c) h

theorem le_orbitMax (hmax : HasMax K) {c : Config K} {x : K} (hx : x ∈ orbit c) : x ≤ orbitMax c :=
  (orbitMax_spec hmax c).2 hx

theorem orbitMax_le_of_deriv (hmax : HasMax K) {c c' : Config K} (h : Deriv c c') :
    orbitMax c' ≤ orbitMax c :=
  le_orbitMax hmax (h.orbit_subset (orbitMax_spec hmax c').1)

theorem orbitMax_eq_of_deriv (hmax : HasMax K) {c c' : Config K} (h : Deriv c c') (h' : Deriv c' c) :
    orbitMax c' = orbitMax c :=
  le_antisymm (orbitMax_le_of_deriv hmax h) (orbitMax_le_of_deriv hmax h')

/-! ### Variant 10 -/

/-- variant 10, the sub-self closure of variant 6: the greatest value of variant 6 on the
orbit of the configuration -/
noncomputable def odrsuw_h (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb S ag T ε _ G p := orbitMax (Config.mk S ag T ε G p false)
  Rf S ag T ε _ G p := orbitMax (Config.mk S ag T ε G p true)

theorem odrsuw_h_val (c : Config K) : c.val (odrsuw_h K) = orbitMax c := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b <;> rfl

/-- a helper: an equality step in both directions gives equal maxima -/
theorem orbitMax_eq_of_eqStep (hmax : HasMax K) {c c' : Config K} (h : EqStep c c') :
    orbitMax c' = orbitMax c :=
  orbitMax_eq_of_deriv hmax (Deriv.single (OrbitStep.eq h)) (Deriv.single (OrbitStep.eq' h))

theorem odrsuw_h_OwnOnly (hmax : HasMax K) : (odrsuw_h K).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  exact ⟨(orbitMax_eq_of_eqStep hmax (EqStep.own S ag ag' T ε G G' hm p false)).symm,
    (orbitMax_eq_of_eqStep hmax (EqStep.own S ag ag' T ε G G' hm p true)).symm⟩

theorem odrsuw_h_GSM (hmax : HasMax K) : (odrsuw_h K).GSM := by
  intro I O _ S ag T hT ε _ G G' hGG' p
  exact ⟨orbitMax_le_of_deriv hmax (Deriv.single (OrbitStep.sub S ag T hT ε G' G hGG' p false)),
    orbitMax_le_of_deriv hmax (Deriv.single (OrbitStep.sub S ag T hT ε G' G hGG' p true))⟩

theorem odrsuw_h_IGC (hmax : HasMax K) : (odrsuw_h K).IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  exact ⟨orbitMax_eq_of_eqStep hmax (EqStep.igc S ag T hT ε G i i' hi hi' p false),
    orbitMax_eq_of_eqStep hmax (EqStep.igc S ag T hT ε G i i' hi hi' p true)⟩

theorem odrsuw_h_IND (hmax : HasMax K) : (odrsuw_h K).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  exact ⟨fun hq => orbitMax_eq_of_eqStep hmax
      (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq),
    fun hq hql => orbitMax_eq_of_eqStep hmax
      (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql)⟩

theorem odrsuw_h_IATdec (hmax : HasMax K) : (odrsuw_h K).IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G c1 q
  exact ⟨fun hq => orbitMax_eq_of_eqStep hmax (EqStep.iat S ι κ ag T T' hT hT' h ε G c1 q hq),
    fun hq => orbitMax_eq_of_eqStep hmax (EqStep.iatf S ι κ ag T T' hT hT' h ε G c1 q hq)⟩

theorem odrsuw_h_IATchn (hmax : HasMax K) : (odrsuw_h K).IATchn := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => orbitMax_eq_of_eqStep hmax (EqStep.iatc S ag T T' hT hT' h ε G q hq),
    fun hq => orbitMax_eq_of_eqStep hmax (EqStep.iatcf S ag T T' hT hT' h ε G q hq)⟩

theorem odrsuw_h_IAT (hmax : HasMax K) : (odrsuw_h K).IAT := ⟨odrsuw_h_IATchn hmax, odrsuw_h_IATdec hmax⟩

theorem odrsuw_h_IST (hmax : HasMax K) : (odrsuw_h K).IST := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => orbitMax_eq_of_eqStep hmax (EqStep.ist S ag T T' hT hT' h hc ε G q hq),
    fun hq => orbitMax_eq_of_eqStep hmax (EqStep.istf S ag T T' hT hT' h hc ε G q hq)⟩

theorem odrsuw_h_PAM (hmax : HasMax K) : (odrsuw_h K).PAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hl hq hy c1 r hr
  exact orbitMax_le_of_deriv hmax
    (Deriv.single (OrbitStep.pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr))

theorem odrsuw_h_CAM (hmax : HasMax K) : (odrsuw_h K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hl hq hy c1
  exact orbitMax_le_of_deriv hmax (Deriv.single (OrbitStep.cam S ι ag y T T' hT hT' h ε G q hl hq hy c1))

/-- variant 10 is invariant under renamings (labels along an injective map, actions bijectively,
outcomes compatibly with the event): a renaming is an equality move of the orbit -/
theorem odrsuw_h_IsoInv (hmax : HasMax K) : (odrsuw_h K).IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact ⟨orbitMax_eq_of_eqStep hmax (EqStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q false),
    orbitMax_eq_of_eqStep hmax (EqStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q true)⟩

/-- variant 10 is invariant under re-indexing the successors of ambiguity and chance nodes
(anywhere in the tree): a re-indexing is an equality move of the orbit -/
theorem odrsuw_h_Reindex (hmax : HasMax K) : (odrsuw_h K).Reindex := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => orbitMax_eq_of_eqStep hmax (EqStep.reidx S ag T T' hT hT' h ε G q hq),
    fun hq => orbitMax_eq_of_eqStep hmax (EqStep.reidxf S ag T T' hT hT' h ε G q hq)⟩

/-- variant 6 lies below variant 10 -/
theorem odrsuw_le_odrsuw_h (hmax : HasMax K) (c : Config K) : c.val (odrsuw (ownerInfos K)) ≤ c.val (odrsuw_h K) := by
  rw [odrsuw_h_val]
  exact le_orbitMax hmax (self_mem_orbit c)

/-- variant 10 is the least function above variant 6 (on well-formed trees) with (OwnOnly),
(GSM), (IGC), (IND), (IAT), (IST), (PAM), (CAM) and invariance under renaming and re-indexing -/
theorem odrsuw_h_least (hmax : HasMax K) (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC)
    (hN : R.IND) (hA : R.IAT) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv)
    (hX : R.Reindex) (hle : ∀ c : Config K, c.T.WF → c.val (odrsuw (ownerInfos K)) ≤ c.val R)
    (c : Config K) (hc : c.T.WF) : c.val (odrsuw_h K) ≤ c.val R := by
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hmax c).1
  rw [hx]
  exact (hle c' (hd.wf hc)).trans (hd.le R hO hG hI hN hA.2 hA.1 hS hP hC hR hX)

end Responsibility
