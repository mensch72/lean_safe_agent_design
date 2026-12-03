import Responsibility.Axioms.Axioms

/-!
# The convention: no node has a single successor

Under the convention every decision node offers at least two actions and every ambiguity
and chance node has at least two successors (`GTree.NoUnary`).  A node with a single
successor is no decision and no uncertainty; (IST) says it does not matter.  The deletion
axioms can leave such a node, so under the convention they read "delete, then contract the
nodes left with a single successor": the deletion is followed by an (IST) derivation, and the
trees compared (before the deletion and after the contraction) satisfy the convention.

This file states those versions of (PAM), (CAM), (AMF) and (IZP) (`RF.PAMc`, `RF.CAMc`,
`RF.AMFc`, `RF.IZPc`) and shows that each follows from the original axiom together with
(IST) (`RF.PAMc_of`, …).  So for every function with (IST) — variants 0–8 and the closures
2^c–5^c — the entries for the deletion axioms carry over to the convention; the
counterexamples are re-stated with trees satisfying the convention in
`Results/ConventionCE.lean`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-- every decision node has at least two actions, every ambiguity and chance node at least two
successors -/
def GTree.NoUnary : GTree S O K → Prop
  | .outcome _ => True
  | .decision y child => 2 ≤ (S.act y).elems.length ∧ ∀ a, (child a).NoUnary
  | .ambiguity ι child => 2 ≤ ι.elems.length ∧ ∀ i, (child i).NoUnary
  | .chance ι _ child => 2 ≤ ι.elems.length ∧ ∀ i, (child i).NoUnary

/-- a decision procedure for `GTree.NoUnary` -/
def GTree.noUnaryB : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child =>
      decide (2 ≤ (S.act y).elems.length) && (S.act y).elems.all fun a => (child a).noUnaryB
  | .ambiguity ι child => decide (2 ≤ ι.elems.length) && ι.elems.all fun i => (child i).noUnaryB
  | .chance ι _ child => decide (2 ≤ ι.elems.length) && ι.elems.all fun i => (child i).noUnaryB

theorem GTree.noUnary_of_B : ∀ t : GTree S O K, t.noUnaryB = true → t.NoUnary
  | .outcome _, _ => trivial
  | .decision y child, h => by
      simp only [GTree.noUnaryB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨h.1, fun a => GTree.noUnary_of_B _ (h.2 a (Ix.mem_elems _ a))⟩
  | .ambiguity ι child, h => by
      simp only [GTree.noUnaryB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨h.1, fun i => GTree.noUnary_of_B _ (h.2 i (Ix.mem_elems _ i))⟩
  | .chance ι p child, h => by
      simp only [GTree.noUnaryB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact ⟨h.1, fun i => GTree.noUnary_of_B _ (h.2 i (Ix.mem_elems _ i))⟩

namespace RF

variable (R : RF K)

/-- (PAM) under the convention: removing a non-taken action of a past complete-information
decision node of the group and then contracting the nodes left with a single successor does
not increase backward responsibility at outcomes below the node -/
def PAMc : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' T'' : GTree (S.addLabel ι) O K}, T.WF → T'.WF → T''.WF →
    T.NoUnary → T''.NoUnary →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
      (h' : Ctx (SigHom.id (S.addLabel ι)) Responsibility.IST T' T''),
    (∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 → ∀ (r : Path q.subtree) (q'' : Path T''), r.subtree.isOutcome = true →
      q''.subtree.isOutcome = true → h'.back IST.bk q'' = q.append r →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T'' ε G q'' ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

/-- (CAM) under the convention: removing an action of the current complete-information
decision node of the group and contracting the nodes left with a single successor does not
increase forward responsibility at the node, if it survives the contraction -/
def CAMc : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' T'' : GTree (S.addLabel ι) O K}, T.WF → T'.WF → T''.WF →
    T.NoUnary → T''.NoUnary →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
      (h' : Ctx (SigHom.id (S.addLabel ι)) Responsibility.IST T' T''),
    (∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 → ∀ q'' : Path T'', q''.subtree.isDecision = true → h'.back IST.bk q'' = q →
      R.Rf _ (fun z : Option S.Y => z.elim (ag y) ag) T'' ε G q'' ≤ R.Rf S ag T ε G (h.back CAM.bk q)

/-- (AMF) under the convention: removing a possibility of an ambiguity node and contracting
the nodes left with a single successor does not increase forward responsibility at any
remaining decision node -/
def AMFc : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' T'' : GTree S O K},
    T.WF → T'.WF → T''.WF → T.NoUnary → T''.NoUnary →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (h' : Ctx (SigHom.id S) Responsibility.IST T' T''),
    (∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T''), q.subtree.isDecision = true →
      (h'.back IST.bk q).subtree.isDecision = true →
      R.Rf S ag T'' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk (h'.back IST.bk q))

/-- (IZP) under the convention: removing successors of chance nodes with probability zero and
contracting the nodes left with a single successor changes nothing -/
def IZPc : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' T'' : GTree S O K},
    T.WF → T'.WF → T''.WF → T.NoUnary → T''.NoUnary →
    ∀ (h : Ctx (SigHom.id S) Responsibility.IZP T T') (h' : Ctx (SigHom.id S) Responsibility.IST T' T''),
    (∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T''),
      (q.subtree.isOutcome = true → (h'.back IST.bk q).subtree.isOutcome = true →
        R.Rb S ag T'' ε G q = R.Rb S ag T ε G (h.back IZP.bk (h'.back IST.bk q))) ∧
      (q.subtree.isDecision = true → (h'.back IST.bk q).subtree.isDecision = true →
        R.Rf S ag T'' ε G q = R.Rf S ag T ε G (h.back IZP.bk (h'.back IST.bk q)))

/-- (IZP′) under the convention -/
def IZP'c : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' T'' : GTree S O K},
    T.WF → T'.WF → T''.WF → T.NoUnary → T''.NoUnary →
    ∀ (h : Ctx (SigHom.id S) Responsibility.IZP T T') (h' : Ctx (SigHom.id S) Responsibility.IST T' T''),
    (∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0) →
    (∀ l ∈ h'.locals, ∀ z ∈ l.2.2.label?, T''.countLabel z = 0) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T''),
      (q.subtree.isOutcome = true → (h'.back IST.bk q).subtree.isOutcome = true →
        R.Rb S ag T'' ε G q = R.Rb S ag T ε G (h.back IZP.bk (h'.back IST.bk q))) ∧
      (q.subtree.isDecision = true → (h'.back IST.bk q).subtree.isDecision = true →
        R.Rf S ag T'' ε G q = R.Rf S ag T ε G (h.back IZP.bk (h'.back IST.bk q)))

variable {R}

theorem PAMc_of (hP : R.PAM) (hS : R.IST) : R.PAMc := by
  intro I O _ S ι ag y T T' T'' hT hT' hT'' _ _ h h' hc ε _ G q hlab hloc hy c1 r q'' hr hq'' hb
  rw [(hS _ _ hT' hT'' h' ε G hc q'').1 hq'', hb]
  exact hP S ι ag y hT hT' h ε G q hlab hloc hy c1 r hr

theorem CAMc_of (hC : R.CAM) (hS : R.IST) : R.CAMc := by
  intro I O _ S ι ag y T T' T'' hT hT' hT'' _ _ h h' hc ε _ G q hlab hloc hy c1 q'' hq'' hb
  rw [(hS _ _ hT' hT'' h' ε G hc q'').2 hq'', hb]
  exact hC S ι ag y hT hT' h ε G q hlab hloc hy c1

theorem AMFc_of (hA : R.AMF) (hS : R.IST) : R.AMFc := by
  intro I O _ S ag T T' T'' hT hT' hT'' _ _ h h' hc ε _ G q hq hq'
  rw [(hS S ag hT' hT'' h' ε G hc q).2 hq]
  exact hA S ag hT hT' h ε G (h'.back IST.bk q) hq'

theorem IZPc_of (hZ : R.IZP) (hS : R.IST) : R.IZPc := by
  intro I O _ S ag T T' T'' hT hT' hT'' _ _ h h' hc ε _ G q
  refine ⟨fun hq hq' => ?_, fun hq hq' => ?_⟩
  · rw [(hS S ag hT' hT'' h' ε G hc q).1 hq]
    exact (hZ S ag hT hT' h ε G trivial (h'.back IST.bk q)).1 hq'
  · rw [(hS S ag hT' hT'' h' ε G hc q).2 hq]
    exact (hZ S ag hT hT' h ε G trivial (h'.back IST.bk q)).2 hq'

theorem IZP'c_of (hZ : R.IZP') (hS : R.IST) : R.IZP'c := by
  intro I O _ S ag T T' T'' hT hT' hT'' _ _ h h' hz hc ε _ G q
  refine ⟨fun hq hq' => ?_, fun hq hq' => ?_⟩
  · rw [(hS S ag hT' hT'' h' ε G hc q).1 hq]
    exact (hZ S ag hT hT' h ε G hz (h'.back IST.bk q)).1 hq'
  · rw [(hS S ag hT' hT'' h' ε G hc q).2 hq]
    exact (hZ S ag hT hT' h ε G hz (h'.back IST.bk q)).2 hq'

end RF

end Responsibility
