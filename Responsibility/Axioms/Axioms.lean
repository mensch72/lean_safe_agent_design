import Responsibility.Axioms.Basic

set_option linter.unusedSectionVars false

/-!
# The axioms

Formal statements of the axioms of Section 2.2 and the Appendix of the paper, as predicates
on an abstract responsibility function `R : RF`.  Example-based axioms (Norm, NWT, NUT, NFT,
NUD, UFR, MFR, CFR, OPR, MAR) are in `Axioms/Paradigmatic.lean`.

Conventions (see `Transform/Local.lean` for the rewrites):
* invariance axioms quantify over derivations `h : Ctx φ L T T'` and relate positions of
  `T'` to their images under `h.back`; where the paper says "`R(v)` remains unchanged" for
  nodes `v` that persist, this is exactly the quantification over all positions of `T'`;
* "complete-information node" means that its label occurs exactly once in the tree;
* where the paper distinguishes one successor or action of a node, the rewrites fix it to be
  the `none` of an `Option`-shaped index (via a bijection for actions); the re-indexing
  axiom `Reindex` and the relabelling axiom `Relabel` make this lose no generality.

Continuity in the probabilities is stated with the metric of `K` in two forms: H&H's (PCont)
(`RF.PCont`, one chance node varied at a time) and the joint form (PContJ) (`RF.PContJ`, all
chance nodes at once; (PContJ) ⇒ (PCont)).  Both fail for variant 6 and its closure at zero
probabilities (`Results/PCont_odrsuw.lean`, `Results/PContHH.lean`); variants 0–5 have both
(`Results/SweepPCont.lean`, `Results/SweepP2b.lean`).
-/

namespace Responsibility

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-! ### Symmetry axioms -/

/-- (Anon) individuals' identities are irrelevant: renaming agents injectively (and the
group accordingly) leaves responsibility unchanged -/
def Anon : Prop :=
  ∀ {I I' O : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (f : I → I'), Function.Injective f →
    ∀ p : Path T,
      R.Rb S (f ∘ ag) T ε (G.image f) p = R.Rb S ag T ε G p ∧
        R.Rf S (f ∘ ag) T ε (G.image f) p = R.Rf S ag T ε G p

/-- (IGC) independence of group composition: replacing a group member `i'` by another
member `i` in all its information sets leaves the group's responsibility unchanged -/
def IGC : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (i i' : I), i ∈ G → i' ∈ G → ∀ p : Path T,
      R.Rb S (fun y => if ag y = i' then i else ag y) T ε G p = R.Rb S ag T ε G p ∧
        R.Rf S (fun y => if ag y = i' then i else ag y) T ε G p = R.Rf S ag T ε G p

/-- (Relabel) renaming information sets bijectively and renaming actions bijectively
(the paper's (ACon)) leaves responsibility unchanged -/
def Relabel : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S'), Function.Bijective φ.f →
    ∀ (ag : OwnerMap S I) (ag' : OwnerMap S' I), (∀ y, ag' (φ.f y) = ag y) →
    ∀ (T : GTree S O K), T.WF → ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path (T.relabel φ)),
      R.Rb S' ag' (T.relabel φ) ε G q = R.Rb S ag T ε G (q.relabelBack φ) ∧
        R.Rf S' ag' (T.relabel φ) ε G q = R.Rf S ag T ε G (q.relabelBack φ)

/-- (OCon) outcomes are only relevant via their membership in the event -/
def OCon : Prop :=
  ∀ {I O O' : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε'] (g : O → O'),
    (∀ o, ε' (g o) ↔ ε o) → ∀ (G : Group I) (q : Path (T.mapO g)),
      R.Rb S ag (T.mapO g) ε' G q = R.Rb S ag T ε G (q.mapOBack g) ∧
        R.Rf S ag (T.mapO g) ε' G q = R.Rf S ag T ε G (q.mapOBack g)

/-- (FCS) forward responsibility does not change when the event is complemented -/
def FCS : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
    R.Rf S ag T (fun o => ¬ ε o) G p = R.Rf S ag T ε G p

/-- (Reindex) the order of the successors of ambiguity and chance nodes is irrelevant
(the paper's successors form a set; this axiom is implicit there) -/
def Reindex : Prop :=
  R.InvariantUnder Responsibility.Reindex Reindex.bk fun _ _ _ _ _ _ _ _ _ => True

/-! ### Independence and simplification axioms -/

/-- (IST) nodes with a single successor may be eliminated (decision nodes only if they are
complete-information nodes, i.e. their label does not occur in the resulting tree) -/
def IST : Prop :=
  R.InvariantUnder Responsibility.IST IST.bk fun _ _ _ _ _ _ _ T' h =>
    ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0

/-- (IZP) successors of chance nodes with probability zero may be removed -/
def IZP : Prop := R.InvariantUnder Responsibility.IZP IZP.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (IZP) restricted to the case where no information set straddles a removed branch: a
label occurring in a removed branch does not occur in the resulting tree -/
def IZP' : Prop :=
  R.InvariantUnder Responsibility.IZP IZP.bk fun _ _ _ _ _ _ _ T' h =>
    ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0

/-- (ICPs) cloning a possibility of an ambiguity node changes nothing -/
def ICPs : Prop := R.InvariantUnder Responsibility.ICP ICP.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (INA) nested ambiguity nodes may be merged -/
def INA : Prop := R.InvariantUnder Responsibility.INA INA.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (INP) nested chance nodes may be merged -/
def INP : Prop := R.InvariantUnder Responsibility.INP INP.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (IAT), chance part: an ambiguity node may be pulled before a preceding chance node -/
def IATchn : Prop := R.InvariantUnder Responsibility.IATchn IATchn.bk fun _ _ _ _ _ _ _ _ _ => True

/-- (IAT), decision part: an ambiguity node may be pulled before a preceding
complete-information decision node of any agent (no condition on the group;
`countLabel none = 1`), whose copies then form an information set; stated for
a node with the fresh label `none` of `S.addLabel (.opt ι)`, see `Responsibility.IATdec` -/
def IATdec : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι κ : Ix) (ag : Option S.Y → I)
    {T T' : GTree (S.addLabel (.opt ι)) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id _) (Responsibility.IATdec ι κ) T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), T.countLabel none = 1 → ∀ q : Path T',
      (q.subtree.isOutcome = true → R.Rb _ ag T' ε G q = R.Rb _ ag T ε G (h.back IATdec.bk q)) ∧
        (q.subtree.isDecision = true → R.Rf _ ag T' ε G q = R.Rf _ ag T ε G (h.back IATdec.bk q))

/-- (IAT) both parts -/
def IAT : Prop := R.IATchn ∧ R.IATdec

/-- (IOAci) a complete-information decision node of an agent outside the group may be turned
into an ambiguity node.  Complete information is stated both as "the label occurs once in
the old tree" and as "the label does not occur in the new tree" (equivalent for such
derivations); see the plan for why this condition is needed.  This is H&H's (IOA)
restricted to complete-information nodes (a new axiom, "IOA for complete-information nodes"). -/
def IOAci : Prop :=
  R.InvariantUnder Responsibility.IOA IOA.bk fun _ _ _ _ ag G T T' h =>
    ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0

/-- (IOA) of H&H (`eap_responsibility.tex`, l. 516, 1537), without the complete-information
condition -/
def IOA : Prop :=
  R.InvariantUnder Responsibility.IOA IOA.bk fun _ _ _ _ ag G _ _ h =>
    ∀ l ∈ h.locals, ag l.2.2.label ∉ G

/-- (IND) two nested complete-information decision nodes of the same agent may be merged
into one; backward responsibility is unchanged everywhere, forward responsibility at all
nodes other than the merged one.  Stated for an outer node with the fresh label `none` of
`S.addLabel (.opt ι)` and an inner node with label `some y'`, see `Responsibility.IND`.
The merged node carries the fresh label `none` of the further extended signature; the
hypotheses say that both old labels occur exactly once in `T` (complete information) and
that the new tree uses the merged label exactly once and the old labels not at all (i.e.
the derivation contains exactly one local step). -/
def IND : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (y' : S.Y) (ι : Ix) (ag : Option S.Y → I)
    {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}, T.WF → T'.WF →
    ∀ (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I),
    ag none = ag (some y') → T.countLabel none = 1 → T.countLabel (some y') = 1 →
    T'.countLabel none = 1 → T'.countLabel (some none) = 0 → T'.countLabel (some (some y')) = 0 →
    ∀ q : Path T',
      (q.subtree.isOutcome = true →
        R.Rb _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q =
          R.Rb _ ag T ε G (h.back IND.bk q)) ∧
        (q.subtree.isDecision = true → q ∉ h.localPositions →
          R.Rf _ (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' ε G q =
            R.Rf _ ag T ε G (h.back IND.bk q))

/-- (FIU) forward responsibility of an individual is the same at nodes it cannot
distinguish -/
def FIU : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (i : I) (y : S.Y) (p q : Path T),
    p.subtree.label? = some y → q.subtree.label? = some y → ag y = i →
      R.Rf S ag T ε {i} p = R.Rf S ag T ε {i} q

/-- (BIL) backward responsibility is the same at outcomes reached through the same decision
nodes with the same choices (they differ only in luck below the last decision) -/
def BIL : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p q : Path T),
    p.subtree.isOutcome = true → q.subtree.isOutcome = true → p.decPrefixes = q.decPrefixes →
      R.Rb S ag T ε G p = R.Rb S ag T ε G q

/-! ### Monotonicity and inequality axioms -/

/-- (CAM) removing an action (and its branch) from the current complete-information
decision node of the group does not increase forward responsibility there -/
def CAM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 →
      R.Rf _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G q ≤ R.Rf S ag T ε G (h.back CAM.bk q)

/-- (PAM) removing a non-taken action (and its branch) from a past complete-information
decision node of the group does not increase backward responsibility at outcomes below it -/
def PAM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 → ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

/-- (PAM) under complete information: every label of the tree occurs at most once.
Variants 1 and 2 satisfy this restricted version but not (PAM). -/
def PAMci : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∈ G →
    T.countLabel y = 1 → (∀ z, T.countLabel z ≤ 1) →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

/-- (AMF) removing a possibility of an ambiguity node does not increase forward
responsibility at any remaining decision node (H&H, main text, l. 579; the appendix version,
l. 1588, is `RF.AMFa`) -/
def AMF : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (ε : Event O) [DecidablePred ε]
    (G : Group I) (q : Path T'), q.subtree.isDecision = true →
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q)

/-- (AMFa) the appendix version of (AMF) (H&H, `eap_responsibility.tex`, l. 1588): removing
the branch of a possibility of an ambiguity node `v_a` does not increase forward responsibility
at a decision node `v ∉ B(v_a)`, i.e. not below `v_a`.  The main text (l. 579, `RF.AMF`) asks it at
every remaining node, so (AMF) ⇒ (AMFa).  Here: the evaluated position is not an extension of
the position of any removal. -/
def AMFa : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (ε : Event O) [DecidablePred ε]
    (G : Group I) (q : Path T'), q.subtree.isDecision = true →
    (∀ r ∈ h.localPositions, ∀ s : Path r.subtree, q ≠ r.append s) →
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q)

/-- (GSM) larger groups have no less responsibility -/
def GSM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I), G ⊆ G' → ∀ p : Path T,
      R.Rb S ag T ε G p ≤ R.Rb S ag T ε G' p ∧ R.Rf S ag T ε G p ≤ R.Rf S ag T ε G' p

/-- (GSA) group subadditivity -/
def GSA : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I) (p : Path T),
      R.Rb S ag T ε (G ∪ G') p ≤ R.Rb S ag T ε G p + R.Rb S ag T ε G' p ∧
        R.Rf S ag T ε (G ∪ G') p ≤ R.Rf S ag T ε G p + R.Rf S ag T ε G' p

/-- (GPA) group superadditivity -/
def GPA : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I) (p : Path T),
      R.Rb S ag T ε G p + R.Rb S ag T ε G' p ≤ R.Rb S ag T ε (G ∪ G') p ∧
        R.Rf S ag T ε G p + R.Rf S ag T ε G' p ≤ R.Rf S ag T ε (G ∪ G') p

/-- (GA) group additivity for disjoint groups -/
def GA : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G G' : Group I), Disjoint G G' → ∀ p : Path T,
      R.Rb S ag T ε (G ∪ G') p = R.Rb S ag T ε G p + R.Rb S ag T ε G' p ∧
        R.Rf S ag T ε (G ∪ G') p = R.Rf S ag T ε G p + R.Rf S ag T ε G' p

/-- (MBF) forward responsibility at a decision node of the group is bounded by the backward
responsibility at some outcome reachable by some strategy of the group -/
def MBF : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), p.subtree.isGdec ag G = true →
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ R.Rf S ag T ε G p ≤ R.Rb S ag T ε G (p.append q)

/-! ### Existence axioms -/

/-- (NRV) no responsibility voids: without uncertainty nodes and with some outcome outside
the event, every outcome in the event has some (nonempty) responsible group -/
def NRV : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε → ∃ G : Group I, G.Nonempty ∧ 0 < R.Rb S ag T ε G q

/-- (NUR) no unavoidable backward responsibility: every group has a strategy all of whose
possible outcomes carry zero backward responsibility -/
def NUR : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), ∃ σ : Profile S, ∀ q : Path T,
      q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-! ### Continuity -/

/-- (PContJ) joint probability continuity (new name; formerly called (PCont)): responsibility
depends continuously on the probability vectors of all chance nodes at once (stated in the
absolute value of `K`: for every tolerance there is a bound on the change of the probabilities within
which the values move by less than the tolerance).  It implies H&H's (PCont) (`RF.PCont`), which
varies one chance node at a time (`RF.PCont_of_PContJ`, `Results/PContHH.lean`). -/
def PContJ : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (δ : K), 0 < δ →
    ∃ η : K, 0 < η ∧ ∀ (T' : GTree S O K) (h : T.SameShape T'), T'.WF → h.dist < η →
      |R.Rb S ag T' ε G (h.transport p) - R.Rb S ag T ε G p| < δ ∧
        |R.Rf S ag T' ε G (h.transport p) - R.Rf S ag T ε G p| < δ

/-- (PCont) probability continuity of H&H (`eap_responsibility.tex`, l. 1571): "if `v ∈ V` and
for any `v_p ∈ V_p` the probability distribution `p_{v_p}` is varied continuously, then `R(v)`
does not change discontinuously in dependence on `p_{v_p}`".  Continuity in the distribution of
each chance node separately: the perturbed tree `T'` differs from `T` in at most one chance
node's probability vector (`h.nodesChanged ≤ 1`); one bound `η` serves all chance nodes, which
is equivalent to a bound per node because a tree has finitely many.  The statement is for every
ordered field `K` and is the printed axiom for `K = ℝ`; only theorems stated over `ℚ` give
continuity at rational points (a failure over `ℚ` is a failure for every real extension that
agrees on rational points, a proof over `ℚ` gives continuity on rational points only). -/
def PCont : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (δ : K), 0 < δ →
    ∃ η : K, 0 < η ∧ ∀ (T' : GTree S O K) (h : T.SameShape T'), T'.WF → h.nodesChanged ≤ 1 →
      h.dist < η →
      |R.Rb S ag T' ε G (h.transport p) - R.Rb S ag T ε G p| < δ ∧
        |R.Rf S ag T' ε G (h.transport p) - R.Rf S ag T ε G p| < δ

/-! ### Axioms beyond the paper -/

/-- (NSR) no responsibility for a safe strategy under complete information: if every label of
a group member occurs at most once in the tree and the group has a strategy under which the
event cannot occur (whatever the others do and however uncertainty is resolved), the group
bears no backward responsibility at any outcome that strategy allows -/
def NSR : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ σ : Profile S,
      (∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε) →
      ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-- (ULI) unused labels are irrelevant: adding a fresh label to the signature (assigned to any
agent) and relabelling the tree along the inclusion leaves responsibility unchanged.  The
paper has no signatures, so this is implicit there; formally it is needed to relate trees
with different numbers of labels, which the bijective (Relabel) cannot do. -/
def ULI : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I),
    (∀ y, ag' (some y) = ag y) → ∀ (T : GTree S O K), T.WF → ∀ (ε : Event O) [DecidablePred ε]
    (G : Group I) (q : Path (T.relabel (S.addLabelHom ι))),
      R.Rb _ ag' (T.relabel (S.addLabelHom ι)) ε G q = R.Rb S ag T ε G (q.relabelBack _) ∧
        R.Rf _ ag' (T.relabel (S.addLabelHom ι)) ε G q = R.Rf S ag T ε G (q.relabelBack _)

end RF

end Responsibility
