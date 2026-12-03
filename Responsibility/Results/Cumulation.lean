import Responsibility.Results.GSMlimit
import Responsibility.Results.LabelClosure
import Responsibility.Results.OCon
import Responsibility.Results.RelabelInv

/-!
# The cumulation trilemma

A backward responsibility function is *cumulative* if its value at an outcome is a sum, over
the group's decision nodes on the way there, of a term that depends only on the subtree at
the decision and the action taken:

  `R_b(o) = Σ_{v ∈ V_G on the path to o} c(T_v, a_v)`.                                 (CUM)

Variant 1 is of this form (`c = Δγ`, `Cumulation.lbods_CUM`).  This file shows that cumulation,
the bound `R_b ≤ 1` at the outcomes of a single decision with deterministic outcomes, and
(IND) + (GSM) + (IGC) with the load-and-shoot chain of `Results/GSMlimit.lean` cannot be had
together once a deterministic choice between a safe and a bad outcome is normalised as in
(Norm).  The argument is double counting.  Let `TH = {stop, go → J}` with `J = {safe, bad}`,
all nodes owned by one agent, and let `TH'` be its (IND)-merger, one node with the actions
stop, (go, safe), (go, bad).

1. The chain, (GSM) and (IGC) give `R_b(go, safe) ≥ 1` in `TH` (`one_node_two_safe`, read
   back through (IND)).
2. (CUM) at `TH` and at `J` as a tree of its own gives
   `R_b(go, bad) − R_b(go, safe) = c(J, bad) − c(J, safe) = R_b^J(bad) − R_b^J(safe)`
   (`Cumulation.cum_TH`): going on is charged once, whatever follows.
3. (Norm), carried to `J` by (Reindex), (IZP′), (IST), (OCon), (ULI) and (OwnOnly), gives
   `R_b^J(safe) = 0`, `R_b^J(bad) = 1` (`Cumulation.normDet`), so
   `R_b(go, bad) = R_b(go, safe) + 1 ≥ 2` (`Cumulation.cum_step`).
4. (IND) moves this to `TH'`: `R_b ≥ 2` after (go, bad) (`cum_two_le_bad`), against the
   bound.

Main results:
* `cumulation_trilemma`: no function has (CUMci), (DetBound), (IND), (GSM), (OwnOnly), the
  chain (OCon), (Relabel), (IATdec), (CFR), (ULI), (IOAci), and (Norm) with (Reindex), (IZP′),
  (IST); (OwnOnly) stands for (IGC) and (Anon), which it implies, and also carries (Norm) to
  the agents and group of `TH`;
* `cumulation_trilemma_lt`: the same with (Norm) weakened to `R_b(v2) < R_b(v5)` in its tree;
* `cumulation_trilemma_core`: the chain, (GSM), (IGC), (IND), (CUMci), (DetBound) and the
  single strict inequality `R_b^J(safe) < R_b^J(bad)` (no (Norm), no (OwnOnly));
* `cumulation_trilemma_resp`: the core form with the new axiom (DetResp) in its place.

Cumulation is required only under complete information, (CUMci), which is weaker than (CUM)
(`RF.CUM.ci`); all trees of the argument have complete information.  The literal (CUM) is
too strong where information sets matter: its term for the shooter's decision in the
load-and-shoot tree sees only the subtree of the scenario "not loaded", in which the event
cannot occur, and (CFR) then charges shooting there as well (`Cumulation.cum_CFR`), against
(NSR) (`Cumulation.no_CUM_CFR_NSR`).  Hence variant 6 is not cumulative
(`Cumulation.odrsuw_not_CUM`).

New properties, not in the catalogue: (CUM), (CUMci), (DetBound) and (DetResp).

Sanity check (`Cumulation.lbods_cumulation_profile`): variant 1 satisfies (CUM), (DetBound),
(DetResp), (OwnOnly), (IGC), (Anon), (GSM), (IND), (IOAci), (IST), (Reindex), (IZP′), (Norm),
(OCon), (Relabel) and (ULI), and fails (IATdec) and (CFR).  So the hypotheses of
`cumulation_trilemma` other than (IATdec) and (CFR) are jointly satisfiable, and so are those
of `cumulation_trilemma_resp` other than these two.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the per-decision terms of a cumulative function: a rational number for every signature,
agent assignment, event, group, tree (the subtree at the decision) and step from its root -/
abbrev CumTerm : Type 1 :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig), (S.Y → I) → (ε : Event O) → [DecidablePred ε] →
    Finset I → (t : GTree S O K) → Step t → K

namespace RF

variable (R : RF K)

/-- (CUM) cumulation, not in the catalogue: there is a per-decision term `c` such that at
every outcome position of a well-formed tree, backward responsibility is the sum of
`c(subtree at v, step taken at v)` over the group's decision nodes `v` on the path.

The term sees the whole signature, agent assignment, event and group (in Lean these are total
functions on all labels and outcomes; restricting them to the subtree would need a signature
per subtree), but nothing else of the tree: neither the path above `v` nor the other
branches.  A term depending only on the subtree with its agents, the event on its outcomes
and the group's members among its agents is a special case, so this (CUM) is weaker than the
informal one and the impossibility results below are correspondingly stronger. -/
def CUM : Prop :=
  ∃ c : CumTerm, ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), p.subtree.isOutcome = true →
      R.Rb S ag T ε G p = pathSum ag G T (fun q s => c S ag ε G q.subtree s) p

/-- (CUMci) cumulation under complete information, not in the catalogue: (CUM) required
only on trees in which every label occurs at most once.  The per-decision terms of variants
2–4 and of the prototype's CUM (`prototype/cum10.py`) range over the information set of the
decision, which on such trees is the decision alone (not formally verified for them). -/
def CUMci : Prop :=
  ∃ c : CumTerm, ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    (∀ y, T.countLabel y ≤ 1) →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), p.subtree.isOutcome = true →
      R.Rb S ag T ε G p = pathSum ag G T (fun q s => c S ag ε G q.subtree s) p

/-- (CUM) implies (CUMci) -/
theorem CUM.ci {R : RF K} (h : R.CUM) : R.CUMci := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun S ag T hT _ ε _ G p hp => hc S ag T hT ε G p hp⟩

/-- (DetBound) not in the catalogue: at every outcome of a tree consisting of one decision
node whose successors are all outcomes, backward responsibility is at most `1` (for every
group) -/
def DetBound : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K),
    (∀ a, (child a).isOutcome = true) → ∀ (ε : Event O) [DecidablePred ε] (G : Group I)
    (a : S.Act y), R.Rb S ag (.decision y child) ε G (.cons (.dec a) .here) ≤ 1

/-- (DetResp) strict responsiveness for deterministic choices, not in the catalogue: in a tree
consisting of one decision node of the group whose successors are all outcomes, an action
leading into the event carries strictly more backward responsibility than an action leading
outside it -/
def DetResp : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K),
    (∀ a, (child a).isOutcome = true) → ∀ (ε : Event O) [DecidablePred ε] (G : Group I),
    ag y ∈ G → ∀ a b : S.Act y, (child a).certain ε = true → (child b).certain ε = false →
      R.Rb S ag (.decision y child) ε G (.cons (.dec b) .here) <
        R.Rb S ag (.decision y child) ε G (.cons (.dec a) .here)

end RF

namespace Cumulation

open Examples RF.ShootIAT GSMlimit

/-! ### (OwnOnly) gives (IGC) and (Anon) -/

theorem ownOnly_IGC (R : RF K) (h : R.OwnOnly) : R.IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p

theorem ownOnly_Anon (R : RF K) (h : R.OwnOnly) : R.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact h S _ ag T ε (G.image f) G (fun y => (own_iff_image ag G f hf y).symm) p

/-! ### The two-stage tree and its inner node -/

/-- the inner node of `TH` (`0` = safe, `1` = bad) as a tree of its own -/
abbrev J {K : Type} : GTree SgH Bool K := .decision (some 0) childH

/-- the safe and the bad outcome of `J` -/
def jsafe {K : Type} : Path (J (K := K)) := .cons (.dec 0) .here
def jbad {K : Type} : Path (J (K := K)) := .cons (.dec 1) .here

theorem wfJ : (J (K := K)).WF := rfl
theorem ciJQ : ∀ y, (J (K := ℚ)).countLabel y ≤ 1 := by decide
theorem ciTHQ : ∀ y, (TH (K := ℚ)).countLabel y ≤ 1 := by decide
/-- the label counts do not depend on the field -/
theorem ciJ : ∀ y, (J (K := K)).countLabel y ≤ 1 := by
  intro y
  rcases y with _ | y
  · exact Nat.le_of_ble_eq_true rfl
  · fin_cases y; exact Nat.le_of_ble_eq_true rfl
theorem ciTH : ∀ y, (TH (K := K)).countLabel y ≤ 1 := by
  intro y
  rcases y with _ | y
  · exact Nat.le_of_ble_eq_true rfl
  · fin_cases y; exact Nat.le_of_ble_eq_true rfl

/-- double counting: under (CUMci), choosing badly after going on costs, relative to choosing
safely after going on, exactly what the bad choice costs relative to the safe one in `J`
alone -/
theorem cum_TH (R : RF K) (hCUM : R.CUMci) :
    R.Rb SgH agH TH ε' Finset.univ vH2 = R.Rb SgH agH TH ε' Finset.univ vH +
      (R.Rb SgH agH J ε' Finset.univ jbad - R.Rb SgH agH J ε' Finset.univ jsafe) := by
  obtain ⟨c, hc⟩ := hCUM
  rw [hc SgH agH TH wfTH ciTH ε' Finset.univ vH2 rfl, hc SgH agH TH wfTH ciTH ε' Finset.univ vH rfl,
    hc SgH agH J wfJ ciJ ε' Finset.univ jbad rfl, hc SgH agH J wfJ ciJ ε' Finset.univ jsafe rfl]
  have e1 : pathSum agH Finset.univ TH (fun q s => c SgH agH ε' Finset.univ q.subtree s) vH2 =
      c SgH agH ε' Finset.univ TH (.dec none) + (c SgH agH ε' Finset.univ J (.dec 1) + 0) := rfl
  have e2 : pathSum agH Finset.univ TH (fun q s => c SgH agH ε' Finset.univ q.subtree s) vH =
      c SgH agH ε' Finset.univ TH (.dec none) + (c SgH agH ε' Finset.univ J (.dec 0) + 0) := rfl
  have e3 : pathSum agH Finset.univ J (fun q s => c SgH agH ε' Finset.univ q.subtree s) jbad =
      c SgH agH ε' Finset.univ J (.dec 1) + 0 := rfl
  have e4 : pathSum agH Finset.univ J (fun q s => c SgH agH ε' Finset.univ q.subtree s) jsafe =
      c SgH agH ε' Finset.univ J (.dec 0) + 0 := rfl
  rw [e1, e2, e3, e4]
  ring

/-- the forced value of `one_node_two_safe`, read back through (IND): going on and then
choosing safely carries at least `1` -/
theorem one_le_TH_safe (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC) (hIND : R.IND) :
    1 ≤ R.Rb SgH agH TH ε' Finset.univ vH := by
  have e8 := (one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND).1
  have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5 v).1 rfl
  rw [vH_back] at this
  rw [← this]
  exact e8

/-- the successors of the merged node are outcomes -/
theorem childH'_outcome : ∀ a, (childH' (K := K) a).isOutcome = true := by
  intro a
  rcases a with i | k
  · fin_cases i <;> rfl
  · fin_cases k; rfl

/-- under (CUMci), any strict preference of the bad over the safe choice in `J` pushes the
bad action of the merged one-node tree above `1` -/
theorem bad_gt_one (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC) (hIND : R.IND)
    (hCUM : R.CUMci)
    (hresp : R.Rb SgH agH J ε' Finset.univ jsafe < R.Rb SgH agH J ε' Finset.univ jbad) :
    1 < R.Rb SgH' agH' TH' ε' Finset.univ vbad := by
  have h1 := one_le_TH_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND
  have h2 := cum_TH R hCUM
  have h3 : 1 < R.Rb SgH agH TH ε' Finset.univ vH2 := by rw [h2]; linarith
  have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5 vbad).1 rfl
  rw [vH2_back] at this
  show 1 < R.Rb SgH' (fun z : Option SgH.Y => z.elim (agH none) agH) TH' ε' Finset.univ vbad
  rw [this]
  exact h3

/-! ### (Norm) carried to the deterministic choice `J`

`MinProb.T 0 1` (Fig. 1(c) with `p = 0`, `q = 1`) becomes `J` in six steps: (Reindex) puts
the zero-probability branch of each chance node at `none`, (IZP′) removes it, (IST) removes
the chance nodes, now with a single successor, (OCon) collapses the outcomes to their
membership in the event, (ULI) adds the label of the outer node of `TH`, and (OwnOnly) passes
from the agent `()` and group `{()}` to the agent assignment `agH` and group `univ` of `TH`. -/

namespace NormDet

/-- re-indexing the first chance node: the zero-probability branch `1` becomes `none` -/
def e0 : (Ix.opt (.fin 0)).T ≃ (Ix.fin 1).T where
  toFun j := Option.elim j 1 fun _ => 0
  invFun := ![some 0, none]
  left_inv j := by cases j with | none => rfl | some k => fin_cases k; rfl
  right_inv i := by fin_cases i <;> rfl

/-- re-indexing the second chance node: the zero-probability branch `0` becomes `none` -/
def e1 : (Ix.opt (.fin 0)).T ≃ (Ix.fin 1).T where
  toFun j := Option.elim j 0 fun _ => 1
  invFun := ![none, some 0]
  left_inv j := by cases j with | none => rfl | some k => fin_cases k; rfl
  right_inv i := by fin_cases i <;> rfl

/-- the tree of (Norm) after re-indexing -/
def T1 {K : Type} [Field K] : GTree MinProb.Sg (Fin 6) K :=
  .decision 0 ![.chance (.opt (.fin 0)) (fun j => ![1 - 0, 0] (e0 j)) (fun j => ![.outcome 2, .outcome 3] (e0 j)),
    .chance (.opt (.fin 0)) (fun j => ![1 - 1, 1] (e1 j)) (fun j => ![.outcome 4, .outcome 5] (e1 j))]

def h1 {K : Type} [Field K] : Ctx (SigHom.id MinProb.Sg) Responsibility.Reindex (MinProb.TK (0 : K) 1) T1 :=
  Ctx.decision (S := MinProb.Sg) (S' := MinProb.Sg) (O := Fin 6) (φ := SigHom.id MinProb.Sg)
    (L := Responsibility.Reindex) (0 : Fin 1) fun b => match b with
    | 0 => Ctx.here (Reindex.chn (.fin 1) (.opt (.fin 0)) e0 ![1 - 0, 0] ![.outcome 2, .outcome 3])
    | 1 => Ctx.here (Reindex.chn (.fin 1) (.opt (.fin 0)) e1 ![1 - 1, 1] ![.outcome 4, .outcome 5])

/-- the zero-probability branches removed -/
def T2 {K : Type} [Field K] : GTree MinProb.Sg (Fin 6) K :=
  .decision 0 ![.chance (.fin 0) (fun i => ![1 - 0, 0] (e0 (some i)))
      (fun i => ![.outcome 2, .outcome 3] (e0 (some i))),
    .chance (.fin 0) (fun i => ![1 - 1, 1] (e1 (some i))) (fun i => ![.outcome 4, .outcome 5] (e1 (some i)))]

def h2 {K : Type} [Field K] : Ctx (SigHom.id MinProb.Sg) Responsibility.IZP (T1 (K := K)) T2 :=
  Ctx.decision (S := MinProb.Sg) (S' := MinProb.Sg) (O := Fin 6) (φ := SigHom.id MinProb.Sg)
    (L := Responsibility.IZP) (0 : Fin 1) fun b => match b with
    | 0 => Ctx.here (IZP.zero (.fin 0) (fun j => ![1 - 0, 0] (e0 j))
        (fun j => ![.outcome 2, .outcome 3] (e0 j)) rfl)
    | 1 => Ctx.here (IZP.zero (.fin 0) (fun j => ![1 - 1, 1] (e1 j))
        (fun j => ![.outcome 4, .outcome 5] (e1 j)) (sub_self 1))

/-- the chance nodes with a single successor removed -/
def T3 {K : Type} : GTree MinProb.Sg (Fin 6) K := .decision 0 ![.outcome 2, .outcome 5]

def h3 {K : Type} [Field K] : Ctx (SigHom.id MinProb.Sg) Responsibility.IST (T2 (K := K)) T3 :=
  Ctx.decision (S := MinProb.Sg) (S' := MinProb.Sg) (O := Fin 6) (φ := SigHom.id MinProb.Sg)
    (L := Responsibility.IST) (0 : Fin 1) fun b => match b with
    | 0 => Ctx.here (IST.chn (fun i => ![1 - 0, 0] (e0 (some i))) (GTree.outcome (S := MinProb.Sg) 2))
    | 1 => Ctx.here (IST.chn (fun i => ![1 - 1, 1] (e1 (some i))) (GTree.outcome (S := MinProb.Sg) 5))

theorem wf0 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (MinProb.TK (0 : K) 1).WF := by simp [T1, T2, T3, MinProb.TK, e0, e1, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, List.map_nil] <;> repeat' constructor
theorem wf1 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (T1 (K := K)).WF := by simp [T1, T2, T3, MinProb.TK, e0, e1, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, List.map_nil] <;> repeat' constructor
theorem wf2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (T2 (K := K)).WF := by simp [T1, T2, T3, MinProb.TK, e0, e1, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, List.map_nil] <;> repeat' constructor
theorem wf3 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (T3 (K := K)).WF := rfl

/-- outcomes collapsed to their membership in the event -/
def g (o : Fin 6) : Bool := decide (MinProb.ε o)

theorem hg : ∀ o, ε' (g o) ↔ MinProb.ε o := fun _ => ⟨of_decide_eq_true, decide_eq_true⟩

abbrev T4 {K : Type} : GTree MinProb.Sg Bool K := (T3 (K := K)).mapO g

/-- the inclusion into the signature of `TH` -/
abbrev φ5 : SigHom MinProb.Sg (MinProb.Sg.addLabel (.opt (.fin 0))) :=
  MinProb.Sg.addLabelHom (.opt (.fin 0))

abbrev T5 {K : Type} : GTree SgH Bool K := T4.relabel φ5

/-- the agent `()` owns every label -/
def ag5 : SgH.Y → Unit := fun _ => ()

theorem wf4 : (T4 (K := K)).WF := rfl

theorem hc5 {K : Type} : ∀ b : Fin 2, ((![GTree.outcome 2, GTree.outcome 5] (φ5.actBack (y := 0) b) :
    GTree MinProb.Sg (Fin 6) K).mapO g).relabel φ5 = childH b := by
  intro b; fin_cases b <;> rfl

theorem h5 {K : Type} : (T5 (K := K)) = J := congrArg (GTree.decision (S := SgH) (some 0)) (funext hc5)

theorem cond3 {K : Type} [Field K] : ∀ l ∈ (h3 (K := K)).locals, ∀ y ∈ l.2.2.label?, (T3 (K := K)).countLabel y = 0 := by
  intro l hl y hy
  have : h3.locals =
      [⟨_, _, IST.chn (fun i => ![(1 : K) - 0, 0] (e0 (some i))) (GTree.outcome (S := MinProb.Sg) 2)⟩,
        ⟨_, _, IST.chn (fun i => ![(1 : K) - 1, 1] (e1 (some i))) (GTree.outcome (S := MinProb.Sg) 5)⟩] := rfl
  rw [this] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp [IST.label?] at hy

theorem cond2 {K : Type} [Field K] : ∀ l ∈ (h2 (K := K)).locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 →
    (T2 (K := K)).countLabel y = 0 := by
  intro l hl y hy
  have : h2.locals =
      [⟨_, _, IZP.zero (.fin 0) (fun j => ![(1 : K) - 0, 0] (e0 j))
          (fun j => ![GTree.outcome (S := MinProb.Sg) 2, .outcome 3] (e0 j)) rfl⟩,
        ⟨_, _, IZP.zero (.fin 0) (fun j => ![(1 : K) - 1, 1] (e1 j))
          (fun j => ![GTree.outcome (S := MinProb.Sg) 4, .outcome 5] (e1 j)) (sub_self 1)⟩] := rfl
  rw [this] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact absurd rfl hy

/-- backward values at outcomes of `J` are those at the corresponding outcomes of the tree of
(Norm) -/
theorem transfer (R : RF K) (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST) (hO : R.OCon)
    (hL : R.ULI) (hOwn : R.OwnOnly) (q : Path (J (K := K))) (q5 : Path (T5 (K := K)))
    (q3 : Path (T3 (K := K))) (q2 : Path (T2 (K := K)))
    (q1 : Path (T1 (K := K))) (v : Path (MinProb.TK (0 : K) 1)) (e5 : q5.cast h5 = q)
    (e3 : (q5.relabelBack φ5).mapOBack g = q3) (o3 : q3.subtree.isOutcome = true)
    (e2 : h3.back IST.bk q3 = q2) (o2 : q2.subtree.isOutcome = true)
    (e1 : h2.back IZP.bk q2 = q1) (o1 : q1.subtree.isOutcome = true)
    (e0 : h1.back Reindex.bk q1 = v) :
    R.Rb SgH agH J ε' Finset.univ q =
      R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G v := by
  subst e5 e3 e2 e1 e0
  calc R.Rb SgH agH J ε' Finset.univ (q5.cast h5)
      = R.Rb SgH agH T5 ε' Finset.univ q5 := (R.Rb_cast agH ε' Finset.univ h5 q5).symm
    _ = R.Rb SgH ag5 T5 ε' MinProb.G q5 :=
        ((hOwn SgH ag5 agH T5 ε' MinProb.G Finset.univ
          (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_singleton_self _⟩) q5).1).symm
    _ = R.Rb MinProb.Sg MinProb.ag T4 ε' MinProb.G (q5.relabelBack φ5) :=
        (hL MinProb.Sg (.opt (.fin 0)) MinProb.ag ag5 (fun _ => rfl) T4 wf4 ε' MinProb.G q5).1
    _ = R.Rb MinProb.Sg MinProb.ag T3 MinProb.ε MinProb.G ((q5.relabelBack φ5).mapOBack g) :=
        (hO MinProb.Sg MinProb.ag T3 wf3 MinProb.ε ε' g hg MinProb.G _).1
    _ = R.Rb MinProb.Sg MinProb.ag T2 MinProb.ε MinProb.G (h3.back IST.bk _) :=
        (hST MinProb.Sg MinProb.ag wf2 wf3 h3 MinProb.ε MinProb.G cond3 _).1 o3
    _ = R.Rb MinProb.Sg MinProb.ag T1 MinProb.ε MinProb.G (h2.back IZP.bk _) :=
        (hZ MinProb.Sg MinProb.ag wf1 wf2 h2 MinProb.ε MinProb.G cond2 _).1 o2
    _ = R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (h1.back Reindex.bk _) :=
        (hRe MinProb.Sg MinProb.ag wf0 wf1 h1 MinProb.ε MinProb.G trivial _).1 o1

theorem cast_safe {K : Type} : (Path.cons (t := T5 (K := K)) (.dec (0 : Fin 2)) .here).cast h5 = jsafe :=
  (Path.cast_cons_dec hc5 h5 (0 : Fin 2) .here).trans
    (congrArg (Path.cons (t := J) (.dec (0 : Fin 2))) (Path.cast_here (hc5 0)))

theorem cast_bad {K : Type} : (Path.cons (t := T5 (K := K)) (.dec (1 : Fin 2)) .here).cast h5 = jbad :=
  (Path.cast_cons_dec hc5 h5 (1 : Fin 2) .here).trans
    (congrArg (Path.cons (t := J) (.dec (1 : Fin 2))) (Path.cast_here (hc5 1)))

end NormDet

open NormDet in
/-- the outcomes of `J` carry the backward values of the outcomes `v2` (safe) and `v5` (bad)
of the tree of (Norm) -/
theorem normDet_eq (R : RF K) (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST) (hO : R.OCon)
    (hL : R.ULI) (hOwn : R.OwnOnly) :
    R.Rb SgH agH J ε' Finset.univ jsafe =
        R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v2K 0 1) ∧
      R.Rb SgH agH J ε' Finset.univ jbad =
        R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v5K 0 1) :=
  ⟨transfer R hRe hZ hST hO hL hOwn jsafe _ (.cons (.dec 0) .here) _ _ (MinProb.v2K 0 1) cast_safe
      rfl rfl rfl rfl rfl rfl rfl,
    transfer R hRe hZ hST hO hL hOwn jbad _ (.cons (.dec 1) .here) _ _ (MinProb.v5K 0 1) cast_bad
      rfl rfl rfl rfl rfl rfl rfl⟩

/-- (Norm), carried to `J`: the safe choice carries `0`, the bad one `1` -/
theorem normDet (R : RF K) (hN : R.Norm) (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST)
    (hO : R.OCon) (hL : R.ULI) (hOwn : R.OwnOnly) :
    R.Rb SgH agH J ε' Finset.univ jsafe = 0 ∧ R.Rb SgH agH J ε' Finset.univ jbad = 1 := by
  obtain ⟨e0, e1⟩ := normDet_eq R hRe hZ hST hO hL hOwn
  exact ⟨e0.trans hN.2.2, e1.trans hN.2.1⟩

/-- F41's step: with (CUMci) and (Norm) (carried to `J`), choosing badly after going on costs
exactly `1` more than choosing safely after going on -/
theorem cum_step (R : RF K) (hCUM : R.CUMci) (hN : R.Norm) (hRe : R.Reindex) (hZ : R.IZP')
    (hST : R.IST) (hO : R.OCon) (hL : R.ULI) (hOwn : R.OwnOnly) :
    R.Rb SgH agH TH ε' Finset.univ vH2 = R.Rb SgH agH TH ε' Finset.univ vH + 1 := by
  obtain ⟨n0, n1⟩ := normDet R hN hRe hZ hST hO hL hOwn
  rw [cum_TH R hCUM, n0, n1, sub_zero]

end Cumulation

open Examples RF.ShootIAT GSMlimit Cumulation

/-- **The cumulation trilemma, core form.**  No responsibility function satisfies the
load-and-shoot chain ((OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci)), (GSM), (IGC),
(IND), cumulation under complete information (CUMci) and the bound (DetBound), if it prefers
the bad to the safe choice of the deterministic one-node tree `J` in the strict sense
`R_b(safe) < R_b(bad)`. -/
theorem cumulation_trilemma_core (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC)
    (hIND : R.IND) (hCUM : R.CUMci) (hB : R.DetBound)
    (hresp : R.Rb SgH agH J ε' Finset.univ jsafe < R.Rb SgH agH J ε' Finset.univ jbad) : False := by
  have h1 := bad_gt_one R hO hRel hI hC hA hL hIOAci hG hIGC hIND hCUM hresp
  have h2 : R.Rb SgH' agH' TH' ε' Finset.univ vbad ≤ 1 :=
    hB SgH' agH' none childH' childH'_outcome ε' Finset.univ (Sum.inl 1)
  exact absurd h2 (not_le.2 h1)

/-- the cumulation trilemma with the new axiom (DetResp) in place of the strict preference -/
theorem cumulation_trilemma_resp (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC)
    (hIND : R.IND) (hCUM : R.CUMci) (hB : R.DetBound) (hD : R.DetResp) : False :=
  cumulation_trilemma_core R hO hRel hI hC hA hL hIOAci hG hIGC hIND hCUM hB
    (hD SgH agH (some 0) childH (fun a => by fin_cases a <;> rfl) ε' Finset.univ
      (Finset.mem_univ _) 1 0 rfl rfl)

/-- F41's double counting: with the chain, (GSM), (OwnOnly), (IND), (CUMci) and (Norm) (carried
to `J` by (Reindex), (IZP′), (IST)), the bad action of the merged one-node tree carries at
least `2`, while the two safe ones carry at least `1` (`one_node_two_safe`) -/
theorem cum_two_le_bad (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hOwn : R.OwnOnly) (hIND : R.IND)
    (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST) (hN : R.Norm) (hCUM : R.CUMci) :
    2 ≤ R.Rb SgH' agH' TH' ε' Finset.univ vbad := by
  have hA : R.Anon := ownOnly_Anon R hOwn
  have hIGC : R.IGC := ownOnly_IGC R hOwn
  have h1 := one_le_TH_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND
  have h3 : 2 ≤ R.Rb SgH agH TH ε' Finset.univ vH2 := by
    rw [cum_step R hCUM hN hRe hZ hST hO hL hOwn]; linarith
  have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5 vbad).1 rfl
  rw [vH2_back] at this
  show 2 ≤ R.Rb SgH' (fun z : Option SgH.Y => z.elim (agH none) agH) TH' ε' Finset.univ vbad
  rw [this]
  exact h3

/-- the cumulation trilemma with the backward part of (Norm) weakened to the strict inequality
`R_b(v2) < R_b(v5)` in Fig. 1(c) with `p = 0`, `q = 1` -/
theorem cumulation_trilemma_lt (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hOwn : R.OwnOnly) (hIND : R.IND)
    (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST)
    (hN : R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v2K 0 1) <
      R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v5K 0 1))
    (hCUM : R.CUMci) (hB : R.DetBound) : False := by
  obtain ⟨e0, e1⟩ := normDet_eq R hRe hZ hST hO hL hOwn
  exact cumulation_trilemma_core R hO hRel hI hC (ownOnly_Anon R hOwn) hL hIOAci hG
    (ownOnly_IGC R hOwn) hIND hCUM hB (by rw [e0, e1]; exact hN)

/-- **The cumulation trilemma.**  No responsibility function satisfies cumulation under complete
information (CUMci), the bound `R_b ≤ 1` for a single decision with deterministic outcomes
(DetBound), (IND), (GSM), (OwnOnly), the load-and-shoot chain ((OCon), (Relabel), (IATdec),
(CFR), (ULI), (IOAci)), and (Norm) with the invariances (Reindex), (IZP′), (IST) that carry it to a
deterministic choice.  (OwnOnly) stands for (IGC) and (Anon), which it implies, and is needed
to carry (Norm) to the agent assignment and group of the hand-over tree.  Of (Norm) only the
backward values are used, and only through `R_b(v2) < R_b(v5)` (`cumulation_trilemma_lt`). -/
theorem cumulation_trilemma (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hOwn : R.OwnOnly) (hIND : R.IND)
    (hRe : R.Reindex) (hZ : R.IZP') (hST : R.IST) (hN : R.Norm) (hCUM : R.CUMci)
    (hB : R.DetBound) : False :=
  cumulation_trilemma_lt R hO hRel hI hC hL hIOAci hG hOwn hIND hRe hZ hST
    (by rw [hN.2.1, hN.2.2]; exact zero_lt_one) hCUM hB

/-! ### Why cumulation is required under complete information only

Under the literal (CUM), the term of the shooter's decision in the load-and-shoot tree depends
only on its subtree, which for the scenario "not loaded" is the tree `{pass → 3, shoot → 4}`
in which the event cannot occur; so (CFR) charges shooting there `1` as well
(`Cumulation.cum_CFR`), against (NSR).  Variant 6 has (CFR) and (NSR), so it is not cumulative
(`Cumulation.odrsuw_not_CUM`); the information set of the shooter is what (CUMci) leaves out. -/

namespace Cumulation

/-- the "not loaded" subtree of the load-and-shoot tree as a tree of its own -/
abbrev Tnl : GTree Shoot.Sg (Fin 7) K := .decision 0 ![.outcome 3, .outcome 4]

/-- under (CUM), (CFR) charges shooting in the tree `{pass → 3, shoot → 4}`, where the event
(outcome 6) cannot occur -/
theorem cum_CFR (R : RF ℚ) (hCUM : R.CUM) (hC : R.CFR) :
    R.Rb Shoot.Sg Shoot.ag Tnl Shoot.ε Shoot.G (.cons (.dec 1) .here) = 1 := by
  obtain ⟨c, hc⟩ := hCUM
  have e1 := hc Shoot.Sg Shoot.ag Shoot.T Shoot.wf Shoot.ε Shoot.G Shoot.v4 rfl
  have e2 := hc Shoot.Sg Shoot.ag Tnl (by decide) Shoot.ε Shoot.G (.cons (.dec 1) .here) rfl
  have p1 : pathSum Shoot.ag Shoot.G Shoot.T (fun q s => c Shoot.Sg Shoot.ag Shoot.ε Shoot.G q.subtree s)
      Shoot.v4 = 0 + (c Shoot.Sg Shoot.ag Shoot.ε Shoot.G Tnl (.dec 1) + 0) := rfl
  have p2 : pathSum Shoot.ag Shoot.G Tnl (fun q s => c Shoot.Sg Shoot.ag Shoot.ε Shoot.G q.subtree s)
      (.cons (.dec 1) .here) = c Shoot.Sg Shoot.ag Shoot.ε Shoot.G Tnl (.dec 1) + 0 := rfl
  have hC' : R.Rb Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v4 = 1 := hC
  rw [e1, p1] at hC'
  rw [e2, p2]
  linarith

/-- the literal (CUM) is incompatible with (CFR) and (NSR) -/
theorem no_CUM_CFR_NSR (R : RF ℚ) (hCUM : R.CUM) (hC : R.CFR) (hN : R.NSR) : False := by
  have h1 := cum_CFR R hCUM hC
  have h0 := hN Shoot.Sg Shoot.ag Tnl (by decide) Shoot.ε Shoot.G (fun y _ => by fin_cases y; decide)
    (fun _ => 1) (Path.forall_of_all (by decide +kernel)) (.cons (.dec 1) .here) rfl (by decide)
  rw [h0] at h1
  exact zero_ne_one h1

/-- variant 6 is not cumulative in the literal sense -/
theorem odrsuw_not_CUM : ¬ (odrsuw (ownerInfos ℚ)).CUM := fun h => no_CUM_CFR_NSR _ h odrsuw_CFR odrsuw_NSR

end Cumulation

/-! ### Sanity check: variant 1 -/

namespace Cumulation

section lbods
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- a decision node whose successors are all outcomes is well-formed -/
theorem wf_of_outcomes {y : S.Y} {child : S.Act y → GTree S O K}
    (hc : ∀ a, (child a).isOutcome = true) : (GTree.decision y child).WF := by
  have h : ∀ a, ∃ o, child a = .outcome o := fun a => by
    cases h : child a with
    | outcome o => exact ⟨o, rfl⟩
    | decision _ _ => have := hc a; rw [h] at this; simp [GTree.isOutcome] at this
    | ambiguity _ _ => have := hc a; rw [h] at this; simp [GTree.isOutcome] at this
    | chance _ _ _ => have := hc a; rw [h] at this; simp [GTree.isOutcome] at this
  unfold GTree.WF GTree.wfB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · obtain ⟨o, ho⟩ := h a; rw [ho]; rfl
  · obtain ⟨o, ho⟩ := h a; rw [ho]; rfl

theorem gammaT_outcome (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (o : O) :
    gammaT ag G ε (.outcome o : GTree S O K) = if ε o then 1 else 0 := by
  apply le_antisymm
  · exact (pmin_le _ S.defaultProfile).trans ((pmin_le _ S.defaultProfile).trans
      (rmin_le _ (Res.default (.outcome o : GTree S O K))))
  · exact le_pmin fun σ => le_pmin fun τ => le_rmin fun r => le_of_eq rfl

theorem gammaT_nonneg (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {t : GTree S O K} (ht : t.WF) : 0 ≤ gammaT ag G ε t :=
  le_pmin fun σ => le_pmin fun τ => le_rmin fun r => like_nonneg ag G ε σ τ t ht r

theorem gammaT_le_one (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {t : GTree S O K} (ht : t.WF) : gammaT ag G ε t ≤ 1 :=
  (pmin_le _ S.defaultProfile).trans ((pmin_le _ S.defaultProfile).trans
    ((rmin_le _ (Res.default t)).trans (like_le_one ag G ε _ _ t ht _)))

/-- variant 1 at a single decision: the term of the decision, if it is the group's -/
theorem Rb_lbods_one_node (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {y : S.Y}
    (child : S.Act y → GTree S O K) (a : S.Act y) :
    Rb_lbods ag G ε (.decision y child) (.cons (.dec a) .here) =
      if ag y ∈ G then gammaT ag G ε (child a) - gammaT ag G ε (.decision y child) else 0 := by
  have e : Rb_lbods ag G ε (.decision y child) (.cons (.dec a) .here) =
      (if (GTree.decision y child).isGdec ag G = true then
        dgammaT ag G ε (.decision y child) (.dec a) else 0) + 0 := rfl
  rw [e, add_zero]
  by_cases hy : ag y ∈ G
  · simp only [GTree.isGdec, hy, decide_true, ↓reduceIte]; rfl
  · simp only [GTree.isGdec, hy, decide_false, Bool.false_eq_true, ↓reduceIte]

end lbods

/-- variant 1 is cumulative, with the term `Δγ` -/
theorem lbods_CUM : (lbods K).CUM :=
  ⟨fun _ ag ε _ G t s => dgammaT ag G ε t s, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- variant 1 satisfies the bound -/
theorem lbods_DetBound : (lbods K).DetBound := by
  intro I O _ S ag y child hc ε _ G a
  show Rb_lbods ag G ε (.decision y child) (.cons (.dec a) .here) ≤ 1
  have hwf := wf_of_outcomes hc
  rw [Rb_lbods_one_node]
  split_ifs
  · have h1 := gammaT_le_one ag G ε (hwf.decision a)
    have h2 := gammaT_nonneg ag G ε hwf
    linarith
  · norm_num

/-- variant 1 is strictly responsive at deterministic choices -/
theorem lbods_DetResp : (lbods K).DetResp := by
  intro I O _ S ag y child hc ε _ G hy a b ha hb
  show Rb_lbods ag G ε (.decision y child) (.cons (.dec b) .here) <
    Rb_lbods ag G ε (.decision y child) (.cons (.dec a) .here)
  simp only [Rb_lbods_one_node, hy, ↓reduceIte]
  have hout : ∀ x, ∃ o, child x = .outcome o := fun x => by
    cases h : child x with
    | outcome o => exact ⟨o, rfl⟩
    | decision _ _ => have := hc x; rw [h] at this; simp [GTree.isOutcome] at this
    | ambiguity _ _ => have := hc x; rw [h] at this; simp [GTree.isOutcome] at this
    | chance _ _ _ => have := hc x; rw [h] at this; simp [GTree.isOutcome] at this
  obtain ⟨oa, hoa⟩ := hout a
  obtain ⟨ob, hob⟩ := hout b
  rw [hoa] at ha ⊢
  rw [hob] at hb ⊢
  have ha' : ε oa := of_decide_eq_true ha
  have hb' : ¬ ε ob := of_decide_eq_false hb
  simp only [gammaT_outcome, ha', hb', ↓reduceIte]
  linarith

/-- variant 1 depends on the agent assignment and the group only through membership -/
theorem lbods_OwnOnly : (lbods K).OwnOnly :=
  fun _ _ _ _ ε _ _ _ h p => ⟨Rb_lbods_congr_own ε h p, Rf_lbods_congr_own ε h p⟩

/-- **Sanity check.**  Variant 1 satisfies (CUM), (CUMci), (DetBound), (DetResp), (OwnOnly),
(IGC), (Anon), (GSM), (IND), (IOAci), (IST), (Reindex), (IZP′), (Norm), (OCon), (Relabel) and
(ULI), and fails (IATdec) and (CFR): of the hypotheses of `cumulation_trilemma` and
`cumulation_trilemma_resp` it violates exactly these two. -/
theorem lbods_cumulation_profile :
    (lbods ℚ).CUM ∧ (lbods ℚ).CUMci ∧ (lbods ℚ).DetBound ∧ (lbods ℚ).DetResp ∧ (lbods ℚ).OwnOnly ∧ (lbods ℚ).IGC ∧ (lbods ℚ).Anon ∧
      (lbods ℚ).GSM ∧ (lbods ℚ).IND ∧ (lbods ℚ).IOAci ∧ (lbods ℚ).IST ∧ (lbods ℚ).Reindex ∧ (lbods ℚ).IZP' ∧ (lbods ℚ).Norm ∧
      (lbods ℚ).OCon ∧ (lbods ℚ).Relabel ∧ (lbods ℚ).ULI ∧ ¬ (lbods ℚ).IATdec ∧ ¬ (lbods ℚ).CFR :=
  ⟨lbods_CUM, lbods_CUM.ci, lbods_DetBound, lbods_DetResp, lbods_OwnOnly, lbods_IGC, lbods_Anon, lbods_GSM,
    lbods_IND, lbods_IOAci, lbods_IST, lbods_Reindex, lbods_IZP', lbods_Norm, lbods_OCon, lbods_Relabel, lbods_ULI,
    lbods_not_IATdec, lbods_not_CFR⟩

end Cumulation

end Responsibility
