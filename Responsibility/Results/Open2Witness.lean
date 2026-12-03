import Responsibility.Results.SweepDom
import Responsibility.Results.RecallGSA

/-!
# Round 2: counterexamples for variants 1–4 (group additivity, (JFR) forms, (DomZero))

All values by kernel computation.

* **quwods (2): (GSA), (GSApgr), (GA) fail** (`quwods_not_GSA`, `quwods_not_GSApgr`, `quwods_not_GA`):
  `Examples.O2Dis`, the rock throwing tree with complete information (`j` first, `i` seeing
  `j`'s choice, harm if anyone throws).  At "`j` throws, `i` does not" the pair has `1` (the
  pair could have avoided the harm), each member `0` (each alone could not, in the worst case
  over the other); also at `j`'s node forward.
* **odquwns (4): (GSA), (GSApgr), (GA) fail** (`odquwns_not_GSA`, `odquwns_not_GSApgr`, `odquwns_not_GA`):
  `Examples.O2Neg`: `i` chooses between `j`'s node (safe / harm) and an ambiguity (safe /
  harm).  For `i` alone both actions carry risk `1`, so no negligence; for the pair the first
  action is riskless, so the second is negligent (`1`).  Complete information.
* **odquws (3): (GA) fails** (`odquws_not_GA`): `Examples.O2Con`, harm iff both throw, `i` not
  seeing `j`: each member `1`, the pair `1`.  ((GSA) holds for odquws, `Results/Open2Group.lean`.)
* **lbods (1): (GA), (GSA), (GSApgr) fail at a chance node** (`lbods_not_GA`, `lbods_not_GSA`,
  `lbods_not_GSApgr`): Lean's forward value of variant 1 is `max_s Δγ` at every position and does
  not depend on the group; at the root of `Examples.O2Chn` (a fair coin before an information set
  whose two members are mirror images) the guaranteed likelihood is `½` at the root and `0`
  below, so `R_f = −½` for every group, and `−½ ≤ −1` fails (`G = G' = ∅`, perfect group recall
  holds vacuously).  This is an artefact of evaluating forward responsibility at a chance node;
  the axioms quantify over all positions.  The backward part of (GA) holds for lbods
  (`Results/Open2Group.lean`).
* **(JFRci), (JFRpgr) fail for 2, 3, 4** (`quwods_not_JFRci` … `odquwns_not_JFRpgr`):
  `Examples.O2Amb`, `i` chooses between an ambiguity (harm, or `j`'s node) and safety; `j`
  then chooses harm.  The pair has complete information and there is no chance node; the pair
  gets `2` (one unit at each node).
* **(DomZeroCI), (DomZeroPGR) fail for 1–4** (`lbods_not_DomZeroCI` … `odquwns_not_DomZeroPGR`): the
  zero-reach tree `L 0`: the lone node `U1` behind a chance branch of probability `0`; the plan
  "harm at `U1`" is root-dominant (the likelihood is `0` whatever is chosen), but variants 1–4
  do not weigh by reach probability and give `1`.  (The positive-probability form is not in the
  tables; eodpsuw, eodksuw weigh by reach probability, `eodpsuw_DomZeroPGR`.)
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.O2

abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }
/-- label `0` is `j`'s, labels `1`, `2` are `i`'s -/
def ag : Fin 3 → Fin 2 := ![0, 1, 1]
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))
def o0 : GTree Sg (Fin 2) ℚ := .outcome 0
def o1 : GTree Sg (Fin 2) ℚ := .outcome 1

abbrev Sg2 : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
def ag2 : Fin 2 → Fin 2 := ![0, 1]
def p0 : GTree Sg2 (Fin 2) ℚ := .outcome 0
def p1 : GTree Sg2 (Fin 2) ℚ := .outcome 1

end Examples.O2

open Examples.O2

/-! ### quwods: (GSA), (GSApgr), (GA) -/

namespace Examples.O2Dis

def T : GTree Sg (Fin 2) ℚ := .decision 0 ![.decision 1 ![o0, o1], .decision 2 ![o1, o1]]
/-- `j` throws, `i` does not -/
def o : Path T := .cons (.dec 1) (.cons (.dec 0) .here)

theorem wf : T.WF := by decide +kernel
theorem ci : ∀ y, ag y ∈ ({0} ∪ {1} : Finset (Fin 2)) → T.countLabel y ≤ 1 := by decide +kernel

theorem vals : (quwods (ownerInfos ℚ)).Rb Sg ag T ε ({0} ∪ {1}) o = 1 ∧
    (quwods (ownerInfos ℚ)).Rb Sg ag T ε {0} o = 0 ∧ (quwods (ownerInfos ℚ)).Rb Sg ag T ε {1} o = 0 := by
  decide +kernel

end Examples.O2Dis

theorem quwods_not_GSApgr : ¬ (quwods (ownerInfos ℚ)).GSApgr := by
  intro h
  have hp : Examples.O2Dis.T.PerfectGroupRecall ag ({0} ∪ {1}) :=
    GTree.perfectGroupRecall_of_ci (S := Sg) (O := Fin 2) (I := Fin 2) ag ({0} ∪ {1})
      (T := Examples.O2Dis.T) (by exact Examples.O2Dis.ci)
  have := (h Sg ag Examples.O2Dis.T Examples.O2Dis.wf ε {0} {1} hp Examples.O2Dis.o).1
  obtain ⟨e1, e2, e3⟩ := Examples.O2Dis.vals
  rw [e1, e2, e3] at this
  norm_num at this

theorem quwods_not_GSA : ¬ (quwods (ownerInfos ℚ)).GSA := fun h => quwods_not_GSApgr (RF.GSA_GSApgr _ h)

theorem quwods_not_GA : ¬ (quwods (ownerInfos ℚ)).GA := by
  intro h
  have := (h Sg ag Examples.O2Dis.T Examples.O2Dis.wf ε {0} {1} (by decide) Examples.O2Dis.o).1
  obtain ⟨e1, e2, e3⟩ := Examples.O2Dis.vals
  rw [e1, e2, e3] at this
  norm_num at this

/-! ### odquwns: (GSA), (GSApgr), (GA) -/

namespace Examples.O2Neg

def T : GTree Sg2 (Fin 2) ℚ := .decision 0 ![.decision 1 ![p0, p1], .ambiguity (.fin 1) ![p0, p1]]
/-- `i` takes the ambiguity, which resolves safely -/
def o : Path T := .cons (.dec 1) (.cons (.amb 0) .here)

theorem wf : T.WF := by decide +kernel
theorem ci : ∀ y, ag2 y ∈ ({0} ∪ {1} : Finset (Fin 2)) → T.countLabel y ≤ 1 := by decide +kernel

theorem vals : (odquwns (ownerInfos ℚ)).Rb Sg2 ag2 T ε ({0} ∪ {1}) o = 1 ∧
    (odquwns (ownerInfos ℚ)).Rb Sg2 ag2 T ε {0} o = 0 ∧ (odquwns (ownerInfos ℚ)).Rb Sg2 ag2 T ε {1} o = 0 := by
  decide +kernel

end Examples.O2Neg

theorem odquwns_not_GSApgr : ¬ (odquwns (ownerInfos ℚ)).GSApgr := by
  intro h
  have := (h Sg2 ag2 Examples.O2Neg.T Examples.O2Neg.wf ε {0} {1}
    (GTree.perfectGroupRecall_of_ci (S := Sg2) (O := Fin 2) (I := Fin 2) ag2 ({0} ∪ {1})
      (T := Examples.O2Neg.T) (by exact Examples.O2Neg.ci)) Examples.O2Neg.o).1
  obtain ⟨e1, e2, e3⟩ := Examples.O2Neg.vals
  rw [e1, e2, e3] at this
  norm_num at this

theorem odquwns_not_GSA : ¬ (odquwns (ownerInfos ℚ)).GSA := fun h => odquwns_not_GSApgr (RF.GSA_GSApgr _ h)

theorem odquwns_not_GA : ¬ (odquwns (ownerInfos ℚ)).GA := by
  intro h
  have := (h Sg2 ag2 Examples.O2Neg.T Examples.O2Neg.wf ε {0} {1} (by decide) Examples.O2Neg.o).1
  obtain ⟨e1, e2, e3⟩ := Examples.O2Neg.vals
  rw [e1, e2, e3] at this
  norm_num at this

/-! ### odquws: (GA) -/

namespace Examples.O2Con

def T : GTree Sg (Fin 2) ℚ := .decision 0 ![.decision 1 ![o0, o0], .decision 1 ![o0, o1]]
def o : Path T := .cons (.dec 1) (.cons (.dec 1) .here)

theorem wf : T.WF := by decide +kernel

theorem vals : (odquws (ownerInfos ℚ)).Rb Sg ag T ε ({0} ∪ {1}) o = 1 ∧
    (odquws (ownerInfos ℚ)).Rb Sg ag T ε {0} o = 1 ∧ (odquws (ownerInfos ℚ)).Rb Sg ag T ε {1} o = 1 := by
  decide +kernel

end Examples.O2Con

theorem odquws_not_GA : ¬ (odquws (ownerInfos ℚ)).GA := by
  intro h
  have := (h Sg ag Examples.O2Con.T Examples.O2Con.wf ε {0} {1} (by decide) Examples.O2Con.o).1
  obtain ⟨e1, e2, e3⟩ := Examples.O2Con.vals
  rw [e1, e2, e3] at this
  norm_num at this

/-! ### lbods: forward value at a chance node -/

namespace Examples.O2Chn

def T : GTree Sg2 (Fin 2) ℚ :=
  .chance (.fin 1) ![1 / 2, 1 / 2] ![.decision 0 ![p1, p0], .decision 0 ![p0, p1]]

theorem wf : T.WF := by decide +kernel
theorem val : (lbods ℚ).Rf Sg2 ag2 T ε ∅ .here = -1 / 2 := by decide +kernel
theorem ci : ∀ y, ag2 y ∈ ((∅ : Finset (Fin 2)) ∪ ∅) → T.countLabel y ≤ 1 := by decide

end Examples.O2Chn

theorem lbods_not_GSApgr : ¬ (lbods ℚ).GSApgr := by
  intro h
  have := (h Sg2 ag2 Examples.O2Chn.T Examples.O2Chn.wf ε ∅ ∅
    (GTree.perfectGroupRecall_of_ci (S := Sg2) (O := Fin 2) (I := Fin 2) ag2 (∅ ∪ ∅)
      (T := Examples.O2Chn.T) (by exact Examples.O2Chn.ci)) .here).2
  rw [Finset.union_self, Examples.O2Chn.val] at this
  norm_num at this

theorem lbods_not_GSA : ¬ (lbods ℚ).GSA := fun h => lbods_not_GSApgr (RF.GSA_GSApgr _ h)

theorem lbods_not_GA : ¬ (lbods ℚ).GA := by
  intro h
  have := (h Sg2 ag2 Examples.O2Chn.T Examples.O2Chn.wf ε ∅ ∅ (by decide) .here).2
  rw [Finset.union_self, Examples.O2Chn.val] at this
  norm_num at this

/-! ### (JFRci), (JFRpgr) for 2, 3, 4 -/

namespace Examples.O2Amb

def T : GTree Sg2 (Fin 2) ℚ := .decision 1 ![.ambiguity (.fin 1) ![p1, .decision 0 ![p0, p1]], p0]
def o : Path T := .cons (.dec 0) (.cons (.amb 1) (.cons (.dec 1) .here))
def G : Finset (Fin 2) := {0, 1}

theorem wf : T.WF := by decide +kernel
theorem ci : ∀ y, ag2 y ∈ G → T.countLabel y ≤ 1 := by decide +kernel
theorem late : T.chanceLate ag2 G = true := by decide +kernel
theorem nc : ∀ x ∈ o.prefixes, x.1.subtree.isGdec ag2 G = true → x.1.noChanceAfterG ag2 G = true := by
  decide +kernel

theorem vals : (quwods (ownerInfos ℚ)).Rb Sg2 ag2 T ε G o = 2 ∧ (odquws (ownerInfos ℚ)).Rb Sg2 ag2 T ε G o = 2 ∧
    (odquwns (ownerInfos ℚ)).Rb Sg2 ag2 T ε G o = 2 := by decide +kernel

theorem not_JFRci (R : RF ℚ) (hv : R.Rb Sg2 ag2 T ε G o = 2) : ¬ R.JFRci := by
  intro h
  have := h Sg2 ag2 T wf ε G ci o rfl nc
  rw [hv] at this
  norm_num at this

theorem not_JFRpgr (R : RF ℚ) (hv : R.Rb Sg2 ag2 T ε G o = 2) : ¬ R.JFRpgr := by
  intro h
  have := h Sg2 ag2 T wf ε G (GTree.perfectGroupRecall_of_ci (T := T) ag2 G ci) late o rfl
  rw [hv] at this
  norm_num at this

end Examples.O2Amb

theorem quwods_not_JFRci : ¬ (quwods (ownerInfos ℚ)).JFRci := Examples.O2Amb.not_JFRci _ Examples.O2Amb.vals.1
theorem odquws_not_JFRci : ¬ (odquws (ownerInfos ℚ)).JFRci := Examples.O2Amb.not_JFRci _ Examples.O2Amb.vals.2.1
theorem odquwns_not_JFRci : ¬ (odquwns (ownerInfos ℚ)).JFRci := Examples.O2Amb.not_JFRci _ Examples.O2Amb.vals.2.2
theorem quwods_not_JFRpgr : ¬ (quwods (ownerInfos ℚ)).JFRpgr := Examples.O2Amb.not_JFRpgr _ Examples.O2Amb.vals.1
theorem odquws_not_JFRpgr : ¬ (odquws (ownerInfos ℚ)).JFRpgr :=
  Examples.O2Amb.not_JFRpgr _ Examples.O2Amb.vals.2.1
theorem odquwns_not_JFRpgr : ¬ (odquwns (ownerInfos ℚ)).JFRpgr :=
  Examples.O2Amb.not_JFRpgr _ Examples.O2Amb.vals.2.2

/-! ### (DomZeroCI), (DomZeroPGR) for 1–4 -/

namespace Examples.ZeroReach

/-- the plan "harm at `U1`" -/
def σh : Profile Sg := Function.update Sg.defaultProfile (some 0) (1 : Fin 2)
/-- `U1`'s harmful outcome in `L 0` -/
def oL : Path (L (0 : ℚ)) := .cons (.chn none) (.cons (.dec 1) .here)

theorem domL : RootDom ag MinProb.ε (L (0 : ℚ)) G σh := rootDom_of_check (by decide +kernel)
theorem ciL : ∀ y, ag y ∈ G → (L (0 : ℚ)).countLabel y ≤ 1 := by decide +kernel

theorem not_DomZeroCI_L (R : RF ℚ) (hv : R.Rb Sg ag (L (0 : ℚ)) MinProb.ε G oL = 1) : ¬ R.DomZeroCI := by
  intro h
  have := h Sg ag (L (0 : ℚ)) (wfL 0 le_rfl zero_le_one) MinProb.ε G ciL σh (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact domL) oL rfl (by decide +kernel)
  rw [hv] at this
  norm_num at this

theorem valsL : (lbods ℚ).Rb Sg ag (L (0 : ℚ)) MinProb.ε G oL = 1 ∧
    (quwods (ownerInfos ℚ)).Rb Sg ag (L (0 : ℚ)) MinProb.ε G oL = 1 ∧
    (odquws (ownerInfos ℚ)).Rb Sg ag (L (0 : ℚ)) MinProb.ε G oL = 1 ∧
    (odquwns (ownerInfos ℚ)).Rb Sg ag (L (0 : ℚ)) MinProb.ε G oL = 1 := by decide +kernel

end Examples.ZeroReach

open Examples.ZeroReach in
theorem lbods_not_DomZeroCI : ¬ (lbods ℚ).DomZeroCI := not_DomZeroCI_L _ valsL.1
open Examples.ZeroReach in
theorem quwods_not_DomZeroCI : ¬ (quwods (ownerInfos ℚ)).DomZeroCI := not_DomZeroCI_L _ valsL.2.1
open Examples.ZeroReach in
theorem odquws_not_DomZeroCI : ¬ (odquws (ownerInfos ℚ)).DomZeroCI := not_DomZeroCI_L _ valsL.2.2.1
open Examples.ZeroReach in
theorem odquwns_not_DomZeroCI : ¬ (odquwns (ownerInfos ℚ)).DomZeroCI := not_DomZeroCI_L _ valsL.2.2.2

theorem lbods_not_DomZeroPGR : ¬ (lbods ℚ).DomZeroPGR := fun h => lbods_not_DomZeroCI (RF.DomZeroPGR_DomZeroCI _ h)
theorem quwods_not_DomZeroPGR : ¬ (quwods (ownerInfos ℚ)).DomZeroPGR := fun h =>
  quwods_not_DomZeroCI (RF.DomZeroPGR_DomZeroCI _ h)
theorem odquws_not_DomZeroPGR : ¬ (odquws (ownerInfos ℚ)).DomZeroPGR := fun h =>
  odquws_not_DomZeroCI (RF.DomZeroPGR_DomZeroCI _ h)
theorem odquwns_not_DomZeroPGR : ¬ (odquwns (ownerInfos ℚ)).DomZeroPGR := fun h =>
  odquwns_not_DomZeroCI (RF.DomZeroPGR_DomZeroCI _ h)

end Responsibility
