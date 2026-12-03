import Responsibility.Results.B6nrv

/-!
# Round 4 (agent C): odrsuw.ck and odrsuw.xky fail (PAMci)

Two complete-information witnesses (found by `prototype/gaps233.py`, `search_pamci`, with the
atom maxima added).  In both, the group's root action `0` is removed (`CAM.remove`, the
action `e.symm none = 0` of `finSuccEquiv 1`), and backward responsibility rises at an outcome
below the remaining action.

* `Examples.PAMci_odrsuw_ck` (one agent, labels `0`, `1`): the root chooses between a lottery
  `{o0, o1*}` and the node `1` with `{ambiguity {o2, o3*}, o4*}`.  odrsuw.ck charges `1/2` at
  `o4*` before the removal and `1` after (the (NUR) correction subtracts the group's unavoidable
  responsibility, which depends on the removed branch).
* `Examples.PAMci_odrsuw_xky` (two agents, labels `0`, `3` of `i`, `1`, `2` of `j`, `G = {i}`):
  odrsuw.xky charges `0` at `o3*` before the removal and `1` after.
-/

namespace Responsibility

namespace Examples.PAMci_odrsuw_ck

abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := ![0, 0]

def ε (o : Fin 5) : Prop := o = 1 ∨ o = 3 ∨ o = 4

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 3 ∨ o = 4))

def child : Fin 2 → GTree Sg (Fin 5) ℚ :=
  ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.outcome 0, .outcome 1],
    .decision 1 ![.ambiguity (.fin 1) ![.outcome 2, .outcome 3], .outcome 4]]

abbrev T : GTree Sg (Fin 5) ℚ := .decision 0 child

def e : Sg.Act 0 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1

abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)

abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 5) ℚ :=
  .decision none fun i => (child (e.symm (some i))).relabel φ

def h : Ctx φ (CAM (.fin 0)) T T' := .here (CAM.remove (S := Sg) (O := Fin 5) (ι := .fin 0) (0 : Fin 2) e child)

def ag' : Option (Fin 2) → Fin 1 := fun z => z.elim (ag 0) ag

def q : Path T' := .here
def r : Path q.subtree := .cons (.dec (0 : Fin 1)) (.cons (.dec (1 : Fin 2)) .here)

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [(0 : Fin 2)] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

theorem v_new : (odrsuw_ck (K := ℚ)).Rb (Sg.addLabel (.fin 0)) ag' T' ε {0} (q.append r) = 1 := by decide +kernel
theorem v_old : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) = 1 / 2 := by decide +kernel

end Examples.PAMci_odrsuw_ck

open Examples.PAMci_odrsuw_ck in
/-- **odrsuw.ck fails (PAMci)** -/
theorem odrsuw_ck_not_PAMci : ¬ (odrsuw_ck (K := ℚ)).PAMci := by
  intro hax
  have := hax Sg (.fin 0) ag _ wf wf' h ε {0} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (odrsuw_ck (K := ℚ)).Rb (Sg.addLabel (.fin 0)) ag' T' ε {0} (q.append r) ≤
      (odrsuw_ck (K := ℚ)).Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) := this
  rw [v_new, v_old] at h1
  norm_num at h1

namespace Examples.PAMci_odrsuw_xky

abbrev Sg : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1, 1, 0]

def ε (o : Fin 6) : Prop := o = 1 ∨ o = 3 ∨ o = 5

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 3 ∨ o = 5))

def child : Fin 2 → GTree Sg (Fin 6) ℚ :=
  ![.decision 1 ![.outcome 0, .outcome 1],
    .decision 2 ![.decision 3 ![.outcome 2, .outcome 3], .ambiguity (.fin 1) ![.outcome 4, .outcome 5]]]

abbrev T : GTree Sg (Fin 6) ℚ := .decision 0 child

def e : Sg.Act 0 ≃ (Ix.opt (.fin 0)).T := finSuccEquiv 1

abbrev φ : SigHom Sg (Sg.addLabel (.fin 0)) := Sg.addLabelHom (.fin 0)

abbrev T' : GTree (Sg.addLabel (.fin 0)) (Fin 6) ℚ :=
  .decision none fun i => (child (e.symm (some i))).relabel φ

def h : Ctx φ (CAM (.fin 0)) T T' := .here (CAM.remove (S := Sg) (O := Fin 6) (ι := .fin 0) (0 : Fin 4) e child)

def ag' : Option (Fin 4) → Fin 2 := fun z => z.elim (ag 0) ag

def q : Path T' := .here
def r : Path q.subtree := .cons (.dec (0 : Fin 1)) (.cons (.dec (0 : Fin 2)) (.cons (.dec (1 : Fin 2)) .here))

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel
theorem hlab : h.locals.map (fun l => l.2.2.label) = [(0 : Fin 4)] := rfl
theorem hloc : h.localPositions = [q] := rfl
theorem hr : r.subtree.isOutcome = true := rfl

theorem v_new : (odrsuw_xky ℚ).Rb (Sg.addLabel (.fin 0)) ag' T' ε {0} (q.append r) = 1 := by decide +kernel
theorem v_old : (odrsuw_xky ℚ).Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) = 0 := by decide +kernel

end Examples.PAMci_odrsuw_xky

open Examples.PAMci_odrsuw_xky in
/-- **odrsuw.xky fails (PAMci)** -/
theorem odrsuw_xky_not_PAMci : ¬ (odrsuw_xky ℚ).PAMci := by
  intro hax
  have := hax Sg (.fin 0) ag _ wf wf' h ε {0} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (odrsuw_xky ℚ).Rb (Sg.addLabel (.fin 0)) ag' T' ε {0} (q.append r) ≤
      (odrsuw_xky ℚ).Rb Sg ag T ε {0} (h.back CAM.bk (q.append r)) := this
  rw [v_new, v_old] at h1
  norm_num at h1

end Responsibility
