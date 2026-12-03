import Responsibility.Results.WeightedInv

/-!
# eodpsuw.t: failure of (PAM)

A kernel computation on a small tree (`decide +kernel`), in a file of its own because it needs
much memory.  The removal splits an atom of one agent, and the atom closure gains a union of
atoms with a larger value (see `Results/WeightedInv.lean`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ## (PAM) fails for eodpsuw.t

The same mechanism as for (AMF): the removed action of a past complete-information node of
the group leads to a node of `w` above a node of `v` and joins the two atoms of `j`.  The
tree of `Examples.AMFatom` below the action `c` of a root node `r` of `i`, the action `d`
leading to that joining branch (all outcomes in the event).  At the outcome after `c`,
`w → n1`, `n1: a`, eodpsuw.t gives `7/20` before the removal of `d` and `2/3` after it
(prototype: odrsuw.t is not affected). -/

namespace Examples.PAMatom

/-- labels: `0` = `x`, `3` = `r` (of `i`), `1` = `w`, `2` = `v` (of `j`) -/
abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1, 1, 0]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

def N1 : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 5, 2 / 5] ![.outcome true, .outcome false]]
def W1 : GTree Sg Bool ℚ := .decision 1 ![N1, .outcome false]
def W2 : GTree Sg Bool ℚ :=
  .decision 1 ![.chance (.fin 1) ![1 / 3, 2 / 3] ![.outcome true, .outcome false], .outcome true]
def V6 : GTree Sg Bool ℚ :=
  .decision 2 ![.chance (.fin 1) ![3 / 5, 2 / 5] ![.outcome true, .outcome false], .outcome true]
def N2 : GTree Sg Bool ℚ := .decision 0 ![V6, W2]
def T₀ : GTree Sg Bool ℚ := .chance (.fin 1) ![1 / 4, 3 / 4] ![W1, N2]
/-- the branch of the removed action -/
def Z : GTree Sg Bool ℚ := .decision 1 ![.decision 2 ![.outcome true, .outcome true], .outcome true]

def childR : Sg.Act 3 → GTree Sg Bool ℚ := ![T₀, Z]

/-- action `1` (`d`) is the removed one -/
def e : Sg.Act 3 ≃ (Ix.opt (Ix.fin 0)).T where
  toFun := ![some 0, none]
  invFun j := j.elim 1 fun _ => 0
  left_inv a := by fin_cases a <;> rfl
  right_inv j := by
    cases j with
    | none => rfl
    | some k => fin_cases k; rfl

def T : GTree Sg Bool ℚ := .decision 3 childR
def T' : GTree (Sg.addLabel (.fin 0)) Bool ℚ :=
  .decision none fun i => (childR (e.symm (some i))).relabel (Sg.addLabelHom (.fin 0))

def h : Ctx (Sg.addLabelHom (.fin 0)) (Responsibility.CAM (.fin 0)) T T' :=
  Ctx.here (CAM.remove (S := Sg) (3 : Fin 4) e childR)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- the outcome after `c`, `w → n1`, `n1: a` (all first actions and branches), below the
root of the new tree -/
def o2 : Path (Path.here : Path T').subtree := Path.followTo (Sg.addLabel (.fin 0)).defaultProfile T'

theorem o2_out : o2.subtree.isOutcome = true := Path.followTo_isOutcome _ _

/-- the outcome in the old tree -/
def o2b : Path T := h.back CAM.bk (Path.here.append o2)

/-- the assignment of the new tree -/
def ag' : Option Sg.Y → Fin 2 := fun z => z.elim (ag 3) ag

/-! The values, one union of atoms at a time. -/

theorem atomSets_T : atomSets ag T Finset.univ = {∅, {1, 2}, {0, 3}, {0, 1, 2, 3}} := by
  decide +kernel
theorem mem_after : ({none, some 0, some 1} : Finset (Sg.addLabel (.fin 0)).Y) ∈
    atomSets ag' T' Finset.univ := by
  decide +kernel

theorem e_after : (eodpsuw (ownerInfos ℚ)).Rb (Sg.addLabel (.fin 0))
    (agFict ag' ({none, some 0, some 1} : Finset (Sg.addLabel (.fin 0)).Y)) T' ε {none}
    (Path.here.append o2) = 2 / 3 := by
  decide +kernel
theorem e_b0 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag ∅) T ε {none} o2b = 0 := by decide +kernel
theorem e_b1 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {1, 2}) T ε {none} o2b = 0 := by decide +kernel
theorem e_b2 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 3}) T ε {none} o2b = 7 / 20 := by
  decide +kernel
theorem e_b3 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1, 2, 3}) T ε {none} o2b = 4 / 15 := by
  decide +kernel

theorem Rb_eodpsuw_t_after : 2 / 3 ≤ (eodpsuw_t ℚ).Rb (Sg.addLabel (.fin 0)) ag' T' ε Finset.univ (Path.here.append o2) :=
  e_after.ge.trans ((eodpsuw (ownerInfos ℚ)).le_atomClosure_Rb (S := Sg.addLabel (.fin 0)) ag' T' ε
    (G := Finset.univ) mem_after (Path.here.append o2))

theorem Rb_eodpsuw_t_before : (eodpsuw_t ℚ).Rb Sg ag T ε Finset.univ o2b ≤ 7 / 20 := by
  refine (eodpsuw (ownerInfos ℚ)).atomClosure_Rb_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · rw [e_b0]; norm_num
  · rw [e_b1]; norm_num
  · rw [e_b2]
  · rw [e_b3]; norm_num

end Examples.PAMatom

open Examples.PAMatom in
/-- **eodpsuw.t violates (PAM)**: removing a non-taken action raises backward responsibility
from `7/20` to `2/3` -/
theorem eodpsuw_t_not_PAM : ¬ (eodpsuw_t ℚ).PAM := by
  intro hR
  have e := hR Sg (.fin 0) ag 3 wfT wfT' h ε Finset.univ .here rfl rfl (Finset.mem_univ _)
    (by decide +kernel) o2 o2_out
  have := Rb_eodpsuw_t_after.trans (e.trans Rb_eodpsuw_t_before)
  norm_num at this

end Responsibility
