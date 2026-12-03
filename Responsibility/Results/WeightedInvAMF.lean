import Responsibility.Results.WeightedInv

/-!
# eodpsuw.t: failure of (AMF)

A kernel computation on a small tree (`decide +kernel`), in a file of its own because it needs
much memory.  The removal splits an atom of one agent, and the atom closure gains a union of
atoms with a larger value (see `Results/WeightedInv.lean`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ## (AMF) fails for eodpsuw.t

eodpsuw is not antitone in the group at a node whose information set is straddled by chance:
a label of another agent above one node of the set and below another couples the scenario
there with the group's past.  In the tree below, `x` (agent `i`) has the nodes `n1`, `n2`; `w`
(agent `j`) lies above `n1` and below `n2`, `v` (agent `j`) below `n2`; at `n1` eodpsuw gives
the groups owning `{x}`, `{x, w}`, `{x, w, v}` the values `2/5`, `2/3`, `4/15`.  `w` and `v`
are not nested, so they are two atoms of `j` and eodpsuw.t gives `2/3`.  A third branch of
the root chance node leads to an ambiguity node (not above `n1`, `n2`) with a second
possibility in which a node of `w` lies above a node of `v`; this joins the two atoms, and
eodpsuw.t gives `max(2/5, 4/15) = 2/5`.  Removing that possibility raises forward
responsibility at `n1` from `2/5` to `2/3`.  The removed ambiguity node is not above the
evaluated information set, so the witness also refutes the restriction (AMFf).  eodpsuw
(`eodpsuw_AMF`) and odrsuw.t (`2/3` on both trees, prototype) are not affected; (AMFn), (AMF)
for removals that remove no nesting of one agent's labels, holds (`RF.atomClosure_AMFn`). -/

namespace Examples.AMFatom

/-- labels: `0` = `x` (of `i`), `1` = `w`, `2` = `v` (of `j`); two actions each -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1, 1]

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
/-- the possibility that joins the atoms of `w` and `v` -/
def Z : GTree Sg Bool ℚ := .decision 1 ![.decision 2 ![.outcome false, .outcome false], .outcome false]

def childA : (Ix.opt (Ix.fin 0)).T → GTree Sg Bool ℚ := fun j => j.elim Z fun _ => .outcome false

def A : GTree Sg Bool ℚ := .ambiguity (.opt (.fin 0)) childA
def A' : GTree Sg Bool ℚ := .ambiguity (.fin 0) fun i => childA (some i)

def T : GTree Sg Bool ℚ := .chance (.fin 2) ![1 / 2, 1 / 8, 3 / 8] ![A, W1, N2]
def T' : GTree Sg Bool ℚ := .chance (.fin 2) ![1 / 2, 1 / 8, 3 / 8] ![A', W1, N2]

def h : Ctx (SigHom.id Sg) Responsibility.AMF T T' :=
  Ctx.chance (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg) (L := Responsibility.AMF)
    (.fin 2) ![1 / 2, 1 / 8, 3 / 8] fun k => match k with
    | 0 => Ctx.here (AMF.remove (.fin 0) childA)
    | 1 => Ctx.refl _ W1
    | 2 => Ctx.refl _ N2

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- the node `n1` -/
def n1 : Path T' := .cons (.chn 1) (.cons (.dec 0) .here)

theorem back_n1 : h.back AMF.bk n1 = .cons (.chn 1) (.cons (.dec 0) .here) := rfl

/-- the node `n1` in the old tree -/
def n1b : Path T := .cons (.chn 1) (.cons (.dec 0) .here)

theorem back_n1' : h.back AMF.bk n1 = n1b := rfl

/-! The values, one union of atoms at a time. -/

theorem atomSets_T : atomSets ag T Finset.univ = {∅, {0}, {1, 2}, {0, 1, 2}} := by decide +kernel
theorem mem_after : ({0, 1} : Finset Sg.Y) ∈ atomSets ag T' Finset.univ := by decide +kernel

theorem e_after : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1}) T' ε {none} n1 = 2 / 3 := by
  decide +kernel
theorem e_b0 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag ∅) T ε {none} n1b = 0 := by decide +kernel
theorem e_b1 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0}) T ε {none} n1b = 2 / 5 := by decide +kernel
theorem e_b2 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {1, 2}) T ε {none} n1b = 0 := by decide +kernel
theorem e_b3 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1, 2}) T ε {none} n1b = 4 / 15 := by
  decide +kernel

theorem Rf_eodpsuw_t_after_Q : 2 / 3 ≤ (eodpsuw_t ℚ).Rf Sg ag T' ε Finset.univ n1 :=
  e_after.ge.trans ((eodpsuw (ownerInfos ℚ)).le_atomClosure_Rf ag T' ε mem_after n1)

theorem Rf_eodpsuw_t_before_Q : (eodpsuw_t ℚ).Rf Sg ag T ε Finset.univ n1b ≤ 2 / 5 := by
  refine (eodpsuw (ownerInfos ℚ)).atomClosure_Rf_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · rw [e_b0]; norm_num
  · rw [e_b1]
  · rw [e_b2]; norm_num
  · rw [e_b3]; norm_num

end Examples.AMFatom

open Examples.AMFatom in
/-- **eodpsuw.t violates (AMF)**: removing one possibility (of an ambiguity node not above the
evaluated information set) raises forward responsibility from `2/5` to `2/3` -/
theorem eodpsuw_t_not_AMF : ¬ (eodpsuw_t ℚ).AMF := by
  intro hR
  have e := hR Sg ag wfT wfT' h ε Finset.univ n1 rfl
  rw [back_n1'] at e
  have := Rf_eodpsuw_t_after_Q.trans (e.trans Rf_eodpsuw_t_before_Q)
  norm_num at this

end Responsibility
