import Responsibility.Results.PastWeightedAMF

/-!
# PLW.t and eodpsuw.t fail (AMFf)

Kernel computations (`decide +kernel`) in a file of their own because they need much memory.
The tree is the witness of `eodpsuw_t_not_AMF` (`Results/WeightedInvAMF.lean`, not imported here),
rebuilt in the namespace `Examples.AMFatomW`: `x` (agent `i`) has the nodes `n1`, `n2`; `w`
(agent `j`) lies above `n1` and below `n2`, `v` (agent `j`) below `n2`; a third branch of the
root chance node leads to an ambiguity node, not above `n1`, `n2`, whose removed possibility
`Z` has a node of `w` above a node of `v`.  In the old tree `w` and `v` form one atom of `j`,
in the new tree two.  At `n1` and with the group `{i, j}`:

| union of atoms `M` | PLW before | PLW after | eodpsuw before | eodpsuw after |
|---|---|---|---|---|
| `{x}` | `7/20` | | `2/5` | |
| `{w, v}` | `0` | | `0` | |
| `{x, w, v}` | `17/80` | | `4/15` | |
| `{x, w}` (after only) | | `47/80` | | `2/3` |

so PLW.t goes from `7/20` to at least `47/80`, eodpsuw.t from `2/5` to at least `2/3`, although
the label `x` does not occur in the ambiguity node's subtree: (AMFf) fails for both atom
closures (`eodksuw_t_not_AMFf`, `eodpsuw_t_not_AMFf`), while PLW and eodpsuw have it (`eodksuw_AMFf`,
`eodpsuw_AMFf`) and the closures have it when the removal keeps the nesting (`eodksuw_t_AMFfn`,
`eodpsuw_t_AMFfn`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.AMFatomW

/-- labels: `0` = `x` (of `i`), `1` = `w`, `2` = `v` (of `j`); two actions each -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1, 1]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

def N1 : GTree Sg Bool K :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 5, 2 / 5] ![.outcome true, .outcome false]]
def W1 : GTree Sg Bool K := .decision 1 ![N1, .outcome false]
def W2 : GTree Sg Bool K :=
  .decision 1 ![.chance (.fin 1) ![1 / 3, 2 / 3] ![.outcome true, .outcome false], .outcome true]
def V6 : GTree Sg Bool K :=
  .decision 2 ![.chance (.fin 1) ![3 / 5, 2 / 5] ![.outcome true, .outcome false], .outcome true]
def N2 : GTree Sg Bool K := .decision 0 ![V6, W2]
/-- the possibility that joins the atoms of `w` and `v` -/
def Z : GTree Sg Bool K := .decision 1 ![.decision 2 ![.outcome false, .outcome false], .outcome false]

def childA : (Ix.opt (Ix.fin 0)).T → GTree Sg Bool K := fun j => j.elim Z fun _ => .outcome false

def A : GTree Sg Bool K := .ambiguity (.opt (.fin 0)) childA
def A' : GTree Sg Bool K := .ambiguity (.fin 0) fun i => childA (some i)

def T : GTree Sg Bool K := .chance (.fin 2) ![1 / 2, 1 / 8, 3 / 8] ![A, W1, N2]
def T' : GTree Sg Bool K := .chance (.fin 2) ![1 / 2, 1 / 8, 3 / 8] ![A', W1, N2]

def h : Ctx (SigHom.id Sg) Responsibility.AMF (T (K := K)) T' :=
  Ctx.chance (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg) (L := Responsibility.AMF)
    (.fin 2) ![1 / 2, 1 / 8, 3 / 8] fun k => match k with
    | 0 => Ctx.here (AMF.remove (.fin 0) childA)
    | 1 => Ctx.refl _ W1
    | 2 => Ctx.refl _ N2

theorem wfT : (T (K := ℚ)).WF := by decide +kernel
theorem wfT' : (T' (K := ℚ)).WF := by decide +kernel

/-- the node `n1` -/
def n1 : Path (T' (K := K)) := .cons (.chn 1) (.cons (.dec 0) .here)
/-- the node `n1` in the old tree -/
def n1b : Path (T (K := K)) := .cons (.chn 1) (.cons (.dec 0) .here)

theorem back_n1 : h.back AMF.bk (n1 (K := K)) = n1b := rfl

/-- the removed ambiguity node is not above the information set of `x` -/
theorem locals_h : ∀ l ∈ (h (K := ℚ)).locals, l.1.countLabel (0 : Sg.Y) = 0 := by decide +kernel

theorem atomSets_T : atomSets ag (T (K := ℚ)) Finset.univ = {∅, {0}, {1, 2}, {0, 1, 2}} := by decide +kernel
theorem mem_after : ({0, 1} : Finset Sg.Y) ∈ atomSets ag (T' (K := ℚ)) Finset.univ := by decide +kernel

theorem w_after : (eodksuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1}) T' ε {none} n1 = 47 / 80 := by
  decide +kernel
theorem w_b0 : (eodksuw (ownerInfos ℚ)).Rf Sg (agFict ag ∅) T ε {none} n1b = 0 := by decide +kernel
theorem w_b1 : (eodksuw (ownerInfos ℚ)).Rf Sg (agFict ag {0}) T ε {none} n1b = 7 / 20 := by decide +kernel
theorem w_b2 : (eodksuw (ownerInfos ℚ)).Rf Sg (agFict ag {1, 2}) T ε {none} n1b = 0 := by decide +kernel
theorem w_b3 : (eodksuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1, 2}) T ε {none} n1b = 17 / 80 := by
  decide +kernel

theorem e_after : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1}) T' ε {none} n1 = 2 / 3 := by
  decide +kernel
theorem e_b0 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag ∅) T ε {none} n1b = 0 := by decide +kernel
theorem e_b1 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0}) T ε {none} n1b = 2 / 5 := by decide +kernel
theorem e_b2 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {1, 2}) T ε {none} n1b = 0 := by decide +kernel
theorem e_b3 : (eodpsuw (ownerInfos ℚ)).Rf Sg (agFict ag {0, 1, 2}) T ε {none} n1b = 4 / 15 := by
  decide +kernel

theorem Rf_eodksuw_t_after : 47 / 80 ≤ (eodksuw_t ℚ).Rf Sg ag T' ε Finset.univ n1 :=
  w_after.ge.trans ((eodksuw (ownerInfos ℚ)).le_atomClosure_Rf ag T' ε mem_after n1)

theorem Rf_eodksuw_t_before : (eodksuw_t ℚ).Rf Sg ag T ε Finset.univ n1b ≤ 7 / 20 := by
  refine (eodksuw (ownerInfos ℚ)).atomClosure_Rf_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · rw [w_b0]; norm_num
  · rw [w_b1]
  · rw [w_b2]; norm_num
  · rw [w_b3]; norm_num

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

end Examples.AMFatomW

open Examples.AMFatomW in
/-- **PLW.t violates (AMFf)**: removing a possibility of an ambiguity node that is not above the
evaluated information set raises forward responsibility at `n1` from `7/20` to `47/80`; the
removal splits an atom of `j` -/
theorem eodksuw_t_not_AMFf : ¬ (eodksuw_t ℚ).AMFf := by
  intro hR
  have e := hR Sg ag wfT wfT' h ε Finset.univ n1 (0 : Sg.Y) rfl locals_h
  rw [back_n1] at e
  have := Rf_eodksuw_t_after.trans (e.trans Rf_eodksuw_t_before)
  norm_num at this

open Examples.AMFatomW in
/-- **eodpsuw.t violates (AMFf)** on the same tree: from `2/5` to `2/3` -/
theorem eodpsuw_t_not_AMFf : ¬ (eodpsuw_t ℚ).AMFf := by
  intro hR
  have e := hR Sg ag wfT wfT' h ε Finset.univ n1 (0 : Sg.Y) rfl locals_h
  rw [back_n1] at e
  have := Rf_eodpsuw_t_after_Q.trans (e.trans Rf_eodpsuw_t_before_Q)
  norm_num at this

end Responsibility
