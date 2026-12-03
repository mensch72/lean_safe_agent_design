import Responsibility.Results.ClosureInstances

/-!
# Round 4 (agent C): variant 5 and 5^c fail (GSA)

`Examples.GSA_odqsuw` (found by `prototype/gaps233.py`, 15 nodes, no chance and no ambiguity):
labels `0`, `1` of `i` (`0` occurs twice), `2`, `3` of `j` (`2` occurs three times).  At the
outcome `0` the pair gets `3`, each agent alone `1`.  The pair's risks at its three decisions
on the path are each maximised over an information set, at members that need incompatible
behaviour of the other agent; each agent alone has to fix the other's behaviour once per
scenario.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.GSA_odqsuw

abbrev Sg : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 2 := ![0, 0, 1, 1]
def T : GTree Sg (Fin 8) ℚ :=
  .decision 3 ![.decision 0 ![.decision 1 ![.decision 2 ![.outcome 0, .outcome 1],
      .decision 2 ![.outcome 2, .outcome 3]], .outcome 4],
    .decision 0 ![.outcome 5, .decision 2 ![.outcome 6, .outcome 7]]]
def ε (o : Fin 8) : Prop := o = 0 ∨ o = 2 ∨ o = 3 ∨ o = 5 ∨ o = 7
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2 ∨ o = 3 ∨ o = 5 ∨ o = 7))
def o : Path T := .cons (.dec 0) (.cons (.dec 0) (.cons (.dec 1) (.cons (.dec 0) .here)))

theorem wf : T.WF := by decide +kernel

theorem v_ij : (odqsuw (ownerInfos ℚ)).Rb Sg ag T ε ({0} ∪ {1}) o = 3 := by decide +kernel
theorem v_i : (odqsuw (ownerInfos ℚ)).Rb Sg ag T ε {0} o = 1 := by decide +kernel
theorem v_j : (odqsuw (ownerInfos ℚ)).Rb Sg ag T ε {1} o = 1 := by decide +kernel
theorem c_ij : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag T ε ({0} ∪ {1}) o = 3 := by decide +kernel
theorem c_i : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag T ε {0} o = 1 := by decide +kernel
theorem c_j : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag T ε {1} o = 1 := by decide +kernel

theorem not_GSA (R : RF ℚ) (h1 : R.Rb Sg ag T ε ({0} ∪ {1}) o = 3) (h2 : R.Rb Sg ag T ε {0} o = 1)
    (h3 : R.Rb Sg ag T ε {1} o = 1) : ¬ R.GSA := by
  intro h
  have := (h Sg ag T wf ε {0} {1} o).1
  rw [h1, h2, h3] at this
  norm_num at this

end Examples.GSA_odqsuw

open Examples.GSA_odqsuw in
/-- **variant 5 fails (GSA)** (the prototype's p✗ is confirmed) -/
theorem odqsuw_not_GSA : ¬ (odqsuw (ownerInfos ℚ)).GSA := not_GSA _ v_ij v_i v_j
open Examples.GSA_odqsuw in
/-- **5^c fails (GSA)** (the prototype's p✗ is confirmed) -/
theorem odqsuw_g_not_GSA : ¬ (odqsuw (ownerInfos ℚ)).closure.GSA := not_GSA _ c_ij c_i c_j

end Responsibility
