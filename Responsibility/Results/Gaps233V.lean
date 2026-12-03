import Responsibility.Results.Atom_odrspuw

/-!
# Round 4 (agent C): odrspuw (6h) and odrspuw.t (7h) fail (GSA)

`Examples.GSA_odrspuw` (found by `prototype/gaps233.py`; two agents, information sets of both, one
coin per branch): at the outcome `4` the pair gets `1`, `i` alone `1/2`, `j` alone `0`.  The
prototype's p✓ for (GSA) of 6h was a search gap (it had looked at 1646 instances).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.GSA_odrspuw

abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }
/-- labels `0`, `1` of `i` (agent `0`), `2`, `3` of `j` (agent `1`) -/
def ag : Sg.Y → Fin 2 := ![0, 0, 1, 1]
def T : GTree Sg (Fin 11) ℚ :=
  .decision 3 ![.outcome 0, .decision 1 ![.decision 0 ![.decision 2 ![.outcome 1, .outcome 2], .outcome 3],
    .decision 2 ![.decision 0 ![.chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.outcome 4, .outcome 5],
        .chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.outcome 6, .outcome 7]],
      .decision 0 ![.outcome 8, .chance (.fin 1) ![(1/2 : ℚ), (1/2 : ℚ)] ![.outcome 9, .outcome 10]]]]]
def ε (o : Fin 11) : Prop := o = 0 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 6 ∨ o = 8 ∨ o = 9
instance : DecidablePred ε := fun o =>
  inferInstanceAs (Decidable (o = 0 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 6 ∨ o = 8 ∨ o = 9))
def o : Path T := .cons (.dec 1) (.cons (.dec 1) (.cons (.dec 0) (.cons (.dec 0) (.cons (.chn 0) .here))))

theorem wf : T.WF := by decide +kernel

theorem v_ij : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε ({0} ∪ {1}) o = 1 := by decide +kernel
theorem v_i : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε {0} o = 1 / 2 := by decide +kernel
theorem v_j : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε {1} o = 0 := by decide +kernel

theorem w_ij : (odrspuw_t ℚ).Rb Sg ag T ε ({0} ∪ {1}) o = 1 := by decide +kernel
theorem w_i : (odrspuw_t ℚ).Rb Sg ag T ε {0} o = 1 / 2 := by decide +kernel
theorem w_j : (odrspuw_t ℚ).Rb Sg ag T ε {1} o = 0 := by decide +kernel

end Examples.GSA_odrspuw

open Examples.GSA_odrspuw in
/-- **odrspuw (6h) fails (GSA)** (the prototype's p✓ was wrong) -/
theorem odrspuw_not_GSA : ¬ (odrspuw (ownerInfos ℚ)).GSA := by
  intro h
  have := (h Sg ag T wf ε {0} {1} o).1
  rw [v_ij, v_i, v_j] at this
  norm_num at this

open Examples.GSA_odrspuw in
/-- **odrspuw.t (7h) fails (GSA)**: each agent's labels form one atom -/
theorem odrspuw_t_not_GSA : ¬ (odrspuw_t ℚ).GSA := by
  intro h
  have := (h Sg ag T wf ε {0} {1} o).1
  rw [w_ij, w_i, w_j] at this
  norm_num at this

end Responsibility
