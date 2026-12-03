import Responsibility.Results.B6nrv
import Responsibility.Results.RecallGSA

/-!
# Round 4 (agent C): odrsuw.xky fails (GSA) and (GSA-pgr)

`Examples.GSA_odrsuw_xky` (found by `prototype/gaps233.py`, 10 nodes, every label once, so the pair
has perfect group recall): `i` chooses at the root between a chance node (an ambiguity node
`{o1*, o2}` with probability `1/6`, `o0*` with `1/2`, `o3` with `1/3`) and a node of `j`
(`{o4*, o5}`).  Neither agent alone has a strategy free of variant-6 responsibility, so the gate
of `odrsuw_xk` cuts both to `0`, and neither has a safe strategy, so the augmentation adds nothing;
the pair has the clean safe strategy "to `j`, then `o5`", and the augmentation charges it `1`
at the outcome `o0*` reached with positive probability: `1 > 0 + 0`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.GSA_odrsuw_xky

abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1]

def T : GTree Sg (Fin 6) ℚ :=
  .decision 0 ![.chance (.fin 2) ![(1/6 : ℚ), (1/2 : ℚ), (1/3 : ℚ)]
      ![.ambiguity (.fin 1) ![.outcome 1, .outcome 2], .outcome 0, .outcome 3],
    .decision 1 ![.outcome 4, .outcome 5]]

def ε (o : Fin 6) : Prop := o = 0 ∨ o = 1 ∨ o = 4

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 1 ∨ o = 4))

def o : Path T := .cons (.dec 0) (.cons (.chn 1) .here)

theorem wf : T.WF := by decide +kernel

theorem ci : ∀ y, ag y ∈ ({0} ∪ {1} : Finset (Fin 2)) → T.countLabel y ≤ 1 := by decide +kernel

theorem v_ij : (odrsuw_xky ℚ).Rb Sg ag T ε ({0} ∪ {1}) o = 1 := by decide +kernel
theorem v_i : (odrsuw_xky ℚ).Rb Sg ag T ε {0} o = 0 := by decide +kernel
theorem v_j : (odrsuw_xky ℚ).Rb Sg ag T ε {1} o = 0 := by decide +kernel

end Examples.GSA_odrsuw_xky

open Examples.GSA_odrsuw_xky in
/-- **odrsuw.xky fails (GSA-pgr)** -/
theorem odrsuw_xky_not_GSApgr : ¬ (odrsuw_xky ℚ).GSApgr := by
  intro h
  have hp := GTree.perfectGroupRecall_of_ci (S := Sg) (O := Fin 6) (I := Fin 2) ag ({0} ∪ {1})
    (T := T) (by exact ci)
  have := (h Sg ag T wf ε {0} {1} hp o).1
  rw [v_ij, v_i, v_j] at this
  norm_num at this

/-- **odrsuw.xky fails (GSA)** -/
theorem odrsuw_xky_not_GSA : ¬ (odrsuw_xky ℚ).GSA := fun h => odrsuw_xky_not_GSApgr (RF.GSA_GSApgr _ h)

end Responsibility
