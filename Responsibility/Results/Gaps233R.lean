import Responsibility.Results.Interior

/-!
# Round 4 (agent C): the interior 6^o fails (OwnOnly)

The interior minimises over supergroups `G ∪ H`, `H` a set of *agents*; which label sets can be
added depends on how the labels outside `G` are distributed over agents, not only on `G`'s
labels.  `Examples.OwnInt` (found by `prototype/gaps233.py`): with `j` and `k` separate,
`{i, j}` is a supergroup and gives `1/3` at the outcome `o₄`; after merging `k` into `j`
(memberships of `{i}` unchanged) only `{i}`, `{i, j}` (now owning `k`'s label too) remain,
and the value is `1`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.OwnInt

abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }
/-- agents `0 = i`, `1 = j`, `2 = k` -/
def ag : Sg.Y → Fin 3 := ![0, 1, 1, 2]
/-- `k` merged into `j` -/
def ag' : Sg.Y → Fin 3 := ![0, 1, 1, 1]
def T : GTree Sg (Fin 7) K :=
  .decision 0 ![.chance (.fin 1) ![(1/3 : K), (2/3 : K)]
      ![.decision 3 ![.outcome 0, .outcome 1], .decision 1 ![.outcome 2, .outcome 3]],
    .decision 1 ![.outcome 4, .decision 2 ![.outcome 5, .outcome 6]]]
def ε (o : Fin 7) : Prop := o = 0 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))
def o : Path (T (K := K)) := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 0) .here))

theorem v : (odrsuw_o.Rb (K := ℚ)) Sg ag T ε {0} o = 1 / 3 := by decide +kernel
theorem v' : (odrsuw_o.Rb (K := ℚ)) Sg ag' T ε {0} o = 1 := by decide +kernel

end Examples.OwnInt

open Examples.OwnInt in
/-- **6^o fails (OwnOnly)** -/
theorem odrsuw_o_not_OwnOnly : ¬ (odrsuw_o.OwnOnly (K := ℚ)) := by
  intro h
  have := (h Sg ag ag' T ε {0} {0} (fun y => by fin_cases y <;> decide) o).1
  rw [v, v'] at this
  norm_num at this

end Responsibility
