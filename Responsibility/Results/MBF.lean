import Responsibility.Results.General

set_option linter.unusedSectionVars false

/-!
# (MBF) fails for variant 3

The influence `R_f^3` at a node is a maximum over *all* scenarios of the node's information
class, including scenarios whose true node is a different member of the class; the risk
`R_b^3` of an outcome below the node only counts risks actually taken on the way there.  In
the tree below (found by random search with `prototype/random_check.py`), agent `1`'s node
with label `2` reached via the root action `1` has influence `1` because of the *other*
node with label `2`, while both outcomes below it are bad, so every reachable outcome has
`R_b^3 = 0`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.MBFfail

/-- labels `0`, `1` (agent `0`) and `2`, `3` (agent `1`), two actions each; label `2` is an
information set of two nodes -/
abbrev Sg : Sig where
  Y := Fin 4
  ys := [0, 1, 2, 3]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def ε : Fin 7 → Prop := fun o => o = 1 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6
instance : DecidablePred ε := fun o =>
  inferInstanceAs (Decidable (o = 1 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6))

abbrev T : GTree Sg (Fin 7) K :=
  .decision 1 ![.decision 2 ![.outcome 0, .decision 3 ![.outcome 1, .outcome 2]],
    .decision 0 ![.decision 2 ![.outcome 3, .outcome 4],
      .ambiguity (.fin 1) ![.outcome 5, .outcome 6]]]

/-- the second node with label `2` -/
def p : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 0) .here)

theorem wf : (T (K := K)).WF := rfl
theorem Rf_odquws_p : (Rf_odquws (K := ℚ)) ownerInfo ag {1} ε T p = 1 := by decide +kernel
theorem Rb_odquws_below : ∀ a : Fin 2,
    (Rb_odquws (K := ℚ)) ownerInfo ag {1} ε T (p.append (.cons (.dec a) .here)) = 0 := by decide +kernel

end Examples.MBFfail

open Examples.MBFfail in
/-- variant 3 violates (MBF) -/
theorem odquws_not_MBF : ¬ (odquws (ownerInfos ℚ)).MBF := by
  intro hax
  obtain ⟨σ, q, hq, -, hle⟩ := hax Sg ag T wf ε {1} p rfl
  have hle' : Rf_odquws ownerInfo ag {1} ε T p ≤ Rb_odquws ownerInfo ag {1} ε T (p.append q) := hle
  have h2 : Rb_odquws ownerInfo ag {1} ε T (p.append q) = 0 := by
    cases q with
    | here => exact absurd hq (by decide)
    | cons s q' =>
      cases s with
      | dec a =>
        cases q' with
        | here => exact Rb_odquws_below a
        | cons s' _ => fin_cases a <;> cases s'
  rw [Rf_odquws_p, h2] at hle'
  norm_num at hle'

end Responsibility
