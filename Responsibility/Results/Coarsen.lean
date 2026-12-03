import Responsibility.Results.Variant_odrsuw_g

/-!
# Feigned ignorance can lower variant 6

Coarsening a group member's information (merging two of its information sets into one, as an
agent might by claiming it could not tell the nodes apart) is not one of the paper's
transformations.  On random trees it never lowered variant 6's verdict for a group containing
the agent (`prototype/coarsening_survey.py`: 331 instances), whereas it lowered the verdicts of
variants 7–10 in 6–19% of the instances.  It can lower variant 6, however:

the single agent first chooses `a` or `b`; each leads to a chance node (`1/2`, `1/2`) with one
node of information set `y1` and one of `y2`.  Below `a`, `y1`'s action `x` is bad and `y` is a
fair gamble, `y2`'s `x` is safe and `y` bad; below `b`, `y1`'s `x` is bad and `y` safe, `y2`'s
`x` safe and `y` bad.  Acting separately at `y1` and `y2`, the agent can make `b` perfectly safe
and `a` bad with probability `1/4`, so `a` carries forward responsibility `1/4` at the root.
After `y2` is merged into `y1` the agent must act alike at all four nodes; then both `a` and
`b` are bad with probability at least `1/2`, the baseline rises, and `a` carries nothing
(`Rf_odrsuw_T_root`, `Rf_odrsuw_U_root`).  Backward responsibility at the bad outcome after `a` and `x`
drops from `5/4` to `1` (`Rb_odrsuw_T_o1`, `Rb_odrsuw_U_o1`).
-/

namespace Responsibility

namespace Examples.Coarsen

/-- three labels: `0` the root (`z`), `1` and `2` the information sets `y1`, `y2`; two
actions each (`0` = `a`/`x`, `1` = `b`/`y`) -/
abbrev Sg : Sig :=
  { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

/-- one agent -/
def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

/-- `ε`: the outcome `true` is bad -/
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the tree with the two nodes below each chance node in different information sets
(`y2 = 2`), and the coarsened tree (`y2` merged into `y1 = 1`) -/
def tree (y2 : Sg.Y) : GTree Sg Bool ℚ :=
  .decision 0
    ![.chance (.fin 1) ![1/2, 1/2]
        ![.decision 1 ![.outcome true, .chance (.fin 1) ![1/2, 1/2] ![.outcome true, .outcome false]],
          .decision y2 ![.outcome false, .outcome true]],
      .chance (.fin 1) ![1/2, 1/2]
        ![.decision 1 ![.outcome true, .outcome false],
          .decision y2 ![.outcome false, .outcome true]]]

def T : GTree Sg Bool ℚ := tree 2
def U : GTree Sg Bool ℚ := tree 1

theorem wfT : T.WF := by decide +kernel
theorem wfU : U.WF := by decide +kernel

/-- the bad outcome after `a` and `x` at the `y1` node -/
def o1T : Path T := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 0) .here))
def o1U : Path U := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 0) .here))

theorem Rf_odrsuw_T_root : (odrsuw (ownerInfos ℚ)).Rf Sg ag T ε G .here = 1/4 := by decide +kernel
theorem Rf_odrsuw_U_root : (odrsuw (ownerInfos ℚ)).Rf Sg ag U ε G .here = 0 := by decide +kernel
theorem Rb_odrsuw_T_o1 : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G o1T = 5/4 := by decide +kernel
theorem Rb_odrsuw_U_o1 : (odrsuw (ownerInfos ℚ)).Rb Sg ag U ε G o1U = 1 := by decide +kernel

end Examples.Coarsen

end Responsibility
