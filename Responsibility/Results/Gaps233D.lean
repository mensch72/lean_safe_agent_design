import Responsibility.Results.ClosureInstances

/-!
# Round 4 (agent C): variant 5 fails (ICPs) and (IATchn)

Variant 5 maximises the per-scenario risk over the *whole* information class, reachable or
not.  When a rewrite duplicates a subtree containing an ambiguity node (cloning a possibility,
(ICPs); pulling an ambiguity node before a chance node copies the other branches, (IATchn)),
the two copies can be resolved independently within one scenario, and the class maximum at a
node can then use one copy's resolution while the path continues in the other copy.

`Examples.ICPs_odqsuw.V` (one agent, labels `0` and `1`):
`v₁ = {a ↦ v₂, b ↦ safe}`, `v₂ = {a₂ ↦ ½ bad + ½ safe, b₂ ↦ amb{bad, safe}}`.  At the bad
outcome of `a₂` the risk of `a₂` is `½` if the ambiguity is resolved "safe", the risk of `a` at
`v₁` is `½` if it is resolved "bad": in one tree the two conflict (`R_b = ½`), after duplicating
`V` the class maxima use different copies (`R_b = 1`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.ICPs_odqsuw

/-- labels `0` (`v₁`) and `1` (`v₂`), two actions each -/
abbrev Sg : Sig where
  Y := Fin 2
  ys := [0, 1]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

/-- one agent -/
def ag : Fin 2 → Fin 1 := fun _ => 0
/-- outcome `0` is bad -/
def ε : Fin 2 → Prop := fun o => o = 0
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0))

/-- the subtree with the conflicting ambiguity -/
def V : GTree Sg (Fin 2) ℚ :=
  .decision 0 ![.decision 1 ![.chance (.fin 1) ![1/2, 1/2] ![.outcome 0, .outcome 1],
      .ambiguity (.fin 1) ![.outcome 0, .outcome 1]], .outcome 1]

/-! ### (ICPs) -/

abbrev T : GTree Sg (Fin 2) ℚ := .ambiguity (.fin 0) ![V]
abbrev T' : GTree Sg (Fin 2) ℚ := .ambiguity (.opt (.fin 0)) fun j => j.elim (![V] 0) ![V]

def h : Ctx (SigHom.id Sg) ICP T T' := .here (ICP.clone (.fin 0) ![V] 0)

/-- the bad outcome of the lottery, in the copy `some 0` -/
def q' : Path T' := .cons (.amb (some 0)) (.cons (.dec 0) (.cons (.dec 0) (.cons (.chn 0) .here)))

theorem wf : T.WF := by decide +kernel
theorem wf' : T'.WF := by decide +kernel

theorem Rb_odqsuw_T' : (odqsuw (ownerInfos ℚ)).Rb Sg ag T' ε {0} q' = 1 := by decide +kernel
theorem Rb_odqsuw_T : (odqsuw (ownerInfos ℚ)).Rb Sg ag T ε {0} (h.back ICP.bk q') = 1 / 2 := by decide +kernel
theorem Rb_odqsuw_g_T' : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag T' ε {0} q' = 1 := by decide +kernel
theorem Rb_odqsuw_g_T : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag T ε {0} (h.back ICP.bk q') = 1 / 2 := by
  decide +kernel

theorem not_ICPs (R : RF ℚ) (h1 : R.Rb Sg ag T' ε {0} q' = 1)
    (h2 : R.Rb Sg ag T ε {0} (h.back ICP.bk q') = 1 / 2) : ¬ R.ICPs := by
  intro hax
  have := (hax Sg ag wf wf' h ε {0} trivial q').1 rfl
  rw [h1, h2] at this
  norm_num at this

/-! ### (IATchn) -/

def p : (Ix.opt (.fin 0)).T → ℚ := fun _ => 1 / 2
def inner : Fin 2 → GTree Sg (Fin 2) ℚ := ![.outcome 0, .outcome 1]
def other : Fin 1 → GTree Sg (Fin 2) ℚ := ![V]

abbrev Tc : GTree Sg (Fin 2) ℚ :=
  .chance (.opt (.fin 0)) p fun j => j.elim (.ambiguity (.fin 1) inner) other
abbrev Tc' : GTree Sg (Fin 2) ℚ :=
  .ambiguity (.fin 1) fun k => .chance (.opt (.fin 0)) p fun j => j.elim (inner k) other

def hc : Ctx (SigHom.id Sg) IATchn Tc Tc' := .here (IATchn.pull (.fin 0) (.fin 1) p inner other)

/-- the bad outcome of the lottery, in the copy `0` of `V` -/
def qc' : Path Tc' :=
  .cons (.amb 0) (.cons (.chn (some 0)) (.cons (.dec 0) (.cons (.dec 0) (.cons (.chn 0) .here))))

theorem wfc : Tc.WF := by decide +kernel
theorem wfc' : Tc'.WF := by decide +kernel

theorem Rb_odqsuw_Tc' : (odqsuw (ownerInfos ℚ)).Rb Sg ag Tc' ε {0} qc' = 1 := by decide +kernel
theorem Rb_odqsuw_Tc : (odqsuw (ownerInfos ℚ)).Rb Sg ag Tc ε {0} (hc.back IATchn.bk qc') = 1 / 2 := by
  decide +kernel
theorem Rb_odqsuw_g_Tc' : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag Tc' ε {0} qc' = 1 := by decide +kernel
theorem Rb_odqsuw_g_Tc : (odqsuw (ownerInfos ℚ)).closure.Rb Sg ag Tc ε {0} (hc.back IATchn.bk qc') = 1 / 2 := by
  decide +kernel

theorem not_IATchn (R : RF ℚ) (h1 : R.Rb Sg ag Tc' ε {0} qc' = 1)
    (h2 : R.Rb Sg ag Tc ε {0} (hc.back IATchn.bk qc') = 1 / 2) : ¬ R.IATchn := by
  intro hax
  have := (hax Sg ag wfc wfc' hc ε {0} trivial qc').1 rfl
  rw [h1, h2] at this
  norm_num at this

end Examples.ICPs_odqsuw

open Examples.ICPs_odqsuw in
/-- **variant 5 fails (ICPs)** -/
theorem odqsuw_not_ICPs : ¬ (odqsuw (ownerInfos ℚ)).ICPs := not_ICPs _ Rb_odqsuw_T' Rb_odqsuw_T
open Examples.ICPs_odqsuw in
/-- **5^c fails (ICPs)** -/
theorem odqsuw_g_not_ICPs : ¬ (odqsuw (ownerInfos ℚ)).closure.ICPs := not_ICPs _ Rb_odqsuw_g_T' Rb_odqsuw_g_T
open Examples.ICPs_odqsuw in
/-- **variant 5 fails (IATchn)** -/
theorem odqsuw_not_IATchn : ¬ (odqsuw (ownerInfos ℚ)).IATchn := not_IATchn _ Rb_odqsuw_Tc' Rb_odqsuw_Tc
open Examples.ICPs_odqsuw in
/-- **5^c fails (IATchn)** -/
theorem odqsuw_g_not_IATchn : ¬ (odqsuw (ownerInfos ℚ)).closure.IATchn := not_IATchn _ Rb_odqsuw_g_Tc' Rb_odqsuw_g_Tc

end Responsibility
