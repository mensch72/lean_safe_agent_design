import Responsibility.Results.NSRweak
import Responsibility.Results.ClosureInstances

/-!
# Round 4 (agent C): 2^c and 4^c fail (NSRmin)

`Examples.NSRmin_quwods_g` (found by `prototype/nsr_weak.py` with the closures added; two agents,
three labels, complete information, `G = {i, j}`): the plan of `G` is safe, and the part of
every nonempty subgroup minimises its worst-case probability of harm at the root, yet the
closure of quwods charges `G` with `2/3` and that of odquwns with `1/3` at the plan's outcome.
-/

namespace Responsibility

namespace Examples.NSRmin_quwods_g

/-- labels `0`, `1` (`i`), `2` (`j`) -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 2 := ![0, 0, 1]
/-- `i` (label `1`) passes to `j` or ends badly; `j` takes a lottery (`1/3` bad) or passes back
to `i` (label `0`), who ends safely or badly -/
def T : GTree Sg (Fin 6) ℚ :=
  .decision 1 ![.decision 2 ![.chance (.fin 2) ![1/3, 1/3, 1/3] ![.outcome 0, .outcome 1, .outcome 2],
    .decision 0 ![.outcome 3, .outcome 4]], .outcome 5]
def ε (o : Fin 6) : Prop := o = 2 ∨ o = 4 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2 ∨ o = 4 ∨ o = 5))
def G : Finset (Fin 2) := {0, 1}
/-- the plan: `i` plays `0` at both nodes, `j` passes back -/
def σ : Profile Sg := fun y => (![0, 0, 1] : Fin 3 → Fin 2) y
def o : Path T := .cons (.dec 0) (.cons (.dec 1) (.cons (.dec 0) .here))

theorem wf : T.WF := by decide +kernel
theorem ci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1 := by decide +kernel

theorem minSafe : MinSafe ag T ε G σ := by
  refine ⟨?_, fun H hH _ σ' => ?_⟩
  · unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  · have key : ∀ H ∈ G.powerset, (Sg.allProfiles.all fun σ' =>
        decide (worstLike ag T ε H σ ≤ worstLike ag T ε H σ')) = true := by decide +kernel
    have := key H (Finset.mem_powerset.2 hH)
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this σ' (Sg.mem_allProfiles σ')

theorem not_NSRmin (R : RF ℚ) {v : ℚ} (hv : R.Rb Sg ag T ε G o = v) (hv0 : v ≠ 0) : ¬ R.NSRmin := by
  intro h
  have := h Sg ag T wf ε G ci σ minSafe o rfl (by decide +kernel)
  rw [hv] at this
  exact hv0 this

end Examples.NSRmin_quwods_g

open Examples.NSRmin_quwods_g in
/-- **2^c fails (NSRmin)** -/
theorem quwods_g_not_NSRmin : ¬ (quwods (ownerInfos ℚ)).closure.NSRmin :=
  not_NSRmin _ (v := 2 / 3) (by decide +kernel) (by norm_num)
open Examples.NSRmin_quwods_g in
/-- **4^c fails (NSRmin)** -/
theorem odquwns_g_not_NSRmin : ¬ (odquwns (ownerInfos ℚ)).closure.NSRmin :=
  not_NSRmin _ (v := 1 / 3) (by decide +kernel) (by norm_num)

end Responsibility
