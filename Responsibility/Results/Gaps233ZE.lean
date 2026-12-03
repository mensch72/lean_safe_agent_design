import Responsibility.Results.NSRweak
import Responsibility.Results.B6nrv

/-!
# Round 4 (agent C): odrsuw.ck and odrsuw.xky fail (NSRmin)

`Examples.NSRmin7` (found by `prototype/nsr_weak.py` with the two atom maxima added; two
agents, three labels, complete information, `G = {i, j}`): the plan `σ` of `G` is safe, and the
part of every nonempty subgroup minimises its worst-case probability of harm at the root, yet
both variants charge `G` with `1` at the plan's outcome `o0`.  The atom maximum looks at one
agent's atom at a time, for which the other member is an adversary.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.NSRmin7

abbrev Sg : Sig :=
  { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

/-- labels `0`, `1` of `i`; `2` of `j` -/
def ag : Sg.Y → Fin 2 := ![0, 0, 1]

/-- `i` (label `1`) passes to `j` or ends badly; `j` passes back to `i` (label `0`) or ends
safely; `i` then ends safely or badly -/
def T : GTree Sg (Fin 4) ℚ :=
  .decision 1 ![.decision 2 ![.decision 0 ![.outcome 0, .outcome 1], .outcome 2], .outcome 3]

def ε (o : Fin 4) : Prop := o = 1 ∨ o = 3

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 3))

def G : Finset (Fin 2) := {0, 1}

/-- the plan: action `0` everywhere -/
def σ : Profile Sg := fun _ => 0

def o : Path T := .cons (.dec 0) (.cons (.dec 0) (.cons (.dec 0) .here))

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

theorem v_mn : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε G o = 1 := by decide +kernel
theorem v_zq : (odrsuw_xky ℚ).Rb Sg ag T ε G o = 1 := by decide +kernel

end Examples.NSRmin7

open Examples.NSRmin7 in
/-- **odrsuw.ck fails (NSRmin)** -/
theorem odrsuw_ck_not_NSRmin : ¬ (odrsuw_ck (K := ℚ)).NSRmin := not_NSRmin _ v_mn one_ne_zero

open Examples.NSRmin7 in
/-- **odrsuw.xky fails (NSRmin)** -/
theorem odrsuw_xky_not_NSRmin : ¬ (odrsuw_xky ℚ).NSRmin := not_NSRmin _ v_zq one_ne_zero

end Responsibility
