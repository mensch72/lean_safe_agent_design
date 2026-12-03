import Responsibility.Results.B6nrv
import Responsibility.Results.ASM

/-!
# Round 4 (agent C): odrsuw.ck and odrsuw.xky fail (ASM)

`Examples.ASM7` (found by `prototype/gaps233.py`-style search, 7 nodes): `i` (label `0`) at the
root chooses between a node of `k` (label `1`, `{o0*, o1}`) and an ambiguity node `{o2*, o3}`.
For the pair `{i, k}` both variants give `0` behind the ambiguity node (`o2*` for `odrsuw_ck`,
`o3` for `odrsuw_xky`); after merging `k` into `i` the two labels form one atom of one agent and both
give `1` there (values by `decide`).  Merging two members of the group raises backward
responsibility, against (ASM).  The atom maximum takes one atom at a time, so the merge
enlarges the family it maximises over.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.ASM7

abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1]

/-- `k` merged into `i` -/
def agM : Sg.Y → Fin 2 := fun y => if ag y = 1 then 0 else ag y

def T : GTree Sg (Fin 4) ℚ :=
  .decision 0 ![.decision 1 ![.outcome 0, .outcome 1], .ambiguity (.fin 1) ![.outcome 2, .outcome 3]]

def ε (o : Fin 4) : Prop := o = 0 ∨ o = 2

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))

def o2 : Path T := .cons (.dec 1) (.cons (.amb 0) .here)
def o3 : Path T := .cons (.dec 1) (.cons (.amb 1) .here)

theorem wf : T.WF := by decide +kernel

theorem mn_merged : (odrsuw_ck (K := ℚ)).Rb Sg agM T ε Finset.univ o2 = 1 := by decide +kernel
theorem mn_before : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε Finset.univ o2 = 0 := by decide +kernel
theorem zq_merged : (odrsuw_xky ℚ).Rb Sg agM T ε Finset.univ o3 = 1 := by decide +kernel
theorem zq_before : (odrsuw_xky ℚ).Rb Sg ag T ε Finset.univ o3 = 0 := by decide +kernel

theorem not_ASM (R : RF ℚ) (q : Path T) (h1 : R.Rb Sg agM T ε Finset.univ q = 1)
    (h2 : R.Rb Sg ag T ε Finset.univ q = 0) : ¬ R.ASM := by
  intro h
  have := (h Sg ag T wf ε Finset.univ 0 1 (Finset.mem_univ _) (Finset.mem_univ _) q).1
  have e : (fun y => if ag y = 1 then 0 else ag y) = agM := rfl
  rw [e, h1, h2] at this
  norm_num at this

end Examples.ASM7

open Examples.ASM7 in
/-- **odrsuw.ck fails (ASM)** -/
theorem odrsuw_ck_not_ASM : ¬ (odrsuw_ck (K := ℚ)).ASM := not_ASM _ o2 mn_merged mn_before

open Examples.ASM7 in
/-- **odrsuw.xky fails (ASM)** -/
theorem odrsuw_xky_not_ASM : ¬ (odrsuw_xky ℚ).ASM := not_ASM _ o3 zq_merged zq_before

end Responsibility
