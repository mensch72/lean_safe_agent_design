import Responsibility.Results.NURtransfer
import Responsibility.Results.ConventionCE

/-!
# (IZP′) does not pass to the (NUR) correction

`RF.nurCorrect` inherits the invariances that rewrite the tree (`Results/NURtransfer.lean`)
because the rewrites map the possible outcomes of corresponding strategies onto each other.
(IZP′) removes a zero-probability branch, whose outcomes are then not hit; the unavoidable
responsibility can only drop, and it stays the same exactly when the outcomes inside the
branch are dominated by outcomes outside it that are possible under the same strategy.
Monotonicity along a path does not give that, since the branch may carry its own
unavoidable responsibility.

The witness: nature reaches Fig. 2(a) with probability `0`, a risky choice with probability
`1/2` and a safe outcome with probability `1/2`; the zero-probability branch is removed.
Both trees satisfy the convention (no node with a single successor), so the counterexample
refutes the convention version as well.  Variants 1 and 3 have (IZP′) but charge the bad
outcomes of Fig. 2(a) also inside the zero-probability branch (`Rb_lbods_inside`, `Rb_odquws_inside`),
so the unavoidable responsibility is positive before the removal and `0` after it, and their
corrected values at the risky choice's bad outcome differ
(`nurCorrect_IZP'_not_inherited`, `nurCorrect_IZP'c_not_inherited`).

Variant 6 charges nothing inside the branch on this tree (`Rb_odrsuw_inside`: the risk of a step
counts only class members reachable with positive probability), and the corrected variant
7 keeps its value (`Rb_odrsuw_gc_T`, `Rb_odrsuw_gc_T'`).  The corrections of 6–8 do have (IZP′)
(`Results/NURizp_odrsuw.lean`): under (IZP′)'s condition no member of the class of a step inside a
removed branch is reachable, so those steps carry no risk, and the path sum does not decrease
along a path, so an outcome beside the branch dominates.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.IZPfail

/-- one agent; label 0: the risky choice, label 1: the information set of Fig. 2(a) -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()

/-- Fig. 2(a): an ambiguity between two states, one information set in both; whatever the
agent does, one state ends badly (`1` or `2`) -/
def climate : GTree Sg (Fin 7) K :=
  .ambiguity (.fin 1) ![.decision 1 ![.outcome 0, .outcome 1], .decision 1 ![.outcome 2, .outcome 3]]

/-- the risky choice: `4` is bad, `5` is safe -/
def choice : GTree Sg (Fin 7) K := .decision 0 ![.outcome 4, .outcome 5]

def p : (Ix.opt (.fin 1)).T → K := fun j => j.elim 0 fun _ => 1 / 2
def child : (Ix.opt (.fin 1)).T → GTree Sg (Fin 7) K := fun j => j.elim climate ![choice, .outcome 6]

/-- nature: Fig. 2(a) with probability `0`, the choice and a safe outcome with `1/2` each -/
def T : GTree Sg (Fin 7) K := .chance (.opt (.fin 1)) p child
/-- the zero-probability branch removed -/
def T' : GTree Sg (Fin 7) K := .chance (.fin 1) (fun i => p (some i)) fun i => child (some i)

def ε (o : Fin 7) : Prop := o = 1 ∨ o = 2 ∨ o = 4
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 2 ∨ o = 4))

def h : Ctx (SigHom.id Sg) IZP (T (K := K)) T' := .here (IZP.zero (.fin 1) p child rfl)

/-- the empty contraction: `T'` has no node with a single successor -/
def h' : Ctx (SigHom.id Sg) IST (T' (K := K)) T' := Ctx.refl IST T'

/-- the bad outcome of the risky choice -/
def o4 : Path (T' (K := K)) := .cons (.chn 0) (.cons (.dec 0) .here)

def G : Finset Unit := {()}

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem wf' : (T' (K := ℚ)).WF := by decide +kernel
theorem nu : (T (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem nu' : (T' (K := ℚ)).NoUnary := GTree.noUnary_of_B _ (by decide)
theorem cond : ∀ l ∈ (h (K := ℚ)).locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → (T' (K := ℚ)).countLabel y = 0 := by
  decide
theorem cond' : ∀ l ∈ (h' (K := ℚ)).locals, ∀ z ∈ l.2.2.label?, (T' (K := ℚ)).countLabel z = 0 := by decide

/-- the four outcomes inside the zero-probability branch -/
def inside : List (Path (T (K := K))) :=
  [.cons (.chn none) (.cons (.amb 0) (.cons (.dec 0) .here)),
   .cons (.chn none) (.cons (.amb 0) (.cons (.dec 1) .here)),
   .cons (.chn none) (.cons (.amb 1) (.cons (.dec 0) .here)),
   .cons (.chn none) (.cons (.amb 1) (.cons (.dec 1) .here))]

theorem Rb_lbods_inside : inside.map ((lbods ℚ).Rb Sg ag T ε G) = [0, 1, 1, 0] := by decide +kernel
theorem Rb_odquws_inside : inside.map ((odquws (ownerInfos ℚ)).Rb Sg ag T ε G) = [1, 1, 1, 1] := by
  decide +kernel
theorem Rb_odrsuw_inside : inside.map ((odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G) = [0, 0, 0, 0] := by
  decide +kernel

theorem Rb_lbods_c_T' : (lbods ℚ).nurCorrect.Rb Sg ag T' ε G o4 = 1 := by decide +kernel
theorem Rb_lbods_c_T : (lbods ℚ).nurCorrect.Rb Sg ag T ε G (h.back IZP.bk o4) = 0 := by decide +kernel
theorem Rb_odquws_c_T' : (odquws (ownerInfos ℚ)).nurCorrect.Rb Sg ag T' ε G o4 = 1 := by decide +kernel
theorem Rb_odquws_c_T : (odquws (ownerInfos ℚ)).nurCorrect.Rb Sg ag T ε G (h.back IZP.bk o4) = 0 := by
  decide +kernel
theorem Rb_odrsuw_gc_T' : (odrsuw_gc ℚ).Rb Sg ag T' ε G o4 = 1 := by decide +kernel
theorem Rb_odrsuw_gc_T : (odrsuw_gc ℚ).Rb Sg ag T ε G (h.back IZP.bk o4) = 1 := by decide +kernel

theorem back' : h'.back IST.bk (o4 (K := K)) = o4 := rfl

end Examples.IZPfail

open Examples.IZPfail

/-- the corrected variant 1 fails (IZP′) -/
theorem lbods_nurCorrect_not_IZP' : ¬ (lbods ℚ).nurCorrect.IZP' := fun hR => by
  have := (hR Sg ag wf wf' h ε G cond o4).1 rfl
  rw [Rb_lbods_c_T', Rb_lbods_c_T] at this
  norm_num at this

/-- the corrected variant 3 fails (IZP′) -/
theorem odquws_nurCorrect_not_IZP' : ¬ (odquws (ownerInfos ℚ)).nurCorrect.IZP' := fun hR => by
  have := (hR Sg ag wf wf' h ε G cond o4).1 rfl
  rw [Rb_odquws_c_T', Rb_odquws_c_T] at this
  norm_num at this

/-- the corrected variant 1 fails (IZP′) under the convention -/
theorem lbods_nurCorrect_not_IZP'c : ¬ (lbods ℚ).nurCorrect.IZP'c := fun hR => by
  have := (hR Sg ag wf wf' wf' nu nu' h h' cond cond' ε G o4).1 rfl rfl
  rw [back', Rb_lbods_c_T', Rb_lbods_c_T] at this
  norm_num at this

/-- the corrected variant 3 fails (IZP′) under the convention -/
theorem odquws_nurCorrect_not_IZP'c : ¬ (odquws (ownerInfos ℚ)).nurCorrect.IZP'c := fun hR => by
  have := (hR Sg ag wf wf' wf' nu nu' h h' cond cond' ε G o4).1 rfl rfl
  rw [back', Rb_odquws_c_T', Rb_odquws_c_T] at this
  norm_num at this

/-- (IZP′) does not pass to the correction in general -/
theorem nurCorrect_IZP'_not_inherited : ¬ ∀ R : RF ℚ, R.IZP' → R.nurCorrect.IZP' :=
  fun hR => lbods_nurCorrect_not_IZP' (hR _ lbods_IZP')

/-- nor does its convention version -/
theorem nurCorrect_IZP'c_not_inherited : ¬ ∀ R : RF ℚ, R.IZP'c → R.nurCorrect.IZP'c :=
  fun hR => lbods_nurCorrect_not_IZP'c (hR _ lbods_IZP'c)

end Responsibility
