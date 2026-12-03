import Responsibility.Results.Gaps233ZI
import Responsibility.Results.GapsBIZP1
import Responsibility.Results.NoPContAMF

/-!
# odrsuw.xky (7zq) fails (IZP1′) and (IZPn)

The clean-safe augmentation of odrsuw.xky (`odrsuw_xky`) charges a group `1` at every harmful outcome
of positive probability as soon as it has a *clean safe* strategy: all of the strategy's possible
outcomes harmless and free of responsibility.  "Possible" ignores probabilities, so a harmful
outcome behind a probability-`0` branch spoils a strategy that is safe in every scenario.

`Examples.IZPclean`: one agent chooses between a lottery that is safe with probability `1` but
has a harmful outcome of probability `0`, and a fair coin between harm and safety.  Before the
removal of the probability-`0` branch no strategy is clean safe and odrsuw.xky gives variant 6's
value `1/2` at "coin, harm"; after it the first lottery is a clean safe strategy and the
augmentation gives `1`.  The removed branch is a single outcome: one removal, no labels, no
nesting is removed, so both (IZP1′) and (IZPn) apply: `odrsuw_xky_not_IZP1'`, `odrsuw_xky_not_IZPn`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.IZPclean

/-- one label, two actions: `0` the safe lottery, `1` the fair coin -/
abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0

/-- outcomes: `0` harmful (probability `0`), `1` safe, `2` harmful (coin), `3` safe (coin) -/
def ε (o : Fin 4) : Prop := o = 0 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))

def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
def cz : (Ix.opt (Ix.fin 0)).T → GTree Sg (Fin 4) ℚ := fun j => j.elim (.outcome 0) fun _ => .outcome 1
def Cb : GTree Sg (Fin 4) ℚ := .chance (.fin 1) ![1/2, 1/2] ![.outcome 2, .outcome 3]

def T : GTree Sg (Fin 4) ℚ := .decision 0 ![.chance (.opt (.fin 0)) pz cz, Cb]
def T' : GTree Sg (Fin 4) ℚ :=
  .decision 0 ![.chance (.fin 0) (fun i => pz (some i)) (fun i => cz (some i)), Cb]

def h : Ctx (SigHom.id Sg) Responsibility.IZP T T' :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Fin 4) (φ := SigHom.id Sg) (L := Responsibility.IZP)
    (0 : Fin 1) fun b => match b with
    | 0 => Ctx.here (IZP.zero (.fin 0) pz cz rfl)
    | 1 => Ctx.refl Responsibility.IZP Cb

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- "coin, harm" -/
def o : Path T' := .cons (.dec (1 : Fin 2)) (.cons (.chn 0) .here)
def ob : Path T := .cons (.dec (1 : Fin 2)) (.cons (.chn 0) .here)

theorem back_o : h.back IZP.bk o = ob := rfl

theorem locals_h : h.locals = [⟨_, _, IZP.zero (.fin 0) pz cz rfl⟩] := by
  simp [h, Ctx.locals, Ctx.refl, Cb, Ix.elems, List.finRange]

theorem cond1 : h.locals.length = 1 ∧
    ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0 := by
  refine ⟨by rw [locals_h]; rfl, fun l hl y hy => ?_⟩
  rw [locals_h, List.mem_singleton] at hl
  subst hl
  exact absurd rfl hy

theorem condn : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 → (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs) := by
  decide +kernel

theorem zq_after : (odrsuw_xky ℚ).Rb Sg ag T' ε {0} o = 1 := by decide +kernel
theorem zq_before : (odrsuw_xky ℚ).Rb Sg ag T ε {0} ob = 1 / 2 := by decide +kernel

end Examples.IZPclean

open Examples.IZPclean in
/-- **odrsuw.xky fails (IZP1′)** -/
theorem odrsuw_xky_not_IZP1' : ¬ (odrsuw_xky ℚ).IZP1' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε {0} cond1 o).1 rfl
  rw [back_o, zq_after, zq_before] at e
  norm_num at e

open Examples.IZPclean in
/-- **odrsuw.xky fails (IZPn)** -/
theorem odrsuw_xky_not_IZPn : ¬ (odrsuw_xky ℚ).IZPn := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε {0} condn o).1 rfl
  rw [back_o, zq_after, zq_before] at e
  norm_num at e

end Responsibility
