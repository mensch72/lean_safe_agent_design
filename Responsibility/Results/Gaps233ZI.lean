import Responsibility.Results.GapsBIZP
import Responsibility.Results.B6nrv

/-!
# Round 4 (agent C): removals that split atoms: (IST), (IZP′), (IZP) for odrsuw.ck, odrsuw.xky

* `Examples.IZPcoin` (`Results/GapsBIZP.lean`, two zero-probability branches holding the fresh
  label `3` below `i0` and `i1`): for the group `{i}` odrsuw.xky gives `1` after the removals
  and `1/2` before: `odrsuw_xky_not_IZP'`, `odrsuw_xky_not_IZP`.
* `Examples.ISTsplit` (one agent; a single-action node `0` above a fair coin between the nodes
  `1` and `2`): the node `0` nests `1` and `2`, so before the elimination of `0` the three labels
  form one atom and after it two.  Node `1` has a riskless action, node `2` none, so the
  (NUR) correction and the gate charge the three-label atom nothing, while the atom `{1}`
  alone is charged `1` at the outcome of `1`'s risky action: `odrsuw_ck_not_IST`, `odrsuw_xky_not_IST`.
* `Examples.IZPsplit`: the same two nodes, linked instead by a fresh label in two
  zero-probability branches below them; removing the branches splits the atom:
  `odrsuw_ck_not_IZP'`, `odrsuw_ck_not_IZP`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Examples.IZPcoin in
/-- **odrsuw.xky fails (IZP′)** -/
theorem odrsuw_xky_not_IZP' : ¬ (odrsuw_xky ℚ).IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε {0} cond o).1 rfl
  rw [back_o] at e
  have h1 : (odrsuw_xky ℚ).Rb Sg ag T' ε {0} o = 1 := by decide +kernel
  have h2 : (odrsuw_xky ℚ).Rb Sg ag T ε {0} ob = 1 / 2 := by decide +kernel
  rw [h1, h2] at e
  norm_num at e

/-- **odrsuw.xky fails (IZP)** -/
theorem odrsuw_xky_not_IZP : ¬ (odrsuw_xky ℚ).IZP := fun hR => odrsuw_xky_not_IZP' fun S ag _ _ hT hT' d ε _ G _ q =>
  hR S ag hT hT' d ε G trivial q

namespace Examples.ISTsplit

abbrev Sg : Sig :=
  { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := ![.fin 0, .fin 1, .fin 1] }

def ag : Sg.Y → Fin 1 := fun _ => 0

def ε (o : Fin 7) : Prop := o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 6

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 6))

def C : GTree Sg (Fin 7) ℚ :=
  .chance (.fin 1) ![1 / 2, 1 / 2]
    ![.decision 1 ![.outcome 0, .ambiguity (.fin 1) ![.outcome 1, .outcome 2]],
      .decision 2 ![.ambiguity (.fin 1) ![.outcome 3, .outcome 4],
        .ambiguity (.fin 1) ![.outcome 5, .outcome 6]]]

def child0 : Sg.Act 0 → GTree Sg (Fin 7) ℚ := fun _ => C

def T : GTree Sg (Fin 7) ℚ := .decision 0 child0
def T' : GTree Sg (Fin 7) ℚ := C

theorem hy0 : ∀ a b : Sg.Act 0, a = b := fun a b =>
  (Fin.fin_one_eq_zero (a : Fin 1)).trans (Fin.fin_one_eq_zero (b : Fin 1)).symm

def h : Ctx (SigHom.id Sg) Responsibility.IST T T' :=
  Ctx.here (IST.dec (S := Sg) (O := Fin 7) (0 : Fin 3) hy0 child0)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel
theorem cond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0 := by decide

def o : Path T' := .cons (.chn 0) (.cons (.dec (0 : Fin 2)) .here)
def ob : Path T := .cons (.dec (0 : Fin 1)) o

theorem back_o : h.back IST.bk o = ob := rfl

theorem mn_after : (odrsuw_ck (K := ℚ)).Rb Sg ag T' ε {0} o = 1 := by decide +kernel
theorem mn_before : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε {0} ob = 0 := by decide +kernel
theorem zq_after : (odrsuw_xky ℚ).Rb Sg ag T' ε {0} o = 1 := by decide +kernel
theorem zq_before : (odrsuw_xky ℚ).Rb Sg ag T ε {0} ob = 0 := by decide +kernel

theorem not_IST (R : RF ℚ) (h1 : R.Rb Sg ag T' ε {0} o = 1) (h2 : R.Rb Sg ag T ε {0} ob = 0) :
    ¬ R.IST := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε {0} cond o).1 rfl
  rw [back_o, h1, h2] at e
  norm_num at e

end Examples.ISTsplit

open Examples.ISTsplit in
/-- **odrsuw.ck fails (IST)** -/
theorem odrsuw_ck_not_IST : ¬ (odrsuw_ck (K := ℚ)).IST := not_IST _ mn_after mn_before

open Examples.ISTsplit in
/-- **odrsuw.xky fails (IST)** -/
theorem odrsuw_xky_not_IST : ¬ (odrsuw_xky ℚ).IST := not_IST _ zq_after zq_before

namespace Examples.IZPsplit

/-- labels `0`, `1` (two nodes of one agent behind a fair coin) and `2` (the fresh label in
the two zero-probability branches) -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0

def ε (o : Fin 9) : Prop := o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 6

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 6))

def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
def cz (t : GTree Sg (Fin 9) ℚ) : (Ix.opt (Ix.fin 0)).T → GTree Sg (Fin 9) ℚ :=
  fun j => j.elim (.decision 2 ![.outcome 7, .outcome 8]) fun _ => t
def Z (t : GTree Sg (Fin 9) ℚ) : GTree Sg (Fin 9) ℚ := .chance (.opt (.fin 0)) pz (cz t)
def Z' (t : GTree Sg (Fin 9) ℚ) : GTree Sg (Fin 9) ℚ :=
  .chance (.fin 0) (fun i => pz (some i)) (fun i => cz t (some i))

def A0 : GTree Sg (Fin 9) ℚ := .outcome 0
def A1 : GTree Sg (Fin 9) ℚ := .ambiguity (.fin 1) ![.outcome 1, .outcome 2]
def B0 : GTree Sg (Fin 9) ℚ := .ambiguity (.fin 1) ![.outcome 3, .outcome 4]
def B1 : GTree Sg (Fin 9) ℚ := .ambiguity (.fin 1) ![.outcome 5, .outcome 6]

def T : GTree Sg (Fin 9) ℚ :=
  .chance (.fin 1) ![1 / 2, 1 / 2] ![.decision 0 ![Z A0, A1], .decision 1 ![Z B0, B1]]

def T' : GTree Sg (Fin 9) ℚ :=
  .chance (.fin 1) ![1 / 2, 1 / 2] ![.decision 0 ![Z' A0, A1], .decision 1 ![Z' B0, B1]]

def h : Ctx (SigHom.id Sg) Responsibility.IZP T T' :=
  Ctx.chance (.fin 1) ![1 / 2, 1 / 2] fun k => match k with
    | 0 => Ctx.decision (S := Sg) (S' := Sg) (O := Fin 9) (φ := SigHom.id Sg)
        (L := Responsibility.IZP) (0 : Fin 3) fun b => match b with
      | 0 => Ctx.here (IZP.zero (.fin 0) pz (cz A0) rfl)
      | 1 => Ctx.refl Responsibility.IZP A1
    | 1 => Ctx.decision (S := Sg) (S' := Sg) (O := Fin 9) (φ := SigHom.id Sg)
        (L := Responsibility.IZP) (1 : Fin 3) fun b => match b with
      | 0 => Ctx.here (IZP.zero (.fin 0) pz (cz B0) rfl)
      | 1 => Ctx.refl Responsibility.IZP B1

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

def o : Path T' := .cons (.chn 0) (.cons (.dec (0 : Fin 2)) (.cons (.chn 0) .here))
def ob : Path T := .cons (.chn 0) (.cons (.dec (0 : Fin 2)) (.cons (.chn (some 0)) .here))

theorem back_o : h.back IZP.bk o = ob := rfl

theorem locals_h : h.locals = [⟨_, _, IZP.zero (.fin 0) pz (cz A0) rfl⟩,
    ⟨_, _, IZP.zero (.fin 0) pz (cz B0) rfl⟩] := rfl

theorem cond : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0 := by
  intro l hl y hy
  rw [locals_h] at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  have hy2 : y = 2 := by
    rcases hl with rfl | rfl <;> (revert hy; fin_cases y <;> decide)
  subst hy2
  decide +kernel

theorem mn_after : (odrsuw_ck (K := ℚ)).Rb Sg ag T' ε {0} o = 1 := by decide +kernel
theorem mn_before : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε {0} ob = 0 := by decide +kernel

end Examples.IZPsplit

open Examples.IZPsplit in
/-- **odrsuw.ck fails (IZP′)** -/
theorem odrsuw_ck_not_IZP' : ¬ (odrsuw_ck (K := ℚ)).IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε {0} cond o).1 rfl
  rw [back_o, mn_after, mn_before] at e
  norm_num at e

/-- **odrsuw.ck fails (IZP)** -/
theorem odrsuw_ck_not_IZP : ¬ (odrsuw_ck (K := ℚ)).IZP := fun hR => odrsuw_ck_not_IZP' fun S ag _ _ hT hT' d ε _ G _ q =>
  hR S ag hT hT' d ε G trivial q

end Responsibility
