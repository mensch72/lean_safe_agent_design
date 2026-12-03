import Responsibility.Results.WeightedInv

/-!
# eodpsuw.t: failure of (IZP′)

A kernel computation on a small tree (`decide +kernel`), in a file of its own because it needs
much memory.  The removal splits an atom of one agent, and the atom closure gains a union of
atoms with a larger value (see `Results/WeightedInv.lean`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ## (IZP′) fails for the atom closures

(IZP′) as formalised removes any number of probability-`0` branches at once (a derivation may
have several local steps).  Two such branches, each holding a node of a fresh label of `i`,
below two complete-information nodes of `i` that lie in different branches of a chance node,
join the two nodes' atoms; removing both branches splits the atom again, and the atom closure
gains a union.  Witness (11 nodes after the removal; every label occurs at most once):
`j` chooses `x` (safe) or `y` → chance `3/4` → `i0` (`x` → sure-thing chance (safe; with
probability `0` the fresh label), `y` bad), `1/4` → `i1` (`x` safe, `y` → sure-thing chance
(bad; with probability `0` the fresh label)).  At "`y`, `i0`, `y`" the group `{i, j}` gets
`5/4` from the union `{j's label, i0}` after the removal (`j`: `1/4` for the risk that `i1`
plays `y`; `i0`: `1`), and `1` before it, where `i0` and `i1` form one atom.  The same values
hold for odrsuw.t (`odrsuw_t`); with one removed branch the atoms do not change (the prototype's
(IZP′) test inserts one branch). -/

namespace Examples.IZPpair

/-- labels: `0` of `j`, `1` (`i0`), `2` (`i1`), `3` (the fresh label) of `i`; two actions each -/
abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

/-- agent `1` is `j`, agent `0` is `i` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0, 0]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the sure-thing chance node with a probability-`0` branch (the fresh label `3`) -/
def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
def cz (b : Bool) : (Ix.opt (Ix.fin 0)).T → GTree Sg Bool ℚ :=
  fun j => j.elim (.decision 3 ![.outcome true, .outcome true]) fun _ => .outcome b
def Z (b : Bool) : GTree Sg Bool ℚ := .chance (.opt (.fin 0)) pz (cz b)
def Z' (b : Bool) : GTree Sg Bool ℚ := .chance (.fin 0) (fun i => pz (some i)) (fun i => cz b (some i))

def T : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 4, 1 / 4]
    ![.decision 1 ![Z false, .outcome true], .decision 2 ![.outcome false, Z true]]]

def T' : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 4, 1 / 4]
    ![.decision 1 ![Z' false, .outcome true], .decision 2 ![.outcome false, Z' true]]]

/-- the two removals -/
def h : Ctx (SigHom.id Sg) Responsibility.IZP T T' :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg) (L := Responsibility.IZP)
    (0 : Fin 4) fun a => match a with
    | 0 => Ctx.outcome false
    | 1 => Ctx.chance (.fin 1) ![3 / 4, 1 / 4] fun k => match k with
      | 0 => Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg)
          (L := Responsibility.IZP) (1 : Fin 4) fun b => match b with
        | 0 => Ctx.here (IZP.zero (.fin 0) pz (cz false) rfl)
        | 1 => Ctx.outcome true
      | 1 => Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg)
          (L := Responsibility.IZP) (2 : Fin 4) fun b => match b with
        | 0 => Ctx.outcome false
        | 1 => Ctx.here (IZP.zero (.fin 0) pz (cz true) rfl)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- "`y`, `i0`, `y`" -/
def o6 : Path T' := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here))

theorem back_o6 : h.back IZP.bk o6 = .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here)) := rfl

theorem locals_h : h.locals = [⟨_, _, IZP.zero (.fin 0) pz (cz false) rfl⟩,
    ⟨_, _, IZP.zero (.fin 0) pz (cz true) rfl⟩] := rfl

/-- the removed branches hold only the fresh label, which does not occur in the new tree -/
theorem cond : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0 := by
  intro l hl y hy
  rw [locals_h] at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  have hy3 : y = 3 := by
    rcases hl with rfl | rfl <;> (revert hy; fin_cases y <;> decide)
  subst hy3
  decide +kernel

/-! The values, one union of atoms at a time (the whole maximum at once needs too much
memory in the kernel). -/

/-- the position of `o6` in the old tree -/
def o6b : Path T := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here))

theorem back_o6' : h.back IZP.bk o6 = o6b := rfl

/-- the unions of atoms of `{i, j}` before the removal: `i0`, `i1` and the fresh label form one
atom -/
theorem atomSets_T : atomSets ag T Finset.univ = {∅, {0}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide +kernel

theorem mem_after : ({0, 1} : Finset Sg.Y) ∈ atomSets ag T' Finset.univ := by decide +kernel

theorem e_after : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o6 = 5 / 4 := by
  decide +kernel
theorem e_b0 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag ∅) T ε {none} o6b = 0 := by decide +kernel
theorem e_b1 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0}) T ε {none} o6b = 1 := by decide +kernel
theorem e_b2 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {1, 2, 3}) T ε {none} o6b = 1 := by
  decide +kernel
theorem e_b3 : (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1, 2, 3}) T ε {none} o6b = 1 := by
  decide +kernel

theorem a_after : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o6 = 5 / 4 := by
  decide +kernel
theorem a_b0 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag ∅) T ε {none} o6b = 0 := by decide +kernel
theorem a_b1 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0}) T ε {none} o6b = 1 := by decide +kernel
theorem a_b2 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {1, 2, 3}) T ε {none} o6b = 1 := by
  decide +kernel
theorem a_b3 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1, 2, 3}) T ε {none} o6b = 1 := by
  decide +kernel

theorem Rb_eodpsuw_t_after : 5 / 4 ≤ (eodpsuw_t ℚ).Rb Sg ag T' ε Finset.univ o6 :=
  e_after.ge.trans ((eodpsuw (ownerInfos ℚ)).le_atomClosure_Rb ag T' ε mem_after o6)

theorem Rb_eodpsuw_t_before : (eodpsuw_t ℚ).Rb Sg ag T ε Finset.univ o6b ≤ 1 := by
  refine (eodpsuw (ownerInfos ℚ)).atomClosure_Rb_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · rw [e_b0]; norm_num
  · rw [e_b1]
  · rw [e_b2]
  · rw [e_b3]

theorem Rb_odrsuw_t_after : 5 / 4 ≤ (odrsuw_t ℚ).Rb Sg ag T' ε Finset.univ o6 :=
  a_after.ge.trans ((odrsuw (ownerInfos ℚ)).le_atomClosure_Rb ag T' ε mem_after o6)

theorem Rb_odrsuw_t_before : (odrsuw_t ℚ).Rb Sg ag T ε Finset.univ o6b ≤ 1 := by
  refine (odrsuw (ownerInfos ℚ)).atomClosure_Rb_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · rw [a_b0]; norm_num
  · rw [a_b1]
  · rw [a_b2]
  · rw [a_b3]

end Examples.IZPpair

open Examples.IZPpair in
/-- **eodpsuw.t violates (IZP′)** (two probability-`0` branches removed at once) -/
theorem eodpsuw_t_not_IZP' : ¬ (eodpsuw_t ℚ).IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o6).1 rfl
  rw [back_o6'] at e
  have := Rb_eodpsuw_t_after.trans (e.le.trans Rb_eodpsuw_t_before)
  norm_num at this

open Examples.IZPpair in
/-- so does odrsuw.t, on the same tree (the trees have complete information) -/
theorem odrsuw_t_not_IZP' : ¬ (odrsuw_t ℚ).IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o6).1 rfl
  rw [back_o6'] at e
  have := Rb_odrsuw_t_after.trans (e.le.trans Rb_odrsuw_t_before)
  norm_num at this

end Responsibility
