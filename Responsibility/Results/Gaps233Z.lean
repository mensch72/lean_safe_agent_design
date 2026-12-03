import Responsibility.Results.B6nrv
import Responsibility.Results.CalbSeq

/-!
# Round 4 (agent C): odrsuw.ck (7mn) fails (SEQ)

The (NUR) correction subtracts the responsibility the group cannot avoid, and that depends on
the tree: in the hole `u` taken alone every strategy is charged `1` (one agent, an information
set `{v₁, v₂}` behind a fair coin, each action bad at one of its members), so the corrected
value in `u` is `0`; in `T`, where the first choice can avoid `u`, nothing is unavoidable.
`Examples.SEQ_odrsuw_ck`: `3/2` in `T`, `1/2` at the lottery, `0` in `u`, and (SEQ) asks for
`3/2 = 1/2 + 0`.  (Variant 6: `3/2 = 1/2 + 1`.)  The single agent's labels lie in one atom, so
the atom maximum is the corrected variant 6 here.
-/

namespace Responsibility

namespace Examples.SEQ_odrsuw_ck

abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Unit := fun _ => ()
def G : Finset Unit := {()}
def ε (o : Fin 2) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- the coin and the information set `{v₁, v₂}` (label `2`): at `v₁` action `0` is safe, at `v₂`
action `1` -/
abbrev C : GTree Sg (Fin 2) ℚ :=
  .chance (.fin 1) ![1/2, 1/2] ![.decision 2 ![.outcome 0, .outcome 1], .decision 2 ![.outcome 1, .outcome 0]]
/-- the hole: a node of label `1` before the coin -/
abbrev u : GTree Sg (Fin 2) ℚ := .decision 1 ![C, C]
abbrev T : GTree Sg (Fin 2) ℚ := .decision 0 ![u, .outcome 0]
def σ₀ : Profile Sg := fun _ => (0 : Fin 2)

/-- the lottery of `u` -/
abbrev L : GTree Sg (Fin 2) ℚ := u.play σ₀
abbrev T' : GTree Sg (Fin 2) ℚ := .decision 0 ![L, .outcome 0]

def gT : (a : Fin 2) → Graft u (u.play σ₀) (![u, GTree.outcome 0] a) (![L, GTree.outcome 0] a)
  | 0 => .here
  | 1 => .outcome 0

def g : Graft u (u.play σ₀) T T' :=
  Graft.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (0 : Fin 3) gT

def pw : Path T := .cons (.dec 0) .here
def pw' : Path T' := .cons (.dec 0) .here
def qb : Path pw.subtree := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 1) .here))
def ql : Path pw'.subtree := .cons (.chn 1) .here

theorem isHole : g.IsHole pw pw' :=
  Graft.IsHole.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (y := (0 : Fin 3))
    (h := gT) (0 : Fin 2) Graft.IsHole.here

theorem wfT : T.WF := by decide +kernel

theorem lot_sum (σ : Profile Sg) (c : Fin 2) :
    lotP ε (GTree.play σ (![GTree.outcome 0, GTree.outcome 1] c : GTree Sg (Fin 2) ℚ)) +
      lotP ε (GTree.play σ (![GTree.outcome 1, GTree.outcome 0] c : GTree Sg (Fin 2) ℚ)) = 1 := by
  fin_cases c <;> simp [lotP, GTree.play, ε]

theorem hopt : ∀ (σ : Profile Sg) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r := by
  intro σ r
  rw [wlike_play ε σ₀ u rfl r, wlike_play ε σ u rfl r]
  simp only [GTree.play]
  generalize σ 1 = a
  fin_cases a <;> simp [lotP, ε, σ₀, Ix.elems, List.finRange, GTree.play] <;>
    linarith [lot_sum σ (σ 2)]

theorem hS2 : ∀ (x : Path T) (z : Sg.Y), x.subtree.label? = some z → z ∈ u.decLabels →
    ∃ q : Path pw.subtree, x = pw.append q := by
  intro x z hx hz
  cases x with
  | here =>
    have : z = 0 := by simpa [GTree.label?] using hx.symm
    subst this
    exact absurd hz (by decide)
  | cons s x' =>
    cases s with
    | dec a =>
      fin_cases a
      · exact ⟨x', rfl⟩
      · cases x' with
        | here => simp [Path.subtree, Step.target, GTree.label?] at hx
        | cons s _ => cases s

theorem seq_bad (R : RF ℚ) (hS : R.SEQ) :
    R.Rb Sg ag T ε G (pw.append qb) = R.Rb Sg ag T' ε G (pw'.append ql) + R.Rb Sg ag u ε G qb := by
  obtain ⟨-, hii⟩ := hS Sg ag G () ε T T' u σ₀ g pw pw' isHole wfT (Finset.mem_singleton_self _)
    rfl (fun _ _ => rfl) rfl hopt (by decide) hS2 (by decide +kernel)
  exact hii qb ql rfl rfl

theorem v_T : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε G (pw.append qb) = 3 / 2 := by decide +kernel
theorem v_T' : (odrsuw_ck (K := ℚ)).Rb Sg ag T' ε G (pw'.append ql) = 1 / 2 := by decide +kernel
theorem v_u : (odrsuw_ck (K := ℚ)).Rb Sg ag u ε G qb = 0 := by decide +kernel

end Examples.SEQ_odrsuw_ck

open Examples.SEQ_odrsuw_ck in
/-- **odrsuw.ck (7mn) fails (SEQ)** -/
theorem odrsuw_ck_not_SEQ : ¬ (odrsuw_ck (K := ℚ)).SEQ := by
  intro h
  have := seq_bad _ h
  rw [v_T, v_T', v_u] at this
  norm_num at this

end Responsibility
