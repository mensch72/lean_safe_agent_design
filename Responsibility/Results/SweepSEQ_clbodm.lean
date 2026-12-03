import Responsibility.Results.CalbSeq

/-!
# Sweep: strict causation fails (SEQ)

(SEQ) (`RF.SEQ`, `Results/CalbSeq.lean`) replaces a subtree `u` of the member `i` by the lottery
of a strategy `σ₀` minimising the probability of the event in `u`.  The lottery of `σ₀` may be
*certain* although `u` is not: here `u` offers a harmful outcome and a lottery whose only safe
outcome has probability `0`, so every strategy has harm probability `1` and `σ₀` may take the
harmful outcome.  Strict causation reads certainty, not probabilities: at the outcome "first
lottery harmful" outside the hole, `i`'s first decision did not make harm certain in `T` (`u`
is not certain) but does in `T'` (`0` becomes `1`), against part (i) of (SEQ)
(`clbodm_not_SEQ`, `Examples.SEQzero`).  The witness needs the zero-probability branch: under
the convention of positive probabilities (PLAN F64) it is excluded.
-/

namespace Responsibility

namespace Examples.SEQzero

abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()
def G : Finset Unit := {()}
/-- `0` safe stop, `1` harm in the first lottery, `2` harm, `3` the zero-probability safe
outcome, `4` harm -/
def ε (o : Fin 5) : Prop := o = 1 ∨ o = 2 ∨ o = 4
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 2 ∨ o = 4))

/-- the second decision: a lottery with a safe outcome of probability `0`, or harm -/
abbrev u : GTree Sg (Fin 5) ℚ :=
  .decision 1 ![.chance (.fin 1) ![1, 0] ![.outcome 2, .outcome 3], .outcome 4]
abbrev T : GTree Sg (Fin 5) ℚ :=
  .decision 0 ![.chance (.fin 1) ![1/2, 1/2] ![.outcome 1, u], .outcome 0]
/-- `u` replaced by the lottery of `σ₀` (harm, a single outcome) -/
abbrev T' : GTree Sg (Fin 5) ℚ :=
  .decision 0 ![.chance (.fin 1) ![1/2, 1/2] ![.outcome 1, .outcome 4], .outcome 0]
/-- `σ₀` takes the harmful outcome at `u` -/
def σ₀ : Profile Sg := fun _ => (1 : Fin 2)

def gc : (j : Fin 2) → Graft u (u.play σ₀) (![GTree.outcome 1, u] j) (![GTree.outcome 1, GTree.outcome 4] j)
  | 0 => .outcome 1
  | 1 => .here

def gch : (a : Fin 2) → Graft u (u.play σ₀)
    (![GTree.chance (.fin 1) ![1/2, 1/2] ![GTree.outcome 1, u], GTree.outcome 0] a)
    (![GTree.chance (.fin 1) ![1/2, 1/2] ![GTree.outcome 1, GTree.outcome 4], GTree.outcome 0] a)
  | 0 => .chance (.fin 1) ![1/2, 1/2] gc
  | 1 => .outcome 0

def g : Graft u (u.play σ₀) T T' :=
  Graft.decision (S := Sg) (O := Fin 5) (u := u) (u' := u.play σ₀) (0 : Fin 2) gch

def pw : Path T := .cons (.dec 0) (.cons (.chn 1) .here)
def pw' : Path T' := .cons (.dec 0) (.cons (.chn 1) .here)
/-- harm in the first lottery, outside the hole -/
def o1 : Path T' := .cons (.dec 0) (.cons (.chn 0) .here)

theorem isHole : g.IsHole pw pw' :=
  Graft.IsHole.decision (S := Sg) (O := Fin 5) (u := u) (u' := u.play σ₀) (y := (0 : Fin 2))
    (h := gch) (0 : Fin 2)
    (Graft.IsHole.chance (S := Sg) (O := Fin 5) (u := u) (u' := u.play σ₀) (ι := .fin 1)
      (pr := ![1/2, 1/2]) (h := gc) (1 : Fin 2) Graft.IsHole.here)

theorem wfT : T.WF := by decide +kernel

theorem Rb_clbodm_T' : Rb_clbodm ag G ε T' o1 = 1 := by decide +kernel
theorem Rb_clbodm_T : Rb_clbodm ag G ε T (g.back o1) = 0 := by decide +kernel

end Examples.SEQzero

open Examples.SEQzero in
/-- **strict causation fails (SEQ)** (at a zero-probability branch) -/
theorem clbodm_not_SEQ : ¬ (clbodm ℚ).SEQ := by
  intro hS
  have hopt : ∀ (σ : Profile Sg) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r := by
    intro σ r
    simp only [wlike, σ₀]
    generalize σ 1 = a
    fin_cases a <;> simp [wlike, ε, Ix.elems, List.finRange]
  have hS2 : ∀ (x : Path T) (z : Sg.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := by
    intro x z hx hz
    have hz1 : z = 1 := by
      simp [GTree.decLabels, Ix.elems, List.finRange] at hz; exact hz
    subst hz1
    have hmem := (mem_positionsWithLabel 1 x).2 hx
    have hpos : positionsWithLabel 1 T = [pw] := rfl
    rw [hpos, List.mem_singleton] at hmem
    exact ⟨.here, hmem⟩
  have hclean : Path.clean ag {()} pw = true := by decide +kernel
  obtain ⟨hi, -⟩ := hS Sg ag G () ε T T' u σ₀ g pw pw' isHole wfT (Finset.mem_singleton_self _)
    rfl (fun _ _ => rfl) rfl hopt
    (by intro z hz hz'; simp [GTree.decLabels, Ix.elems, List.finRange] at hz hz'
        rw [hz] at hz'; exact absurd hz' (by decide)) hS2 hclean
  have h1 : Rb_clbodm ag G ε T' o1 = Rb_clbodm ag G ε T (g.back o1) := hi o1 rfl rfl
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

end Responsibility
