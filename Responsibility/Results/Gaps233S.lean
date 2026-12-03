import Responsibility.Results.CalbSeq
import Responsibility.Results.Atom_odrspuw

/-!
# Round 4 (agent C): odrspuw (6h) and odrspuw.t (7h) fail (SEQ)

Variant 6h counts a decision only if it follows the group's history `π` of the scenario, and
maximises over the members of an information set that `π` leads to.  The maximum over `π` sits
outside the path sum, so the history that maximises the path sum to the hole need not lead into
the hole.  `Examples.SEQ_odrspuw` (one agent, clean path, a fair coin at the root):

* left: `v` (label `0`) `a ↦ w`, `b ↦ safe`; `w` (label `1`) `c ↦ u`, `d ↦ safe`;
  `u` (label `2`, the hole) `bad` or `safe`;
* right: `v′` (label `0`) `a ↦ safe`, `b ↦ w′`; `w′` (label `1`) `c ↦ bad`, `d ↦ safe`.

At "left, a, c, bad" the history `π(0) = b`, `π(1) = c` charges the risk `1` of `c` at `w′`
(the actual decision at `v` does not follow `π`, so it and the hole contribute `0`), the
history following the path charges `0` before the hole and `1` in it: `R_b = 1`.  With the hole
replaced by its safe lottery `R_b = 1`, and the hole alone gives `1`; (SEQ) asks for `2`.
The atom closure 7h agrees (all three labels lie in one atom).  The prototype's p✗ for 6h and
7h is confirmed in the form of the Lean axiom (its random batteries had no failure among the
instances that Lean's (SEQ) covers).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.SEQ_odrspuw

abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Unit := fun _ => ()
def G : Finset Unit := {()}
def ε (o : Fin 2) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- the hole: bad (`0`) or safe (`1`) -/
abbrev u : GTree Sg (Fin 2) ℚ := .decision 2 ![.outcome 1, .outcome 0]
abbrev W : GTree Sg (Fin 2) ℚ := .decision 1 ![u, .outcome 0]
abbrev V : GTree Sg (Fin 2) ℚ := .decision 0 ![W, .outcome 0]
abbrev W' : GTree Sg (Fin 2) ℚ := .decision 1 ![.outcome 1, .outcome 0]
abbrev V' : GTree Sg (Fin 2) ℚ := .decision 0 ![.outcome 0, W']
abbrev T : GTree Sg (Fin 2) ℚ := .chance (.fin 1) ![1/2, 1/2] ![V, V']
/-- the hole replaced by its safe lottery -/
abbrev W0 : GTree Sg (Fin 2) ℚ := .decision 1 ![.outcome 0, .outcome 0]
abbrev V0 : GTree Sg (Fin 2) ℚ := .decision 0 ![W0, .outcome 0]
abbrev T' : GTree Sg (Fin 2) ℚ := .chance (.fin 1) ![1/2, 1/2] ![V0, V']

def σ₀ : Profile Sg := fun _ => (1 : Fin 2)

def gW : (c : Fin 2) → Graft u (u.play σ₀) (![u, GTree.outcome 0] c) (![GTree.outcome 0, GTree.outcome 0] c)
  | 0 => .here
  | 1 => .outcome 0

def gV : (a : Fin 2) → Graft u (u.play σ₀) (![W, GTree.outcome 0] a)
    (![W0, GTree.outcome 0] a)
  | 0 => Graft.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (1 : Fin 3) gW
  | 1 => .outcome 0

def gW' : (c : Fin 2) → Graft u (u.play σ₀) (![GTree.outcome 1, GTree.outcome 0] c)
    (![GTree.outcome 1, GTree.outcome 0] c)
  | 0 => .outcome 1
  | 1 => .outcome 0

def gV' : (a : Fin 2) → Graft u (u.play σ₀) (![GTree.outcome 0, W'] a) (![GTree.outcome 0, W'] a)
  | 0 => .outcome 0
  | 1 => Graft.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (1 : Fin 3) gW'

def gT : (j : Fin 2) → Graft u (u.play σ₀) (![V, V'] j)
    (![V0, V'] j)
  | 0 => Graft.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (0 : Fin 3) gV
  | 1 => Graft.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (0 : Fin 3) gV'

def g : Graft u (u.play σ₀) T T' :=
  Graft.chance (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (.fin 1) ![1/2, 1/2] gT

def pw : Path T := .cons (.chn 0) (.cons (.dec 0) (.cons (.dec 0) .here))
def pw' : Path T' := .cons (.chn 0) (.cons (.dec 0) (.cons (.dec 0) .here))
/-- the bad outcome of the hole -/
def qb : Path pw.subtree := .cons (.dec 0) .here

theorem isHole : g.IsHole pw pw' :=
  Graft.IsHole.chance (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (ι := .fin 1)
    (pr := ![1/2, 1/2]) (h := gT) (0 : Fin 2)
    (Graft.IsHole.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (y := (0 : Fin 3))
      (h := gV) (0 : Fin 2)
      (Graft.IsHole.decision (S := Sg) (O := Fin 2) (u := u) (u' := u.play σ₀) (y := (1 : Fin 3))
        (h := gW) (0 : Fin 2) Graft.IsHole.here))

theorem wfT : T.WF := by decide +kernel

theorem hopt : ∀ (σ : Profile Sg) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r := by
  intro σ r
  show (0 : ℚ) ≤ _
  simp only [wlike]
  generalize σ 2 = a
  fin_cases a <;> simp [wlike, ε]

theorem hS2 : ∀ (x : Path T) (z : Sg.Y), x.subtree.label? = some z → z ∈ u.decLabels →
    ∃ q : Path pw.subtree, x = pw.append q := by
  intro x z hx hz
  have hz2 : z = (2 : Fin 3) := by
    simp [GTree.decLabels, Ix.elems, List.finRange] at hz; exact hz
  subst hz2
  have hmem := (mem_positionsWithLabel (2 : Fin 3) x).2 hx
  have hpos : positionsWithLabel (2 : Fin 3) T = [pw] := rfl
  rw [hpos, List.mem_singleton] at hmem
  exact ⟨.here, hmem⟩

/-- what (SEQ) asks at the bad outcome of the hole -/
theorem seq_bad (R : RF ℚ) (hS : R.SEQ) :
    R.Rb Sg ag T ε G (pw.append qb) = R.Rb Sg ag T' ε G (pw'.append .here) + R.Rb Sg ag u ε G qb := by
  obtain ⟨-, hii⟩ := hS Sg ag G () ε T T' u σ₀ g pw pw' isHole wfT (Finset.mem_singleton_self _)
    rfl (fun _ _ => rfl) rfl hopt (by decide) hS2 (by decide +kernel)
  exact hii qb .here rfl rfl

theorem v6h_T : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε G (pw.append qb) = 1 := by decide +kernel
theorem v6h_T' : (odrspuw (ownerInfos ℚ)).Rb Sg ag T' ε G (pw'.append .here) = 1 := by decide +kernel
theorem v6h_u : (odrspuw (ownerInfos ℚ)).Rb Sg ag u ε G qb = 1 := by decide +kernel
theorem v7h_T : (odrspuw_t ℚ).Rb Sg ag T ε G (pw.append qb) = 1 := by decide +kernel
theorem v7h_T' : (odrspuw_t ℚ).Rb Sg ag T' ε G (pw'.append .here) = 1 := by decide +kernel
theorem v7h_u : (odrspuw_t ℚ).Rb Sg ag u ε G qb = 1 := by decide +kernel

end Examples.SEQ_odrspuw

open Examples.SEQ_odrspuw in
/-- **odrspuw (6h) fails (SEQ)** -/
theorem odrspuw_not_SEQ : ¬ (odrspuw (ownerInfos ℚ)).SEQ := by
  intro h
  have := seq_bad _ h
  rw [v6h_T, v6h_T', v6h_u] at this
  norm_num at this

open Examples.SEQ_odrspuw in
/-- **odrspuw.t (7h) fails (SEQ)** -/
theorem odrspuw_t_not_SEQ : ¬ (odrspuw_t ℚ).SEQ := by
  intro h
  have := seq_bad _ h
  rw [v7h_T, v7h_T', v7h_u] at this
  norm_num at this

end Responsibility
