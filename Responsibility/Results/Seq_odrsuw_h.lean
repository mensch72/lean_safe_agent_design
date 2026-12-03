import Responsibility.Results.OrbitC
import Responsibility.Results.CalbSeq
import Responsibility.Results.Gaps233L

/-!
# Variants 10 and 10h fail (SEQ)

Fig. 1(d) at `p = 1` (`Examples.Multiple.T 1`), the hole at the second node `u` (label `1`):
replacing `u` by its safe lottery (rescue) leaves the tree `T'` in which `i` owns one label, at a
complete-information node, so 10 and 10h are variant 6 there and charge the outcome `v6`
(behind the probability-`0` branch) with `0`.  In the original tree the fictitious group owning
the first node alone is on the orbit (`odrsuw_i ≤ odrsuw_h`, and `odrsuw_i ≤ odrspuw_h` under complete
information) and is charged `1` at `v6` (`odrsuw_i_multiple_v6`, the witness of `odrsuw_i_not_MAR`).
Part (i) of (SEQ), the outcomes outside the hole keep their values, fails: `0 ≠ 1`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.Seq_odrsuw_h

open Multiple OrbitA OrbitB

/-- the hole -/
abbrev u : GTree Sg (Fin 7) ℚ := .decision 1 ![.outcome 4, .outcome 5]
def σ₀ : Profile Sg := fun _ => (0 : Fin 2)
/-- the tree with the hole replaced by its safe lottery -/
abbrev T' : GTree Sg (Fin 7) ℚ :=
  .decision 0 ![.outcome 3, .chance (.fin 1) ![1, 1 - 1] ![u.play σ₀, .outcome 6]]

def gC : (j : Fin 2) → Graft u (u.play σ₀) (![u, GTree.outcome 6] j) (![u.play σ₀, GTree.outcome 6] j)
  | 0 => .here
  | 1 => .outcome 6

def gD : (a : Fin 2) → Graft u (u.play σ₀)
    (![.outcome 3, .chance (.fin 1) ![1, 1 - 1] ![u, .outcome 6]] a)
    (![.outcome 3, .chance (.fin 1) ![1, 1 - 1] ![u.play σ₀, .outcome 6]] a)
  | 0 => .outcome 3
  | 1 => Graft.chance (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (.fin 1) ![1, 1 - 1] gC

def g : Graft u (u.play σ₀) (T 1) T' :=
  Graft.decision (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (0 : Fin 2) gD

def pw : Path (T 1) := .cons (.dec 1) (.cons (.chn 0) .here)
def pw' : Path T' := .cons (.dec 1) (.cons (.chn 0) .here)
/-- `v6` in the new tree -/
def w6 : Path T' := .cons (.dec 1) (.cons (.chn 1) .here)

theorem isHole : g.IsHole pw pw' :=
  Graft.IsHole.decision (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (y := (0 : Fin 2))
    (h := gD) (1 : Fin 2)
    (Graft.IsHole.chance (S := Sg) (O := Fin 7) (u := u) (u' := u.play σ₀) (ι := .fin 1)
      (pr := ![1, 1 - 1]) (h := gC) (0 : Fin 2) Graft.IsHole.here)

theorem wfT : (T 1).WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

theorem hopt : ∀ (σ : Profile Sg) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r := by
  intro σ r
  show (0 : ℚ) ≤ _
  simp only [wlike]
  generalize σ 1 = a
  fin_cases a <;> simp [wlike, ε]

theorem hS2 : ∀ (x : Path (T 1)) (z : Sg.Y), x.subtree.label? = some z → z ∈ u.decLabels →
    ∃ q : Path pw.subtree, x = pw.append q := by
  intro x z hx hz
  have hz1 : z = (1 : Fin 2) := by
    simp [GTree.decLabels, Ix.elems, List.finRange] at hz; exact hz
  subst hz1
  have hmem := (mem_positionsWithLabel (1 : Fin 2) x).2 hx
  have hpos : positionsWithLabel (1 : Fin 2) (T 1) = [pw] := rfl
  rw [hpos, List.mem_singleton] at hmem
  exact ⟨.here, hmem⟩

/-- what part (i) of (SEQ) asks at `v6` -/
theorem seq_out (R : RF ℚ) (hS : R.SEQ) :
    R.Rb Sg ag T' ε G w6 = R.Rb Sg ag (T 1) ε G (v6 1) := by
  obtain ⟨hi, -⟩ := hS Sg ag G () ε (T 1) T' u σ₀ g pw pw' isHole wfT (Finset.mem_singleton_self _)
    rfl (fun _ _ => rfl) rfl hopt (by decide) hS2 (by decide +kernel)
  exact hi w6 rfl rfl

theorem odrsuw_w6 : (odrsuw (ownerInfos ℚ)).Rb Sg ag T' ε G w6 = 0 := by decide +kernel

theorem ci' : CIm ag G T' := by
  intro y _ _; fin_cases y <;> decide +kernel
theorem one' : OneMulti ag G T' := by
  intro y y' _ _ _ _ hy hy'
  have e : ∀ z : Sg.Y, T'.countLabel z ≠ 0 → z = 0 := by decide +kernel
  rw [e y hy, e y' hy']
theorem two' : TwoG ag G T' := by
  intro y _ _; fin_cases y <;> decide +kernel

theorem odrsuw_h_w6 : (odrsuw_h ℚ).Rb Sg ag T' ε G w6 = 0 :=
  (odrsuw_h_val_eq_odrsuw_C (c := Config.mk Sg ag T' ε G w6 false) wfT' rfl ci' one' two').trans odrsuw_w6

theorem odrspuw_h_w6 : (odrspuw_h ℚ).Rb Sg ag T' ε G w6 ≤ 0 :=
  (odrspuw_h_le_odrsuw_h (Config.mk Sg ag T' ε G w6 false) wfT').trans odrsuw_h_w6.le

theorem odrsuw_h_v6 : 1 ≤ (odrsuw_h ℚ).Rb Sg ag (T 1) ε G (v6 1) := by
  have h := OrbitC.odrsuw_i_le_odrsuw_h_Rb ag wfT ε G (v6 1)
  rw [odrsuw_i_multiple_v6] at h
  exact h

theorem odrspuw_h_v6 : 1 ≤ (odrspuw_h ℚ).Rb Sg ag (T 1) ε G (v6 1) := by
  have h := OrbitC.odrsuw_i_le_odrspuw_h_Rb_ci ag wfT ε G
    (by intro y; fin_cases y <;> decide +kernel) (v6 1)
  rw [odrsuw_i_multiple_v6] at h
  exact h

end Examples.Seq_odrsuw_h

open Examples.Seq_odrsuw_h in
/-- **odrsuw.h fails (SEQ)** -/
theorem odrsuw_h_not_SEQ : ¬ (odrsuw_h ℚ).SEQ := by
  intro h
  have e := seq_out _ h
  have h1 := odrsuw_h_v6
  rw [← e, odrsuw_h_w6] at h1
  norm_num at h1

open Examples.Seq_odrsuw_h in
/-- **odrspuw.h fails (SEQ)** -/
theorem odrspuw_h_not_SEQ : ¬ (odrspuw_h ℚ).SEQ := by
  intro h
  have e := seq_out _ h
  have h1 := odrspuw_h_v6
  rw [← e] at h1
  linarith [odrspuw_h_w6]

end Responsibility
