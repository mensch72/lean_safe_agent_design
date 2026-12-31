import Trial.Rules.ProposalStrict

/-!
# The zero/one boundary for strict responsibility for one harm

`Proposal.strict_iff` characterises when the strict-causation backward degree is one.
This file adds the complementary necessary and sufficient condition for zero, using only
the rule's primitive least-harm values and the choices on the path.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap Rb_clbodm)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable [DecidableEq St] [Fintype St] {D : Proposal n St Ar Ah Γ Θ}
variable {I : Type} [DecidableEq I] {ag : OwnerMap D.playSig I}
  {G : Responsibility.Group I}

/-- **The strict-causation degree is zero exactly when no choice on the path makes harm
certain.**  More precisely, there is no chosen `(s, a)` for which the least probability of
harm at `s` is below `1` while its expected least probability after `a` is `1`.

This is the zero half of the boundary; the one half is `Proposal.strict_iff`. -/
theorem strict_eq_zero_iff (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (p : Path (D.robotTree N s)) :
    Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 0 ↔
      ∀ c ∈ D.choices p, ¬(D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1) := by
  obtain ⟨honeIFF, h01⟩ := strict_iff hD hG hN p
  constructor
  · intro hzero c hc hcertain
    have hone' : Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 1 :=
      honeIFF.2 ⟨c, hc, hcertain⟩
    rw [hzero] at hone'
    exact zero_ne_one hone'
  · intro hnone
    rcases h01 with hone | hzero
    · obtain ⟨c, hc, hcertain⟩ := honeIFF.1 hone
      exact absurd hcertain (hnone c hc)
    · exact hzero

/-- **The complete zero/one boundary** for the strict backward degree of `D.harmEvent`:
one exactly when some choice raises the least harm from below one to one, and zero exactly
when no choice on the path does so. -/
theorem strict_zero_one_boundary (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (p : Path (D.robotTree N s)) :
    (Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 1 ↔
      ∃ c ∈ D.choices p, D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1) ∧
    (Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 0 ↔
      ∀ c ∈ D.choices p, ¬(D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1)) := by
  exact ⟨(strict_iff hD hG hN p).1, strict_eq_zero_iff hD hG hN p⟩

end Proposal

end SafeAgents.Constrained
