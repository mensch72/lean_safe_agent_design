import Trial.Rules.EndlessRuleOne

/-!
# The zero-exponent base case for unequal move durations

This file records the base of a continuation argument in `β / η`. When `β = 0`,
the rule is independent of the long-term values, so uniqueness follows from
existence under `TimeRuns` alone; no comparison of move durations is needed.
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- At zero exponent the rule does not depend on the long-term values. -/
theorem ruleOf_eq_of_beta_eq_zero (hβ : N.par.β = 0) (W W' : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : N.ruleOf W s a = N.ruleOf W' s a := by
  simp [ruleOf, softRule, hβ]

/-- **Exactly one consistent policy when `β = 0`, with unequal move durations allowed.**

The hypotheses are precisely those needed for `steady_exists`, together with `β = 0`.
In particular, `SameTime` and `NoHand` are not needed in this boundary case. -/
theorem steady_exactly_one_of_beta_eq_zero [Fintype H] (hH : N.base.HandLaw)
    (hS : N.Sound) (hF : N.StaysIn F) (hβ : N.par.β = 0) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' → ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF hT hm hV
  refine ⟨p, V, W, hp, h, fun p' V' W' h' s hs hs' a => ?_⟩
  rw [h'.rule s hs hs' a, h.rule s hs hs' a]
  exact ruleOf_eq_of_beta_eq_zero hβ W' W s a

end SafeAgents.OpenHier
