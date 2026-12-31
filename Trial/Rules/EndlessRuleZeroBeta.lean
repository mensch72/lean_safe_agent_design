import Trial.Rules.EndlessRuleContinuation

/-!
# The explicit form of the rule at zero exponent
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St}

open Classical in
/-- At zero exponent the rule is uniform on every menu: an action on a menu of cardinality `n` has
probability `1 / n`, and an action off the menu has probability zero. -/
theorem ruleOf_eq_uniform_of_beta_eq_zero (hβ : N.par.β = 0)
    (W : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    N.ruleOf W s a = if a ∈ N.base.menuAt s then 1 / ((N.base.menuAt s).card : ℝ) else 0 := by
  simp [ruleOf, softRule, hβ, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end SafeAgents.OpenHier
