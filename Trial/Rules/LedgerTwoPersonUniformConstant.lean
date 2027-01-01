import Trial.Rules.LedgerTwoPersonHalf

/-!
# Sharpness of the uniform two-person square-root constant

For the inequality quantified over **all** horizons, including `n = 1`, the
constant `1 / 2` is optimal: the exact one-step value attains the general
square-root upper bound.  The two-step lower bound concerns a different,
large-horizon or `n ≥ 2` formulation.
-/

namespace SafeAgents.Ledger.TwoPersonValue.UniformConstant

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-- Constants giving the stated shortfall bound at every nonnegative gain scale
and every finite horizon, including the one-step horizon. -/
def IsUniformConstant (c : ℝ) : Prop :=
  ∀ (G : ℝ), 0 ≤ G → ∀ n : ℕ,
    value G n (0, 0) ≤ c * G * Real.sqrt n

/-- The general square-root estimate shows that `1 / 2` is a uniform constant. -/
theorem isUniformConstant_half : IsUniformConstant (1 / 2) := by
  intro G hG n
  have h := value_sqrt_half hG n
  convert h using 1
  ring

/-- No constant strictly below `1 / 2` can work uniformly: horizon one already
has exact value `G / 2`. -/
theorem half_le_of_isUniformConstant {c : ℝ} (hc : IsUniformConstant c) :
    (1 / 2 : ℝ) ≤ c := by
  have h := hc 1 (by norm_num) 1
  rw [value_one_origin (by norm_num : (0 : ℝ) ≤ 1)] at h
  norm_num at h
  exact h

/-- **The least constant in the all-horizons formulation is exactly `1 / 2`.** -/
theorem isLeast_uniformConstant :
    IsLeast {c : ℝ | IsUniformConstant c} (1 / 2) := by
  exact ⟨isUniformConstant_half, fun _ hc => half_le_of_isUniformConstant hc⟩

/-- In particular, the requested improvement to a constant below `1 / 2` is
impossible without excluding or otherwise changing the one-step horizon. -/
theorem not_isUniformConstant_of_lt_half {c : ℝ} (hc : c < 1 / 2) :
    ¬ IsUniformConstant c := by
  intro h
  have := half_le_of_isUniformConstant h
  linarith

end SafeAgents.Ledger.TwoPersonValue.UniformConstant
