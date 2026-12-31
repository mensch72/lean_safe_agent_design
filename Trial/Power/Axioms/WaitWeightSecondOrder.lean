import Trial.Power.Axioms.TwoRates

/-!
# The second-order recurrence for wait weights

The merged development proves the two first-order recurrences for `waitWeight`.
This file records the resulting recurrence whose characteristic roots are the two
rates, and proves that it together with the first two values characterises the
wait-weight sequence.
-/

namespace SafeAgents.TwoRates.WaitWeightSecondOrder

/-- The wait weights satisfy the second-order recurrence with characteristic
roots `a` and `g`. -/
theorem waitWeight_succ_succ (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 2) =
      (a + g) * waitWeight a g (K + 1) - a * g * waitWeight a g K := by
  rw [show K + 2 = (K + 1) + 1 by omega,
    waitWeight_succ a g (K + 1), waitWeight_succ a g K]
  have hpow : g ^ (K + 2) = g ^ (K + 1) * g := by
    rw [show K + 2 = (K + 1) + 1 by omega, pow_succ]
  rw [hpow]
  ring

/-- The second-order recurrence and its first two values uniquely determine the
wait-weight sequence. -/
theorem eq_waitWeight_of_succ_succ {a g : ℝ} (w : ℕ → ℝ)
    (hzero : w 0 = waitWeight a g 0) (hone : w 1 = waitWeight a g 1)
    (hrec : ∀ K : ℕ, w (K + 2) =
      (a + g) * w (K + 1) - a * g * w K) (K : ℕ) :
    w K = waitWeight a g K := by
  induction K using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more K ihzero ihone =>
      calc
        w (K + 2) = (a + g) * w (K + 1) - a * g * w K := hrec K
        _ = (a + g) * waitWeight a g (K + 1) - a * g * waitWeight a g K := by
          rw [ihzero, ihone]
        _ = waitWeight a g (K + 2) := (waitWeight_succ_succ a g K).symm

end SafeAgents.TwoRates.WaitWeightSecondOrder
