import Trial.Power.Axioms.TwoRates

/-!
# Decomposition of wait weights at an arbitrary split

The merged development gives the first- and second-order recurrences, closed
forms, and the consecutive Casoratian of `waitWeight`.  This file adds the
exact two-block decomposition obtained by splitting the defining sum after
`m + 1` terms, together with its odd-index factorisation.
-/

namespace SafeAgents.TwoRates.WaitWeightDecomposition

open SafeAgents.TwoRates

/-- Splitting the `m + n + 2` moments after the first `m + 1` moments gives
the exact two-block decomposition of a wait weight. -/
theorem waitWeight_add_add_one (a g : ℝ) (m n : ℕ) :
    waitWeight a g (m + n + 1) =
      a ^ (n + 1) * waitWeight a g m + g ^ (m + 1) * waitWeight a g n := by
  induction n generalizing m with
  | zero => simpa [waitWeight_zero] using waitWeight_succ a g m
  | succ n ih =>
      calc
        waitWeight a g (m + (n + 1) + 1) =
            a * waitWeight a g (m + n + 1) + g ^ (m + n + 2) := by
          simpa only [Nat.add_assoc] using waitWeight_succ a g (m + n + 1)
        _ = a * (a ^ (n + 1) * waitWeight a g m +
            g ^ (m + 1) * waitWeight a g n) + g ^ (m + n + 2) := by rw [ih]
        _ = a ^ (n + 2) * waitWeight a g m +
            g ^ (m + 1) * waitWeight a g (n + 1) := by
          rw [waitWeight_succ a g n]
          have ha : a ^ (n + 2) = a * a ^ (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
            ring
          have hg : g ^ (m + n + 2) = g ^ (m + 1) * g ^ (n + 1) := by
            rw [show m + n + 2 = (m + 1) + (n + 1) by omega, pow_add]
          rw [ha, hg]
          ring
        _ = a ^ (n + 1 + 1) * waitWeight a g m +
            g ^ (m + 1) * waitWeight a g (n + 1) := by rfl

/-- At a symmetric split, an odd-index wait weight factors into the corresponding
power sum and the wait weight of half the index. -/
theorem waitWeight_two_mul_add_one (a g : ℝ) (K : ℕ) :
    waitWeight a g (2 * K + 1) =
      (a ^ (K + 1) + g ^ (K + 1)) * waitWeight a g K := by
  rw [show 2 * K + 1 = K + K + 1 by omega, waitWeight_add_add_one]
  ring

end SafeAgents.TwoRates.WaitWeightDecomposition
