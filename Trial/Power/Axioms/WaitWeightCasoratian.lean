import Trial.Power.Axioms.TwoRatesAssetValue
import Trial.Power.Axioms.WaitWeightSecondOrder

/-!
# The exact Casoratian of the wait-weight recurrence

The wait weights form a second-order recurrence with characteristic roots `a`
and `g`.  Its Casoratian has an exact closed form, with no case split at `a = g`.
For nonnegative rates this is a log-concavity inequality; for positive rates it
is strict.
-/

namespace SafeAgents.TwoRates.WaitWeightCasoratian

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

private theorem casoratian_step (P S x y z w : ℝ)
    (hz : z = S * y - P * x) (hw : w = S * z - P * y) :
    z ^ 2 - y * w = P * (y ^ 2 - x * z) := by
  rw [hw, hz]
  ring

/-- The exact Casoratian identity for consecutive wait weights. -/
theorem waitWeight_casoratian (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) ^ 2 - waitWeight a g K * waitWeight a g (K + 2) =
      (a * g) ^ (K + 1) := by
  induction K with
  | zero =>
      have h₂ : waitWeight a g 2 =
          (a + g) * waitWeight a g 1 - a * g * waitWeight a g 0 := by
        simpa using waitWeight_succ_succ a g 0
      norm_num only [Nat.zero_add, pow_one]
      rw [h₂]
      simp only [waitWeight_zero, waitWeight_one]
      ring
  | succ K ih =>
      have h₂ := waitWeight_succ_succ a g K
      have h₃ : waitWeight a g (K + 3) =
          (a + g) * waitWeight a g (K + 2) - a * g * waitWeight a g (K + 1) := by
        simpa only [show K + 1 + 2 = K + 3 by omega,
          show K + 1 + 1 = K + 2 by omega] using waitWeight_succ_succ a g (K + 1)
      rw [show K + 1 + 1 = K + 2 by omega,
        show K + 1 + 2 = K + 3 by omega]
      calc
        _ = (a * g) * (waitWeight a g (K + 1) ^ 2 -
            waitWeight a g K * waitWeight a g (K + 2)) :=
          casoratian_step (a * g) (a + g) _ _ _ _ h₂ h₃
        _ = (a * g) * (a * g) ^ (K + 1) := by rw [ih]
        _ = (a * g) ^ (K + 2) := by rw [pow_succ]; ring

/-- For nonnegative rates, consecutive wait weights are log-concave, with the
exact nonnegative defect displayed by `waitWeight_casoratian`. -/
theorem waitWeight_mul_add_two_le_sq (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    waitWeight a g K * waitWeight a g (K + 2) ≤ waitWeight a g (K + 1) ^ 2 := by
  have h := waitWeight_casoratian a g K
  have hnonneg : 0 ≤ (a * g) ^ (K + 1) := pow_nonneg (mul_nonneg ha hg) _
  linarith

/-- For positive rates the log-concavity inequality is strict at every index. -/
theorem waitWeight_mul_add_two_lt_sq (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    waitWeight a g K * waitWeight a g (K + 2) < waitWeight a g (K + 1) ^ 2 := by
  have h := waitWeight_casoratian a g K
  have hpos : 0 < (a * g) ^ (K + 1) := pow_pos (mul_pos ha hg) _
  linarith

end SafeAgents.TwoRates.WaitWeightCasoratian
