import Trial.Power.Axioms.WaitWeightRatioAudit

/-!
# Residual factorisations and lagged Casoratians for wait weights

The merged development proves the consecutive Casoratian and strict decrease of
successive wait-weight ratios.  This file identifies the two ordered one-step
residuals, factors the Casoratian through them, and extends the Casoratian to an
arbitrary lag.  Dividing the lagged identity gives the exact drop between two
wait-weight ratios, rather than only its sign.
-/

namespace SafeAgents.TwoRates.WaitWeightResidualIdentities

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

/-- Removing the `a`-multiple of the current wait weight leaves the next power
of `g`. -/
theorem waitWeight_sub_mul_left (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) - a * waitWeight a g K = g ^ (K + 1) := by
  rw [waitWeight_succ]
  ring

/-- Removing the `g`-multiple of the current wait weight leaves the next power
of `a`. -/
theorem waitWeight_sub_mul_right (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) - g * waitWeight a g K = a ^ (K + 1) := by
  rw [waitWeight_succ_left]
  ring

/-- The consecutive Casoratian factors as the product of the two ordered
one-step residuals. -/
theorem waitWeight_casoratian_factor (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) ^ 2 - waitWeight a g K * waitWeight a g (K + 2) =
      (waitWeight a g (K + 1) - a * waitWeight a g K) *
        (waitWeight a g (K + 1) - g * waitWeight a g K) := by
  rw [waitWeight_succ_succ]
  ring

/-- The product of the two ordered one-step residuals is exactly `(a * g)^(K+1)`. -/
theorem waitWeight_residual_mul (a g : ℝ) (K : ℕ) :
    (waitWeight a g (K + 1) - a * waitWeight a g K) *
        (waitWeight a g (K + 1) - g * waitWeight a g K) =
      (a * g) ^ (K + 1) := by
  rw [waitWeight_sub_mul_left, waitWeight_sub_mul_right, mul_pow]
  ring

/-- The Casoratian with arbitrary lag `n`.  At `n = 0` this is the merged
consecutive Casoratian; induction on `K` multiplies it by `a * g` at each step. -/
theorem waitWeight_casoratian_add (a g : ℝ) (K n : ℕ) :
    waitWeight a g (K + 1) * waitWeight a g (K + n + 1) -
        waitWeight a g K * waitWeight a g (K + n + 2) =
      (a * g) ^ (K + 1) * waitWeight a g n := by
  induction K generalizing n with
  | zero =>
      simp only [Nat.zero_add, pow_one, waitWeight_zero, one_mul]
      have h₂ : waitWeight a g (n + 2) =
          a * waitWeight a g (n + 1) + g ^ (n + 2) := by
        simpa only [show n + 1 + 1 = n + 2 by omega] using
          waitWeight_succ a g (n + 1)
      have h₃ := waitWeight_succ a g n
      have hpow : g ^ (n + 2) = g ^ (n + 1) * g := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      rw [waitWeight_one, h₂, h₃, hpow]
      ring
  | succ K ih =>
      rw [show K + 1 + 1 = K + 2 by omega,
        show K + 1 + n + 1 = K + n + 2 by omega,
        show K + 1 + n + 2 = K + n + 3 by omega]
      have h₂ := waitWeight_succ_succ a g K
      have h₃ : waitWeight a g (K + n + 3) =
          (a + g) * waitWeight a g (K + n + 2) -
            a * g * waitWeight a g (K + n + 1) := by
        simpa only [show K + n + 1 + 2 = K + n + 3 by omega,
          show K + n + 1 + 1 = K + n + 2 by omega] using
          waitWeight_succ_succ a g (K + n + 1)
      calc
        waitWeight a g (K + 2) * waitWeight a g (K + n + 2) -
            waitWeight a g (K + 1) * waitWeight a g (K + n + 3) =
            (a * g) * (waitWeight a g (K + 1) * waitWeight a g (K + n + 1) -
              waitWeight a g K * waitWeight a g (K + n + 2)) := by
          rw [h₂, h₃]
          ring
        _ = (a * g) * ((a * g) ^ (K + 1) * waitWeight a g n) := by rw [ih]
        _ = (a * g) ^ (K + 1 + 1) * waitWeight a g n := by
          rw [pow_succ]
          ring

/-- For positive rates, the exact drop from the ratio at `K` to the ratio at
`K + n + 1` is the lagged Casoratian divided by the two denominator weights. -/
theorem waitWeight_ratio_sub_ratio_add (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K n : ℕ) :
    waitWeight a g (K + 1) / waitWeight a g K -
        waitWeight a g (K + n + 2) / waitWeight a g (K + n + 1) =
      (a * g) ^ (K + 1) * waitWeight a g n /
        (waitWeight a g K * waitWeight a g (K + n + 1)) := by
  have hK : 0 < waitWeight a g K := waitWeight_pos ha.le hg K
  have hKn : 0 < waitWeight a g (K + n + 1) := waitWeight_pos ha.le hg (K + n + 1)
  have h := waitWeight_casoratian_add a g K n
  field_simp [hK.ne', hKn.ne']
  linear_combination h

/-- The exact drop between consecutive wait-weight ratios. -/
theorem waitWeight_ratio_sub_ratio (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K : ℕ) :
    waitWeight a g (K + 1) / waitWeight a g K -
        waitWeight a g (K + 2) / waitWeight a g (K + 1) =
      (a * g) ^ (K + 1) /
        (waitWeight a g K * waitWeight a g (K + 1)) := by
  simpa [waitWeight_zero] using waitWeight_ratio_sub_ratio_add a g ha hg K 0

end SafeAgents.TwoRates.WaitWeightResidualIdentities
