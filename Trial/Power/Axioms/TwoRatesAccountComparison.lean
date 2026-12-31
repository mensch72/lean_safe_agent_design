import Trial.Power.Axioms.TwoRatesGeneralAccount

/-!
# Comparison principles for the step-by-step account

The general account recursion in `TwoRatesGeneralAccount` has closed forms and
boundedness criteria, but no comparison principles. These theorems show that
its value is monotone in both the new increments and the step factors, and that
a strict increase at any increment with positive remaining weight makes the
account strictly larger.
-/

namespace SafeAgents.TwoRates

/-- Increasing every new increment increases the account when all step factors
are nonnegative. -/
theorem accountAlong_le_of_increments_le {ρ u v : ℕ → ℝ}
    (hρ : ∀ n, 0 ≤ ρ n) (huv : ∀ n, u n ≤ v n) (N : ℕ) :
    accountAlong ρ u N ≤ accountAlong ρ v N := by
  induction N with
  | zero => exact huv 0
  | succ N ih =>
      rw [accountAlong_succ, accountAlong_succ]
      exact add_le_add (huv (N + 1)) (mul_le_mul_of_nonneg_left ih (hρ N))

/-- Increasing every step factor increases the account when the original
factors and all increments are nonnegative. -/
theorem accountAlong_le_of_factors_le {ρ σ u : ℕ → ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρσ : ∀ n, ρ n ≤ σ n) (hu0 : ∀ n, 0 ≤ u n)
    (N : ℕ) :
    accountAlong ρ u N ≤ accountAlong σ u N := by
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (hρ0 n).trans (hρσ n)
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
      rw [accountAlong_succ, accountAlong_succ]
      exact add_le_add le_rfl
        (mul_le_mul (hρσ N) ih
          (accountAlong_nonneg ρ u hρ0 hu0 N) (hσ0 N))

/-- A strict increase at one increment strictly increases the account at every
later time, provided all step factors are positive and no increment decreases. -/
theorem accountAlong_lt_of_increments_lt {ρ u v : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (huv : ∀ n, u n ≤ v n)
    {N k : ℕ} (hkN : k ≤ N) (hk : u k < v k) :
    accountAlong ρ u N < accountAlong ρ v N := by
  rw [accountAlong_closed, accountAlong_closed]
  apply Finset.sum_lt_sum
  · intro n _
    exact mul_le_mul_of_nonneg_right (huv n)
      (accountWeight_pos ρ hρ n N).le
  · refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), ?_⟩
    exact mul_lt_mul_of_pos_right hk (accountWeight_pos ρ hρ k N)

end SafeAgents.TwoRates
