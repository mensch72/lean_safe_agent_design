import Trial.Power.Axioms.TwoRatesAccountComparison
import Trial.Power.Axioms.TwoRatesPlayAccount

/-!
# Strict comparison of accounts in their step factors

The weak comparison in `TwoRatesAccountComparison` is refined through the
suffix-product closed form.  A strict factor increase changes the account
strictly when it belongs to the weight of a positive increment.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Suffix products are monotone in the factors when the original factors
are nonnegative. -/
theorem accountWeight_le_of_factors_le {ρ σ : ℕ → ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρσ : ∀ n, ρ n ≤ σ n) (k N : ℕ) :
    accountWeight ρ k N ≤ accountWeight σ k N := by
  unfold accountWeight
  exact Finset.prod_le_prod₀ (fun n _ => hρ0 n) (fun n _ => hρσ n)

/-- A strict factor increase strictly increases every suffix product whose
interval contains that factor, when all original factors are positive. -/
theorem accountWeight_lt_of_factors_lt {ρ σ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρσ : ∀ n, ρ n ≤ σ n) {k N j : ℕ}
    (hkj : k ≤ j) (hjN : j < N) (hjk : ρ j < σ j) :
    accountWeight ρ k N < accountWeight σ k N := by
  unfold accountWeight
  apply Finset.prod_lt_prod₀
  · intro n _
    exact hρ n
  · intro n _
    exact hρσ n
  · exact ⟨j, Finset.mem_Ico.mpr ⟨hkj, hjN⟩, hjk⟩

/-- Increasing one step factor strictly increases the account at every later
time, provided the changed factor belongs to the suffix weight of a positive
increment, no factor decreases, and all increments are nonnegative. -/
theorem accountAlong_lt_of_factors_lt {ρ σ u : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρσ : ∀ n, ρ n ≤ σ n) (hu0 : ∀ n, 0 ≤ u n)
    {N j k : ℕ} (hkj : k ≤ j) (hjN : j < N) (hjk : ρ j < σ j)
    (huk : 0 < u k) :
    accountAlong ρ u N < accountAlong σ u N := by
  rw [accountAlong_closed, accountAlong_closed]
  apply Finset.sum_lt_sum
  · intro n _
    exact mul_le_mul_of_nonneg_left
      (accountWeight_le_of_factors_le (fun n => (hρ n).le) hρσ n N) (hu0 n)
  · have hkN : k ≤ N := by omega
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), ?_⟩
    exact mul_lt_mul_of_pos_left
      (accountWeight_lt_of_factors_lt hρ hρσ hkj hjN hjk) huk

/-- The two general-account recursors define the same function. -/
theorem playAccount_eq_accountAlong (ρ u : ℕ → ℝ) (N : ℕ) :
    playAccount ρ u N = accountAlong ρ u N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [playAccount_succ, accountAlong_succ, ih]

/-- Weak factor comparison for the `playAccount` formulation. -/
theorem playAccount_le_of_factors_le {ρ σ u : ℕ → ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρσ : ∀ n, ρ n ≤ σ n) (hu0 : ∀ n, 0 ≤ u n)
    (N : ℕ) :
    playAccount ρ u N ≤ playAccount σ u N := by
  rw [playAccount_eq_accountAlong ρ u N, playAccount_eq_accountAlong σ u N]
  exact accountAlong_le_of_factors_le hρ0 hρσ hu0 N

/-- Strict factor comparison for the `playAccount` formulation. -/
theorem playAccount_lt_of_factors_lt {ρ σ u : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρσ : ∀ n, ρ n ≤ σ n) (hu0 : ∀ n, 0 ≤ u n)
    {N j k : ℕ} (hkj : k ≤ j) (hjN : j < N) (hjk : ρ j < σ j)
    (huk : 0 < u k) :
    playAccount ρ u N < playAccount σ u N := by
  rw [playAccount_eq_accountAlong ρ u N, playAccount_eq_accountAlong σ u N]
  exact accountAlong_lt_of_factors_lt hρ hρσ hu0 hkj hjN hjk huk

end SafeAgents.TwoRates
