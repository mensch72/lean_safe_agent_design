import Trial.Power.Axioms.AccountFactorComparison

/-!
# Gauge scaling and comparison of step-by-step accounts

Scaling every step factor by `c` and the increment at time `n` by `c ^ n`
scales the account at time `N` by `c ^ N`.  Besides the exact scaling laws for
both account recursors, this gives weak and strict comparisons between two
such scaled finite-horizon accounts.
-/

namespace SafeAgents.TwoRates

/-- The suffix weight scales by the power of `c` equal to its length. -/
theorem accountWeight_scale (c : ℝ) (ρ : ℕ → ℝ) (k N : ℕ) :
    accountWeight (fun n => c * ρ n) k N =
      c ^ (N - k) * accountWeight ρ k N := by
  simp [accountWeight, Finset.prod_mul_distrib, Nat.card_Ico]

/-- Gauge scaling of factors and increments scales the general account. -/
theorem accountAlong_scale (c : ℝ) (ρ u : ℕ → ℝ) (N : ℕ) :
    accountAlong (fun n => c * ρ n) (fun n => c ^ n * u n) N =
      c ^ N * accountAlong ρ u N := by
  induction N with
  | zero => simp [accountAlong]
  | succ N ih =>
      rw [accountAlong_succ, accountAlong_succ, ih, pow_succ]
      ring

/-- The same gauge-scaling law for the `playAccount` recursor. -/
theorem playAccount_scale (c : ℝ) (ρ u : ℕ → ℝ) (N : ℕ) :
    playAccount (fun n => c * ρ n) (fun n => c ^ n * u n) N =
      c ^ N * playAccount ρ u N := by
  rw [playAccount_eq_accountAlong, playAccount_eq_accountAlong]
  exact accountAlong_scale c ρ u N

/-- Positive increments make every general-account value positive, even when
some step factors vanish. -/
theorem accountAlong_pos_of_pos {ρ u : ℕ → ℝ}
    (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 < u n) (N : ℕ) :
    0 < accountAlong ρ u N := by
  induction N with
  | zero => simpa [accountAlong] using hu 0
  | succ N ih =>
      rw [accountAlong_succ]
      exact add_pos_of_pos_of_nonneg (hu _) (mul_nonneg (hρ _) ih.le)

/-- Weak comparison of two gauge-scaled finite-horizon accounts. -/
theorem accountAlong_scale_le_of_le {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    {ρ u : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 ≤ u n) (N : ℕ) :
    accountAlong (fun n => c * ρ n) (fun n => c ^ n * u n) N ≤
      accountAlong (fun n => d * ρ n) (fun n => d ^ n * u n) N := by
  rw [accountAlong_scale, accountAlong_scale]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcd N)
    (accountAlong_nonneg ρ u hρ hu N)

/-- At a positive horizon, strictly increasing the gauge parameter strictly
increases the account when the original increments are positive. -/
theorem accountAlong_scale_lt_of_lt {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    {ρ u : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 < u n)
    {N : ℕ} (hN : N ≠ 0) :
    accountAlong (fun n => c * ρ n) (fun n => c ^ n * u n) N <
      accountAlong (fun n => d * ρ n) (fun n => d ^ n * u n) N := by
  rw [accountAlong_scale, accountAlong_scale]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hcd hc hN)
    (accountAlong_pos_of_pos hρ hu N)

/-- Strict gauge comparison for the `playAccount` formulation. -/
theorem playAccount_scale_lt_of_lt {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    {ρ u : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 < u n)
    {N : ℕ} (hN : N ≠ 0) :
    playAccount (fun n => c * ρ n) (fun n => c ^ n * u n) N <
      playAccount (fun n => d * ρ n) (fun n => d ^ n * u n) N := by
  rw [playAccount_eq_accountAlong, playAccount_eq_accountAlong]
  exact accountAlong_scale_lt_of_lt hc hcd hρ hu hN

end SafeAgents.TwoRates
