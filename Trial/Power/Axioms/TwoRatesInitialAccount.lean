import Trial.Power.Axioms.TwoRatesAccount

/-!
# Section 9: the initial account needed to honour a finite-horizon promise

The account recursion in `notes/two-rates.md`, Section 9, is considered here with an
arbitrary initial account rather than with the initial value `u 0`.  For step factors `ρ`
and new-option values `u`,

`accountFrom ρ u m₀ 0 = m₀` and
`accountFrom ρ u m₀ (n+1) = u (n+1) + ρ n * accountFrom ρ u m₀ n`.

For a terminal target `b`, `requiredInitial ρ u b N` is defined by backward induction:
it is the initial account at which the forward account after `N` steps equals `b`.
The main theorem `feasible_iff_requiredInitial_le` says that, for positive step factors,
the terminal promise is feasible exactly when the initial account is at least this
threshold.  This is the precise finite-horizon initial-account/no-shortfall statement;
it does not by itself prove the note's additional, hand-waved Theorem C stock-rate claim.
-/

namespace SafeAgents.TwoRates.Section9InitialAccount

/-- The factor in Section 9 for a step of count weight `w`, forecast probability `p`,
duration `D`, and robot discount rate `ωr`. -/
noncomputable def section9Factor (w p D ωr : ℝ) : ℝ :=
  w / (Real.exp (-ωr * D) * p)

/-- The Section 9 account recursion with an arbitrary initial account `m₀`. -/
noncomputable def accountFrom (ρ u : ℕ → ℝ) (m₀ : ℝ) : ℕ → ℝ
  | 0 => m₀
  | n + 1 => u (n + 1) + ρ n * accountFrom ρ u m₀ n

@[simp] theorem accountFrom_zero (ρ u : ℕ → ℝ) (m₀ : ℝ) :
    accountFrom ρ u m₀ 0 = m₀ := rfl

theorem accountFrom_succ (ρ u : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    accountFrom ρ u m₀ (n + 1) =
      u (n + 1) + ρ n * accountFrom ρ u m₀ n := rfl

/-- The concrete one-player account obtained by using the Section 9 factor at every step. -/
noncomputable def section9Account (ωr : ℝ) (w p D u : ℕ → ℝ) (m₀ : ℝ) : ℕ → ℝ :=
  accountFrom (fun n => section9Factor (w n) (p n) (D n) ωr) u m₀

/-- The concrete account obeys exactly the recursion displayed in Section 9. -/
theorem section9Account_succ (ωr : ℝ) (w p D u : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    section9Account ωr w p D u m₀ (n + 1) =
      u (n + 1) + (w n / (Real.exp (-ωr * D n) * p n)) *
        section9Account ωr w p D u m₀ n := rfl

/-- The least initial account that honours terminal target `b` after `N` steps.
After the first step, the same problem remains for the tail sequences, with target `b`
and horizon `N`; positivity of `ρ 0` makes the displayed division the exact inverse of
the first forward step. -/
noncomputable def requiredInitial (ρ u : ℕ → ℝ) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 =>
      (requiredInitial (fun k => ρ (k + 1)) (fun k => u (k + 1)) b n - u 1) / ρ 0

@[simp] theorem requiredInitial_zero (ρ u : ℕ → ℝ) (b : ℝ) :
    requiredInitial ρ u b 0 = b := rfl

/-- The one-step backward characterisation of the required initial account. -/
theorem requiredInitial_succ (ρ u : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    requiredInitial ρ u b (N + 1) =
      (requiredInitial (fun k => ρ (k + 1)) (fun k => u (k + 1)) b N - u 1) / ρ 0 :=
  rfl

/-- Restarting the forward recursion after its first step gives the tail recursion. -/
theorem accountFrom_tail (ρ u : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    accountFrom (fun k => ρ (k + 1)) (fun k => u (k + 1))
        (u 1 + ρ 0 * m₀) n =
      accountFrom ρ u m₀ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [accountFrom_succ]
      rw [ih]
      congr 2

/-- **Finite-horizon feasibility/no-shortfall criterion.**  With positive step factors,
the terminal target `b` is met exactly when `m₀` is at least the backward-computed
required initial account. -/
theorem feasible_iff_requiredInitial_le (ρ u : ℕ → ℝ) (b m₀ : ℝ)
    (hρ : ∀ n, 0 < ρ n) (N : ℕ) :
    b ≤ accountFrom ρ u m₀ N ↔ requiredInitial ρ u b N ≤ m₀ := by
  induction N generalizing ρ u m₀ with
  | zero => simp
  | succ N ih =>
      rw [← accountFrom_tail ρ u m₀ N]
      rw [ih (fun k => ρ (k + 1)) (fun k => u (k + 1))
        (u 1 + ρ 0 * m₀) (fun n => hρ (n + 1))]
      rw [requiredInitial_succ, div_le_iff₀ (hρ 0)]
      constructor <;> intro h <;> nlinarith

/-- At the exact threshold, the forward account honours the terminal target with equality. -/
theorem accountFrom_requiredInitial (ρ u : ℕ → ℝ) (b : ℝ)
    (hρ : ∀ n, 0 < ρ n) (N : ℕ) :
    accountFrom ρ u (requiredInitial ρ u b N) N = b := by
  induction N generalizing ρ u with
  | zero => simp
  | succ N ih =>
      rw [← accountFrom_tail ρ u (requiredInitial ρ u b (N + 1)) N]
      rw [requiredInitial_succ]
      have hinit : u 1 + ρ 0 *
          ((requiredInitial (fun k => ρ (k + 1)) (fun k => u (k + 1)) b N - u 1) / ρ 0) =
          requiredInitial (fun k => ρ (k + 1)) (fun k => u (k + 1)) b N := by
        field_simp [(hρ 0).ne']
        ring
      rw [hinit]
      exact ih (fun k => ρ (k + 1)) (fun k => u (k + 1)) (fun n => hρ (n + 1))

/-- With initial account `u 0`, the arbitrary-initial-account recursion restricted to
a constant factor is exactly the existing mere-wait account in `TwoRatesAccount`. -/
theorem accountFrom_const_eq_account (r : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    accountFrom (fun _ => r) u (u 0) N = account r u N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [accountFrom_succ, account_succ, ih]

/-- A concrete two-step one-player example: unit new-option values and factor `2` require
initial account `1` to meet terminal target `7`, since `m₂ = 3 + 4 * m₀`. -/
theorem requiredInitial_example :
    requiredInitial (fun _ => (2 : ℝ)) (fun _ => 1) 7 2 = 1 := by
  norm_num [requiredInitial]

theorem accountFrom_example :
    accountFrom (fun _ => (2 : ℝ)) (fun _ => 1) 1 2 = 7 := by
  norm_num [accountFrom]

theorem feasible_example (m₀ : ℝ) :
    7 ≤ accountFrom (fun _ => (2 : ℝ)) (fun _ => 1) m₀ 2 ↔ 1 ≤ m₀ := by
  rw [feasible_iff_requiredInitial_le _ _ _ _ (fun _ => by norm_num) 2,
    requiredInitial_example]

end SafeAgents.TwoRates.Section9InitialAccount
