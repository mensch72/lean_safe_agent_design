import Trial.Power.Axioms.TwoRatesInitialAccount

/-!
# Section 9(A): varying step factors, with the indexing made precise

For the recursion

`m (n + 1) = u (n + 1) + r n * m n`,

an increment at time `k` is multiplied by the **suffix** product over
`Ico k N`, not by the prefix product over `range k`.  This file proves the
closed form for an arbitrary initial account, its `m₀ = u 0` specialisation,
a uniform-contraction bound, and the unit-factor sum and divergence theorem.
It also gives counterexamples to the literal prefix-product formula and to
divergence under merely pointwise-positive increments.
-/

namespace SafeAgents.TwoRates.Section9VaryingAccount

open Finset Filter
open SafeAgents.TwoRates.Section9InitialAccount

/-- The product of the step factors applying to an increment at time `k`
through the account at time `N`. -/
noncomputable def suffixProd (r : ℕ → ℝ) (k N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico k N, r j

@[simp] theorem suffixProd_self (r : ℕ → ℝ) (N : ℕ) :
    suffixProd r N N = 1 := by
  simp [suffixProd]

theorem suffixProd_succ_top (r : ℕ → ℝ) {k N : ℕ} (hkN : k ≤ N) :
    suffixProd r k (N + 1) = suffixProd r k N * r N := by
  exact Finset.prod_Ico_succ_top hkN r

/-- **Closed form with an arbitrary initial account.**  The initial account is
multiplied by all `N` factors; the increment `u (k + 1)` is multiplied by the
factors after that increment. -/
theorem accountFrom_closed (r u : ℕ → ℝ) (m₀ : ℝ) (N : ℕ) :
    accountFrom r u m₀ N =
      m₀ * suffixProd r 0 N +
        ∑ k ∈ Finset.range N, u (k + 1) * suffixProd r (k + 1) N := by
  induction N with
  | zero => simp [accountFrom, suffixProd]
  | succ N ih =>
      rw [accountFrom_succ, ih]
      have h₀ : suffixProd r 0 (N + 1) = suffixProd r 0 N * r N :=
        suffixProd_succ_top r (Nat.zero_le N)
      rw [h₀]
      conv_rhs => rw [Finset.sum_range_succ]
      have hsplit : ∀ k ∈ Finset.range N,
          u (k + 1) * suffixProd r (k + 1) (N + 1) =
            r N * (u (k + 1) * suffixProd r (k + 1) N) := by
        intro k hk
        have hkN : k + 1 ≤ N := by
          have h := Finset.mem_range.mp hk
          omega
        rw [suffixProd_succ_top r hkN]
        ring
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, suffixProd_self]
      ring

/-- **Product–sum formula for the usual initial condition `m₀ = u 0`.**
The weight of `u k` is `∏ j ∈ Ico k N, r j`. -/
theorem accountFrom_initial_closed (r u : ℕ → ℝ) (N : ℕ) :
    accountFrom r u (u 0) N =
      ∑ k ∈ Finset.range (N + 1), u k * suffixProd r k N := by
  induction N with
  | zero => simp [accountFrom, suffixProd]
  | succ N ih =>
      rw [accountFrom_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have hsplit : ∀ k ∈ Finset.range (N + 1),
          u k * suffixProd r k (N + 1) =
            r N * (u k * suffixProd r k N) := by
        intro k hk
        have hkN : k ≤ N := by
          have h := Finset.mem_range.mp hk
          omega
        rw [suffixProd_succ_top r hkN]
        ring
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, suffixProd_self]
      ring

/-- Nonnegative factors, increments, and initial account give a nonnegative
account at every time. -/
theorem accountFrom_nonneg (r u : ℕ → ℝ) {m₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hu : ∀ n, 0 ≤ u n) (hm₀ : 0 ≤ m₀) (N : ℕ) :
    0 ≤ accountFrom r u m₀ N := by
  induction N with
  | zero => simpa [accountFrom] using hm₀
  | succ N ih =>
      rw [accountFrom_succ]
      exact add_nonneg (hu _) (mul_nonneg (hr _) ih)

/-- **Uniform contraction bound**, including an arbitrary initial account.
If `0 ≤ r k ≤ ρ < 1`, `0 ≤ u k ≤ M`, and `0 ≤ m₀ ≤ M`, then every account
value is at most `M / (1 - ρ)`.  The hypotheses on `ρ` and `M` follow from
those on the sequences, so they need not be assumed separately. -/
theorem accountFrom_le_of_uniform_contraction {r u : ℕ → ℝ} {ρ M m₀ : ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hrρ : ∀ k, r k ≤ ρ) (hρ1 : ρ < 1)
    (hu0 : ∀ k, 0 ≤ u k) (huM : ∀ k, u k ≤ M)
    (hm₀0 : 0 ≤ m₀) (hm₀M : m₀ ≤ M) (N : ℕ) :
    accountFrom r u m₀ N ≤ M / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := (hr0 0).trans (hrρ 0)
  have hM : 0 ≤ M := (hu0 0).trans (huM 0)
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hne : 1 - ρ ≠ 0 := ne_of_gt hden
  have hMB : M ≤ M / (1 - ρ) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hM hρ0]
  induction N with
  | zero => simpa [accountFrom] using hm₀M.trans hMB
  | succ N ih =>
      rw [accountFrom_succ]
      have hmul : r N * accountFrom r u m₀ N ≤ ρ * (M / (1 - ρ)) :=
        mul_le_mul (hrρ N) ih
          (accountFrom_nonneg r u hr0 hu0 hm₀0 N) hρ0
      have hid : M + ρ * (M / (1 - ρ)) = M / (1 - ρ) := by
        field_simp [hne]
        ring
      have hu := huM (N + 1)
      linarith

/-- The uniform-contraction bound under the standard initial condition
`m₀ = u 0`; this is exactly the bound requested in Section 9(A). -/
theorem accountFrom_initial_le_of_uniform_contraction {r u : ℕ → ℝ} {ρ M : ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hrρ : ∀ k, r k ≤ ρ) (hρ1 : ρ < 1)
    (hu0 : ∀ k, 0 ≤ u k) (huM : ∀ k, u k ≤ M) (N : ℕ) :
    accountFrom r u (u 0) N ≤ M / (1 - ρ) :=
  accountFrom_le_of_uniform_contraction hr0 hrρ hρ1 hu0 huM (hu0 0) (huM 0) N

/-- With every factor equal to one, the account is exactly the sum of all
increments through time `N`. -/
theorem accountFrom_unit_initial_closed (u : ℕ → ℝ) (N : ℕ) :
    accountFrom (fun _ => (1 : ℝ)) u (u 0) N =
      ∑ k ∈ Finset.range (N + 1), u k := by
  induction N with
  | zero => simp [accountFrom]
  | succ N ih =>
      rw [accountFrom_succ, ih]
      simp only [one_mul]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

/-- A positive lower bound on the increments gives a linear lower bound when
all factors are one. -/
theorem accountFrom_unit_lower_bound {u : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, c ≤ u n) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) * c ≤ accountFrom (fun _ => (1 : ℝ)) u (u 0) N := by
  rw [accountFrom_unit_initial_closed]
  have hsum : (∑ _k ∈ Finset.range (N + 1), c) ≤
      ∑ k ∈ Finset.range (N + 1), u k :=
    Finset.sum_le_sum fun k _ => hu k
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

/-- **Divergence for unit factors.**  A uniform positive lower bound on the
increments is sufficient; pointwise positivity alone is not (see the
geometric counterexample below). -/
theorem accountFrom_unit_tendsto_atTop {u : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : ∀ n, c ≤ u n) :
    Tendsto (accountFrom (fun _ => (1 : ℝ)) u (u 0)) atTop atTop := by
  refine tendsto_atTop_mono (fun N => accountFrom_unit_lower_bound hu N) ?_
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact Filter.Tendsto.atTop_mul_const hc hnat

/-- For a constant positive increment and unit factors, the account is the
linear function `(N + 1) * a`, and hence tends to infinity. -/
theorem accountFrom_unit_const_closed (a : ℝ) (N : ℕ) :
    accountFrom (fun _ => (1 : ℝ)) (fun _ => a) a N =
      ((N + 1 : ℕ) : ℝ) * a := by
  rw [accountFrom_unit_initial_closed]
  simp [nsmul_eq_mul]

theorem accountFrom_unit_const_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (accountFrom (fun _ => (1 : ℝ)) (fun _ => a) a) atTop atTop :=
  accountFrom_unit_tendsto_atTop ha (fun _ => le_rfl)

/-- A strictly positive but summable increment sequence. -/
noncomputable def geometricIncrement (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem geometricIncrement_pos (n : ℕ) : 0 < geometricIncrement n := by
  unfold geometricIncrement
  positivity

/-- Unit factors and strictly positive geometric increments nevertheless give
an account bounded by `2`. -/
theorem accountFrom_unit_geometric_le_two (N : ℕ) :
    accountFrom (fun _ => (1 : ℝ)) geometricIncrement (geometricIncrement 0) N ≤ 2 := by
  rw [accountFrom_unit_initial_closed]
  change geomSum (1 / 2 : ℝ) (N + 1) ≤ 2
  have h := geomSum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (N + 1)
  norm_num at h
  exact h

/-- Thus pointwise positivity of every `u k` does **not** imply divergence
when `r k = 1`: this strictly positive sequence has a bounded account. -/
theorem accountFrom_unit_geometric_not_tendsto :
    ¬ Tendsto
      (accountFrom (fun _ => (1 : ℝ)) geometricIncrement (geometricIncrement 0))
      atTop atTop := by
  intro h
  have hev := (Filter.tendsto_atTop.1 h) 3
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hge := hN N le_rfl
  have hle := accountFrom_unit_geometric_le_two N
  linarith

/-- The prefix-product formula stated with the recurrence in the prompt is
false.  At time one, `r 0 = 2`, `u 0 = 1`, and `u 1 = 0` give account `2`,
whereas the prefix sum is `1`.  The correct products are suffix products. -/
theorem accountFrom_prefix_formula_not_valid :
    ¬ ∀ (r u : ℕ → ℝ), accountFrom r u (u 0) 1 =
      ∑ k ∈ Finset.range 2, u k * ∏ j ∈ Finset.range k, r j := by
  intro h
  let r : ℕ → ℝ := fun _ => 2
  let u : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have h1 := h r u
  norm_num [accountFrom, r, u, Finset.sum_range_succ, Finset.prod_range_succ] at h1

end SafeAgents.TwoRates.Section9VaryingAccount
