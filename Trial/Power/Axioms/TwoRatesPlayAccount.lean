import Trial.Power.Axioms.TwoRatesAccount

/-!
# Two rates: the account along a general play and periodic factors

`notes/two-rates.md`, Section 9, gives the account along a play:
`m(s') = u(s') + m(s) * w / (e^(−ω_r D) p)`. Along a sequence of steps with factors
`ρ n = w n / (e^(−ω_r D n) p n)` this is the recursion
`m 0 = u 0`, `m (n+1) = u (n+1) + ρ n * m n`.

This file generalises `TwoRatesAccount.lean` from a constant factor `r` to a non-constant
sequence of factors `ρ`.

* **`playAccount ρ u`**: the account along a play, `playAccount ρ u 0 = u 0` and
  `playAccount ρ u (n+1) = u (n+1) + ρ n * playAccount ρ u n`.
* **`playAccount_closed`**: the closed form
  `playAccount ρ u N = ∑ k ≤ N, u k * ∏ j < N − k, ρ (k + j)`.
* **`playAccount_closed_prefProd`**: the same with prefix products of the reversed factor
  sequence, when all factors are nonzero.
* **`playAccount_const`**: for a constant factor `r` it is `account r u`.
* **`playAccount_abs_le_finite`**: if `|u| ≤ M` and `|ρ| ≤ R`, then
  `|playAccount ρ u N| ≤ M * geomSum R (N+1)`, the finite-horizon bound.
* **`playAccount_abs_le_of_contracting`**: if `|ρ| ≤ θ < 1` and `|u| ≤ M`, then
  `|playAccount ρ u N| ≤ M / (1 − θ)`.
* **`playAccount_unbounded_of_eventually_one_le`**: if `0 ≤ ρ`, `ρ n ≥ 1` eventually and
  `u ≥ c > 0`, then the account is unbounded above (indeed grows at least linearly).
* Periodic factors: if `ρ` has period `L ≥ 1`, `0 ≤ ρ n ≤ A` and the product over one period
  `P = ∏ j < L, ρ j` is below `1`, the account is bounded above by an explicit constant;
  if `ρ n ≥ B > 0` and `P ≥ 1` and `u ≥ c > 0`, the account is unbounded above.
* **`mereWaitFactor`**: the factor `a/g = e^(−ζ ω_H d) / e^(−ω_r d)` of a mere wait;
  `mereWaitFactor_lt_one_iff` says `a/g < 1 ↔ ω_r < ζ ω_H`, and
  `playAccount_mere_wait_bounded_iff` recovers the mere-wait criterion.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

/-! ### The account along a general play -/

/-- **The account along a general play**: `u` is the value of a new option at each moment,
`ρ n` is the factor of the step from moment `n` to moment `n + 1`. -/
noncomputable def playAccount (ρ u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n + 1 => u (n + 1) + ρ n * playAccount ρ u n

@[simp] theorem playAccount_zero (ρ u : ℕ → ℝ) : playAccount ρ u 0 = u 0 := rfl

theorem playAccount_succ (ρ u : ℕ → ℝ) (n : ℕ) :
    playAccount ρ u (n + 1) = u (n + 1) + ρ n * playAccount ρ u n := rfl

/-- **The closed form of the account along a general play**:
`playAccount ρ u N = ∑ k ≤ N, u k * ∏ j < N − k, ρ (k + j)`.
The factor multiplying `u k` is the product of the step factors after moment `k`. -/
theorem playAccount_closed (ρ u : ℕ → ℝ) (N : ℕ) :
    playAccount ρ u N =
      ∑ k ∈ Finset.range (N + 1), u k * ∏ j ∈ Finset.range (N - k), ρ (k + j) := by
  induction N with
  | zero => simp [playAccount]
  | succ N ih =>
    rw [playAccount_succ, ih]
    rw [Finset.sum_range_succ (f := fun k =>
      u k * ∏ j ∈ Finset.range (N + 1 - k), ρ (k + j))]
    have hsplit : ∀ k ∈ Finset.range (N + 1),
        u k * ∏ j ∈ Finset.range (N + 1 - k), ρ (k + j) =
          ρ N * (u k * ∏ j ∈ Finset.range (N - k), ρ (k + j)) := by
      intro k hk
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlen : N + 1 - k = (N - k) + 1 := by omega
      have hlast : ρ (k + (N - k)) = ρ N := by rw [Nat.add_sub_of_le hk']
      rw [hlen, Finset.prod_range_succ, hlast]
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    simp only [Nat.sub_self, Finset.prod_range_zero, mul_one]
    ring

/-- prefix products of a factor sequence: `prefProd ρ k = ∏ j < k, ρ j`. -/
noncomputable def prefProd (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ρ j

/-- **The closed form with prefix products** (for nonzero factors): the product of the step
factors from `k` to `N − 1` is `prefProd ρ N / prefProd ρ k`. -/
theorem playAccount_closed_prefProd {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ≠ 0) (u : ℕ → ℝ) (N : ℕ) :
    playAccount ρ u N =
      ∑ k ∈ Finset.range (N + 1), u k * (prefProd ρ N / prefProd ρ k) := by
  rw [playAccount_closed]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  have hN : prefProd ρ N =
      prefProd ρ k * ∏ j ∈ Finset.range (N - k), ρ (k + j) := by
    unfold prefProd
    have h : N = k + (N - k) := (Nat.add_sub_of_le hkN).symm
    calc ∏ j ∈ Finset.range N, ρ j
        = ∏ j ∈ Finset.range (k + (N - k)), ρ j := by rw [← h]
      _ = (∏ j ∈ Finset.range k, ρ j) * ∏ j ∈ Finset.range (N - k), ρ (k + j) :=
          Finset.prod_range_add ρ k (N - k)
  have hk0 : prefProd ρ k ≠ 0 := by
    unfold prefProd
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hρ j)
  rw [hN, mul_div_cancel_left₀ _ hk0]

/-- **Constant factors recover the mere-wait account**: with `ρ n = r`, `playAccount` is
the `account` of `TwoRatesAccount.lean`. -/
theorem playAccount_const (r : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    playAccount (fun _ => r) u N = account r u N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [playAccount_succ, ih, account_succ]

/-- **The closed form for constant factors** (recovering `account_closed`). -/
theorem playAccount_const_closed (r : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    playAccount (fun _ => r) u N =
      ∑ t ∈ Finset.range (N + 1), r ^ (N - t) * u t := by
  rw [playAccount_const, account_closed]

/-- **Boundedness of the mere-wait account** as a special case of the general criterion. -/
theorem playAccount_const_bounded_iff {r : ℝ} {u : ℕ → ℝ} {c M : ℝ}
    (hr0 : 0 < r) (hc : 0 < c) (hlo : ∀ t, c ≤ u t) (hup : ∀ t, u t ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, playAccount (fun _ => r) u K ≤ C) ↔ r < 1 := by
  simpa only [playAccount_const] using account_bounded_iff hr0 hc hlo hup

/-! ### Finite horizon and contracting factors -/

/-- **Finite-horizon bound**: if every new option is worth at most `M` in absolute value and
every step factor has absolute value at most `R`, then along a play of length `N` the account
is bounded by `M * geomSum R (N + 1)`. This is the bound for a finite hierarchy (a DAG) of
depth at most `N`. -/
theorem playAccount_abs_le_finite {ρ u : ℕ → ℝ} {R M : ℝ}
    (hR : 0 ≤ R) (hρ : ∀ n, |ρ n| ≤ R) (_hM : 0 ≤ M) (hu : ∀ n, |u n| ≤ M) (N : ℕ) :
    |playAccount ρ u N| ≤ M * geomSum R (N + 1) := by
  induction N with
  | zero =>
    simp [playAccount, geomSum, hu 0]
  | succ N ih =>
    rw [playAccount_succ]
    calc |u (N + 1) + ρ N * playAccount ρ u N|
        ≤ |u (N + 1)| + |ρ N * playAccount ρ u N| := abs_add_le _ _
      _ = |u (N + 1)| + |ρ N| * |playAccount ρ u N| := by rw [abs_mul]
      _ ≤ M + R * (M * geomSum R (N + 1)) := by
          have h1 : |u (N + 1)| ≤ M := hu (N + 1)
          have h2 : |ρ N| * |playAccount ρ u N| ≤ R * (M * geomSum R (N + 1)) :=
            mul_le_mul (hρ N) ih (abs_nonneg _) hR
          linarith
      _ = M * (1 + R * geomSum R (N + 1)) := by ring
      _ = M * geomSum R (N + 2) := by
          have hg : geomSum R (N + 2) = 1 + R * geomSum R (N + 1) := by
            have hN : N + 2 = (N + 1) + 1 := by omega
            rw [hN]
            exact geomSum_succ_eq R (N + 1)
          rw [hg]

/-- **A simple finite-horizon bound with `R = 1`**: along a play of length `N`, if
`|u| ≤ M` and `|ρ| ≤ 1`, then `|playAccount ρ u N| ≤ M * (N + 1)`. -/
theorem playAccount_abs_le_of_one {ρ u : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hρ : ∀ n, |ρ n| ≤ 1) (hu : ∀ n, |u n| ≤ M) (N : ℕ) :
    |playAccount ρ u N| ≤ M * (N + 1 : ℝ) := by
  have h := playAccount_abs_le_finite (R := 1) (M := M) zero_le_one hρ hM hu N
  have hg : geomSum (1 : ℝ) (N + 1) = (N + 1 : ℝ) := by
    simp [geomSum]
  simpa [hg] using h

/-- **Contracting factors**: if every step factor satisfies `|ρ n| ≤ θ < 1` and every new
option satisfies `|u n| ≤ M`, then the account is bounded by the explicit constant
`M / (1 − θ)`. -/
theorem playAccount_abs_le_of_contracting {ρ u : ℕ → ℝ} {θ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M)
    (hρ : ∀ n, |ρ n| ≤ θ) (hu : ∀ n, |u n| ≤ M) (N : ℕ) :
    |playAccount ρ u N| ≤ M / (1 - θ) := by
  have hfin := playAccount_abs_le_finite hθ0 hρ hM hu N
  have hgeom : geomSum θ (N + 1) ≤ 1 / (1 - θ) := geomSum_le_inv hθ0 hθ1 (N + 1)
  calc |playAccount ρ u N|
      ≤ M * geomSum θ (N + 1) := hfin
    _ ≤ M * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hgeom hM
    _ = M / (1 - θ) := by ring

/-- **The boundedness consequence of contraction**: `∃ C, ∀ N, |playAccount ρ u N| ≤ C`. -/
theorem playAccount_bounded_of_contracting {ρ u : ℕ → ℝ} {θ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M)
    (hρ : ∀ n, |ρ n| ≤ θ) (hu : ∀ n, |u n| ≤ M) :
    ∃ C : ℝ, ∀ N : ℕ, |playAccount ρ u N| ≤ C :=
  ⟨M / (1 - θ), fun N => playAccount_abs_le_of_contracting hθ0 hθ1 hM hρ hu N⟩

/-! ### Factors eventually at least `1` -/

/-- **Linear growth when the factors are eventually at least `1`**: if `0 ≤ ρ n`, `ρ n ≥ 1`
for `n ≥ N₀` and `u n ≥ c > 0`, then after `N₀` each step adds at least `c`. -/
theorem playAccount_ge_linear {ρ u : ℕ → ℝ} {N₀ : ℕ} {c : ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∀ n ≥ N₀, 1 ≤ ρ n) (hc : 0 < c) (hu : ∀ n, c ≤ u n) :
    ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * c ≤ playAccount ρ u (N₀ + k) := by
  have hnonneg : ∀ n, 0 ≤ playAccount ρ u n := by
    intro n
    induction n with
    | zero => exact le_trans hc.le (hu 0)
    | succ n ih =>
      rw [playAccount_succ]
      exact add_nonneg (le_trans hc.le (hu (n + 1))) (mul_nonneg (hρ0 n) ih)
  intro k
  induction k with
  | zero =>
    have h1 : c ≤ playAccount ρ u N₀ := by
      cases N₀ with
      | zero => simpa [playAccount] using hu 0
      | succ m =>
        rw [playAccount_succ]
        have hnn := mul_nonneg (hρ0 m) (hnonneg m)
        linarith [hu (m + 1)]
    simpa using h1
  | succ k ih =>
    have hstep : playAccount ρ u (N₀ + (k + 1)) =
        u (N₀ + (k + 1)) + ρ (N₀ + k) * playAccount ρ u (N₀ + k) := by
      have h : N₀ + (k + 1) = (N₀ + k) + 1 := by omega
      rw [h, playAccount_succ]
    have hNk : 1 ≤ ρ (N₀ + k) := hρ1 (N₀ + k) (by omega)
    have hm := hnonneg (N₀ + k)
    have hmono : playAccount ρ u (N₀ + k) ≤ ρ (N₀ + k) * playAccount ρ u (N₀ + k) := by
      have : 1 * playAccount ρ u (N₀ + k) ≤ ρ (N₀ + k) * playAccount ρ u (N₀ + k) :=
        mul_le_mul_of_nonneg_right hNk hm
      simpa using this
    rw [hstep]
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hu (N₀ + (k + 1))]

/-- **Unboundedness when the factors are eventually at least `1`**: if `0 ≤ ρ n`, `ρ n ≥ 1`
eventually and `u n ≥ c > 0`, then for every bound `C` some account value exceeds `C`. -/
theorem playAccount_unbounded_of_eventually_one_le {ρ u : ℕ → ℝ} {N₀ : ℕ} {c : ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∀ n ≥ N₀, 1 ≤ ρ n) (hc : 0 < c) (hu : ∀ n, c ≤ u n) :
    ∀ C : ℝ, ∃ N : ℕ, N₀ ≤ N ∧ C < playAccount ρ u N := by
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  have hkc : C < (k : ℝ) * c := by
    have := (div_lt_iff₀ hc).mp hk
    linarith
  refine ⟨N₀ + k, by omega, ?_⟩
  have hlin := playAccount_ge_linear hρ0 hρ1 hc hu k
  have hle : (k : ℝ) * c ≤ ((k + 1 : ℕ) : ℝ) * c := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right this hc.le
  linarith

/-- **The account tends to infinity when the factors are eventually at least `1`**. -/
theorem playAccount_tendsto_atTop_of_eventually_one_le {ρ u : ℕ → ℝ} {N₀ : ℕ} {c : ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∀ n ≥ N₀, 1 ≤ ρ n) (hc : 0 < c) (hu : ∀ n, c ≤ u n) :
    Tendsto (playAccount ρ u) atTop atTop := by
  have hnonneg : ∀ n, 0 ≤ playAccount ρ u n := by
    intro n
    induction n with
    | zero => exact le_trans hc.le (hu 0)
    | succ m ih =>
      rw [playAccount_succ]
      exact add_nonneg (le_trans hc.le (hu (m + 1))) (mul_nonneg (hρ0 m) ih)
  have hmono : ∀ n ≥ N₀, playAccount ρ u n ≤ playAccount ρ u (n + 1) := by
    intro n hn
    rw [playAccount_succ]
    have h1 : 1 ≤ ρ n := hρ1 n hn
    have h2 : playAccount ρ u n ≤ ρ n * playAccount ρ u n := by
      simpa using mul_le_mul_of_nonneg_right h1 (hnonneg n)
    have h3 : c ≤ u (n + 1) := hu (n + 1)
    linarith
  rw [Filter.tendsto_atTop]
  intro C
  obtain ⟨N, hN₀, hN⟩ := playAccount_unbounded_of_eventually_one_le hρ0 hρ1 hc hu C
  refine Filter.eventually_atTop.mpr ⟨max N₀ N, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hN0 : N₀ ≤ N := hN₀
  have hkey : ∀ d : ℕ, playAccount ρ u N ≤ playAccount ρ u (N + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ]
      exact ih.trans (hmono (N + d) (le_trans hN0 (Nat.le_add_right N d)))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnN
  rw [hd]
  exact le_of_lt (lt_of_lt_of_le hN (hkey d))

/-! ### Periodic factors -/

/-- A period-`L` factor sequence has the same product over any block of `L` consecutive
steps. -/
theorem periodic_blockProd {ρ : ℕ → ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hper : ∀ n, ρ (n + L) = ρ n) (n : ℕ) :
    ∏ j ∈ Finset.range L, ρ (n + j) = ∏ j ∈ Finset.range L, ρ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL' : L = (L - 1) + 1 := by omega
    have hprev : ∏ j ∈ Finset.range L, ρ (n + j) =
        (∏ j ∈ Finset.range (L - 1), ρ (n + (j + 1))) * ρ n := by
      conv_lhs => rw [hL']
      rw [Finset.prod_range_succ']
      simp
    have hnext : ∏ j ∈ Finset.range L, ρ (n + 1 + j) =
        (∏ j ∈ Finset.range (L - 1), ρ (n + (j + 1))) * ρ n := by
      conv_lhs => rw [hL']
      rw [Finset.prod_range_succ]
      have hidx : n + 1 + (L - 1) = n + L := by omega
      rw [hidx, hper n]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [hnext, ← hprev, ih]

/-- A product of `q * L + r` consecutive period-`L` factors is the `q`-th power of the product
over one period, times the product of the `r` remaining factors. -/
theorem periodic_prod_eq {ρ : ℕ → ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hper : ∀ n, ρ (n + L) = ρ n) (k q r : ℕ) :
    ∏ j ∈ Finset.range (q * L + r), ρ (k + j) =
      (∏ j ∈ Finset.range L, ρ j) ^ q *
        ∏ j ∈ Finset.range r, ρ (k + q * L + j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (q + 1) * L + r = (q * L + r) + L := by ring
    rw [hsplit, Finset.prod_range_add]
    rw [ih]
    have hblock : ∏ x ∈ Finset.range L, ρ (k + (q * L + r + x)) =
        ∏ j ∈ Finset.range L, ρ j := by
      have := periodic_blockProd hL hper (k + q * L + r)
      simpa [Nat.add_assoc] using this
    rw [hblock]
    have hrem : ∏ j ∈ Finset.range r, ρ (k + q * L + j) =
        ∏ j ∈ Finset.range r, ρ (k + (q + 1) * L + j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hshift : k + (q + 1) * L + j = (k + q * L + j) + L := by ring
      rw [hshift, hper]
    rw [hrem]
    rw [pow_succ]
    ring

/-- **The `k`-step form of the account along a play**: from moment `n` to moment `n + k`, the
account is the multiplier `∏_{j<k} ρ(n+j)` times `playAccount ρ u n`, plus the contributions of
the `k` new options in between. -/
theorem playAccount_add_eq (ρ u : ℕ → ℝ) (n k : ℕ) :
    playAccount ρ u (n + k) =
      (∏ j ∈ Finset.range k, ρ (n + j)) * playAccount ρ u n +
      ∑ i ∈ Finset.range k, u (n + i + 1) *
        ∏ j ∈ Finset.range (k - i - 1), ρ (n + i + 1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : playAccount ρ u (n + (k + 1)) =
        u (n + k + 1) + ρ (n + k) * playAccount ρ u (n + k) := by
      have h : n + (k + 1) = (n + k) + 1 := by omega
      rw [h, playAccount_succ]
    rw [hstep, ih]
    have hprod : ρ (n + k) * ∏ j ∈ Finset.range k, ρ (n + j) =
        ∏ j ∈ Finset.range (k + 1), ρ (n + j) := by
      rw [Finset.prod_range_succ]
      ring
    have hsum : ρ (n + k) *
          ∑ i ∈ Finset.range k, u (n + i + 1) *
            ∏ j ∈ Finset.range (k - i - 1), ρ (n + i + 1 + j) =
        ∑ i ∈ Finset.range k, u (n + i + 1) *
            ∏ j ∈ Finset.range ((k + 1) - i - 1), ρ (n + i + 1 + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hlen : (k + 1) - i - 1 = (k - i - 1) + 1 := by omega
      rw [hlen, Finset.prod_range_succ]
      have hidx : n + i + 1 + (k - i - 1) = n + k := by omega
      rw [hidx]
      ring
    rw [mul_add, ← mul_assoc, hprod, hsum]
    rw [Finset.sum_range_succ (f := fun i =>
      u (n + i + 1) * ∏ j ∈ Finset.range ((k + 1) - i - 1), ρ (n + i + 1 + j))]
    have hzero : (k + 1) - k - 1 = 0 := by omega
    rw [hzero]
    simp
    ring
