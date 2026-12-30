import Trial.Power.Axioms.TwoRatesAccount

/-!
# The account along a general play

The factor may change at every step. The closed form uses **suffix** products:
an increment at time `k` is multiplied by the factors at times `k, ..., N - 1`.
-/

namespace SafeAgents.TwoRates

open Finset Filter

/-- The account along a play with increment sequence `u` and step factors `ρ`. -/
noncomputable def accountAlong (ρ u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n + 1 => u (n + 1) + ρ n * accountAlong ρ u n

theorem accountAlong_succ (ρ u : ℕ → ℝ) (n : ℕ) :
    accountAlong ρ u (n + 1) = u (n + 1) + ρ n * accountAlong ρ u n := rfl

/-- The product of the factors applying to an increment at `k`, through time `N`. -/
noncomputable def accountWeight (ρ : ℕ → ℝ) (k N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico k N, ρ j

theorem accountWeight_self (ρ : ℕ → ℝ) (N : ℕ) :
    accountWeight ρ N N = 1 := by
  simp [accountWeight]

theorem accountWeight_succ_top (ρ : ℕ → ℝ) {k N : ℕ} (hkN : k ≤ N) :
    accountWeight ρ k (N + 1) = accountWeight ρ k N * ρ N := by
  exact Finset.prod_Ico_succ_top hkN ρ

/-- **Closed form along a general play.** The product is over `Ico k N`, not a
prefix product: the increment at `k` is acted on by all subsequent factors. -/
theorem accountAlong_closed (ρ u : ℕ → ℝ) (N : ℕ) :
    accountAlong ρ u N =
      ∑ k ∈ Finset.range (N + 1), u k * accountWeight ρ k N := by
  induction N with
  | zero => simp [accountAlong, accountWeight]
  | succ N ih =>
    rw [accountAlong_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit : ∀ k ∈ Finset.range (N + 1),
        u k * accountWeight ρ k (N + 1) =
          ρ N * (u k * accountWeight ρ k N) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [accountWeight_succ_top ρ hkN]
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, accountWeight_self]
    ring

/-- The prefix-product formula suggested for the recurrence is not valid: at
`N = 1`, take `ρ 0 = 2`, `u 0 = 1` and `u 1 = 0`. The recurrence gives `2`,
while the prefix sum gives `1`. -/
theorem accountAlong_prefix_formula_not_valid :
    ¬ ∀ (ρ u : ℕ → ℝ), accountAlong ρ u 1 =
      ∑ k ∈ Finset.range 2, u k * ∏ j ∈ Finset.range k, ρ j := by
  intro h
  let ρ : ℕ → ℝ := fun _ => 2
  let u : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have h1 := h ρ u
  norm_num [accountAlong, ρ, u, Finset.sum_range_succ, Finset.prod_range_succ] at h1

/-- For constant factors, the general account is exactly the mere-wait account. -/
theorem accountAlong_const (r : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    accountAlong (fun _ => r) u N = account r u N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [accountAlong_succ, account_succ, ih]

/-- The constant-factor special case recovers `account_closed`. -/
theorem accountAlong_const_closed (r : ℝ) (u : ℕ → ℝ) (K : ℕ) :
    accountAlong (fun _ => r) u K =
      ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t := by
  rw [accountAlong_const, account_closed]

theorem accountWeight_const (r : ℝ) (k N : ℕ) :
    accountWeight (fun _ => r) k N = r ^ (N - k) := by
  simp [accountWeight, Nat.card_Ico]

/-- Nonnegative increments and factors make the account nonnegative. -/
theorem accountAlong_nonneg (ρ u : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 ≤ u n) (N : ℕ) :
    0 ≤ accountAlong ρ u N := by
  induction N with
  | zero => simpa [accountAlong] using hu 0
  | succ N ih =>
    rw [accountAlong_succ]
    exact add_nonneg (hu _) (mul_nonneg (hρ _) ih)

/-- **Uniform contraction gives an explicit bound.** If `0 ≤ ρ n ≤ θ < 1`
and `0 ≤ u n ≤ M`, then every account value is at most `M / (1 - θ)`. -/
theorem accountAlong_le_of_uniform_contraction {ρ u : ℕ → ℝ} {θ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρθ : ∀ n, ρ n ≤ θ)
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∀ n, u n ≤ M) (N : ℕ) :
    accountAlong ρ u N ≤ M / (1 - θ) := by
  have hden : 0 < 1 - θ := sub_pos.mpr hθ1
  have hne : 1 - θ ≠ 0 := ne_of_gt hden
  have hMB : M ≤ M / (1 - θ) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hM hθ0]
  induction N with
  | zero => simpa [accountAlong] using (huM 0).trans hMB
  | succ N ih =>
    rw [accountAlong_succ]
    have hmul : ρ N * accountAlong ρ u N ≤ θ * (M / (1 - θ)) :=
      mul_le_mul (hρθ N) ih (accountAlong_nonneg ρ u hρ0 hu0 N) hθ0
    have hid : M + θ * (M / (1 - θ)) = M / (1 - θ) := by
      field_simp [hne]
      ring
    have hu := huM (N + 1)
    linarith

/-- The explicit bound above, packaged as boundedness of the whole account. -/
theorem accountAlong_bounded_of_uniform_contraction {ρ u : ℕ → ℝ} {θ M : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρθ : ∀ n, ρ n ≤ θ)
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∀ n, u n ≤ M) :
    ∃ C : ℝ, ∀ N : ℕ, accountAlong ρ u N ≤ C :=
  ⟨M / (1 - θ), accountAlong_le_of_uniform_contraction
    hθ0 hθ1 hM hρ0 hρθ hu0 huM⟩

/-- **Eventual factors at least one force growth.** Nonnegativity of all factors
is needed: an earlier negative factor could otherwise make the account tend to
minus infinity even when all later factors exceed one. -/
theorem accountAlong_unbounded_of_eventually_one_le {ρ u : ℕ → ℝ} {c : ℝ} {N₀ : ℕ}
    (hc : 0 < c) (hρ0 : ∀ n, 0 ≤ ρ n) (hu : ∀ n, c ≤ u n)
    (hρ : ∀ n ≥ N₀, 1 ≤ ρ n) :
    ∀ C : ℝ, ∃ N : ℕ, C < accountAlong ρ u N := by
  have hpos : ∀ n, 0 ≤ accountAlong ρ u n :=
    accountAlong_nonneg ρ u hρ0 (fun n => hc.le.trans (hu n))
  have hlower : ∀ k : ℕ, c * (k : ℝ) ≤ accountAlong ρ u (N₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hpos N₀
    | succ k ih =>
      have hstep : N₀ + (k + 1) = (N₀ + k) + 1 := by omega
      rw [hstep, accountAlong_succ]
      have hρk : 1 ≤ ρ (N₀ + k) := hρ _ (by omega)
      have hmul : accountAlong ρ u (N₀ + k) ≤
          ρ (N₀ + k) * accountAlong ρ u (N₀ + k) := by
        simpa using mul_le_mul_of_nonneg_right hρk (hpos (N₀ + k))
      have huk := hu (N₀ + k + 1)
      push_cast
      nlinarith
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  refine ⟨N₀ + k, lt_of_lt_of_le ?_ (hlower k)⟩
  have hCk := (div_lt_iff₀ hc).mp hk
  nlinarith

theorem accountWeight_nonneg (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (k N : ℕ) :
    0 ≤ accountWeight ρ k N := by
  unfold accountWeight
  exact Finset.prod_nonneg fun j _ => hρ j

theorem accountWeight_pos (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (k N : ℕ) :
    0 < accountWeight ρ k N := by
  unfold accountWeight
  exact Finset.prod_pos fun j _ => hρ j

/-- Advance the account by `L` steps, separating the old account from the new
increments. -/
theorem accountAlong_advance (ρ u : ℕ → ℝ) (n L : ℕ) :
    accountAlong ρ u (n + L) =
      accountAlong ρ u n * accountWeight ρ n (n + L) +
        ∑ x ∈ Finset.range L,
          u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) := by
  have hold :
      (∑ k ∈ Finset.range (n + 1), u k * accountWeight ρ k (n + L)) =
        (∑ k ∈ Finset.range (n + 1), u k * accountWeight ρ k n) *
          accountWeight ρ n (n + L) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by
      have h := Finset.mem_range.mp hk
      omega
    have hweight : accountWeight ρ k (n + L) =
        accountWeight ρ k n * accountWeight ρ n (n + L) := by
      simpa only [accountWeight] using
        (Finset.prod_Ico_consecutive ρ hkn (show n ≤ n + L by omega)).symm
    rw [hweight]
    ring
  rw [accountAlong_closed ρ u (n + L), accountAlong_closed ρ u n]
  rw [show n + L + 1 = (n + 1) + L by omega, Finset.sum_range_add, hold]

/-- The product over a length-`L` interval is unchanged when its start advances
by one. Positivity allows cancellation even when some factors equal one. -/
theorem accountWeight_period_succ (ρ : ℕ → ℝ) {L : ℕ}
    (hρ : ∀ n, 0 < ρ n) (hper : Function.Periodic ρ L) (n : ℕ) :
    accountWeight ρ (n + 1) (n + 1 + L) = accountWeight ρ n (n + L) := by
  have htop := accountWeight_succ_top ρ (show n ≤ n + L by omega)
  have hbot : accountWeight ρ n (n + L + 1) =
      ρ n * accountWeight ρ (n + 1) (n + L + 1) := by
    simpa only [accountWeight] using
      (Finset.prod_eq_prod_Ico_succ_bot (show n < n + L + 1 by omega) ρ)
  have heq : ρ n * accountWeight ρ (n + 1) (n + 1 + L) =
      ρ n * accountWeight ρ n (n + L) := by
    calc
      ρ n * accountWeight ρ (n + 1) (n + 1 + L) =
          accountWeight ρ n (n + L + 1) := by
        rw [show n + 1 + L = n + L + 1 by omega]
        exact hbot.symm
      _ = accountWeight ρ n (n + L) * ρ (n + L) := htop
      _ = ρ n * accountWeight ρ n (n + L) := by rw [hper n]; ring
  exact mul_left_cancel₀ (ne_of_gt (hρ n)) heq

/-- Every length-`L` interval of a periodic factor sequence has the same product. -/
theorem accountWeight_period_eq (ρ : ℕ → ℝ) {L : ℕ}
    (hρ : ∀ n, 0 < ρ n) (hper : Function.Periodic ρ L) (n : ℕ) :
    accountWeight ρ n (n + L) = accountWeight ρ 0 L := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      accountWeight ρ (n + 1) (n + 1 + L) = accountWeight ρ n (n + L) :=
        accountWeight_period_succ ρ hρ hper n
      _ = accountWeight ρ 0 L := ih

private theorem prod_le_prod_of_nonneg_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    have h0 : 0 ≤ ∏ i ∈ s, f i := by
      apply Finset.prod_nonneg
      intro i hi
      exact hf i (by simp [hi])
    have hga : 0 ≤ g a := (hf a (by simp)).trans (hfg a (by simp))
    apply mul_le_mul (hfg a (by simp)) ?_ h0 hga
    apply ih
    · intro i hi
      exact hf i (by simp [hi])
    · intro i hi
      exact hfg i (by simp [hi])

/-- A deliberately crude finite-horizon bound, useful for the first period. -/
theorem accountAlong_le_crude_finite {ρ u : ℕ → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ0 : ∀ n, 0 ≤ ρ n)
    (hρR : ∀ n, ρ n ≤ R) (hu0 : ∀ n, 0 ≤ u n) (huM : ∀ n, u n ≤ M) (N : ℕ) :
    accountAlong ρ u N ≤ M * ((N : ℝ) + 1) * R ^ N := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction N with
  | zero => simpa [accountAlong] using huM 0
  | succ N ih =>
    rw [accountAlong_succ]
    have hmul : ρ N * accountAlong ρ u N ≤
        R * (M * ((N : ℝ) + 1) * R ^ N) :=
      mul_le_mul (hρR N) ih (accountAlong_nonneg ρ u hρ0 hu0 N) hR0
    have hpow : 1 ≤ R ^ (N + 1) := one_le_pow₀ hR
    have hMpow : M ≤ M * R ^ (N + 1) := by
      simpa using mul_le_mul_of_nonneg_left hpow hM
    calc
      u (N + 1) + ρ N * accountAlong ρ u N ≤
          M + R * (M * ((N : ℝ) + 1) * R ^ N) := add_le_add (huM _) hmul
      _ ≤ M * R ^ (N + 1) + R * (M * ((N : ℝ) + 1) * R ^ N) :=
        add_le_add hMpow le_rfl
      _ = M * (((N + 1 : ℕ) : ℝ) + 1) * R ^ (N + 1) := by
        rw [pow_succ]
        push_cast
        ring

/-- Uniform bound for all the new increments in one `L`-step block. -/
theorem accountAlong_newIncrements_le {ρ u : ℕ → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ0 : ∀ n, 0 ≤ ρ n)
    (hρR : ∀ n, ρ n ≤ R) (huM : ∀ n, u n ≤ M) (n L : ℕ) :
    (∑ x ∈ Finset.range L,
      u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L)) ≤
        M * (L : ℝ) * R ^ L := by
  have hterm : ∀ x ∈ Finset.range L,
      u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) ≤ M * R ^ L := by
    intro x _
    have hprod : (∏ j ∈ Finset.Ico (n + 1 + x) (n + L), ρ j) ≤
        ∏ _j ∈ Finset.Ico (n + 1 + x) (n + L), R :=
      prod_le_prod_of_nonneg_local _ _ _ (fun j _ => hρ0 j) (fun j _ => hρR j)
    have hweight : accountWeight ρ (n + 1 + x) (n + L) ≤ R ^ L := by
      calc
        accountWeight ρ (n + 1 + x) (n + L) ≤ R ^ (n + L - (n + 1 + x)) := by
          simpa [accountWeight, Nat.card_Ico] using hprod
        _ ≤ R ^ L := pow_le_pow_right₀ hR (by omega)
    exact mul_le_mul (huM _) hweight
      (accountWeight_nonneg ρ hρ0 _ _) hM
  calc
    (∑ x ∈ Finset.range L,
      u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L)) ≤
        ∑ _x ∈ Finset.range L, M * R ^ L := Finset.sum_le_sum hterm
    _ = M * (L : ℝ) * R ^ L := by
      simp [nsmul_eq_mul]
      ring

/-- If every `L`-step block contracts by `q < 1`, a bound on the first block
propagates to the whole sequence. -/
theorem bounded_of_block_contraction {a : ℕ → ℝ} {L : ℕ} {q A B₀ : ℝ}
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A) (hB0 : 0 ≤ B₀)
    (hbase : ∀ n < L, a n ≤ B₀) (hblock : ∀ n, a (n + L) ≤ q * a n + A) (N : ℕ) :
    a N ≤ B₀ + A / (1 - q) := by
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hne : 1 - q ≠ 0 := ne_of_gt hden
  have hdiv0 : 0 ≤ A / (1 - q) := div_nonneg hA hden.le
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hNL : N < L
    · exact (hbase N hNL).trans (by linarith)
    · have hLN : L ≤ N := le_of_not_gt hNL
      have hqB : q * B₀ ≤ B₀ := by
        nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hq1.le)]
      calc
        a N = a (N - L + L) := by rw [Nat.sub_add_cancel hLN]
        _ ≤ q * a (N - L) + A := hblock (N - L)
        _ ≤ q * (B₀ + A / (1 - q)) + A := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (ih (N - L) (by omega)) hq0) le_rfl
        _ = q * B₀ + A / (1 - q) := by
          field_simp [hne]
          ring
        _ ≤ B₀ + A / (1 - q) := add_le_add hqB le_rfl

/-- **Periodic factors with product below one give an explicit bound.**  Put
`A = M * L * R ^ L` and `q = accountWeight ρ 0 L`; the bound is
`A + A / (1 - q)`. Individual factors may exceed one. -/
theorem accountAlong_le_of_periodic {ρ u : ℕ → ℝ} {L : ℕ} {M R : ℝ}
    (hL : 0 < L) (hper : Function.Periodic ρ L) (hρ : ∀ n, 0 < ρ n)
    (hρR : ∀ n, ρ n ≤ R) (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∀ n, u n ≤ M)
    (hq : accountWeight ρ 0 L < 1) (N : ℕ) :
    accountAlong ρ u N ≤
      M * (L : ℝ) * R ^ L +
        (M * (L : ℝ) * R ^ L) / (1 - accountWeight ρ 0 L) := by
  let A := M * (L : ℝ) * R ^ L
  change accountAlong ρ u N ≤ A + A / (1 - accountWeight ρ 0 L)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hML : 0 ≤ M * (L : ℝ) := mul_nonneg hM (Nat.cast_nonneg L)
  have hA : 0 ≤ A := mul_nonneg hML (pow_nonneg hR0 L)
  have hq0 : 0 ≤ accountWeight ρ 0 L := (accountWeight_pos ρ hρ 0 L).le
  have hbase : ∀ n < L, accountAlong ρ u n ≤ A := by
    intro n hn
    calc
      accountAlong ρ u n ≤ M * ((n : ℝ) + 1) * R ^ n :=
        accountAlong_le_crude_finite hM hR (fun n => (hρ n).le) hρR hu0 huM n
      _ ≤ M * (L : ℝ) * R ^ n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR0 n)
        apply mul_le_mul_of_nonneg_left _ hM
        exact_mod_cast Nat.succ_le_of_lt hn
      _ ≤ M * (L : ℝ) * R ^ L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_of_lt hn)) hML
      _ = A := rfl
  have hblock : ∀ n, accountAlong ρ u (n + L) ≤
      accountWeight ρ 0 L * accountAlong ρ u n + A := by
    intro n
    calc
      accountAlong ρ u (n + L) =
          accountAlong ρ u n * accountWeight ρ n (n + L) +
            ∑ x ∈ Finset.range L,
              u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) :=
        accountAlong_advance ρ u n L
      _ = accountAlong ρ u n * accountWeight ρ 0 L +
            ∑ x ∈ Finset.range L,
              u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) := by
        rw [accountWeight_period_eq ρ hρ hper n]
      _ ≤ accountAlong ρ u n * accountWeight ρ 0 L + A :=
        add_le_add le_rfl
          (accountAlong_newIncrements_le hM hR (fun n => (hρ n).le) hρR huM n L)
      _ = accountWeight ρ 0 L * accountAlong ρ u n + A := by ring
  exact bounded_of_block_contraction hL hq0 hq hA hA hbase hblock N

/-- The last increment in a nonempty block has empty suffix product, so the
new contribution in every block is at least `c`. -/
theorem accountAlong_newIncrements_ge {ρ u : ℕ → ℝ} {c : ℝ} {L : ℕ}
    (hL : 0 < L) (hρ0 : ∀ n, 0 ≤ ρ n) (hc : 0 < c) (hu : ∀ n, c ≤ u n) (n : ℕ) :
    c ≤ ∑ x ∈ Finset.range L,
      u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) := by
  have hlast : u (n + 1 + (L - 1)) * accountWeight ρ (n + 1 + (L - 1)) (n + L) ≤
      ∑ x ∈ Finset.range L,
        u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L) := by
    apply Finset.single_le_sum
      (f := fun x : ℕ => u (n + 1 + x) * accountWeight ρ (n + 1 + x) (n + L))
      (s := Finset.range L) (a := L - 1)
    · intro i _
      exact mul_nonneg (hc.le.trans (hu _)) (accountWeight_nonneg ρ hρ0 _ _)
    · exact Finset.mem_range.mpr (Nat.sub_lt hL (by omega))
  have hindex : n + 1 + (L - 1) = n + L := by omega
  rw [hindex, accountWeight_self, mul_one] at hlast
  exact (hu (n + L)).trans hlast

/-- **A periodic product at least one makes the account unbounded above**, when
all factors are positive and the increments have a positive lower bound. The
case `q = 1` is included. -/
theorem accountAlong_unbounded_of_periodic_one_le {ρ u : ℕ → ℝ} {c : ℝ} {L : ℕ}
    (hL : 0 < L) (hper : Function.Periodic ρ L) (hρ : ∀ n, 0 < ρ n)
    (hc : 0 < c) (hu : ∀ n, c ≤ u n) (hq : 1 ≤ accountWeight ρ 0 L) :
    ∀ C : ℝ, ∃ N : ℕ, C < accountAlong ρ u N := by
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => (hρ n).le
  have hu0 : ∀ n, 0 ≤ u n := fun n => hc.le.trans (hu n)
  have hpos : ∀ n, 0 ≤ accountAlong ρ u n := accountAlong_nonneg ρ u hρ0 hu0
  have hblock : ∀ n, accountAlong ρ u n + c ≤ accountAlong ρ u (n + L) := by
    intro n
    have hadv := accountAlong_advance ρ u n L
    rw [accountWeight_period_eq ρ hρ hper n] at hadv
    have hsum := accountAlong_newIncrements_ge hL hρ0 hc hu n
    have hqmul : accountAlong ρ u n ≤ accountWeight ρ 0 L * accountAlong ρ u n := by
      simpa using mul_le_mul_of_nonneg_right hq (hpos n)
    nlinarith
  have hlower : ∀ k : ℕ, c * (k : ℝ) ≤ accountAlong ρ u (k * L) := by
    intro k
    induction k with
    | zero => simpa using hpos 0
    | succ k ih =>
      rw [Nat.add_mul, Nat.one_mul]
      have hb := hblock (k * L)
      push_cast
      nlinarith
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  refine ⟨k * L, lt_of_lt_of_le ?_ (hlower k)⟩
  have hCk := (div_lt_iff₀ hc).mp hk
  nlinarith

namespace GeneralAccountExamples

/-- A two-periodic factor sequence whose period product is less than one although
its first factor is greater than one. -/
noncomputable def twoCycleFactor (n : ℕ) : ℝ := if n % 2 = 0 then 2 else 1 / 4

theorem twoCycleFactor_periodic : Function.Periodic twoCycleFactor 2 := by
  intro n
  have hmod : (n + 2) % 2 = n % 2 := by omega
  simp [twoCycleFactor, hmod]

theorem twoCycleFactor_pos (n : ℕ) : 0 < twoCycleFactor n := by
  unfold twoCycleFactor
  split_ifs <;> norm_num

theorem twoCycleFactor_le_two (n : ℕ) : twoCycleFactor n ≤ 2 := by
  unfold twoCycleFactor
  split_ifs <;> norm_num

theorem twoCycleFactor_one_lt : 1 < twoCycleFactor 0 := by
  norm_num [twoCycleFactor]

theorem accountWeight_twoCycleFactor : accountWeight twoCycleFactor 0 2 = 1 / 2 := by
  have hIco : Finset.Ico 0 2 = {0, 1} := by decide
  rw [accountWeight, hIco]
  norm_num [twoCycleFactor]

/-- Non-vacuity of the periodic bound: unit increments with the alternating
factors above have the explicit uniform bound `24`. -/
theorem twoCycleAccount_bounded :
    ∃ C : ℝ, ∀ N : ℕ, accountAlong twoCycleFactor (fun _ => 1) N ≤ C := by
  have hq : accountWeight twoCycleFactor 0 2 < 1 := by
    rw [accountWeight_twoCycleFactor]
    norm_num
  refine ⟨24, fun N => ?_⟩
  have h := accountAlong_le_of_periodic
    (ρ := twoCycleFactor) (u := fun _ => (1 : ℝ)) (L := 2) (M := 1) (R := 2)
    (by omega) twoCycleFactor_periodic twoCycleFactor_pos twoCycleFactor_le_two
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) hq N
  norm_num [accountWeight_twoCycleFactor] at h
  exact h

theorem constantOneAccount_unbounded :
    ∀ C : ℝ, ∃ N : ℕ, C < accountAlong (fun _ => 1) (fun _ => 1) N := by
  apply accountAlong_unbounded_of_periodic_one_le (L := 1) (c := 1)
  · omega
  · intro n
    rfl
  · intro n
    norm_num
  · norm_num
  · intro n
    norm_num
  · simp [accountWeight]

end GeneralAccountExamples

end TwoRates

end SafeAgents
