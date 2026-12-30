import Trial.Power.Axioms.TwoRatesWait

/-!
# Two rates: the account of a mere wait (Section 9)

`notes/two-rates.md`, Section 9: the robot carries an account `m` along the play,
`m(s′) = u(s′) + m(s) · w/(e^(−ω_r D) p)`. On a mere wait `p = 1`, `D = d` and the weight of a
stay is `a`, so with `r = a/g` the account obeys `m (t + 1) = u (t + 1) + r * m t`. The note
says: on a mere wait the account stays bounded exactly if Axiom A holds, that is `a < g`.

* **`account r u`**: `account r u 0 = u 0`, `account r u (t+1) = u (t+1) + r * account r u t`.
* **`account_closed`**: `account r u K = ∑_{t ≤ K} r^(K − t) * u t`.
* **`account_bounded_iff`**: with `u` between `c > 0` and `M`, the account is bounded above for all
  `K` exactly if `r < 1` — that is `a < g`, Axiom A.
* **`account_mere_wait_bounded_iff`**: with `r = expFactor ω_H d ^ ζ / expFactor ω_r d` this is
  `ω_r < ζ ω_H`.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

/-- **The account along a mere wait**: the weight ratio `r`, the value `u` of a new option at
each moment. -/
noncomputable def account (r : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | t + 1 => u (t + 1) + r * account r u t

theorem account_succ (r : ℝ) (u : ℕ → ℝ) (t : ℕ) :
    account r u (t + 1) = u (t + 1) + r * account r u t := rfl

/-- **The closed form of the account**: `account r u K = ∑_{t ≤ K} r^(K − t) u t`. -/
theorem account_closed (r : ℝ) (u : ℕ → ℝ) (K : ℕ) :
    account r u K = ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t := by
  induction K with
  | zero => simp [account]
  | succ K ih =>
    rw [account_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit : ∀ t ∈ Finset.range (K + 1), r ^ (K + 1 - t) * u t =
        r * (r ^ (K - t) * u t) := by
      intro t ht
      have ht' : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpow : r ^ (K + 1 - t) = r * r ^ (K - t) := by
        rw [show K + 1 - t = (K - t) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc]
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

/-- **The account of a mere wait is bounded exactly if `a < g`** (`r < 1`): with a bounded,
positive `u`, `account r u` is bounded above for all `K` exactly if `r < 1`. -/
theorem account_bounded_iff {r : ℝ} {u : ℕ → ℝ} {c M : ℝ}
    (hr0 : 0 < r) (hc : 0 < c) (hlo : ∀ t, c ≤ u t) (hup : ∀ t, u t ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, account r u K ≤ C) ↔ r < 1 := by
  constructor
  · intro hbdd
    by_contra hr1
    have hr : 1 ≤ r := le_of_not_gt hr1
    obtain ⟨C, hC⟩ := hbdd
    have hlow : ∀ K : ℕ, c * (K : ℝ) ≤ account r u K := by
      intro K
      rw [account_closed]
      have h1 : ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t ≤
          ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t := le_rfl
      have hge : ∀ t ∈ Finset.range (K + 1), c ≤ r ^ (K - t) * u t := by
        intro t _
        have hpow : 1 ≤ r ^ (K - t) := one_le_pow₀ hr
        nlinarith [hlo t]
      have hsum : (K + 1 : ℝ) * c ≤ ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t := by
        have := Finset.sum_le_sum hge
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
      have hK : c * (K : ℝ) ≤ (K + 1 : ℝ) * c := by
        have h1 : 0 ≤ (1 : ℝ) * c := by positivity
        nlinarith
      linarith
    have htend : Tendsto (fun K : ℕ => c * (K : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ))
    have hev : ∀ᶠ K : ℕ in atTop, C < c * (K : ℝ) := htend.eventually (Ioi_mem_atTop C)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    have h1 := hK0 K0 le_rfl
    have h2 := hlow K0
    have h3 := hC K0
    linarith
  · intro hr1
    have hM : 0 ≤ M := le_trans (le_trans hc.le (hlo 0)) (hup 0)
    refine ⟨M * (1 / (1 - r)), fun K => ?_⟩
    have hsum : ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t ≤
        M * geomSum r (K + 1) := by
      have hle : ∀ t ∈ Finset.range (K + 1), r ^ (K - t) * u t ≤ r ^ (K - t) * M := by
        intro t _
        exact mul_le_mul_of_nonneg_left (hup t) (pow_nonneg hr0.le _)
      have h2 := Finset.sum_le_sum hle
      calc ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t
          ≤ ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * M := h2
        _ = M * ∑ t ∈ Finset.range (K + 1), r ^ (K - t) := by rw [Finset.mul_sum]; ring_nf
        _ = M * geomSum r (K + 1) := by
              congr 1
              exact Finset.sum_range_reflect (fun t => r ^ t) (K + 1)
    rw [account_closed]
    calc ∑ t ∈ Finset.range (K + 1), r ^ (K - t) * u t
        ≤ M * geomSum r (K + 1) := hsum
      _ ≤ M * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (geomSum_le_inv hr0.le hr1 (K + 1)) hM


/-- **The account of Section 9 on a mere wait in terms of the two rates**: with the weight ratio
`a/g = expFactor ω_H d ^ ζ / expFactor ω_r d`, the account is bounded for all lengths `K`
exactly if `ω_r < ζ ω_H` — Axiom A. -/
theorem account_mere_wait_bounded_iff {ζ ωH ωr d c M : ℝ} {u : ℕ → ℝ}
    (hd : 0 < d) (hc : 0 < c) (hlo : ∀ t, c ≤ u t) (hup : ∀ t, u t ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ,
        account (expFactor ωH d ^ ζ / expFactor ωr d) u K ≤ C) ↔ ωr < ζ * ωH := by
  have hg0 : 0 < expFactor ωr d := Real.exp_pos _
  have ha0 : 0 < expFactor ωH d ^ ζ := Real.rpow_pos_of_pos (Real.exp_pos _) _
  rw [account_bounded_iff (div_pos ha0 hg0) hc hlo hup, div_lt_one hg0]
  exact expFactor_rpow_lt_expFactor_iff hd

end TwoRates

end SafeAgents
