import Trial.Power.Axioms.WaitWeightMomentsAndProduct
import Trial.Power.Axioms.WaitWeightRatioLimits
import Trial.Power.Axioms.TwoRatesAccountRegimes

/-!
# Finite generating sums, alternating sums and a convolution law for wait weights

This file adds exact identities for `waitWeight` beyond the merged recurrence, closed-form,
Casoratian, product-convolution and moment files:

* `waitWeight_range_sum_mul`: the finite weighted generating identity
  `(1 - (a + g) x + a g x^2) ∑_{K ≤ N} x^K w(K)
     = 1 - w(N + 1) x^{N + 1} + a g w(N) x^{N + 2}`;
* `waitWeight_sum_eq`: its value at `x = 1`, giving the cumulative sum of wait weights;
* `waitWeight_alt_sum_eq`: its value at `x = -1`, giving the alternating sum;
* `waitWeight_sum_eq_geomSum`: the same cumulative sum written through `geomSum`;
* `waitWeight_eq_pow_mul_account_const`: the wait weight as a power of `a` times the
  constant-increment account with ratio `g / a`;
* `waitWeight_convolution_sum`: the exact closed form of the self-convolution
  `∑_{k ≤ K} w(k) w(K - k)`;
* the resulting AM–GM comparison `waitWeight_amgm_le` and its strict form.
-/

namespace SafeAgents.TwoRates.WaitWeightSumConvolution

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightHorizonMonotonicity
open SafeAgents.TwoRates.AccountConstant

/-! ## Finite weighted generating identity -/

/-- The weighted finite generating identity for wait weights.  The multiplier is the
characteristic polynomial `1 - (a + g) x + a g x^2` of the second-order recurrence. -/
theorem waitWeight_range_sum_mul (a g x : ℝ) (N : ℕ) :
    (1 - (a + g) * x + a * g * x ^ 2) *
        (∑ K ∈ Finset.range (N + 1), x ^ K * waitWeight a g K) =
      1 - waitWeight a g (N + 1) * x ^ (N + 1) +
        a * g * waitWeight a g N * x ^ (N + 2) := by
  induction N with
  | zero =>
      simp [waitWeight_zero, waitWeight_one]
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hrec := waitWeight_succ_succ a g N
      have h1 : x ^ (N + 2) = x * x ^ (N + 1) := by
        rw [show N + 2 = (N + 1) + 1 by omega, pow_succ']
      have h2 : x ^ (N + 3) = x * x ^ (N + 2) := by
        rw [show N + 3 = (N + 2) + 1 by omega, pow_succ']
      rw [hrec, h1, h2]
      ring

/-- Setting `x = 1` gives the cumulative-sum law
`(1 - a)(1 - g) ∑_{K ≤ N} w(K) = 1 - w(N + 1) + a g w(N)`. -/
theorem waitWeight_sum_eq (a g : ℝ) (N : ℕ) :
    (1 - a) * (1 - g) * (∑ K ∈ Finset.range (N + 1), waitWeight a g K) =
      1 - waitWeight a g (N + 1) + a * g * waitWeight a g N := by
  have h := waitWeight_range_sum_mul a g 1 N
  simp only [one_pow, one_mul, mul_one] at h
  have hcoef : 1 - (a + g) + a * g = (1 - a) * (1 - g) := by ring
  rw [hcoef] at h
  simpa using h

/-- Setting `x = -1` gives the alternating-sum law
`(1 + a)(1 + g) ∑_{K ≤ N} (-1)^K w(K) =
  1 + (-1)^N (w(N + 1) + a g w(N))`. -/
theorem waitWeight_alt_sum_eq (a g : ℝ) (N : ℕ) :
    (1 + a) * (1 + g) *
        (∑ K ∈ Finset.range (N + 1), (-1) ^ K * waitWeight a g K) =
      1 + (-1) ^ N * (waitWeight a g (N + 1) + a * g * waitWeight a g N) := by
  have h := waitWeight_range_sum_mul a g (-1) N
  have hcoef : 1 - (a + g) * (-1) + a * g * (-1) ^ 2 = (1 + a) * (1 + g) := by
    norm_num
    ring
  have hpow1 : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by
    rw [show N + 1 = N + 1 by rfl, pow_succ]
    ring
  have hpow2 : (-1 : ℝ) ^ (N + 2) = (-1) ^ N := by
    rw [show N + 2 = N + 2 by rfl, pow_add]
    norm_num
  rw [hcoef, hpow1, hpow2] at h
  linarith [h]

/-! ## Cumulative sums through `geomSum` -/

/-- The cumulative wait-weight sum through the geometric sums of the two rates. -/
theorem waitWeight_sum_eq_geomSum (a g : ℝ) (N : ℕ) :
    (a - g) * (∑ K ∈ Finset.range (N + 1), waitWeight a g K) =
      a * geomSum a (N + 1) - g * geomSum g (N + 1) := by
  rw [Finset.mul_sum]
  calc
    (∑ K ∈ Finset.range (N + 1), (a - g) * waitWeight a g K) =
        ∑ K ∈ Finset.range (N + 1), (a ^ (K + 1) - g ^ (K + 1)) := by
      refine Finset.sum_congr rfl fun K _ => ?_
      exact waitWeight_mul_sub a g K
    _ = (∑ K ∈ Finset.range (N + 1), a ^ (K + 1)) -
        ∑ K ∈ Finset.range (N + 1), g ^ (K + 1) := by
      rw [Finset.sum_sub_distrib]
    _ = a * geomSum a (N + 1) - g * geomSum g (N + 1) := by
      have ha : (∑ K ∈ Finset.range (N + 1), a ^ (K + 1)) =
          a * geomSum a (N + 1) := by
        rw [geomSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [pow_succ']
      have hg : (∑ K ∈ Finset.range (N + 1), g ^ (K + 1)) =
          g * geomSum g (N + 1) := by
        rw [geomSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [pow_succ']
      rw [ha, hg]

/-! ## Bridge to the constant-increment account -/

/-- A wait weight is `a ^ K` times the constant-increment account with ratio `g / a`. -/
theorem waitWeight_eq_pow_mul_account_const {a g : ℝ} (ha : a ≠ 0) (K : ℕ) :
    waitWeight a g K = a ^ K * account (g / a) (fun _ => (1 : ℝ)) K := by
  rw [waitWeight_comm a g, waitWeight_eq_geom ha K]
  rw [account_const_eq_geomSum]
  simp

/-! ## Exact self-convolution -/

/-- The exact self-convolution of wait weights:
`(a - g)^2 ∑_{k ≤ K} w(k) w(K - k)
   = (K + 1)(a^{K + 2} + g^{K + 2}) - 2 a g w(K)`. -/
theorem waitWeight_convolution_sum (a g : ℝ) (K : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          waitWeight a g k * waitWeight a g (K - k)) =
      ((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) -
        2 * a * g * waitWeight a g K := by
  have hmul : (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          waitWeight a g k * waitWeight a g (K - k)) =
      ∑ k ∈ Finset.range (K + 1),
        ((a - g) * waitWeight a g k) *
          ((a - g) * waitWeight a g (K - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmul]
  have hterm : ∀ k ∈ Finset.range (K + 1),
      ((a - g) * waitWeight a g k) *
          ((a - g) * waitWeight a g (K - k)) =
        (a ^ (K + 2) + g ^ (K + 2)) -
          a ^ (k + 1) * g ^ (K - k + 1) -
            g ^ (k + 1) * a ^ (K - k + 1) := by
    intro k hk
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub a g (K - k)]
    have hexp : k + 1 + (K - k + 1) = K + 2 := by omega
    have hA : a ^ (k + 1) * a ^ (K - k + 1) = a ^ (K + 2) := by
      rw [← pow_add, hexp]
    have hG : g ^ (k + 1) * g ^ (K - k + 1) = g ^ (K + 2) := by
      rw [← pow_add, hexp]
    calc
      (a ^ (k + 1) - g ^ (k + 1)) * (a ^ (K - k + 1) - g ^ (K - k + 1))
          = a ^ (k + 1) * a ^ (K - k + 1) -
              a ^ (k + 1) * g ^ (K - k + 1) -
                g ^ (k + 1) * a ^ (K - k + 1) +
                  g ^ (k + 1) * g ^ (K - k + 1) := by ring
      _ = (a ^ (K + 2) + g ^ (K + 2)) -
            a ^ (k + 1) * g ^ (K - k + 1) -
              g ^ (k + 1) * a ^ (K - k + 1) := by
        rw [hA, hG]
        ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit :
      (∑ k ∈ Finset.range (K + 1),
        (a ^ (K + 2) + g ^ (K + 2) -
          a ^ (k + 1) * g ^ (K - k + 1) -
            g ^ (k + 1) * a ^ (K - k + 1))) =
        (∑ _k ∈ Finset.range (K + 1), (a ^ (K + 2) + g ^ (K + 2))) -
          (∑ k ∈ Finset.range (K + 1), a ^ (k + 1) * g ^ (K - k + 1)) -
            ∑ k ∈ Finset.range (K + 1), g ^ (k + 1) * a ^ (K - k + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have hconst :
      (∑ _k ∈ Finset.range (K + 1), (a ^ (K + 2) + g ^ (K + 2))) =
        ((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hcross1 :
      (∑ k ∈ Finset.range (K + 1), a ^ (k + 1) * g ^ (K - k + 1)) =
        a * g * waitWeight a g K := by
    have hfac : ∀ k ∈ Finset.range (K + 1),
        a ^ (k + 1) * g ^ (K - k + 1) =
          a * g * (a ^ k * g ^ (K - k)) := by
      intro k _
      rw [pow_succ', pow_succ]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hsum : (∑ k ∈ Finset.range (K + 1), a ^ k * g ^ (K - k)) =
        waitWeight a g K := by
      rw [← waitWeight_comm g a K]
      rfl
    rw [hsum]
  have hcross2 :
      (∑ k ∈ Finset.range (K + 1), g ^ (k + 1) * a ^ (K - k + 1)) =
        a * g * waitWeight a g K := by
    have hfac : ∀ k ∈ Finset.range (K + 1),
        g ^ (k + 1) * a ^ (K - k + 1) =
          a * g * (g ^ k * a ^ (K - k)) := by
      intro k _
      rw [pow_succ, pow_succ']
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hsum : (∑ k ∈ Finset.range (K + 1), g ^ k * a ^ (K - k)) =
        waitWeight a g K := rfl
    rw [hsum]
  rw [hconst, hcross1, hcross2]
  ring

/-! ## AM–GM consequence of the convolution identity -/

/-- For nonnegative rates the convolution identity gives the two-sided AM–GM bound
`2 a g w(K) ≤ (K + 1)(a^{K + 2} + g^{K + 2})`. -/
theorem waitWeight_amgm_le {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    2 * a * g * waitWeight a g K ≤
      ((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) := by
  have hconv := waitWeight_convolution_sum a g K
  have hnonneg : 0 ≤
      ∑ k ∈ Finset.range (K + 1),
        waitWeight a g k * waitWeight a g (K - k) := by
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (waitWeight_nonneg_of_nonneg ha hg k)
      (waitWeight_nonneg_of_nonneg ha hg (K - k))
  have hsq : 0 ≤ (a - g) ^ 2 := sq_nonneg _
  have hleft : 0 ≤ (a - g) ^ 2 *
      (∑ k ∈ Finset.range (K + 1),
        waitWeight a g k * waitWeight a g (K - k)) :=
    mul_nonneg hsq hnonneg
  linarith

/-- For positive distinct rates the AM–GM bound is strict. -/
theorem waitWeight_amgm_lt_of_ne {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hne : a ≠ g) (K : ℕ) :
    2 * a * g * waitWeight a g K <
      ((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) := by
  have hconv := waitWeight_convolution_sum a g K
  have hpos : 0 <
      ∑ k ∈ Finset.range (K + 1),
        waitWeight a g k * waitWeight a g (K - k) := by
    refine Finset.sum_pos (fun k _ => ?_) ⟨0, by simp⟩
    exact mul_pos (waitWeight_pos ha.le hg k)
      (waitWeight_pos ha.le hg (K - k))
  have hsq : 0 < (a - g) ^ 2 := by
    have : a - g ≠ 0 := sub_ne_zero.mpr hne
    exact sq_pos_of_ne_zero this
  have hleft : 0 < (a - g) ^ 2 *
      (∑ k ∈ Finset.range (K + 1),
        waitWeight a g k * waitWeight a g (K - k)) :=
    mul_pos hsq hpos
  linarith

end SafeAgents.TwoRates.WaitWeightSumConvolution
