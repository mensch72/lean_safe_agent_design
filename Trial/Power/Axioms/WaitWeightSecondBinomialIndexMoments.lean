import Trial.Power.Axioms.WaitWeightTenthMomentAndWeightedBinomials

/-!
# Second index-weighted binomial moments of wait weights

All-order closed forms for binomial transforms weighted by the square of the
index.  The proofs use `k² = k (k - 1) + k` and are division-free, so they hold
for arbitrary real rates, including coincident and zero rates.
-/

namespace SafeAgents.TwoRates.WaitWeightSecondBinomialIndexMoments

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-- The first index-weighted geometric binomial sum, in the horizon indexing
used by the second-order formulas below. -/
private theorem binomial_first_index_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 2),
      (Nat.choose (K + 1) k : ℝ) * (k : ℝ) * x ^ k *
        A ^ k * B ^ (K + 1 - k)) =
      ((K : ℝ) + 1) * (A * x) * (B + A * x) ^ K := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 1) 0 : ℝ) * ((0 : ℕ) : ℝ) * x ^ 0 *
          A ^ 0 * B ^ (K + 1 - 0) = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ i ∈ Finset.range (K + 1),
      (Nat.choose (K + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) *
          x ^ (i + 1) * A ^ (i + 1) * B ^ (K + 1 - (i + 1)) =
        ((K : ℝ) + 1) * (A * x) *
          ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose :
        (Nat.choose (K + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          ((K : ℝ) + 1) * (Nat.choose K i : ℝ) := by
      have h := Nat.add_one_mul_choose_eq K i
      exact_mod_cast h.symm
    have hsub : K + 1 - (i + 1) = K - i := by omega
    rw [hsub, hchoose, pow_succ x i, pow_succ A i, mul_pow A x i]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
        (B + A * x) ^ K := by
    have hadd := add_pow (A * x) B K
    calc
      (∑ i ∈ Finset.range (K + 1),
          (Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) =
          ∑ i ∈ Finset.range (K + 1),
            (A * x) ^ i * B ^ (K - i) * (Nat.choose K i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = (A * x + B) ^ K := by rw [← hadd]
      _ = (B + A * x) ^ K := by rw [add_comm (A * x) B]
  calc
    (∑ i ∈ Finset.range (K + 1),
        ((K : ℝ) + 1) * (A * x) *
          ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i))) =
        ((K : ℝ) + 1) * (A * x) *
          ∑ i ∈ Finset.range (K + 1),
            ((Nat.choose K i : ℝ) * (A * x) ^ i * B ^ (K - i)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 1) * (A * x) * (B + A * x) ^ K := by rw [hbin]

/-- The falling-factorial part `k (k - 1)` of the second index moment. -/
private theorem binomial_second_falling_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * x ^ k *
        A ^ k * B ^ (K + 2 - k)) =
      ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K := by
  rw [Finset.sum_range_succ']
  have hzero :
      (Nat.choose (K + 2) 0 : ℝ) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
        x ^ 0 * A ^ 0 * B ^ (K + 2 - 0) = 0 := by simp
  rw [hzero, add_zero]
  rw [Finset.sum_range_succ']
  have hone :
      (Nat.choose (K + 2) (0 + 1) : ℝ) * ((0 + 1 : ℕ) : ℝ) *
        (((0 + 1 : ℕ) : ℝ) - 1) * x ^ (0 + 1) * A ^ (0 + 1) *
        B ^ (K + 2 - (0 + 1)) = 0 := by norm_num
  rw [hone, add_zero]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      (Nat.choose (K + 2) (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) *
          (((j + 1 + 1 : ℕ) : ℝ) - 1) * x ^ (j + 1 + 1) * A ^ (j + 1 + 1) *
          B ^ (K + 2 - (j + 1 + 1)) =
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat :
        Nat.choose (K + 1 + 1) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
          (K + 1 + 1) * (K + 1) * Nat.choose K j := by
      have h₁ := Nat.add_one_mul_choose_eq (K + 1) (j + 1)
      have h₂ := Nat.add_one_mul_choose_eq K j
      calc
        Nat.choose (K + 1 + 1) (j + 1 + 1) * (j + 1 + 1) * (j + 1) =
            ((K + 1 + 1) * Nat.choose (K + 1) (j + 1)) * (j + 1) := by rw [← h₁]
        _ = (K + 1 + 1) * (Nat.choose (K + 1) (j + 1) * (j + 1)) := by ring
        _ = (K + 1 + 1) * ((K + 1) * Nat.choose K j) := by rw [← h₂]
        _ = (K + 1 + 1) * (K + 1) * Nat.choose K j := by ring
    have hcast : (((j + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hchoose :
        (Nat.choose (K + 2) (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) *
            (((j + 1 + 1 : ℕ) : ℝ) - 1) =
          ((K : ℝ) + 2) * ((K : ℝ) + 1) * (Nat.choose K j : ℝ) := by
      rw [hcast]
      exact_mod_cast hnat
    have hsub : K + 2 - (j + 1 + 1) = K - j := by omega
    rw [hsub, hchoose]
    rw [show j + 1 + 1 = j + 2 by omega, pow_add x j 2, pow_add A j 2,
      mul_pow A x j]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin :
      (∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) =
        (B + A * x) ^ K := by
    have hadd := add_pow (A * x) B K
    calc
      (∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) =
          ∑ j ∈ Finset.range (K + 1),
            (A * x) ^ j * B ^ (K - j) * (Nat.choose K j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (A * x + B) ^ K := by rw [← hadd]
      _ = (B + A * x) ^ K := by rw [add_comm (A * x) B]
  calc
    (∑ j ∈ Finset.range (K + 1),
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 *
          ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j))) =
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 *
          ∑ j ∈ Finset.range (K + 1),
            ((Nat.choose K j : ℝ) * (A * x) ^ j * B ^ (K - j)) := by
      rw [Finset.mul_sum]
    _ = ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K := by
      rw [hbin]

/-- The second index-weighted geometric binomial sum. -/
private theorem binomial_sq_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
        A ^ k * B ^ (K + 2 - k)) =
      ((K : ℝ) + 2) * (A * x) * (B + A * x) ^ (K + 1) +
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K := by
  calc
    (∑ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
        A ^ k * B ^ (K + 2 - k)) =
        (∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * x ^ k *
            A ^ k * B ^ (K + 2 - k)) +
        ∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) * x ^ k *
            A ^ k * B ^ (K + 2 - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = (((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K) +
        (((K + 1 : ℕ) : ℝ) + 1) * (A * x) * (B + A * x) ^ (K + 1) := by
      rw [binomial_second_falling_pow_sum, binomial_first_index_pow_sum A B x (K + 1)]
    _ = ((K : ℝ) + 2) * (A * x) * (B + A * x) ^ (K + 1) +
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K := by
      push_cast
      ring

/-- Second index-weighted binomial sum with an extra shifted power on both
rates. -/
private theorem binomial_sq_mul_pow_sum (A B x : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
        A ^ (k + 1) * B ^ (K + 2 - k + 1)) =
      A * B * (((K : ℝ) + 2) * (A * x) * (B + A * x) ^ (K + 1) +
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K) := by
  have hfac : ∀ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          A ^ (k + 1) * B ^ (K + 2 - k + 1) =
        A * B * ((Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          A ^ k * B ^ (K + 2 - k)) := by
    intro k hk
    have hk' : k ≤ K + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : K + 2 - k + 1 = (K + 2 - k) + 1 := by omega
    rw [pow_succ A k, hexp, pow_succ B (K + 2 - k)]
    ring
  calc
    (∑ k ∈ Finset.range (K + 3),
        (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          A ^ (k + 1) * B ^ (K + 2 - k + 1)) =
        ∑ k ∈ Finset.range (K + 3),
          A * B * ((Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            A ^ k * B ^ (K + 2 - k)) := by
      exact Finset.sum_congr rfl hfac
    _ = A * B * ∑ k ∈ Finset.range (K + 3),
          ((Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            A ^ k * B ^ (K + 2 - k)) := by
      rw [Finset.mul_sum]
    _ = A * B * (((K : ℝ) + 2) * (A * x) * (B + A * x) ^ (K + 1) +
        ((K : ℝ) + 2) * ((K : ℝ) + 1) * (A * x) ^ 2 * (B + A * x) ^ K) := by
      rw [binomial_sq_pow_sum]

/-- All-order second index-weighted binomial generating identity for a single
wait-weight sequence. -/
theorem waitWeight_binomial_sq_index_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            waitWeight a g k) =
      ((K : ℝ) + 2) *
        (a ^ 2 * x * (1 + a * x) ^ (K + 1) +
          ((K : ℝ) + 1) * a ^ 3 * x ^ 2 * (1 + a * x) ^ K -
          g ^ 2 * x * (1 + g * x) ^ (K + 1) -
          ((K : ℝ) + 1) * g ^ 3 * x ^ 2 * (1 + g * x) ^ K) := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 3),
            (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
              waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            ((a - g) * waitWeight a g k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          ((a - g) * waitWeight a g k) =
        (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k * a ^ (k + 1) -
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k * g ^ (k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib]
  have ha := binomial_sq_mul_pow_sum a 1 x K
  have hg := binomial_sq_mul_pow_sum g 1 x K
  have ha' :
      (∑ k ∈ Finset.range (K + 3),
        (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          a ^ (k + 1) * 1 ^ (K + 2 - k + 1)) =
        ∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            a ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hg' :
      (∑ k ∈ Finset.range (K + 3),
        (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          g ^ (k + 1) * 1 ^ (K + 2 - k + 1)) =
        ∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            g ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← ha', ha, ← hg', hg]
  ring

/-- Value of the second index-weighted binomial transform at `x = 1`. -/
theorem waitWeight_binomial_sq_index_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 *
            waitWeight a g k) =
      ((K : ℝ) + 2) *
        (a ^ 2 * (1 + a) ^ (K + 1) +
          ((K : ℝ) + 1) * a ^ 3 * (1 + a) ^ K -
          g ^ 2 * (1 + g) ^ (K + 1) -
          ((K : ℝ) + 1) * g ^ 3 * (1 + g) ^ K) := by
  have h := waitWeight_binomial_sq_index_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- All-order second index-weighted binomial generating identity for the
cross-convolution of two independent wait-weight sequences. -/
theorem waitWeight_binomial_cross_sq_index_generating
    (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            waitWeight a g k * waitWeight b h (K + 2 - k)) =
      ((K : ℝ) + 2) *
        (a ^ 2 * b * x * (b + a * x) ^ (K + 1) +
          ((K : ℝ) + 1) * a ^ 3 * b * x ^ 2 * (b + a * x) ^ K -
          a ^ 2 * h * x * (h + a * x) ^ (K + 1) -
          ((K : ℝ) + 1) * a ^ 3 * h * x ^ 2 * (h + a * x) ^ K -
          g ^ 2 * b * x * (b + g * x) ^ (K + 1) -
          ((K : ℝ) + 1) * g ^ 3 * b * x ^ 2 * (b + g * x) ^ K +
          g ^ 2 * h * x * (h + g * x) ^ (K + 1) +
          ((K : ℝ) + 1) * g ^ 3 * h * x ^ 2 * (h + g * x) ^ K) := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 3),
            (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
              waitWeight a g k * waitWeight b h (K + 2 - k)) =
        ∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K + 2 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 3),
      (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K + 2 - k)) =
        (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            a ^ (k + 1) * b ^ (K + 2 - k + 1) -
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            a ^ (k + 1) * h ^ (K + 2 - k + 1) -
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            g ^ (k + 1) * b ^ (K + 2 - k + 1) +
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 * x ^ k *
            g ^ (k + 1) * h ^ (K + 2 - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K + 2 - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [binomial_sq_mul_pow_sum a b x K,
    binomial_sq_mul_pow_sum a h x K,
    binomial_sq_mul_pow_sum g b x K,
    binomial_sq_mul_pow_sum g h x K]
  ring

/-- Value of the second index-weighted cross-convolution transform at `x = 1`. -/
theorem waitWeight_binomial_cross_sq_index_sum (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 3),
          (Nat.choose (K + 2) k : ℝ) * (k : ℝ) ^ 2 *
            waitWeight a g k * waitWeight b h (K + 2 - k)) =
      ((K : ℝ) + 2) *
        (a ^ 2 * b * (b + a) ^ (K + 1) +
          ((K : ℝ) + 1) * a ^ 3 * b * (b + a) ^ K -
          a ^ 2 * h * (h + a) ^ (K + 1) -
          ((K : ℝ) + 1) * a ^ 3 * h * (h + a) ^ K -
          g ^ 2 * b * (b + g) ^ (K + 1) -
          ((K : ℝ) + 1) * g ^ 3 * b * (b + g) ^ K +
          g ^ 2 * h * (h + g) ^ (K + 1) +
          ((K : ℝ) + 1) * g ^ 3 * h * (h + g) ^ K) := by
  have h := waitWeight_binomial_cross_sq_index_generating a g b h 1 K
  simpa only [one_pow, mul_one] using h

end SafeAgents.TwoRates.WaitWeightSecondBinomialIndexMoments
