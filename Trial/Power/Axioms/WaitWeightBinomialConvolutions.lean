import Trial.Power.Axioms.WaitWeightRatioLimits

/-!
# Binomial generating transforms and binomial convolutions of wait weights

This file proves all-order (every horizon `K` and arbitrary scalar `x`)
binomial generating identities for wait weights, extending the merged
unweighted convolution laws to the binomial-weighted setting.

* `waitWeight_binomial_generating`: the binomial generating transform of a
  single wait-weight sequence;
* `waitWeight_binomial_sum` and `waitWeight_alt_binomial_sum`: its values at
  `x = 1` and `x = -1`;
* `waitWeight_binomial_cross_generating`: the binomial cross-convolution of
  two independent rate pairs with weight `x^k`;
* `waitWeight_binomial_cross_convolution` and
  `waitWeight_alt_binomial_cross_convolution`: the `x = 1` and `x = -1`
  specialisations;
* `waitWeight_binomial_self_convolution`: the self-convolution specialisation.

All identities are division-free and hold for arbitrary real rates.
-/

namespace SafeAgents.TwoRates.WaitWeightBinomialConvolutions

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-- Binomial generating transform of a single wait-weight sequence. -/
theorem waitWeight_binomial_generating (a g x : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * waitWeight a g k) =
      a * (1 + a * x) ^ K - g * (1 + g * x) ^ K := by
  have hmul :
      (a - g) *
          (∑ k ∈ Finset.range (K + 1),
            (Nat.choose K k : ℝ) * x ^ k * waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k *
            (a ^ (k + 1) - g ^ (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      (a - g) * ((Nat.choose K k : ℝ) * x ^ k * waitWeight a g k) =
          (Nat.choose K k : ℝ) * x ^ k *
            ((a - g) * waitWeight a g k) := by ring
      _ = (Nat.choose K k : ℝ) * x ^ k *
            (a ^ (k + 1) - g ^ (k + 1)) := by rw [waitWeight_mul_sub]
  rw [hmul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hA :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1)) =
        a * (1 + a * x) ^ K := by
    have hadd := add_pow (a * x) 1 K
    simp only [one_pow, mul_one] at hadd
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1)) =
          a * (∑ k ∈ Finset.range (K + 1),
            (a * x) ^ k * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ]
        ring
      _ = a * (a * x + 1) ^ K := by rw [hadd]
      _ = a * (1 + a * x) ^ K := by rw [add_comm (a * x) 1]
  have hG :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1)) =
        g * (1 + g * x) ^ K := by
    have hadd := add_pow (g * x) 1 K
    simp only [one_pow, mul_one] at hadd
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1)) =
          g * (∑ k ∈ Finset.range (K + 1),
            (g * x) ^ k * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ]
        ring
      _ = g * (g * x + 1) ^ K := by rw [hadd]
      _ = g * (1 + g * x) ^ K := by rw [add_comm (g * x) 1]
  rw [hA, hG]

/-- Value of the binomial generating transform at `x = 1`. -/
theorem waitWeight_binomial_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * waitWeight a g k) =
      a * (1 + a) ^ K - g * (1 + g) ^ K := by
  have h := waitWeight_binomial_generating a g 1 K
  simpa only [one_pow, mul_one] using h

/-- Value of the binomial generating transform at `x = -1` (alternating). -/
theorem waitWeight_alt_binomial_sum (a g : ℝ) (K : ℕ) :
    (a - g) *
        (∑ k ∈ Finset.range (K + 1),
          (-1) ^ k * (Nat.choose K k : ℝ) * waitWeight a g k) =
      a * (1 - a) ^ K - g * (1 - g) ^ K := by
  have h := waitWeight_binomial_generating a g (-1) K
  have hpow : ∀ k : ℕ, (-1 : ℝ) ^ k * (Nat.choose K k : ℝ) = 
      (Nat.choose K k : ℝ) * (-1) ^ k := by intro k; ring
  have hsum :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * (-1) ^ k * waitWeight a g k) =
        ∑ k ∈ Finset.range (K + 1),
          (-1) ^ k * (Nat.choose K k : ℝ) * waitWeight a g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum] at h
  have h1 : 1 + a * (-1) = 1 - a := by ring
  have h2 : 1 + g * (-1) = 1 - g := by ring
  rw [h1, h2] at h
  exact h


/-- Binomial cross-generating transform of two independent wait-weight
sequences, with index weight `x ^ k`. -/
theorem waitWeight_binomial_cross_generating (a g b h x : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k *
            waitWeight a g k * waitWeight b h (K - k)) =
      a * b * (b + a * x) ^ K -
        a * h * (h + a * x) ^ K -
        g * b * (b + g * x) ^ K +
        g * h * (h + g * x) ^ K := by
  have hmul :
      (a - g) * (b - h) *
          (∑ k ∈ Finset.range (K + 1),
            (Nat.choose K k : ℝ) * x ^ k *
              waitWeight a g k * waitWeight b h (K - k)) =
        ∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k *
            ((a - g) * waitWeight a g k) *
            ((b - h) * waitWeight b h (K - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (Nat.choose K k : ℝ) * x ^ k *
          ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K - k)) =
        (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * b ^ (K - k + 1) -
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * h ^ (K - k + 1) -
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * b ^ (K - k + 1) +
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * h ^ (K - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K - k)]
    ring
  rw [hmul, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hAB :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * b ^ (K - k + 1)) =
        a * b * (b + a * x) ^ K := by
    have hadd := add_pow (a * x) b K
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * b ^ (K - k + 1)) =
          a * b * (∑ k ∈ Finset.range (K + 1),
            (a * x) ^ k * b ^ (K - k) * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ a k, pow_succ b (K - k)]
        ring
      _ = a * b * (a * x + b) ^ K := by rw [hadd]
      _ = a * b * (b + a * x) ^ K := by rw [add_comm (a * x) b]
  have hAH :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * h ^ (K - k + 1)) =
        a * h * (h + a * x) ^ K := by
    have hadd := add_pow (a * x) h K
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * a ^ (k + 1) * h ^ (K - k + 1)) =
          a * h * (∑ k ∈ Finset.range (K + 1),
            (a * x) ^ k * h ^ (K - k) * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ a k, pow_succ h (K - k)]
        ring
      _ = a * h * (a * x + h) ^ K := by rw [hadd]
      _ = a * h * (h + a * x) ^ K := by rw [add_comm (a * x) h]
  have hGB :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * b ^ (K - k + 1)) =
        g * b * (b + g * x) ^ K := by
    have hadd := add_pow (g * x) b K
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * b ^ (K - k + 1)) =
          g * b * (∑ k ∈ Finset.range (K + 1),
            (g * x) ^ k * b ^ (K - k) * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ g k, pow_succ b (K - k)]
        ring
      _ = g * b * (g * x + b) ^ K := by rw [hadd]
      _ = g * b * (b + g * x) ^ K := by rw [add_comm (g * x) b]
  have hGH :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * h ^ (K - k + 1)) =
        g * h * (h + g * x) ^ K := by
    have hadd := add_pow (g * x) h K
    calc
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k * g ^ (k + 1) * h ^ (K - k + 1)) =
          g * h * (∑ k ∈ Finset.range (K + 1),
            (g * x) ^ k * h ^ (K - k) * (Nat.choose K k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, pow_succ g k, pow_succ h (K - k)]
        ring
      _ = g * h * (g * x + h) ^ K := by rw [hadd]
      _ = g * h * (h + g * x) ^ K := by rw [add_comm (g * x) h]
  rw [hAB, hAH, hGB, hGH]

/-- Binomial cross-convolution of wait weights at `x = 1`. -/
theorem waitWeight_binomial_cross_convolution (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * waitWeight a g k * waitWeight b h (K - k)) =
      a * b * (a + b) ^ K -
        a * h * (a + h) ^ K -
        g * b * (g + b) ^ K +
        g * h * (g + h) ^ K := by
  have hgen := waitWeight_binomial_cross_generating a g b h 1 K
  simpa only [one_pow, mul_one, add_comm] using hgen

/-- Alternating binomial cross-convolution of wait weights at `x = -1`. -/
theorem waitWeight_alt_binomial_cross_convolution (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ Finset.range (K + 1),
          (-1) ^ k * (Nat.choose K k : ℝ) *
            waitWeight a g k * waitWeight b h (K - k)) =
      a * b * (b - a) ^ K -
        a * h * (h - a) ^ K -
        g * b * (b - g) ^ K +
        g * h * (h - g) ^ K := by
  have hgen := waitWeight_binomial_cross_generating a g b h (-1) K
  have hsum :
      (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * (-1) ^ k *
            waitWeight a g k * waitWeight b h (K - k)) =
        ∑ k ∈ Finset.range (K + 1),
          (-1) ^ k * (Nat.choose K k : ℝ) *
            waitWeight a g k * waitWeight b h (K - k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum] at hgen
  have hb : b + a * (-1) = b - a := by ring
  have hh : h + a * (-1) = h - a := by ring
  have hg : b + g * (-1) = b - g := by ring
  have hgh : h + g * (-1) = h - g := by ring
  rw [hb, hh, hg, hgh] at hgen
  exact hgen

/-- Binomial self-convolution of a single wait-weight sequence. -/
theorem waitWeight_binomial_self_convolution (a g x : ℝ) (K : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) * x ^ k *
            waitWeight a g k * waitWeight a g (K - k)) =
      a ^ 2 * (a + a * x) ^ K -
        a * g * (g + a * x) ^ K -
        g * a * (a + g * x) ^ K +
        g ^ 2 * (g + g * x) ^ K := by
  have hgen := waitWeight_binomial_cross_generating a g a g x K
  simpa only [sq] using hgen

/-- Binomial self-convolution at `x = 1`. -/
theorem waitWeight_binomial_self_convolution_one (a g : ℝ) (K : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) *
            waitWeight a g k * waitWeight a g (K - k)) =
      a ^ 2 * (2 * a) ^ K - 2 * a * g * (a + g) ^ K +
        g ^ 2 * (2 * g) ^ K := by
  have hgen := waitWeight_binomial_self_convolution a g 1 K
  have h1 : a + a * 1 = 2 * a := by ring
  have h2 : a + g * 1 = a + g := by ring
  have h3 : g + a * 1 = a + g := by ring
  have h4 : g + g * 1 = 2 * g := by ring
  rw [h1, h2, h3, h4] at hgen
  calc
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (Nat.choose K k : ℝ) *
            waitWeight a g k * waitWeight a g (K - k)) =
        a ^ 2 * (2 * a) ^ K - a * g * (a + g) ^ K -
          g * a * (a + g) ^ K + g ^ 2 * (2 * g) ^ K := by
      simpa only [one_pow, mul_one] using hgen
    _ = a ^ 2 * (2 * a) ^ K - 2 * a * g * (a + g) ^ K +
          g ^ 2 * (2 * g) ^ K := by ring


/-! ## All-order moment definitions and binomial moment transform -/

/-- The `n`-th power moment of the wait-weight distribution on the horizon `K`. -/
noncomputable def waitWeightPowerMoment (a g : ℝ) (K n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ n * g ^ t * a ^ (K - t)

/-- The `j`-th binomial (falling-factorial) moment of the wait-weight
distribution on the horizon `K`. -/
noncomputable def waitWeightBinomialMoment (a g : ℝ) (K j : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (K + 1),
    (Nat.choose t j : ℝ) * g ^ t * a ^ (K - t)

/-- Zeroth power moment is the wait weight itself. -/
theorem waitWeightPowerMoment_zero (a g : ℝ) (K : ℕ) :
    waitWeightPowerMoment a g K 0 = waitWeight a g K := by
  simp [waitWeightPowerMoment, waitWeight]

/-- All-order horizon recurrence for power moments of wait weights. -/
theorem waitWeightPowerMoment_succ (a g : ℝ) (K n : ℕ) :
    waitWeightPowerMoment a g (K + 1) n =
      a * waitWeightPowerMoment a g K n +
        ((K + 1 : ℕ) : ℝ) ^ n * g ^ (K + 1) := by
  rw [waitWeightPowerMoment, waitWeightPowerMoment]
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : K + 1 - (K + 1) = 0 := by omega
  rw [hlast, pow_zero, mul_one]
  have hsum :
      (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ n * g ^ t * a ^ (K + 1 - t)) =
        ∑ t ∈ Finset.range (K + 1),
          a * ((t : ℝ) ^ n * g ^ t * a ^ (K - t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub : K + 1 - t = (K - t) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hsum]

/-- Zeroth binomial moment is the wait weight itself. -/
theorem waitWeightBinomialMoment_zero (a g : ℝ) (K : ℕ) :
    waitWeightBinomialMoment a g K 0 = waitWeight a g K := by
  simp [waitWeightBinomialMoment, waitWeight]

/-- All-order binomial generating identity: shifting the second rate by the
factor `1 + x` expands in the binomial moments. -/
theorem waitWeight_shift_eq_binomialMoment (a g x : ℝ) (K : ℕ) :
    waitWeight a (g * (1 + x)) K =
      ∑ j ∈ Finset.range (K + 1),
        x ^ j * waitWeightBinomialMoment a g K j := by
  have hinner : ∀ t ≤ K,
      (∑ j ∈ Finset.range (t + 1),
          x ^ j * ((Nat.choose t j : ℝ) * g ^ t * a ^ (K - t))) =
        ∑ j ∈ Finset.range (K + 1),
          x ^ j * ((Nat.choose t j : ℝ) * g ^ t * a ^ (K - t)) := by
    intro t ht
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hjnot
      simp only [Finset.mem_range] at hj hjnot
      have hjt : t < j := by omega
      rw [Nat.choose_eq_zero_of_lt hjt]
      simp
  calc
    waitWeight a (g * (1 + x)) K =
        ∑ t ∈ Finset.range (K + 1),
          g ^ t * (1 + x) ^ t * a ^ (K - t) := by
      rw [waitWeight]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow]
    _ = ∑ t ∈ Finset.range (K + 1),
          ∑ j ∈ Finset.range (t + 1),
            x ^ j * ((Nat.choose t j : ℝ) * g ^ t * a ^ (K - t)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hadd := add_pow x 1 t
      simp only [one_pow, mul_one] at hadd
      rw [add_comm x 1] at hadd
      rw [hadd, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ t ∈ Finset.range (K + 1),
          ∑ j ∈ Finset.range (K + 1),
            x ^ j * ((Nat.choose t j : ℝ) * g ^ t * a ^ (K - t)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact hinner t htle
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ t ∈ Finset.range (K + 1),
            x ^ j * ((Nat.choose t j : ℝ) * g ^ t * a ^ (K - t)) := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (K + 1),
          x ^ j * waitWeightBinomialMoment a g K j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [waitWeightBinomialMoment, Finset.mul_sum]


/-- Shifting the second rate to its double is the sum of all binomial moments. -/
theorem waitWeight_double_rate_eq_sum_binomialMoment (a g : ℝ) (K : ℕ) :
    waitWeight a (2 * g) K =
      ∑ j ∈ Finset.range (K + 1), waitWeightBinomialMoment a g K j := by
  have hgen := waitWeight_shift_eq_binomialMoment a g 1 K
  have hmul : g * (1 + 1) = 2 * g := by ring
  rw [hmul] at hgen
  simpa only [one_pow, one_mul] using hgen

/-- Wait weight with zero second rate. -/
theorem waitWeight_zero_rate (a : ℝ) (K : ℕ) :
    waitWeight a 0 K = a ^ K := by
  induction K with
  | zero => simp [waitWeight_zero]
  | succ K ih =>
      rw [waitWeight_succ, ih]
      simp only [pow_succ]
      have h0 : (0 : ℝ) ^ (K + 1) = 0 :=
        zero_pow (Nat.succ_ne_zero K)
      rw [mul_zero, add_zero]
      ring

/-- Alternating sum of all binomial moments equals `a ^ K`. -/
theorem waitWeight_alt_binomialMoment_sum (a g : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1),
        (-1) ^ j * waitWeightBinomialMoment a g K j) = a ^ K := by
  have hgen := waitWeight_shift_eq_binomialMoment a g (-1) K
  have hz : g * (1 + (-1)) = 0 := by ring
  rw [hz] at hgen
  rw [← hgen, waitWeight_zero_rate]

end SafeAgents.TwoRates.WaitWeightBinomialConvolutions
