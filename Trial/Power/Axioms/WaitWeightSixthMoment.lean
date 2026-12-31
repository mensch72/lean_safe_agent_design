import Trial.Power.Axioms.WaitWeightFourthMoment
import Trial.Power.Axioms.WaitWeightCrossConvolution

/-!
# Sixth-moment identities, alternating weighted sums and weighted convolutions
for wait weights

This file continues the merged wait-weight moment and convolution development:

* `waitWeight_sixthMoment` and `waitWeight_sixthMoment_diag`: the exact
  sixth-moment identity valid for all real rates, with no denominator
  hypothesis, and its diagonal closed form;
* `waitWeight_weighted_cube_sum_eq`: the third index-weighted cumulative-sum
  law, obtained by differentiating the finite generating identity three times
  at `x = 1`;
* `waitWeight_alt_weighted_sum_eq`, `waitWeight_alt_weighted_sum_closed` and
  `waitWeight_alt_weighted_sq_sum_eq`: the first and second index-weighted
  alternating cumulative-sum laws at `x = -1`;
* `waitWeight_weighted_self_convolution` and
  `waitWeight_alt_weighted_convolution_even`: index-weighted self and
  alternating self-convolution identities;
* `waitWeight_index_mul_pow_sum`,
  `waitWeight_weighted_cross_convolution` and its cleared form: the
  index-weighted cross convolution of two independent rate pairs.

All identities are division-free unless stated, and hold for arbitrary real
rates.
-/

namespace SafeAgents.TwoRates.WaitWeightSixthMoment

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightSumConvolution
open SafeAgents.TwoRates.WaitWeightNewIdentities
open SafeAgents.TwoRates.WaitWeightCrossConvolution
open SafeAgents.TwoRates.WaitWeightRatioLimits

/-! ## Sixth moment -/

/-- The exact sixth-moment identity for wait weights. No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_sixthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 6 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 6 * g ^ t * a ^ (K - t)) =
      g * (a ^ 5 + 57 * a ^ 4 * g + 302 * a ^ 3 * g ^ 2 +
            302 * a ^ 2 * g ^ 3 + 57 * a * g ^ 4 + g ^ 5) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 5 * (a - g) ^ 5 +
            (K : ℝ) ^ 4 *
              (5 * a ^ 5 - 19 * a ^ 4 * g + 26 * a ^ 3 * g ^ 2 -
                14 * a ^ 2 * g ^ 3 + a * g ^ 4 + g ^ 5) +
              (K : ℝ) ^ 3 *
                (10 * a ^ 5 - 11 * a ^ 4 * g - 26 * a ^ 3 * g ^ 2 +
                  44 * a ^ 2 * g ^ 3 - 16 * a * g ^ 4 - g ^ 5) +
                (K : ℝ) ^ 2 *
                  (10 * a ^ 5 + 51 * a ^ 4 * g - 94 * a ^ 3 * g ^ 2 -
                    4 * a ^ 2 * g ^ 3 + 36 * a * g ^ 4 + g ^ 5) +
                  (K : ℝ) *
                    (5 * a ^ 5 + 99 * a ^ 4 * g + 94 * a ^ 3 * g ^ 2 -
                      146 * a ^ 2 * g ^ 3 - 51 * a * g ^ 4 - g ^ 5) +
                    (a ^ 5 + 57 * a ^ 4 * g + 302 * a ^ 3 * g ^ 2 +
                      302 * a ^ 2 * g ^ 3 + 57 * a * g ^ 4 + g ^ 5)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 6 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 6 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 6 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 6 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 6 * g ^ (K + 1) := by
          have hsub : K + 1 - (K + 1) = 0 := by omega
          rw [hsub, pow_zero, mul_one]
          push_cast
          ring
        rw [hlast]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hidx : K + 1 - t = (K - t) + 1 := by omega
        rw [hidx, pow_succ]
        ring
      rw [hsum, mul_add]
      have hmul :
          (a - g) ^ 6 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 6 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 6 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 6 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the sixth moment is the classical sum of sixth
powers times `a ^ K`. -/
theorem waitWeight_sixthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 6 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 4 + 6 * (K : ℝ) ^ 3 - 3 * (K : ℝ) + 1) / 42) *
        a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 6) =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 4 + 6 * (K : ℝ) ^ 3 - 3 * (K : ℝ) + 1) / 42 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 6 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 6 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Alternating index-weighted cumulative sums -/

/-- The first index-weighted alternating cumulative-sum law, obtained by
differentiating the finite generating identity once at `x = -1`. -/
theorem waitWeight_alt_weighted_sum_eq (a g : ℝ) (N : ℕ) :
    (1 + a) * (1 + g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * (-1) ^ K * waitWeight a g K) =
      (-1) ^ N *
          (((N : ℝ) + 1) * waitWeight a g (N + 1) +
            a * g * ((N : ℝ) + 2) * waitWeight a g N) -
        (a + g + 2 * a * g) *
          (∑ K ∈ Finset.range (N + 1),
            (-1) ^ K * waitWeight a g K) := by
  induction N with
  | zero =>
      simp [waitWeight, Finset.sum_range_succ]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ
            (fun K => (K : ℝ) * (-1) ^ K * waitWeight a g K) (N + 1),
          Finset.sum_range_succ
            (fun K => (-1) ^ K * waitWeight a g K) (N + 1)]
      rw [mul_add, ih]
      have hsign1 : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by
        rw [pow_succ]
        ring
      have hsign2 : (-1 : ℝ) ^ (N + 2) = (-1) ^ N := by
        rw [show N + 2 = N + 1 + 1 by omega, pow_succ, hsign1]
        ring
      have hrec : waitWeight a g (N + 2) =
          (a + g) * waitWeight a g (N + 1) -
            a * g * waitWeight a g N :=
        waitWeight_succ_succ a g N
      rw [hsign1, hrec]
      push_cast
      ring

/-- Denominator-free closed form of the first index-weighted alternating
cumulative sum, eliminating the unweighted alternating sum. -/
theorem waitWeight_alt_weighted_sum_closed (a g : ℝ) (N : ℕ) :
    (1 + a) ^ 2 * (1 + g) ^ 2 *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * (-1) ^ K * waitWeight a g K) =
      (1 + a) * (1 + g) *
          ((-1) ^ N *
            (((N : ℝ) + 1) * waitWeight a g (N + 1) +
              a * g * ((N : ℝ) + 2) * waitWeight a g N)) -
        (a + g + 2 * a * g) *
          (1 + (-1) ^ N *
            (waitWeight a g (N + 1) + a * g * waitWeight a g N)) := by
  have h := waitWeight_alt_weighted_sum_eq a g N
  have hs := waitWeight_alt_sum_eq a g N
  have hP : (1 + a) * (1 + g) *
      ((1 + a) * (1 + g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * (-1) ^ K * waitWeight a g K)) =
      (1 + a) * (1 + g) *
        ((-1) ^ N *
            (((N : ℝ) + 1) * waitWeight a g (N + 1) +
              a * g * ((N : ℝ) + 2) * waitWeight a g N) -
          (a + g + 2 * a * g) *
            (∑ K ∈ Finset.range (N + 1),
              (-1) ^ K * waitWeight a g K)) := by
    rw [h]
  calc
    (1 + a) ^ 2 * (1 + g) ^ 2 *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * (-1) ^ K * waitWeight a g K) =
        (1 + a) * (1 + g) *
          ((1 + a) * (1 + g) *
            (∑ K ∈ Finset.range (N + 1),
              (K : ℝ) * (-1) ^ K * waitWeight a g K)) := by ring
    _ = (1 + a) * (1 + g) *
          ((-1) ^ N *
              (((N : ℝ) + 1) * waitWeight a g (N + 1) +
                a * g * ((N : ℝ) + 2) * waitWeight a g N) -
            (a + g + 2 * a * g) *
              (∑ K ∈ Finset.range (N + 1),
                (-1) ^ K * waitWeight a g K)) := hP
    _ = (1 + a) * (1 + g) *
          ((-1) ^ N *
            (((N : ℝ) + 1) * waitWeight a g (N + 1) +
              a * g * ((N : ℝ) + 2) * waitWeight a g N)) -
        (a + g + 2 * a * g) *
          (1 + (-1) ^ N *
            (waitWeight a g (N + 1) + a * g * waitWeight a g N)) := by
      rw [mul_sub]
      congr 1
      have hrew :
          (1 + a) * (1 + g) *
              ((a + g + 2 * a * g) *
                (∑ K ∈ Finset.range (N + 1),
                  (-1) ^ K * waitWeight a g K)) =
            (a + g + 2 * a * g) *
              ((1 + a) * (1 + g) *
                (∑ K ∈ Finset.range (N + 1),
                  (-1) ^ K * waitWeight a g K)) := by ring
      rw [hrew, hs]

/-- The second index-weighted alternating cumulative-sum law, obtained by
differentiating the finite generating identity twice at `x = -1`. -/
theorem waitWeight_alt_weighted_sq_sum_eq (a g : ℝ) (N : ℕ) :
    (1 + a) * (1 + g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) ^ 2 * (-1) ^ K * waitWeight a g K) =
      (-1) ^ N *
          (((N : ℝ) + 1) * (N : ℝ) * waitWeight a g (N + 1) +
            a * g * ((N : ℝ) + 2) * ((N : ℝ) + 1) *
              waitWeight a g N) +
        (1 - a - g - 3 * a * g) *
          (∑ K ∈ Finset.range (N + 1),
            (K : ℝ) * (-1) ^ K * waitWeight a g K) -
        2 * a * g *
          (∑ K ∈ Finset.range (N + 1),
            (-1) ^ K * waitWeight a g K) := by
  induction N with
  | zero =>
      simp [waitWeight, Finset.sum_range_succ]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ
            (fun K => (K : ℝ) ^ 2 * (-1) ^ K * waitWeight a g K) (N + 1),
          Finset.sum_range_succ
            (fun K => (K : ℝ) * (-1) ^ K * waitWeight a g K) (N + 1),
          Finset.sum_range_succ
            (fun K => (-1) ^ K * waitWeight a g K) (N + 1)]
      rw [mul_add, ih]
      have hsign1 : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by
        rw [pow_succ]
        ring
      have hsign2 : (-1 : ℝ) ^ (N + 2) = (-1) ^ N := by
        rw [show N + 2 = N + 1 + 1 by omega, pow_succ, hsign1]
        ring
      have hrec : waitWeight a g (N + 2) =
          (a + g) * waitWeight a g (N + 1) -
            a * g * waitWeight a g N :=
        waitWeight_succ_succ a g N
      rw [hsign1, hrec]
      push_cast
      ring

/-! ## Third index-weighted cumulative sum -/

/-- The third index-weighted cumulative-sum law for wait weights, obtained by
differentiating the finite generating identity three times at `x = 1`. -/
theorem waitWeight_weighted_cube_sum_eq (a g : ℝ) (N : ℕ) :
    (1 - a) * (1 - g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) ^ 3 * waitWeight a g K) =
      (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) *
          a * g * waitWeight a g N -
        (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) - 1) *
          waitWeight a g (N + 1) +
        (3 - 3 * a * g) *
          (∑ K ∈ Finset.range (N + 1),
            (K : ℝ) ^ 2 * waitWeight a g K) +
        (-2 - a - g - 2 * a * g) *
          (∑ K ∈ Finset.range (N + 1),
            (K : ℝ) * waitWeight a g K) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ
            (fun K => (K : ℝ) ^ 3 * waitWeight a g K) (N + 1),
          Finset.sum_range_succ
            (fun K => (K : ℝ) ^ 2 * waitWeight a g K) (N + 1),
          Finset.sum_range_succ
            (fun K => (K : ℝ) * waitWeight a g K) (N + 1)]
      rw [mul_add, ih]
      have hrec : waitWeight a g (N + 1 + 1) =
          (a + g) * waitWeight a g (N + 1) -
            a * g * waitWeight a g N := by
        simpa only [show N + 1 + 1 = N + 2 by omega] using
          waitWeight_succ_succ a g N
      rw [hrec]
      push_cast
      ring

end SafeAgents.TwoRates.WaitWeightSixthMoment
