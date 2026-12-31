import Trial.Power.Axioms.WaitWeightThirdMoment
import Trial.Power.Axioms.WaitWeightSumConvolution

/-!
# Fourth- and fifth-moment identities and weighted cumulative sums for wait weights

This file extends the merged first-, second- and third-moment identities and
the cumulative-sum laws with:

* `waitWeight_fourthMoment` and `waitWeight_fifthMoment`: exact power-moment
  identities valid for all real rates without any denominator hypothesis;
* `waitWeight_fourthMoment_diag` and `waitWeight_fifthMoment_diag`: their
  diagonal closed forms in terms of the classical sums of fourth and fifth
  powers;
* `waitWeight_weighted_sum_eq`: the exact index-weighted cumulative-sum law
  obtained from the finite generating identity at `x = 1`;
* `waitWeight_weighted_sum_closed`: its denominator-free closed form after
  eliminating the unweighted wait-weight sum.
-/

namespace SafeAgents.TwoRates.WaitWeightFourthMoment

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightSumConvolution

/-! ## Fourth moment -/

/-- The exact fourth-moment identity for wait weights: the `t^4`-weighted sum
is controlled by `waitWeight a g K` and the top power `g ^ (K + 1)`. No
nonzero-denominator hypothesis is needed. -/
theorem waitWeight_fourthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 4 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 4 * g ^ t * a ^ (K - t)) =
      g * (a + g) * (a ^ 2 + 10 * a * g + g ^ 2) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 3 * (a - g) ^ 3 +
            (K : ℝ) ^ 2 * (3 * a ^ 3 - 5 * a ^ 2 * g + a * g ^ 2 + g ^ 3) +
              (K : ℝ) * (3 * a ^ 3 + 5 * a ^ 2 * g - 7 * a * g ^ 2 - g ^ 3) +
                (a ^ 3 + 11 * a ^ 2 * g + 11 * a * g ^ 2 + g ^ 3)) := by
  induction K with
  | zero =>
      simp [waitWeight]
      ring
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 4 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 4 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 4 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 4 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 4 * g ^ (K + 1) := by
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
          (a - g) ^ 4 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 4 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 4 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 4 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the fourth moment is the classical sum of fourth
powers times `a ^ K`. -/
theorem waitWeight_fourthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 4 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 2 + 3 * (K : ℝ) - 1) / 30) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 4) =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (3 * (K : ℝ) ^ 2 + 3 * (K : ℝ) - 1) / 30 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 4 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 4 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Fifth moment -/

/-- The exact fifth-moment identity for wait weights, valid for all real
rates without any denominator hypothesis. -/
theorem waitWeight_fifthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 5 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 5 * g ^ t * a ^ (K - t)) =
      g * (a ^ 4 + 26 * a ^ 3 * g + 66 * a ^ 2 * g ^ 2 +
            26 * a * g ^ 3 + g ^ 4) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 4 * (a - g) ^ 4 +
            (K : ℝ) ^ 3 *
              (4 * a ^ 4 - 11 * a ^ 3 * g + 9 * a ^ 2 * g ^ 2 -
                a * g ^ 3 - g ^ 4) +
              (K : ℝ) ^ 2 *
                (6 * a ^ 4 + a ^ 3 * g - 19 * a ^ 2 * g ^ 2 +
                  11 * a * g ^ 3 + g ^ 4) +
                (K : ℝ) *
                  (4 * a ^ 4 + 29 * a ^ 3 * g - 11 * a ^ 2 * g ^ 2 -
                    21 * a * g ^ 3 - g ^ 4) +
                  (a ^ 4 + 26 * a ^ 3 * g + 66 * a ^ 2 * g ^ 2 +
                    26 * a * g ^ 3 + g ^ 4)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 5 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 5 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 5 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 5 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 5 * g ^ (K + 1) := by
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
          (a - g) ^ 5 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 5 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 5 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 5 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the fifth moment is the classical sum of fifth
powers times `a ^ K`. -/
theorem waitWeight_fifthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 5 * a ^ t * a ^ (K - t)) =
      (((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) - 1)) / 12) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 5) =
      (((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 2 + 2 * (K : ℝ) - 1)) / 12) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 5 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 5 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Index-weighted cumulative sums -/

/-- The index-weighted cumulative-sum law, obtained by differentiating the
finite generating identity at `x = 1`. -/
theorem waitWeight_weighted_sum_eq (a g : ℝ) (N : ℕ) :
    (1 - a) * (1 - g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * waitWeight a g K) =
      -((N : ℝ) + 1) * waitWeight a g (N + 1) +
        a * g * ((N : ℝ) + 2) * waitWeight a g N +
          (a + g - 2 * a * g) *
            (∑ K ∈ Finset.range (N + 1), waitWeight a g K) := by
  induction N with
  | zero =>
      simp [waitWeight, Finset.sum_range_succ]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ (fun K => (K : ℝ) * waitWeight a g K) (N + 1),
          Finset.sum_range_succ (fun K => waitWeight a g K) (N + 1)]
      rw [mul_add, ih]
      have hrec : waitWeight a g (N + 1 + 1) =
          (a + g) * waitWeight a g (N + 1) - a * g * waitWeight a g N := by
        simpa only [show N + 1 + 1 = N + 2 by omega] using waitWeight_succ_succ a g N
      rw [hrec]
      push_cast
      ring

/-- Fully closed denominator-free form of the index-weighted cumulative sum,
with the unweighted wait-weight sum eliminated by `waitWeight_sum_eq`. -/
theorem waitWeight_weighted_sum_closed (a g : ℝ) (N : ℕ) :
    (1 - a) ^ 2 * (1 - g) ^ 2 *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * waitWeight a g K) =
      (1 - a) * (1 - g) *
          (-((N : ℝ) + 1) * waitWeight a g (N + 1) +
            a * g * ((N : ℝ) + 2) * waitWeight a g N) +
        (a + g - 2 * a * g) *
          (1 - waitWeight a g (N + 1) + a * g * waitWeight a g N) := by
  have h := waitWeight_weighted_sum_eq a g N
  have hs := waitWeight_sum_eq a g N
  have hP : (1 - a) * (1 - g) *
      ((1 - a) * (1 - g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * waitWeight a g K)) =
      (1 - a) * (1 - g) *
        (-((N : ℝ) + 1) * waitWeight a g (N + 1) +
          a * g * ((N : ℝ) + 2) * waitWeight a g N +
            (a + g - 2 * a * g) *
              (∑ K ∈ Finset.range (N + 1), waitWeight a g K)) := by
    rw [h]
  calc
    (1 - a) ^ 2 * (1 - g) ^ 2 *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) * waitWeight a g K) =
        (1 - a) * (1 - g) *
          ((1 - a) * (1 - g) *
            (∑ K ∈ Finset.range (N + 1),
              (K : ℝ) * waitWeight a g K)) := by ring
    _ = (1 - a) * (1 - g) *
          (-((N : ℝ) + 1) * waitWeight a g (N + 1) +
            a * g * ((N : ℝ) + 2) * waitWeight a g N +
              (a + g - 2 * a * g) *
                (∑ K ∈ Finset.range (N + 1), waitWeight a g K)) := hP
    _ = (1 - a) * (1 - g) *
          (-((N : ℝ) + 1) * waitWeight a g (N + 1) +
            a * g * ((N : ℝ) + 2) * waitWeight a g N) +
        (a + g - 2 * a * g) *
          (1 - waitWeight a g (N + 1) + a * g * waitWeight a g N) := by
      rw [mul_add]
      congr 1
      have hrew : (1 - a) * (1 - g) * ((a + g - 2 * a * g) *
          (∑ K ∈ Finset.range (N + 1), waitWeight a g K)) =
          (a + g - 2 * a * g) *
            ((1 - a) * (1 - g) *
              (∑ K ∈ Finset.range (N + 1), waitWeight a g K)) := by ring
      rw [hrew, hs]

/-- The second index-weighted cumulative-sum law. The right-hand side keeps
the unweighted and first-weighted sums; its derivation is the second
derivative of the finite generating identity at `x = 1`. -/
theorem waitWeight_weighted_sq_sum_eq (a g : ℝ) (N : ℕ) :
    (1 - a) * (1 - g) *
        (∑ K ∈ Finset.range (N + 1),
          (K : ℝ) ^ 2 * waitWeight a g K) =
      -((N : ℝ) + 1) * (N : ℝ) * waitWeight a g (N + 1) +
        a * g * (((N : ℝ) + 2) * ((N : ℝ) + 1)) * waitWeight a g N +
          (1 + a + g - 3 * a * g) *
            (∑ K ∈ Finset.range (N + 1),
              (K : ℝ) * waitWeight a g K) -
            2 * a * g *
              (∑ K ∈ Finset.range (N + 1), waitWeight a g K) := by
  induction N with
  | zero =>
      simp [waitWeight, Finset.sum_range_succ]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ (fun K => (K : ℝ) ^ 2 * waitWeight a g K) (N + 1),
          Finset.sum_range_succ (fun K => (K : ℝ) * waitWeight a g K) (N + 1),
          Finset.sum_range_succ (fun K => waitWeight a g K) (N + 1)]
      rw [mul_add, ih]
      have hrec : waitWeight a g (N + 1 + 1) =
          (a + g) * waitWeight a g (N + 1) - a * g * waitWeight a g N := by
        simpa only [show N + 1 + 1 = N + 2 by omega] using waitWeight_succ_succ a g N
      rw [hrec]
      push_cast
      ring

end SafeAgents.TwoRates.WaitWeightFourthMoment
