import Trial.Power.Axioms.WaitWeightSixthMoment

/-!
# Seventh-moment identities for wait weights

This file extends the merged moment development through order six.  The exact
seventh-moment identity is valid for all real rates, with no nonzero-denominator
hypothesis, and its diagonal form is the classical sum of seventh powers.
-/

namespace SafeAgents.TwoRates.WaitWeightSeventhMoment

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

/-- The exact seventh-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_seventhMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 7 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 7 * g ^ t * a ^ (K - t)) =
      g * (a ^ 6 + 120 * a ^ 5 * g + 1191 * a ^ 4 * g ^ 2 +
            2416 * a ^ 3 * g ^ 3 + 1191 * a ^ 2 * g ^ 4 +
            120 * a * g ^ 5 + g ^ 6) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 6 * (a - g) ^ 6 +
            (K : ℝ) ^ 5 *
              (6 * a ^ 6 - 29 * a ^ 5 * g + 55 * a ^ 4 * g ^ 2 -
                50 * a ^ 3 * g ^ 3 + 20 * a ^ 2 * g ^ 4 -
                a * g ^ 5 - g ^ 6) +
              (K : ℝ) ^ 4 *
                (15 * a ^ 6 - 34 * a ^ 5 * g - 13 * a ^ 4 * g ^ 2 +
                  92 * a ^ 3 * g ^ 3 - 83 * a ^ 2 * g ^ 4 +
                  22 * a * g ^ 5 + g ^ 6) +
                (K : ℝ) ^ 3 *
                  (20 * a ^ 6 + 69 * a ^ 5 * g - 267 * a ^ 4 * g ^ 2 +
                    188 * a ^ 3 * g ^ 3 + 48 * a ^ 2 * g ^ 4 -
                    57 * a * g ^ 5 - g ^ 6) +
                  (K : ℝ) ^ 2 *
                    (15 * a ^ 6 + 246 * a ^ 5 * g - 83 * a ^ 4 * g ^ 2 -
                      538 * a ^ 3 * g ^ 3 + 267 * a ^ 2 * g ^ 4 +
                      92 * a * g ^ 5 + g ^ 6) +
                    (K : ℝ) *
                      (6 * a ^ 6 + 279 * a ^ 5 * g + 923 * a ^ 4 * g ^ 2 -
                        302 * a ^ 3 * g ^ 3 - 792 * a ^ 2 * g ^ 4 -
                        113 * a * g ^ 5 - g ^ 6) +
                      (a ^ 6 + 120 * a ^ 5 * g + 1191 * a ^ 4 * g ^ 2 +
                        2416 * a ^ 3 * g ^ 3 + 1191 * a ^ 2 * g ^ 4 +
                        120 * a * g ^ 5 + g ^ 6)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 7 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 7 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 7 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 7 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 7 * g ^ (K + 1) := by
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
          (a - g) ^ 7 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 7 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 7 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 7 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the seventh moment is the classical sum of seventh
powers times `a ^ K`. -/
theorem waitWeight_seventhMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 7 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (3 * (K : ℝ) ^ 4 + 6 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 -
            4 * (K : ℝ) + 2) / 24) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 7) =
      (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (3 * (K : ℝ) ^ 4 + 6 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 -
            4 * (K : ℝ) + 2) / 24 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 7 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 7 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightSeventhMoment
