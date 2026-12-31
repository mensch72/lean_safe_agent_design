import Trial.Power.Axioms.WaitWeightEighthMomentAndWeightedConvolutions

/-!
# Ninth-moment identities for wait weights

This file extends the merged moment development through order eight.  The exact
ninth-moment identity is valid for all real rates, with no nonzero-denominator
hypothesis, and its diagonal form is the classical sum of ninth powers.
-/

namespace SafeAgents.TwoRates.WaitWeightNinthMoment

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

set_option maxHeartbeats 1600000 in
/-- The exact ninth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_ninthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 9 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 9 * g ^ t * a ^ (K - t)) =
      g * (a ^ 8 + 502 * a ^ 7 * g + 14608 * a ^ 6 * g ^ 2 + 88234 * a ^ 5 * g ^ 3 + 156190 * a ^ 4 * g ^ 4 + 88234 * a ^ 3 * g ^ 5 + 14608 * a ^ 2 * g ^ 6 + 502 * a * g ^ 7 + g ^ 8) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          (                        ((K : ℝ) ^ 8 * ((a - g) ^ 8)) +
                        ((K : ℝ) ^ 7 * (8 * a ^ 8 - 55 * a ^ 7 * g + 161 * a ^ 6 * g ^ 2 - 259 * a ^ 5 * g ^ 3 + 245 * a ^ 4 * g ^ 4 - 133 * a ^ 3 * g ^ 5 + 35 * a ^ 2 * g ^ 6 - a * g ^ 7 - g ^ 8)) +
                        ((K : ℝ) ^ 6 * (28 * a ^ 8 - 125 * a ^ 7 * g + 163 * a ^ 6 * g ^ 2 + 79 * a ^ 5 * g ^ 3 - 425 * a ^ 4 * g ^ 4 + 457 * a ^ 3 * g ^ 5 - 215 * a ^ 2 * g ^ 6 + 37 * a * g ^ 7 + g ^ 8)) +
                        ((K : ℝ) ^ 5 * (56 * a ^ 8 + 41 * a ^ 7 * g - 919 * a ^ 6 * g ^ 2 + 2021 * a ^ 5 * g ^ 3 - 1675 * a ^ 4 * g ^ 4 + 299 * a ^ 3 * g ^ 5 + 299 * a ^ 2 * g ^ 6 - 121 * a * g ^ 7 - g ^ 8)) +
                        ((K : ℝ) ^ 4 * (70 * a ^ 8 + 841 * a ^ 7 * g - 2483 * a ^ 6 * g ^ 2 + 373 * a ^ 5 * g ^ 3 + 4069 * a ^ 4 * g ^ 4 - 3701 * a ^ 3 * g ^ 5 + 583 * a ^ 2 * g ^ 6 + 247 * a * g ^ 7 + g ^ 8)) +
                        ((K : ℝ) ^ 3 * (56 * a ^ 8 + 2057 * a ^ 7 * g + 1349 * a ^ 6 * g ^ 2 - 12343 * a ^ 5 * g ^ 3 + 7901 * a ^ 4 * g ^ 4 + 4835 * a ^ 3 * g ^ 5 - 3481 * a ^ 2 * g ^ 6 - 373 * a * g ^ 7 - g ^ 8)) +
                        ((K : ℝ) ^ 2 * (28 * a ^ 8 + 2563 * a ^ 7 * g + 14527 * a ^ 6 * g ^ 2 - 8237 * a ^ 5 * g ^ 3 - 28481 * a ^ 4 * g ^ 4 + 11041 * a ^ 3 * g ^ 5 + 8101 * a ^ 2 * g ^ 6 + 457 * a * g ^ 7 + g ^ 8)) +
                        ((K : ℝ) ^ 1 * (8 * a ^ 8 + 1721 * a ^ 7 * g + 24029 * a ^ 6 * g ^ 2 + 52337 * a ^ 5 * g ^ 3 - 15619 * a ^ 4 * g ^ 4 - 49597 * a ^ 3 * g ^ 5 - 12385 * a ^ 2 * g ^ 6 - 493 * a * g ^ 7 - g ^ 8)) +
                        (a ^ 8 + 502 * a ^ 7 * g + 14608 * a ^ 6 * g ^ 2 + 88234 * a ^ 5 * g ^ 3 + 156190 * a ^ 4 * g ^ 4 + 88234 * a ^ 3 * g ^ 5 + 14608 * a ^ 2 * g ^ 6 + 502 * a * g ^ 7 + g ^ 8)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 9 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 9 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 9 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 9 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 9 * g ^ (K + 1) := by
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
          (a - g) ^ 9 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 9 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 9 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 9 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the ninth moment is the classical sum of ninth
powers times `a ^ K`. -/
theorem waitWeight_ninthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 9 * a ^ t * a ^ (K - t)) =
      (((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 6 + 6 * (K : ℝ) ^ 5 + (K : ℝ) ^ 4 -
            8 * (K : ℝ) ^ 3 + (K : ℝ) ^ 2 + 6 * (K : ℝ) - 3) / 20)) *
        a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 9) =
      (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 *
          (2 * (K : ℝ) ^ 6 + 6 * (K : ℝ) ^ 5 + (K : ℝ) ^ 4 -
            8 * (K : ℝ) ^ 3 + (K : ℝ) ^ 2 + 6 * (K : ℝ) - 3) / 20 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 9 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 9 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightNinthMoment
