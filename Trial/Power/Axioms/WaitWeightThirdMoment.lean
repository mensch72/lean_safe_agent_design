import Trial.Power.Axioms.WaitWeightMomentsAndProduct

/-!
# Third-moment identities for wait weights

This file extends the merged first- and second-moment identities to the third
moment. The off-diagonal formula is valid for all real rates, including the
diagonal, and the diagonal specialisation is the classical sum of cubes.
-/

namespace SafeAgents.TwoRates.WaitWeightThirdMoment

open SafeAgents.TwoRates
open Finset

/-- The exact third-moment identity for wait weights. Here the moment sum is
`∑_{t = 0}^K t^3 g^t a^(K-t)`. No nonzero-denominator hypothesis is needed. -/
theorem waitWeight_thirdMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 3 *
        (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 3 * g ^ t * a ^ (K - t)) =
      g * (a ^ 2 + 4 * a * g + g ^ 2) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 2 * (a - g) ^ 2 +
            (K : ℝ) * (a - g) * (2 * a + g) +
              (a ^ 2 + 4 * a * g + g ^ 2)) := by
  induction K with
  | zero => simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 3 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 3 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 3 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 3 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 3 * g ^ (K + 1) := by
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
          (a - g) ^ 3 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 3 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 3 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 3 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      push_cast
      ring

/-- On the diagonal `a = g`, the third moment is the square of the triangular
number `K (K + 1) / 2`, multiplied by `a ^ K`. -/
theorem waitWeight_thirdMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 3 * a ^ t * a ^ (K - t)) =
      (((K : ℝ) * ((K : ℝ) + 1) / 2) ^ 2) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 3) =
      ((K : ℝ) * ((K : ℝ) + 1) / 2) ^ 2 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 3 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 3 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightThirdMoment
