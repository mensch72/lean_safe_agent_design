import Trial.Power.Axioms.WaitWeightEighthMomentAndWeightedConvolutions
import Trial.Power.Axioms.WaitWeightNinthMoment

/-!
# Weighted self-convolution and mixed weighted sums of wait weights

Two further weighted identities: the first index-weighted geometric mixed sum and
the second index-weighted self-convolution of wait weights.
-/

namespace SafeAgents.TwoRates.WaitWeightNinthMomentAndWeightedConvolutions

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightNewIdentities
open SafeAgents.TwoRates.WaitWeightMomentsAndProduct
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightSumConvolution

/-- The elementary closed form of the first index-weighted geometric mixed sum. -/
theorem waitWeight_mixed_weighted_sum_mul_sub (A B : ℝ) (K : ℕ) :
    (A - B) *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) * A ^ k * B ^ (K - k)) =
      ((K : ℝ) + 1) * A ^ (K + 1) - A * waitWeight A B K := by
  have h := waitWeight_firstMoment B A K
  rw [waitWeight_comm B A] at h
  have hneg : (A - B) *
      (∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k * B ^ (K - k)) =
      -((B - A) *
        (∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k * B ^ (K - k))) := by
    ring
  rw [hneg, h, pow_succ A K]
  ring

/-- The second index-weighted self-convolution of wait weights.  The result is
cleared of all denominators by a fourth power of `a - g`. -/
theorem waitWeight_weighted_self_convolution_sq (a g : ℝ) (K : ℕ) :
    (a - g) ^ 4 *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) ^ 2 * waitWeight a g k * waitWeight a g (K - k)) =
      (a - g) ^ 2 * (a ^ (K + 2) + g ^ (K + 2)) *
          ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6) -
        a * g *
          (g * (a + g) * waitWeight a g K -
              g ^ (K + 1) * ((K : ℝ) + 1) *
                (((K : ℝ) + 1) * a - ((K : ℝ) - 1) * g) +
            (a * (a + g) * waitWeight a g K -
              a ^ (K + 1) * ((K : ℝ) + 1) *
                (((K : ℝ) + 1) * g - ((K : ℝ) - 1) * a))) := by
  have hsqsum : (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2) =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 := by
    simpa using waitWeight_secondMoment_diag (1 : ℝ) K
  have hexp : (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) ^ 2 * waitWeight a g k * waitWeight a g (K - k)) =
      (a ^ (K + 2) + g ^ (K + 2)) *
        (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2) -
      a * g *
        ((∑ k ∈ Finset.range (K + 1),
            (k : ℝ) ^ 2 * a ^ k * g ^ (K - k)) +
          (∑ k ∈ Finset.range (K + 1),
            (k : ℝ) ^ 2 * g ^ k * a ^ (K - k))) := by
    have hmul : (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) ^ 2 * waitWeight a g k * waitWeight a g (K - k)) =
        ∑ k ∈ Finset.range (K + 1),
          (k : ℝ) ^ 2 * ((a - g) * waitWeight a g k) *
            ((a - g) * waitWeight a g (K - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hmul]
    have hterm : ∀ k ∈ Finset.range (K + 1),
        (k : ℝ) ^ 2 * ((a - g) * waitWeight a g k) *
            ((a - g) * waitWeight a g (K - k)) =
          (k : ℝ) ^ 2 *
            (a ^ (K + 2) + g ^ (K + 2) -
              a * g * (a ^ k * g ^ (K - k)) -
              a * g * (g ^ k * a ^ (K - k))) := by
      intro k hk
      have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp' : k + 1 + (K - k + 1) = K + 2 := by omega
      have hA : a ^ (k + 1) * a ^ (K - k + 1) = a ^ (K + 2) := by
        rw [← pow_add, hexp']
      have hG : g ^ (k + 1) * g ^ (K - k + 1) = g ^ (K + 2) := by
        rw [← pow_add, hexp']
      have hAg : a ^ (k + 1) * g ^ (K - k + 1) =
          a * g * (a ^ k * g ^ (K - k)) := by
        rw [pow_succ a k, pow_succ g (K - k)]
        ring
      have hGa : g ^ (k + 1) * a ^ (K - k + 1) =
          a * g * (g ^ k * a ^ (K - k)) := by
        rw [pow_succ g k, pow_succ a (K - k)]
        ring
      calc
        (k : ℝ) ^ 2 * ((a - g) * waitWeight a g k) *
            ((a - g) * waitWeight a g (K - k)) =
            (k : ℝ) ^ 2 *
              ((a ^ (k + 1) - g ^ (k + 1)) *
                (a ^ (K - k + 1) - g ^ (K - k + 1))) := by
          rw [waitWeight_mul_sub a g k, waitWeight_mul_sub a g (K - k)]
          ring
        _ = (k : ℝ) ^ 2 *
              (a ^ (k + 1) * a ^ (K - k + 1) -
                a ^ (k + 1) * g ^ (K - k + 1) -
                g ^ (k + 1) * a ^ (K - k + 1) +
                g ^ (k + 1) * g ^ (K - k + 1)) := by ring
        _ = (k : ℝ) ^ 2 *
            (a ^ (K + 2) + g ^ (K + 2) -
              a * g * (a ^ k * g ^ (K - k)) -
              a * g * (g ^ k * a ^ (K - k))) := by
          rw [hA, hG, hAg, hGa]
          ring
    rw [Finset.sum_congr rfl hterm]
    have hrew : ∀ k ∈ Finset.range (K + 1),
        (k : ℝ) ^ 2 *
            (a ^ (K + 2) + g ^ (K + 2) -
              a * g * (a ^ k * g ^ (K - k)) -
              a * g * (g ^ k * a ^ (K - k))) =
          (a ^ (K + 2) + g ^ (K + 2)) * (k : ℝ) ^ 2 -
            a * g * ((k : ℝ) ^ 2 * a ^ k * g ^ (K - k)) -
            a * g * ((k : ℝ) ^ 2 * g ^ k * a ^ (K - k)) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hrew]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hT1' : (a - g) ^ 2 *
      (∑ k ∈ Finset.range (K + 1),
        (k : ℝ) ^ 2 * a ^ k * g ^ (K - k)) =
      a * (a + g) * waitWeight a g K -
        a ^ (K + 1) * ((K : ℝ) + 1) *
          (((K : ℝ) + 1) * g - ((K : ℝ) - 1) * a) := by
    have h := waitWeight_secondMoment g a K
    have hsq : (a - g) ^ 2 = (g - a) ^ 2 := by ring
    rw [hsq, h, waitWeight_comm g a]
    ring
  have hT2' : (a - g) ^ 2 *
      (∑ k ∈ Finset.range (K + 1),
        (k : ℝ) ^ 2 * g ^ k * a ^ (K - k)) =
      g * (a + g) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          (((K : ℝ) + 1) * a - ((K : ℝ) - 1) * g) := by
    simpa using waitWeight_secondMoment a g K
  calc
    (a - g) ^ 4 *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) ^ 2 * waitWeight a g k * waitWeight a g (K - k)) =
        (a - g) ^ 2 * ((a - g) ^ 2 *
          (∑ k ∈ Finset.range (K + 1),
            (k : ℝ) ^ 2 * waitWeight a g k * waitWeight a g (K - k))) := by
      ring
    _ = (a - g) ^ 2 *
          ((a ^ (K + 2) + g ^ (K + 2)) *
              (∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2) -
            a * g *
              ((∑ k ∈ Finset.range (K + 1),
                  (k : ℝ) ^ 2 * a ^ k * g ^ (K - k)) +
                (∑ k ∈ Finset.range (K + 1),
                  (k : ℝ) ^ 2 * g ^ k * a ^ (K - k)))) := by
      rw [hexp]
    _ = ((a - g) ^ 2 * (a ^ (K + 2) + g ^ (K + 2)) *
            ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6)) -
          a * g *
            ((a - g) ^ 2 *
                (∑ k ∈ Finset.range (K + 1),
                  (k : ℝ) ^ 2 * a ^ k * g ^ (K - k)) +
              (a - g) ^ 2 *
                (∑ k ∈ Finset.range (K + 1),
                  (k : ℝ) ^ 2 * g ^ k * a ^ (K - k))) := by
      rw [hsqsum]
      ring
    _ = ((a - g) ^ 2 * (a ^ (K + 2) + g ^ (K + 2)) *
            ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6)) -
          a * g *
            (a * (a + g) * waitWeight a g K -
                a ^ (K + 1) * ((K : ℝ) + 1) *
                  (((K : ℝ) + 1) * g - ((K : ℝ) - 1) * a) +
              (g * (a + g) * waitWeight a g K -
                g ^ (K + 1) * ((K : ℝ) + 1) *
                  (((K : ℝ) + 1) * a - ((K : ℝ) - 1) * g))) := by
      rw [hT1', hT2']
    _ = _ := by ring

end SafeAgents.TwoRates.WaitWeightNinthMomentAndWeightedConvolutions


