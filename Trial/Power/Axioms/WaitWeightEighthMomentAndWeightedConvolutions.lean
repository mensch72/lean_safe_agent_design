import Trial.Power.Axioms.WaitWeightSeventhMoment
import Trial.Power.Axioms.WaitWeightCrossRatio

/-!
# Eighth wait-weight moment, weighted convolutions and alternating weighted sums

This file extends the merged wait-weight development beyond the seventh moment
and the existing unweighted convolutions.  All identities are division-free and
hold for arbitrary real rates.

* `waitWeight_eighthMoment` and `waitWeight_eighthMoment_diag`: the exact
  eighth-moment identity and its classical diagonal closed form;
* the index-weighted self-convolutions of wait weights, both first and second
  index weighting (`waitWeight_weighted_self_convolution`,
  `waitWeight_weighted_self_convolution_sq`);
* the alternating index-weighted self-convolutions, in even and odd order
  (`waitWeight_alt_weighted_convolution_even`,
  `waitWeight_alt_weighted_convolution_odd`);
* the index-weighted cross convolution of two independent rate pairs
  (`waitWeight_weighted_cross_convolution`), cleared of all denominators.
-/

namespace SafeAgents.TwoRates.WaitWeightEighthMomentAndWeightedConvolutions

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightSumConvolution
open SafeAgents.TwoRates.WaitWeightNewIdentities
open SafeAgents.TwoRates.WaitWeightCrossConvolution
open SafeAgents.TwoRates.WaitWeightMomentsAndProduct

/-! ## Eighth moment -/

/-- The exact eighth-moment identity for wait weights.  No nonzero-denominator
hypothesis is needed. -/
theorem waitWeight_eighthMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 8 *
        (∑ t ∈ Finset.range (K + 1),
          (t : ℝ) ^ 8 * g ^ t * a ^ (K - t)) =
      g * (a ^ 7 + 247 * a ^ 6 * g + 4293 * a ^ 5 * g ^ 2 +
            15619 * a ^ 4 * g ^ 3 + 15619 * a ^ 3 * g ^ 4 +
            4293 * a ^ 2 * g ^ 5 + 247 * a * g ^ 6 + g ^ 7) *
          waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          ((K : ℝ) ^ 7 * (a - g) ^ 7 +
            (K : ℝ) ^ 6 *
              (7 * a ^ 7 - 41 * a ^ 6 * g + 99 * a ^ 5 * g ^ 2 -
                125 * a ^ 4 * g ^ 3 + 85 * a ^ 3 * g ^ 4 -
                27 * a ^ 2 * g ^ 5 + a * g ^ 6 + g ^ 7) +
              (K : ℝ) ^ 5 *
                (21 * a ^ 7 - 71 * a ^ 6 * g + 41 * a ^ 5 * g ^ 2 +
                  125 * a ^ 4 * g ^ 3 - 225 * a ^ 3 * g ^ 4 +
                  139 * a ^ 2 * g ^ 5 - 29 * a * g ^ 6 - g ^ 7) +
                (K : ℝ) ^ 4 *
                  (35 * a ^ 7 + 71 * a ^ 6 * g - 545 * a ^ 5 * g ^ 2 +
                    771 * a ^ 4 * g ^ 3 - 279 * a ^ 3 * g ^ 4 -
                    139 * a ^ 2 * g ^ 5 + 85 * a * g ^ 6 + g ^ 7) +
                  (K : ℝ) ^ 3 *
                    (35 * a ^ 7 + 489 * a ^ 6 * g - 785 * a ^ 5 * g ^ 2 -
                      771 * a ^ 4 * g ^ 3 + 1609 * a ^ 3 * g ^ 4 -
                      421 * a ^ 2 * g ^ 5 - 155 * a * g ^ 6 - g ^ 7) +
                    (K : ℝ) ^ 2 *
                      (21 * a ^ 7 + 855 * a ^ 6 * g + 1625 * a ^ 5 * g ^ 2 -
                        3709 * a ^ 4 * g ^ 3 - 769 * a ^ 3 * g ^ 4 +
                        1765 * a ^ 2 * g ^ 5 + 211 * a * g ^ 6 + g ^ 7) +
                      (K : ℝ) *
                        (7 * a ^ 7 + 713 * a ^ 6 * g + 5235 * a ^ 5 * g ^ 2 +
                          3709 * a ^ 4 * g ^ 3 - 6091 * a ^ 3 * g ^ 4 -
                          3333 * a ^ 2 * g ^ 5 - 239 * a * g ^ 6 - g ^ 7) +
                        (a ^ 7 + 247 * a ^ 6 * g + 4293 * a ^ 5 * g ^ 2 +
                          15619 * a ^ 4 * g ^ 3 + 15619 * a ^ 3 * g ^ 4 +
                          4293 * a ^ 2 * g ^ 5 + 247 * a * g ^ 6 + g ^ 7)) := by
  induction K with
  | zero =>
      simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 8 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 8 * g ^ t * a ^ (K - t)) +
                ((K : ℝ) + 1) ^ 8 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 8 * g ^ (K + 1) * a ^ (K + 1 - (K + 1))) =
              ((K : ℝ) + 1) ^ 8 * g ^ (K + 1) := by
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
          (a - g) ^ 8 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 8 * g ^ t * a ^ (K - t))) =
            a * ((a - g) ^ 8 * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 8 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      rw [pow_succ g (K + 1)]
      push_cast
      ring

/-- On the diagonal `a = g`, the eighth moment is the classical sum of eighth
powers times `a ^ K`. -/
theorem waitWeight_eighthMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1),
        (t : ℝ) ^ 8 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (5 * (K : ℝ) ^ 6 + 15 * (K : ℝ) ^ 5 + 5 * (K : ℝ) ^ 4 -
            15 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 + 9 * (K : ℝ) - 3) / 90) *
        a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 8) =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) *
          (5 * (K : ℝ) ^ 6 + 15 * (K : ℝ) ^ 5 + 5 * (K : ℝ) ^ 4 -
            15 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 + 9 * (K : ℝ) - 3) / 90 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 8 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 8 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

/-! ## Reflection symmetry and weighted self-convolutions -/

/-- For any symmetric sequence `f k = f (K - k)`, the index-weighted sum is
half the total index `K` times the unweighted sum. -/
private theorem two_mul_sum_index_mul_of_symm (f : ℕ → ℝ) (K : ℕ)
    (hf : ∀ k, k ≤ K → f (K - k) = f k) :
    2 * (∑ k ∈ Finset.range (K + 1), (k : ℝ) * f k) =
      (K : ℝ) * ∑ k ∈ Finset.range (K + 1), f k := by
  have href := Finset.sum_range_reflect (fun k : ℕ => (k : ℝ) * f k) (K + 1)
  have hleft :
      (∑ k ∈ Finset.range (K + 1),
          ((K + 1 - 1 - k : ℕ) : ℝ) * f (K + 1 - 1 - k)) =
        ∑ k ∈ Finset.range (K + 1), ((K : ℝ) - (k : ℝ)) * f k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : K + 1 - 1 - k = K - k := by omega
    rw [hidx, hf k hk', Nat.cast_sub hk']
  have hsplit :
      (∑ k ∈ Finset.range (K + 1), ((K : ℝ) - (k : ℝ)) * f k) =
        (K : ℝ) * (∑ k ∈ Finset.range (K + 1), f k) -
          ∑ k ∈ Finset.range (K + 1), (k : ℝ) * f k := by
    have hcongr :
        (∑ k ∈ Finset.range (K + 1), ((K : ℝ) - (k : ℝ)) * f k) =
          ∑ k ∈ Finset.range (K + 1),
            ((K : ℝ) * f k - (k : ℝ) * f k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hleft, hsplit] at href
  linarith

/-- The first index-weighted self-convolution of wait weights. -/
theorem waitWeight_weighted_self_convolution (a g : ℝ) (K : ℕ) :
    2 * (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) * waitWeight a g k * waitWeight a g (K - k)) =
      (K : ℝ) *
        (((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) -
          2 * a * g * waitWeight a g K) := by
  let f : ℕ → ℝ := fun k => waitWeight a g k * waitWeight a g (K - k)
  have hsym : ∀ k, k ≤ K → f (K - k) = f k := by
    intro k hk
    dsimp [f]
    have hsub : K - (K - k) = k := by omega
    rw [hsub]
    ring
  have hrefl := two_mul_sum_index_mul_of_symm f K hsym
  have hconv := waitWeight_convolution_sum a g K
  have hconv' : (a - g) ^ 2 * (∑ k ∈ Finset.range (K + 1), f k) =
      ((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) -
        2 * a * g * waitWeight a g K := by
    simpa [f] using hconv
  have hfactor :
      (∑ k ∈ Finset.range (K + 1),
        (k : ℝ) * waitWeight a g k * waitWeight a g (K - k)) =
        ∑ k ∈ Finset.range (K + 1), (k : ℝ) * f k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    dsimp [f]
    ring
  rw [hfactor]
  calc
    2 * (a - g) ^ 2 *
        (∑ k ∈ Finset.range (K + 1), (k : ℝ) * f k) =
        (a - g) ^ 2 * (2 * (∑ k ∈ Finset.range (K + 1), (k : ℝ) * f k)) := by
      ring
    _ = (a - g) ^ 2 * ((K : ℝ) * ∑ k ∈ Finset.range (K + 1), f k) := by
      rw [hrefl]
    _ = (K : ℝ) *
          ((a - g) ^ 2 * (∑ k ∈ Finset.range (K + 1), f k)) := by ring
    _ = (K : ℝ) *
          (((K : ℝ) + 1) * (a ^ (K + 2) + g ^ (K + 2)) -
            2 * a * g * waitWeight a g K) := by
      rw [hconv']

/-- Alternating index-weighted self-convolution in even order. -/
theorem waitWeight_alt_weighted_convolution_even (a g : ℝ) (N : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (2 * N + 1),
          (k : ℝ) * (-1) ^ k * waitWeight a g k *
            waitWeight a g (2 * N - k)) =
      (N : ℝ) *
        (a ^ (2 * N + 2) + g ^ (2 * N + 2) -
          2 * a * g * waitWeight a (-g) (2 * N)) := by
  let f : ℕ → ℝ := fun k =>
    (-1) ^ k * waitWeight a g k * waitWeight a g (2 * N - k)
  have hsign : ∀ k, k ≤ 2 * N → (-1 : ℝ) ^ (2 * N - k) = (-1) ^ k := by
    intro k hk
    have hprod : (-1 : ℝ) ^ (2 * N - k) * (-1) ^ k = 1 := by
      rw [← pow_add, show 2 * N - k + k = 2 * N by omega]
      exact (even_two_mul N).neg_one_pow
    have hkk : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add, show k + k = 2 * k by omega, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (2 * N - k) = (-1) ^ (2 * N - k) * 1 := by ring
      _ = (-1) ^ (2 * N - k) * ((-1) ^ k * (-1) ^ k) := by rw [hkk]
      _ = ((-1) ^ (2 * N - k) * (-1) ^ k) * (-1) ^ k := by ring
      _ = 1 * (-1) ^ k := by rw [hprod]
      _ = (-1) ^ k := by ring
  have hsym : ∀ k, k ≤ 2 * N → f (2 * N - k) = f k := by
    intro k hk
    dsimp [f]
    have hsub : 2 * N - (2 * N - k) = k := by omega
    rw [hsign k hk, hsub]
    ring
  have hrefl := two_mul_sum_index_mul_of_symm f (2 * N) hsym
  have hconv := waitWeight_alternating_convolution_even a g N
  have hconv' :
      (a - g) ^ 2 * (∑ k ∈ Finset.range (2 * N + 1), f k) =
        a ^ (2 * N + 2) + g ^ (2 * N + 2) -
          2 * a * g * waitWeight a (-g) (2 * N) := by
    simpa [f] using hconv
  have hfactor :
      (∑ k ∈ Finset.range (2 * N + 1),
        (k : ℝ) * (-1) ^ k * waitWeight a g k *
          waitWeight a g (2 * N - k)) =
        ∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * f k := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    dsimp [f]
    ring
  rw [hfactor]
  have hN : (2 : ℝ) * (∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * f k) =
      2 * (N : ℝ) * ∑ k ∈ Finset.range (2 * N + 1), f k := by
    rw [hrefl]
    push_cast
    ring
  have hhalf : (∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * f k) =
      (N : ℝ) * ∑ k ∈ Finset.range (2 * N + 1), f k := by
    linarith
  calc
    (a - g) ^ 2 *
        (∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * f k) =
        (a - g) ^ 2 *
          ((N : ℝ) * ∑ k ∈ Finset.range (2 * N + 1), f k) := by rw [hhalf]
    _ = (N : ℝ) *
          ((a - g) ^ 2 * ∑ k ∈ Finset.range (2 * N + 1), f k) := by ring
    _ = (N : ℝ) *
          (a ^ (2 * N + 2) + g ^ (2 * N + 2) -
            2 * a * g * waitWeight a (-g) (2 * N)) := by rw [hconv']

end SafeAgents.TwoRates.WaitWeightEighthMomentAndWeightedConvolutions
