import Trial.Power.Axioms.WaitWeightNewIdentities
import Trial.Power.Axioms.WaitWeightRatioLimits
import Trial.Power.Axioms.WaitWeightSecondOrder
import Trial.Power.Axioms.TwoRatesAssetValue

/-!
# Cross and alternating convolutions of wait weights

The first theorem convolves wait weights belonging to two independent pairs of
rates.  Negating one pair gives an exact alternating self-convolution law.  Its
odd-order form vanishes by reflection, while its even-order form has a closed
form involving one signed wait weight.  All identities are division-free and
hold for arbitrary real rates.
-/

namespace SafeAgents.TwoRates.WaitWeightCrossConvolution

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightRatioLimits
open SafeAgents.TwoRates.WaitWeightNewIdentities
open SafeAgents.TwoRates.WaitWeightSecondOrder

/-- The convolution of wait weights for two independent rate pairs expands as
four wait weights.  No nonzero-denominator hypothesis is needed. -/
theorem waitWeight_cross_convolution (a g b h : ℝ) (K : ℕ) :
    (a - g) * (b - h) *
        (∑ k ∈ range (K + 1),
          waitWeight a g k * waitWeight b h (K - k)) =
      a * b * waitWeight b a K -
        a * h * waitWeight h a K -
        g * b * waitWeight b g K +
        g * h * waitWeight h g K := by
  have hmul : (a - g) * (b - h) *
        (∑ k ∈ range (K + 1),
          waitWeight a g k * waitWeight b h (K - k)) =
      ∑ k ∈ range (K + 1),
        ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmul]
  have hterm : ∀ k ∈ range (K + 1),
      ((a - g) * waitWeight a g k) *
          ((b - h) * waitWeight b h (K - k)) =
        a ^ (k + 1) * b ^ (K - k + 1) -
          a ^ (k + 1) * h ^ (K - k + 1) -
          g ^ (k + 1) * b ^ (K - k + 1) +
          g ^ (k + 1) * h ^ (K - k + 1) := by
    intro k _
    rw [waitWeight_mul_sub a g k, waitWeight_mul_sub b h (K - k)]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hAB : (∑ k ∈ range (K + 1), a ^ (k + 1) * b ^ (K - k + 1)) =
      a * b * waitWeight b a K := by
    have hfac : ∀ k ∈ range (K + 1),
        a ^ (k + 1) * b ^ (K - k + 1) = a * b * (a ^ k * b ^ (K - k)) := by
      intro k _
      rw [pow_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, waitWeight]
  have hAH : (∑ k ∈ range (K + 1), a ^ (k + 1) * h ^ (K - k + 1)) =
      a * h * waitWeight h a K := by
    have hfac : ∀ k ∈ range (K + 1),
        a ^ (k + 1) * h ^ (K - k + 1) = a * h * (a ^ k * h ^ (K - k)) := by
      intro k _
      rw [pow_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, waitWeight]
  have hGB : (∑ k ∈ range (K + 1), g ^ (k + 1) * b ^ (K - k + 1)) =
      g * b * waitWeight b g K := by
    have hfac : ∀ k ∈ range (K + 1),
        g ^ (k + 1) * b ^ (K - k + 1) = g * b * (g ^ k * b ^ (K - k)) := by
      intro k _
      rw [pow_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, waitWeight]
  have hGH : (∑ k ∈ range (K + 1), g ^ (k + 1) * h ^ (K - k + 1)) =
      g * h * waitWeight h g K := by
    have hfac : ∀ k ∈ range (K + 1),
        g ^ (k + 1) * h ^ (K - k + 1) = g * h * (g ^ k * h ^ (K - k)) := by
      intro k _
      rw [pow_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, waitWeight]
  rw [hAB, hAH, hGB, hGH]

/-- Negating one rate pair turns their convolution into the alternating
self-convolution.  This is the signed form of the cross-convolution law. -/
theorem waitWeight_alternating_convolution (a g : ℝ) (K : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ range (K + 1),
          (-1) ^ k * waitWeight a g k * waitWeight a g (K - k)) =
      a ^ 2 * waitWeight a (-a) K +
        g ^ 2 * waitWeight g (-g) K -
        a * g * (waitWeight g (-a) K + waitWeight a (-g) K) := by
  have hsum :
      (∑ k ∈ range (K + 1),
        waitWeight (-a) (-g) k * waitWeight a g (K - k)) =
      ∑ k ∈ range (K + 1),
        (-1) ^ k * waitWeight a g k * waitWeight a g (K - k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [waitWeight_neg a g k]
  have h := waitWeight_cross_convolution (-a) (-g) a g K
  rw [hsum] at h
  linear_combination -h

private theorem waitWeight_neg_self_add_two (a : ℝ) (K : ℕ) :
    waitWeight a (-a) (K + 2) = a ^ 2 * waitWeight a (-a) K := by
  rw [waitWeight_succ_succ]
  ring

/-- On the signed diagonal, even-indexed wait weights are just powers. -/
theorem waitWeight_neg_self_even (a : ℝ) (N : ℕ) :
    waitWeight a (-a) (2 * N) = a ^ (2 * N) := by
  induction N with
  | zero => simp [waitWeight_zero]
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega,
        waitWeight_neg_self_add_two, ih, pow_add]
      ring

/-- Swapping the rates and negating the other one introduces the sign parity. -/
theorem waitWeight_swap_neg (a g : ℝ) (K : ℕ) :
    waitWeight g (-a) K = (-1) ^ K * waitWeight a (-g) K := by
  rw [waitWeight_comm g (-a)]
  simpa using waitWeight_neg a (-g) K

/-- The even-order alternating self-convolution has a one-signed-weight closed
form. -/
theorem waitWeight_alternating_convolution_even (a g : ℝ) (N : ℕ) :
    (a - g) ^ 2 *
        (∑ k ∈ range (2 * N + 1),
          (-1) ^ k * waitWeight a g k * waitWeight a g (2 * N - k)) =
      a ^ (2 * N + 2) + g ^ (2 * N + 2) -
        2 * a * g * waitWeight a (-g) (2 * N) := by
  have hpow : (-1 : ℝ) ^ (2 * N) = 1 := (even_two_mul N).neg_one_pow
  have h := waitWeight_alternating_convolution a g (2 * N)
  rw [waitWeight_neg_self_even a N, waitWeight_neg_self_even g N,
    waitWeight_swap_neg a g (2 * N), hpow] at h
  have ha : a ^ (2 * N + 2) = a ^ 2 * a ^ (2 * N) := by
    rw [pow_add]
    ring
  have hg : g ^ (2 * N + 2) = g ^ 2 * g ^ (2 * N) := by
    rw [pow_add]
    ring
  rw [ha, hg]
  linear_combination h

/-- Every odd-order alternating self-convolution vanishes, including on the
diagonal `a = g`.  Reflecting the sum pairs each term with its negative. -/
theorem waitWeight_alternating_convolution_odd (a g : ℝ) (N : ℕ) :
    (∑ k ∈ range (2 * N + 1 + 1),
      (-1) ^ k * waitWeight a g k * waitWeight a g (2 * N + 1 - k)) = 0 := by
  let f : ℕ → ℝ := fun k =>
    (-1) ^ k * waitWeight a g k * waitWeight a g (2 * N + 1 - k)
  have href := Finset.sum_range_reflect f (2 * N + 1 + 1)
  have hterm : ∀ k ∈ range (2 * N + 1 + 1),
      f (2 * N + 1 + 1 - 1 - k) = -f k := by
    intro k hk
    have hkle : k ≤ 2 * N + 1 := by
      have hlt := Finset.mem_range.mp hk
      omega
    have hidx : 2 * N + 1 + 1 - 1 - k = 2 * N + 1 - k := by omega
    rw [hidx]
    dsimp [f]
    have hsub : 2 * N + 1 - (2 * N + 1 - k) = k := by omega
    rw [hsub]
    have hpowadd : (-1 : ℝ) ^ (2 * N + 1 - k) * (-1) ^ k =
        (-1) ^ (2 * N + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hkle]
    have hKpow : (-1 : ℝ) ^ (2 * N + 1) = -1 :=
      (odd_two_mul_add_one N).neg_one_pow
    have hy_sq : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hp : (-1 : ℝ) ^ (2 * N + 1 - k) = -(-1) ^ k := by
      calc
        (-1 : ℝ) ^ (2 * N + 1 - k) =
            (-1) ^ (2 * N + 1 - k) * 1 := by ring
        _ = (-1) ^ (2 * N + 1 - k) * ((-1) ^ k * (-1) ^ k) := by rw [hy_sq]
        _ = ((-1) ^ (2 * N + 1 - k) * (-1) ^ k) * (-1) ^ k := by ring
        _ = (-1) ^ (2 * N + 1) * (-1) ^ k := by rw [hpowadd]
        _ = -(-1) ^ k := by rw [hKpow]; ring
    rw [hp]
    ring
  have hsum : (∑ k ∈ range (2 * N + 1 + 1), f k) = 0 := by
    have h : (∑ k ∈ range (2 * N + 1 + 1), -f k) =
        ∑ k ∈ range (2 * N + 1 + 1), f k := by
      calc
        (∑ k ∈ range (2 * N + 1 + 1), -f k) =
            ∑ k ∈ range (2 * N + 1 + 1), f (2 * N + 1 + 1 - 1 - k) :=
          (Finset.sum_congr rfl hterm).symm
        _ = _ := href
    rw [Finset.sum_neg_distrib] at h
    linarith
  exact hsum

end SafeAgents.TwoRates.WaitWeightCrossConvolution
