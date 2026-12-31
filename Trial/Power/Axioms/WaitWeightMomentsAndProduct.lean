import Trial.Power.Axioms.WaitWeightNewIdentities
import Trial.Power.Axioms.WaitWeightSecondOrder
import Trial.Power.Axioms.WaitWeightHorizonMonotonicity

/-!
# Second-moment and product identities for wait weights

This file adds exact identities beyond the merged wait-weight audits:

* the shifted product law
  `waitWeight a g (m + 1) * waitWeight a g (n + 1) =
    waitWeight a g (m + n + 2) + a * g * waitWeight a g m * waitWeight a g n`;
* the resulting diagonal convolution `waitWeight_sq_eq_sum`;
* the exact second-moment identity `waitWeight_secondMoment`, expressing
  `∑ t² g^t a^(K-t)` through `waitWeight a g K` and the top power `g^(K+1)`;
* its diagonal closed form `waitWeight_secondMoment_diag`.
-/

namespace SafeAgents.TwoRates.WaitWeightMomentsAndProduct

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder
open SafeAgents.TwoRates.WaitWeightHorizonMonotonicity
open Finset

/-! ## Shifted product law -/

/-- Shifted product identity for wait weights: the product of two shifted wait
weights differs from a single wait weight by `a g` times the product of the
unshifted weights. -/
theorem waitWeight_mul_shift (a g : ℝ) (m n : ℕ) :
    waitWeight a g (m + 1) * waitWeight a g (n + 1) =
      waitWeight a g (m + n + 2) +
        a * g * (waitWeight a g m * waitWeight a g n) := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero =>
      have h := waitWeight_succ_succ a g n
      simp only [zero_add]
      rw [waitWeight_one, waitWeight_zero, one_mul]
      linarith [h]
  | one =>
      have h₂ : waitWeight a g 2 = (a + g) * waitWeight a g 1 - a * g := by
        have h := waitWeight_succ_succ a g 0
        simpa [waitWeight_zero] using h
      have h₃ : waitWeight a g (n + 3) =
          (a + g) * waitWeight a g (n + 2) - a * g * waitWeight a g (n + 1) := by
        simpa only [show n + 1 + 2 = n + 3 by omega,
          show n + 1 + 1 = n + 2 by omega] using waitWeight_succ_succ a g (n + 1)
      have h₀ : (a + g) * waitWeight a g (n + 1) =
          waitWeight a g (n + 2) + a * g * waitWeight a g n := by
        have h := waitWeight_succ_succ a g n
        linarith [h]
      rw [show 1 + n + 2 = n + 3 by omega]
      calc
        waitWeight a g 2 * waitWeight a g (n + 1) =
            ((a + g) * waitWeight a g 1 - a * g) * waitWeight a g (n + 1) := by
          rw [h₂]
        _ = (a + g) * (waitWeight a g 1 * waitWeight a g (n + 1)) -
              a * g * waitWeight a g (n + 1) := by ring
        _ = (a + g) * ((a + g) * waitWeight a g (n + 1)) -
              a * g * waitWeight a g (n + 1) := by rw [waitWeight_one]
        _ = (a + g) * (waitWeight a g (n + 2) +
              a * g * waitWeight a g n) - a * g * waitWeight a g (n + 1) := by
          rw [h₀]
        _ = waitWeight a g (n + 3) +
              a * g * (waitWeight a g 1 * waitWeight a g n) := by
          rw [h₃, waitWeight_one]
          ring
  | more m ih0 ih1 =>
      have hrec : waitWeight a g (m + 3) =
          (a + g) * waitWeight a g (m + 2) -
            a * g * waitWeight a g (m + 1) := by
        simpa only [show m + 1 + 2 = m + 3 by omega,
          show m + 1 + 1 = m + 2 by omega] using waitWeight_succ_succ a g (m + 1)
      have hrec2 : waitWeight a g (m + 2) =
          (a + g) * waitWeight a g (m + 1) -
            a * g * waitWeight a g m := by
        simpa only [show m + 1 + 1 = m + 2 by omega] using
          waitWeight_succ_succ a g m
      have hrec' : waitWeight a g (m + n + 4) =
          (a + g) * waitWeight a g (m + n + 3) -
            a * g * waitWeight a g (m + n + 2) := by
        simpa only [show m + n + 2 + 2 = m + n + 4 by omega,
          show m + n + 2 + 1 = m + n + 3 by omega] using
          waitWeight_succ_succ a g (m + n + 2)
      have hm1 : waitWeight a g (m + 2) * waitWeight a g (n + 1) =
          waitWeight a g (m + n + 3) +
            a * g * (waitWeight a g (m + 1) * waitWeight a g n) := by
        simpa only [show m + 1 + 1 = m + 2 by omega,
          show m + 1 + n + 2 = m + n + 3 by omega] using ih1 n
      have hm0 : waitWeight a g (m + 1) * waitWeight a g (n + 1) =
          waitWeight a g (m + n + 2) +
            a * g * (waitWeight a g m * waitWeight a g n) := ih0 n
      calc
        waitWeight a g (m + 1 + 1 + 1) * waitWeight a g (n + 1) =
            ((a + g) * waitWeight a g (m + 2) -
                a * g * waitWeight a g (m + 1)) * waitWeight a g (n + 1) := by
          rw [show m + 1 + 1 + 1 = m + 3 by omega, hrec]
        _ = (a + g) * (waitWeight a g (m + 2) * waitWeight a g (n + 1)) -
              a * g * (waitWeight a g (m + 1) * waitWeight a g (n + 1)) := by ring
        _ = (a + g) * (waitWeight a g (m + n + 3) +
              a * g * (waitWeight a g (m + 1) * waitWeight a g n)) -
              a * g * (waitWeight a g (m + n + 2) +
                a * g * (waitWeight a g m * waitWeight a g n)) := by
          rw [hm1, hm0]
        _ = waitWeight a g (m + 2 + n + 2) +
              a * g * (waitWeight a g (m + 2) * waitWeight a g n) := by
          rw [show m + 2 + n + 2 = m + n + 4 by omega, hrec', hrec2]
          ring

/-- Diagonal product convolution: the square of the `K`-th wait weight is the
even-indexed sum `∑_{k=0}^{K} (a g)^k waitWeight a g (2 K - 2 k)`. -/
theorem waitWeight_sq_eq_sum (a g : ℝ) (K : ℕ) :
    waitWeight a g K * waitWeight a g K =
      ∑ k ∈ Finset.range (K + 1),
        (a * g) ^ k * waitWeight a g (2 * K - 2 * k) := by
  induction K with
  | zero => simp [waitWeight_zero]
  | succ K ih =>
      have hprod := waitWeight_mul_shift a g K K
      rw [show K + K + 2 = 2 * (K + 1) by omega] at hprod
      calc
        waitWeight a g (K + 1) * waitWeight a g (K + 1) =
            waitWeight a g (2 * (K + 1)) +
              a * g * (waitWeight a g K * waitWeight a g K) := hprod
        _ = waitWeight a g (2 * (K + 1)) +
              a * g * (∑ k ∈ Finset.range (K + 1),
                (a * g) ^ k * waitWeight a g (2 * K - 2 * k)) := by rw [ih]
        _ = ∑ j ∈ Finset.range (K + 1 + 1),
              (a * g) ^ j * waitWeight a g (2 * (K + 1) - 2 * j) := by
          rw [Finset.sum_range_succ' (f := fun j =>
            (a * g) ^ j * waitWeight a g (2 * (K + 1) - 2 * j)) (K + 1)]
          simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero]
          rw [add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hidx : 2 * (K + 1) - 2 * (k + 1) = 2 * K - 2 * k := by
            have hk' : k < K + 1 := Finset.mem_range.mp hk
            omega
          rw [hidx, pow_succ']
          ring

/-- General product convolution for wait weights: the product of the `m`-th and
`n`-th wait weights expands as the alternating-index sum
`∑_{k=0}^{min m n} (a g)^k waitWeight a g (m + n - 2 k)`. -/
theorem waitWeight_mul_eq_sum (a g : ℝ) (m n : ℕ) :
    waitWeight a g m * waitWeight a g n =
      ∑ k ∈ Finset.range (Nat.min m n + 1),
        (a * g) ^ k * waitWeight a g (m + n - 2 * k) := by
  induction m generalizing n with
  | zero => simp [waitWeight_zero]
  | succ m ih =>
      cases n with
      | zero => simp [waitWeight_zero]
      | succ n =>
          have hshift := waitWeight_mul_shift a g m n
          have hmin : Nat.min (m + 1) (n + 1) = Nat.min m n + 1 := by
            exact Nat.succ_min_succ m n
          rw [hshift, ih n, hmin, show m + 1 + (n + 1) = m + n + 2 by omega]
          rw [Finset.mul_sum, add_comm]
          conv_rhs =>
            rw [Finset.sum_range_succ' (f := fun j =>
              (a * g) ^ j * waitWeight a g (m + n + 2 - 2 * j))
              (Nat.min m n + 1)]
          simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < Nat.min m n + 1 := Finset.mem_range.mp hk
          have hidx : m + n + 2 - 2 * (k + 1) = m + n - 2 * k := by
            have hle : k ≤ m := le_trans (Nat.le_of_lt_succ hk') (Nat.min_le_left m n)
            have hle' : k ≤ n := le_trans (Nat.le_of_lt_succ hk') (Nat.min_le_right m n)
            omega
          rw [hidx, pow_succ']
          ring

/-- Supermultiplicativity of wait weights: for nonnegative rates a single
wait weight is at most the product of two shifted wait weights. -/
theorem waitWeight_le_mul_shift (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) (m n : ℕ) :
    waitWeight a g (m + n + 2) ≤
      waitWeight a g (m + 1) * waitWeight a g (n + 1) := by
  have h := waitWeight_mul_shift a g m n
  have hWm : 0 ≤ waitWeight a g m := waitWeight_nonneg_of_nonneg ha hg m
  have hWn : 0 ≤ waitWeight a g n := waitWeight_nonneg_of_nonneg ha hg n
  have hterm : 0 ≤ a * g * (waitWeight a g m * waitWeight a g n) := by
    have hag : 0 ≤ a * g := mul_nonneg ha hg
    have hmn : 0 ≤ waitWeight a g m * waitWeight a g n := mul_nonneg hWm hWn
    exact mul_nonneg hag hmn
  linarith

/-- Strict supermultiplicativity of wait weights for positive rates. -/
theorem waitWeight_lt_mul_shift (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (m n : ℕ) :
    waitWeight a g (m + n + 2) <
      waitWeight a g (m + 1) * waitWeight a g (n + 1) := by
  have h := waitWeight_mul_shift a g m n
  have hWm : 0 < waitWeight a g m := waitWeight_pos ha.le hg m
  have hWn : 0 < waitWeight a g n := waitWeight_pos ha.le hg n
  have hterm : 0 < a * g * (waitWeight a g m * waitWeight a g n) :=
    mul_pos (mul_pos ha hg) (mul_pos hWm hWn)
  linarith

/-! ## Exact second moment -/

/-- Exact second-moment identity for wait weights: the `t²`-weighted sum is
controlled by `waitWeight a g K` and `g ^ (K + 1)`. -/
theorem waitWeight_secondMoment (a g : ℝ) (K : ℕ) :
    (a - g) ^ 2 *
        (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 2 * g ^ t * a ^ (K - t)) =
      g * (a + g) * waitWeight a g K -
        g ^ (K + 1) * ((K : ℝ) + 1) *
          (((K : ℝ) + 1) * a - ((K : ℝ) - 1) * g) := by
  induction K with
  | zero => simp [waitWeight]
  | succ K ih =>
      have hsum :
          (∑ t ∈ Finset.range (K + 1 + 1),
              (t : ℝ) ^ 2 * g ^ t * a ^ (K + 1 - t)) =
            a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 2 * g ^ t * a ^ (K - t))
              + ((K : ℝ) + 1) ^ 2 * g ^ (K + 1) := by
        rw [Finset.sum_range_succ]
        have hlast :
            (((K + 1 : ℕ) : ℝ) ^ 2 * g ^ (K + 1) * a ^ (K + 1 - (K + 1)))
              = ((K : ℝ) + 1) ^ 2 * g ^ (K + 1) := by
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
          (a - g) ^ 2 * (a * (∑ t ∈ Finset.range (K + 1),
              (t : ℝ) ^ 2 * g ^ t * a ^ (K - t)))
            = a * ((a - g) ^ 2 * (∑ t ∈ Finset.range (K + 1),
                (t : ℝ) ^ 2 * g ^ t * a ^ (K - t))) := by ring
      rw [hmul, ih, waitWeight_succ]
      push_cast
      ring

/-- On the diagonal `a = g` the second moment is the square-sum
`K (K + 1) (2 K + 1) / 6` times `a ^ K`. -/
theorem waitWeight_secondMoment_diag (a : ℝ) (K : ℕ) :
    (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 2 * a ^ t * a ^ (K - t)) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6) * a ^ K := by
  have hsum : (∑ t ∈ Finset.range (K + 1), (t : ℝ) ^ 2) =
      ((K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6) := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ t ∈ Finset.range (K + 1),
      (t : ℝ) ^ 2 * a ^ t * a ^ (K - t) = (t : ℝ) ^ 2 * a ^ K := by
    intro t ht
    have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [mul_assoc, show a ^ t * a ^ (K - t) = a ^ K by
      rw [← pow_add, Nat.add_sub_cancel' htle]]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum]

end SafeAgents.TwoRates.WaitWeightMomentsAndProduct
