import Trial.Power.Axioms.WaitWeightSecondOrder

/-!
# Horizon monotonicity of wait weights: a counterexample and a repair

Horizon monotonicity is false in general, even for equal positive rates.  At
`a = g = 3 / 4`, the wait weight increases from index zero to one and decreases
from index three to four.  A valid conditional replacement is antitonicity for
nonnegative rates whose sum is at most one; this follows directly from the
second-order recurrence.
-/

namespace SafeAgents.TwoRates.WaitWeightHorizonMonotonicity

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

/-- Wait weights with nonnegative rates are nonnegative. -/
theorem waitWeight_nonneg_of_nonneg {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (K : ℕ) :
    0 ≤ waitWeight a g K := by
  rw [waitWeight]
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (pow_nonneg hg t) (pow_nonneg ha (K - t))

/-- Under the sum condition, every index from one onward is a decrease. -/
theorem waitWeight_succ_succ_le_of_sum_le_one {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hsum : a + g ≤ 1) (K : ℕ) :
    waitWeight a g (K + 2) ≤ waitWeight a g (K + 1) := by
  rw [waitWeight_succ_succ]
  have hK : 0 ≤ waitWeight a g K := waitWeight_nonneg_of_nonneg ha hg K
  have hK1 : 0 ≤ waitWeight a g (K + 1) := waitWeight_nonneg_of_nonneg ha hg (K + 1)
  have hprod : 0 ≤ a * g * waitWeight a g K := mul_nonneg (mul_nonneg ha hg) hK
  calc
    (a + g) * waitWeight a g (K + 1) - a * g * waitWeight a g K
        ≤ (a + g) * waitWeight a g (K + 1) := sub_le_self _ hprod
    _ ≤ 1 * waitWeight a g (K + 1) := mul_le_mul_of_nonneg_right hsum hK1
    _ = waitWeight a g (K + 1) := one_mul _

/-- Under the sum condition, every consecutive wait-weight step is a decrease. -/
theorem waitWeight_succ_le_of_sum_le_one {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hsum : a + g ≤ 1) (K : ℕ) :
    waitWeight a g (K + 1) ≤ waitWeight a g K := by
  cases K with
  | zero => simpa [waitWeight_zero, waitWeight_succ] using hsum
  | succ K =>
      simpa only [Nat.succ_eq_add_one, show K + 1 + 1 = K + 2 by omega] using
        waitWeight_succ_succ_le_of_sum_le_one ha hg hsum K

/-- **Corrected conditional law.** Nonnegative rates with `a + g ≤ 1` give an
antitone wait-weight sequence in the horizon index. -/
theorem antitone_waitWeight_of_sum_le_one {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hsum : a + g ≤ 1) : Antitone (fun K : ℕ => waitWeight a g K) := by
  apply antitone_nat_of_succ_le
  intro K
  exact waitWeight_succ_le_of_sum_le_one ha hg hsum K

/-- The initial value in the equal-rate `3 / 4` counterexample. -/
theorem waitWeight_threeQuarters_zero :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 0 = 1 := by
  exact waitWeight_zero _ _

/-- The first value in the equal-rate `3 / 4` counterexample. -/
theorem waitWeight_threeQuarters_one :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 1 = 3 / 2 := by
  rw [waitWeight_eq_of_eq]
  norm_num

/-- The third value in the equal-rate `3 / 4` counterexample. -/
theorem waitWeight_threeQuarters_three :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 3 = 27 / 16 := by
  rw [waitWeight_eq_of_eq]
  norm_num

/-- The fourth value in the equal-rate `3 / 4` counterexample. -/
theorem waitWeight_threeQuarters_four :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 4 = 405 / 256 := by
  rw [waitWeight_eq_of_eq]
  norm_num

/-- The equal-rate `3 / 4` sequence strictly increases from index zero to one. -/
theorem waitWeight_threeQuarters_zero_lt_one :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 0 <
      waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 1 := by
  rw [waitWeight_threeQuarters_zero, waitWeight_threeQuarters_one]
  norm_num

/-- The equal-rate `3 / 4` sequence strictly decreases from index three to four. -/
theorem waitWeight_threeQuarters_four_lt_three :
    waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 4 <
      waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) 3 := by
  rw [waitWeight_threeQuarters_four, waitWeight_threeQuarters_three]
  norm_num

/-- Horizon monotonicity is false for wait weights, with an explicit rational
witness at equal positive rates. -/
theorem not_monotone_waitWeight_threeQuarters :
    ¬ Monotone (fun K : ℕ => waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) K) := by
  intro h
  have hle := h (show 3 ≤ 4 by norm_num)
  exact (not_le_of_gt waitWeight_threeQuarters_four_lt_three) hle

/-- Horizon antitonicity is also false in general, with the same explicit
rational witness. -/
theorem not_antitone_waitWeight_threeQuarters :
    ¬ Antitone (fun K : ℕ => waitWeight (3 / 4 : ℝ) (3 / 4 : ℝ) K) := by
  intro h
  have hle := h (show 0 ≤ 1 by norm_num)
  exact (not_le_of_gt waitWeight_threeQuarters_zero_lt_one) hle

end SafeAgents.TwoRates.WaitWeightHorizonMonotonicity
