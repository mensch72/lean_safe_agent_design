import Trial.Power.Axioms.WaitWeightSecondOrder

/-!
# Horizon convexity of wait weights: counterexamples and a sharp repair

Log-concavity of wait weights does not imply convexity or concavity of the
sequence itself.  On the diagonal the second difference has an elementary
factorisation.  It gives rational counterexamples to both unconditional
convexity and unconditional concavity, and classifies exactly the nonnegative
diagonal rates for which every second difference is nonnegative.
-/

namespace SafeAgents.TwoRates.WaitWeightConvexityAudit

open SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightSecondOrder

/-- The second difference of the diagonal wait-weight sequence. -/
noncomputable def diagSecondDifference (a : ℝ) (K : ℕ) : ℝ :=
  waitWeight a a (K + 2) - 2 * waitWeight a a (K + 1) + waitWeight a a K

/-- The general second difference, obtained directly from the second-order
recurrence.  This form does not require the two rates to agree. -/
theorem waitWeight_secondDifference_eq (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 2) - 2 * waitWeight a g (K + 1) + waitWeight a g K =
      (a + g - 2) * waitWeight a g (K + 1) +
        (1 - a * g) * waitWeight a g K := by
  rw [waitWeight_succ_succ]
  ring

/-- On the diagonal the second difference factors into three explicit terms. -/
theorem diagSecondDifference_eq_factor (a : ℝ) (K : ℕ) :
    diagSecondDifference a K =
      a ^ K * (1 - a) * (((K : ℝ) + 1) - ((K : ℝ) + 3) * a) := by
  simp only [diagSecondDifference, waitWeight_eq_of_eq, pow_add, pow_one, pow_two]
  push_cast
  ring

/-- Small nonnegative diagonal rates have nonnegative second differences. -/
theorem diagSecondDifference_nonneg_of_le_oneThird {a : ℝ}
    (ha : 0 ≤ a) (ha3 : a ≤ 1 / 3) (K : ℕ) :
    0 ≤ diagSecondDifference a K := by
  rw [diagSecondDifference_eq_factor]
  have hpow : 0 ≤ a ^ K := pow_nonneg ha K
  have hone : 0 ≤ 1 - a := by linarith
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hKa : 0 ≤ (K : ℝ) * (1 - a) := mul_nonneg hK hone
  have hconst : 0 ≤ 1 - 3 * a := by linarith
  have hbracket : 0 ≤ ((K : ℝ) + 1) - ((K : ℝ) + 3) * a := by
    nlinarith
  exact mul_nonneg (mul_nonneg hpow hone) hbracket

/-- Diagonal rates at least one also have nonnegative second differences. -/
theorem diagSecondDifference_nonneg_of_one_le {a : ℝ}
    (ha : 0 ≤ a) (ha1 : 1 ≤ a) (K : ℕ) :
    0 ≤ diagSecondDifference a K := by
  rw [diagSecondDifference_eq_factor, mul_assoc]
  have hpow : 0 ≤ a ^ K := pow_nonneg ha K
  have hone : 1 - a ≤ 0 := by linarith
  have hK3 : 0 ≤ (K : ℝ) + 3 := by positivity
  have hmul : ((K : ℝ) + 3) * 1 ≤ ((K : ℝ) + 3) * a :=
    mul_le_mul_of_nonneg_left ha1 hK3
  have hbracket : ((K : ℝ) + 1) - ((K : ℝ) + 3) * a ≤ 0 := by
    linarith
  exact mul_nonneg hpow (mul_nonneg_of_nonpos_of_nonpos hone hbracket)

/-- **Sharp corrected conditional law.**  For a nonnegative diagonal rate,
every second difference is nonnegative exactly in the small-rate regime
`a ≤ 1/3` or the expanding regime `1 ≤ a`. -/
theorem forall_diagSecondDifference_nonneg_iff {a : ℝ} (ha : 0 ≤ a) :
    (∀ K : ℕ, 0 ≤ diagSecondDifference a K) ↔ a ≤ 1 / 3 ∨ 1 ≤ a := by
  constructor
  · intro h
    by_contra hn
    have ha3 : 1 / 3 < a := by
      by_contra h
      exact hn (Or.inl (le_of_not_gt h))
    have ha1 : a < 1 := by
      by_contra h
      exact hn (Or.inr (le_of_not_gt h))
    have hzero := h 0
    rw [diagSecondDifference_eq_factor] at hzero
    norm_num at hzero
    have hneg : (1 - a) * (1 - 3 * a) < 0 := by
      apply mul_neg_of_pos_of_neg <;> linarith
    linarith
  · rintro (ha3 | ha1) K
    · exact diagSecondDifference_nonneg_of_le_oneThird ha ha3 K
    · exact diagSecondDifference_nonneg_of_one_le ha ha1 K

/-- The initial second difference at the rational rate `1/2` is negative. -/
theorem diagSecondDifference_half_zero :
    diagSecondDifference (1 / 2 : ℝ) 0 = -1 / 4 := by
  rw [diagSecondDifference_eq_factor]
  norm_num

/-- The initial second difference at the rational rate `1/4` is positive. -/
theorem diagSecondDifference_quarter_zero :
    diagSecondDifference (1 / 4 : ℝ) 0 = 3 / 16 := by
  rw [diagSecondDifference_eq_factor]
  norm_num

/-- Global horizon convexity of wait weights is false, even on the diagonal
with a positive rational rate. -/
theorem not_forall_diagSecondDifference_nonneg_half :
    ¬ ∀ K : ℕ, 0 ≤ diagSecondDifference (1 / 2 : ℝ) K := by
  intro h
  have hzero := h 0
  rw [diagSecondDifference_half_zero] at hzero
  norm_num at hzero

/-- Global horizon concavity is false as well, with another explicit rational
 diagonal rate. -/
theorem not_forall_diagSecondDifference_nonpos_quarter :
    ¬ ∀ K : ℕ, diagSecondDifference (1 / 4 : ℝ) K ≤ 0 := by
  intro h
  have hzero := h 0
  rw [diagSecondDifference_quarter_zero] at hzero
  norm_num at hzero

end SafeAgents.TwoRates.WaitWeightConvexityAudit
