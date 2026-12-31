import Trial.Power.Axioms.WaitWeightResidualIdentities

/-!
# Telescoping sum and cross-ratio product laws for wait weights

The merged residual identities give each successive-ratio drop separately.  This
file sums those drops over an arbitrary finite interval and multiplies the
normalised consecutive Casoratians.  Both finite telescoping forms are exact;
in particular, the second expresses a product of local log-concavity defects as
one cross-ratio of four wait weights.
-/

namespace SafeAgents.TwoRates.WaitWeightCrossRatio

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.WaitWeightResidualIdentities
open SafeAgents.TwoRates.WaitWeightCasoratian

/-- The successive-ratio drops telescope.  The summand is the exact Casoratian
defect at index `K + j`, and the right-hand side is the drop between the ratios
at the two endpoints of the interval. -/
theorem waitWeight_ratio_drop_sum (a g : ℝ) (ha : 0 < a) (hg : 0 < g) (K n : ℕ) :
    (∑ j ∈ range n, (a * g) ^ (K + j + 1) /
      (waitWeight a g (K + j) * waitWeight a g (K + j + 1))) =
    waitWeight a g (K + 1) / waitWeight a g K -
      waitWeight a g (K + n + 1) / waitWeight a g (K + n) := by
  let r : ℕ → ℝ := fun j => waitWeight a g (j + 1) / waitWeight a g j
  calc
    (∑ j ∈ range n, (a * g) ^ (K + j + 1) /
        (waitWeight a g (K + j) * waitWeight a g (K + j + 1))) =
        ∑ j ∈ range n, (r (K + j) - r (K + j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simpa only [r, Nat.add_assoc] using
        (waitWeight_ratio_sub_ratio a g ha hg (K + j)).symm
    _ = r K - r (K + n) := by
      simpa only [Nat.add_assoc, Nat.add_zero] using
        (Finset.sum_range_sub' (fun j => r (K + j)) n)
    _ = waitWeight a g (K + 1) / waitWeight a g K -
        waitWeight a g (K + n + 1) / waitWeight a g (K + n) := by
      rfl

/-- The product of the normalised consecutive Casoratians telescopes to a
cross-ratio.  Every factor is `w(j) * w(j+2) / w(j+1)^2`; all denominators are
nonzero because the two rates are positive. -/
theorem waitWeight_casoratian_ratio_prod (a g : ℝ) (ha : 0 < a) (hg : 0 < g)
    (K n : ℕ) :
    (∏ j ∈ range n,
      (waitWeight a g (K + j) * waitWeight a g (K + j + 2)) /
        (waitWeight a g (K + j + 1)) ^ 2) =
    (waitWeight a g K * waitWeight a g (K + n + 1)) /
      (waitWeight a g (K + 1) * waitWeight a g (K + n)) := by
  have hw : ∀ j : ℕ, waitWeight a g j ≠ 0 :=
    fun j => (waitWeight_pos ha.le hg j).ne'
  induction n with
  | zero =>
      simp only [Finset.prod_range_zero, Nat.add_zero]
      field_simp [hw]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      field_simp [hw]
      ring_nf

/-- Equivalently, the product of the explicit one-minus-Casoratian defects is
the same four-weight cross-ratio.  This form uses the merged Casoratian
identity directly rather than its quotient by a squared wait weight. -/
theorem waitWeight_casoratian_defect_prod (a g : ℝ) (ha : 0 < a) (hg : 0 < g)
    (K n : ℕ) :
    (∏ j ∈ range n,
      (1 - (a * g) ^ (K + j + 1) / (waitWeight a g (K + j + 1)) ^ 2)) =
    (waitWeight a g K * waitWeight a g (K + n + 1)) /
      (waitWeight a g (K + 1) * waitWeight a g (K + n)) := by
  rw [← waitWeight_casoratian_ratio_prod a g ha hg K n]
  apply Finset.prod_congr rfl
  intro j hj
  have h := waitWeight_casoratian a g (K + j)
  have hw : waitWeight a g (K + j + 1) ≠ 0 :=
    (waitWeight_pos ha.le hg (K + j + 1)).ne'
  field_simp [hw]
  linear_combination h

/-- Every nontrivial telescoped cross-ratio is strictly below one for positive
rates.  This is the arbitrary-lag strict comparison obtained from the exact
lagged Casoratian; here the interval has length `m + 1`. -/
theorem waitWeight_crossRatio_lt_one (a g : ℝ) (ha : 0 < a) (hg : 0 < g)
    (K m : ℕ) :
    (waitWeight a g K * waitWeight a g (K + m + 2)) /
      (waitWeight a g (K + 1) * waitWeight a g (K + m + 1)) < 1 := by
  have h := waitWeight_casoratian_add a g K m
  have hpos : 0 < (a * g) ^ (K + 1) * waitWeight a g m :=
    mul_pos (pow_pos (mul_pos ha hg) _) (waitWeight_pos ha.le hg m)
  have hlt : waitWeight a g K * waitWeight a g (K + m + 2) <
      waitWeight a g (K + 1) * waitWeight a g (K + m + 1) := by
    linarith
  have hden : 0 < waitWeight a g (K + 1) * waitWeight a g (K + m + 1) :=
    mul_pos (waitWeight_pos ha.le hg _) (waitWeight_pos ha.le hg _)
  exact (div_lt_one hden).2 hlt

end SafeAgents.TwoRates.WaitWeightCrossRatio
