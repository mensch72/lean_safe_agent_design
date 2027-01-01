import Trial.Rules.RoughBoundaryLayer

/-!
# A uniform path-derivative cap reduces to the scalar cap

The direct path approach cannot avoid the two-action scalar optimization.  Equal
speeds force every derivative cap to be at least one.  Opposite unit speeds
realize `2 * pairU - 1`; on the branch `pairU ≥ 1` its absolute value is exactly
`pairValue`.  Consequently a uniform bound on `pairLogPathDeriv` implies the
same bound on `pairValue`.
-/

namespace SafeAgents.Rough.PathDerivativeReduction

open scoped Real
open SafeAgents.Rough
open SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.BoundaryLayer

/-- A uniform Lipschitz bound for every affine two-coordinate log path. -/
def PathDerivCap (C : ℝ) : Prop :=
  ∀ s x y u v l : ℝ, 1 ≤ s →
    |pairLogPathDeriv s x y u v l| ≤ C * max |u| |v|

/-- Along equal coordinate speeds, the two coefficients sum to one and the
path derivative is exactly the common speed. -/
lemma pairLogPathDeriv_same_speed (s x y u l : ℝ) :
    pairLogPathDeriv s x y u u l = u := by
  unfold pairLogPathDeriv
  rw [← mul_add,
    m10_twoCoeff_add_swap (Real.exp_pos (x + l * u)) (Real.exp_pos (y + l * u)),
    mul_one]

/-- Opposite unit speeds on the logarithmic path from `1` to `w` realize the
signed excess `2 * pairU - 1`. -/
lemma pairLogPathDeriv_log_opposite {t w : ℝ}
    (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairLogPathDeriv (t + 1) (Real.log w) 0 1 (-1) 0 =
      2 * pairU t w - 1 := by
  obtain ⟨hfirst, hsecond⟩ := pairU_eq_twoCoeff ht hw hw1
  unfold pairLogPathDeriv
  simp only [zero_mul, add_zero, Real.exp_zero, Real.exp_log hw, one_mul, neg_one_mul]
  rw [← hfirst, ← hsecond]
  ring

/-- Every uniform path-derivative cap is at least one. -/
lemma one_le_of_pathDerivCap {C : ℝ} (hcap : PathDerivCap C) : 1 ≤ C := by
  have h := hcap 1 0 0 1 1 0 le_rfl
  rw [pairLogPathDeriv_same_speed] at h
  norm_num at h
  exact h

/-- **Reduction of the direct path approach to the scalar problem.**  If all
path derivatives have Lipschitz constant `C`, then `pairValue ≤ C` on the whole
admissible domain.  In particular, no integrated path estimate with a uniform
constant can certify a smaller threshold without proving the corresponding
scalar cap first. -/
theorem pairValue_cap_of_pathDerivCap {C : ℝ} (hcap : PathDerivCap C) :
    ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C := by
  have hC : 1 ≤ C := one_le_of_pathDerivCap hcap
  intro t w ht hw hw1
  by_cases hU : 1 ≤ pairU t w
  · have h := hcap (t + 1) (Real.log w) 0 1 (-1) 0 (by linarith)
    rw [pairLogPathDeriv_log_opposite ht hw hw1] at h
    norm_num at h
    rw [pairValue_eq_two_mul_pairU_sub_one_of_one_le ht hw hw1 hU]
    rwa [abs_of_nonneg (show 0 ≤ 2 * pairU t w - 1 by linarith)] at h
  · have hUle : pairU t w ≤ 1 := le_of_not_ge hU
    rw [pairValue_eq_one_of_pairU_le_one ht hw hw1 hUle]
    exact hC

end SafeAgents.Rough.PathDerivativeReduction
