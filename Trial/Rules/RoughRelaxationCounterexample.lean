import Trial.Rules.RoughRootArithmetic

/-!
# The exponential relaxation alone is too weak for the exact cap

Replacing `A = w ^ t` and `y = t * (1 - w)` by only `0 < A ≤ exp (-y)`
loses too much information.  The following rational triple satisfies all the
relaxed constraints, but its quotient is strictly larger than `yStar / 2`.
-/

namespace SafeAgents.Rough.RelaxationFalsification

open SafeAgents.Rough.ExactSupremum
open SafeAgents.Rough.RootArithmetic

/-- The quotient obtained after forgetting the precise relation between `A`,
`y`, and `w`. -/
noncomputable def relaxedPairU (y w A : ℝ) : ℝ :=
  (1 + A * (1 + y)) / ((1 + A) * (1 + w * A))

/-- The rational exponential constraint used in the counterexample. -/
lemma one_quarter_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg]
  have hexp : Real.exp 1 ≤ (4 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).2 hexp
  simpa only [one_div] using h

/-- At the rational triple `y = 1`, `w = 1 / 1000`, `A = 1 / 4`, the relaxed
quotient is exactly `4800 / 4001`. -/
lemma relaxedPairU_counterexample_eq :
    relaxedPairU 1 (1 / 1000) (1 / 4) = (4800 / 4001 : ℝ) := by
  unfold relaxedPairU
  norm_num

/-- This rational value is strictly above the certified rational upper bound
for the proposed exact scalar cap. -/
lemma cap_upper_lt_relaxedPairU_counterexample :
    (11997 / 10000 : ℝ) < relaxedPairU 1 (1 / 1000) (1 / 4) := by
  rw [relaxedPairU_counterexample_eq]
  norm_num

/-- **The constraints `0 < w ≤ 1` and `0 < A ≤ exp (-y)` do not imply the
exact cap.**  All hypotheses on the left are satisfied by the displayed
rational triple, while its relaxed quotient exceeds `yStar / 2`.  A proof of
the actual theorem must therefore retain additional information from
`A = w ^ t` and `y = t * (1 - w)`. -/
theorem exact_cap_not_forced_by_exponential_relaxation :
    ∃ y w A : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < A ∧ A ≤ Real.exp (-y) ∧
      yStar / 2 < relaxedPairU y w A := by
  refine ⟨1, 1 / 1000, 1 / 4, by norm_num, by norm_num, by norm_num,
    one_quarter_le_exp_neg_one, ?_⟩
  have hcap := yStar_half_tight_rational_enclosure.2
  have hrat := cap_upper_lt_relaxedPairU_counterexample
  linarith

end SafeAgents.Rough.RelaxationFalsification
