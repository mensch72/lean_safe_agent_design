import Trial.Power.Axioms.TwoRatesFixedStateValueConvexity

/-!
# Scale and one-round formulas for the fixed-state value

These are value-level consequences of the fixed-state scaling and one-round
characterisations.  They complement the corresponding plan-level results in
`TwoRatesFixedStateStructure`.
-/

namespace SafeAgents.TwoRates

/-- Simultaneously scaling the stock bound and fixed initial count scales the
fixed-state least-loss value by `c ^ (-θ)`. -/
theorem roundFixedStateValue_roundScale {K : ℕ} {a R x g θ c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundLeastLossFrom K a R x g θ V) :
    roundFixedStateValue K a (c * R) (c * x) g θ =
      c ^ (-θ) * roundFixedStateValue K a R x g θ := by
  rw [roundFixedStateValue_eq (roundLeastLossFrom_roundScale hc hV),
    roundFixedStateValue_eq hV]
  exact roundLoss_roundScale hc hV.1.1.2.1

/-- The fixed-state value strictly decreases when both the stock bound and the
fixed initial count are multiplied by a factor greater than one. -/
theorem roundFixedStateValue_lt_of_one_lt_scale {K : ℕ} {a R x g θ c : ℝ}
    {V : ℕ → ℝ} (hc : 1 < c) (hV : RoundLeastLossFrom K a R x g θ V)
    (hθ : 0 < θ) (hg : 0 < g) (hK : 0 < K) :
    roundFixedStateValue K a (c * R) (c * x) g θ <
      roundFixedStateValue K a R x g θ := by
  rw [roundFixedStateValue_roundScale (zero_lt_one.trans hc) hV]
  have hfactor : c ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  have hpos : 0 < roundFixedStateValue K a R x g θ :=
    roundFixedStateValue_pos hg hK hV
  simpa using mul_lt_mul_of_pos_right hfactor hpos

/-- In one round every feasible plan is optimal, so the fixed-state value is
exactly the date-zero loss term. -/
theorem roundFixedStateValue_one {a R x g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlanFrom 1 a R x V) :
    roundFixedStateValue 1 a R x g θ = x ^ (-θ) := by
  have hleast : RoundLeastLossFrom 1 a R x g θ V :=
    roundLeastLossFrom_one_iff.2 hV
  rw [roundFixedStateValue_eq hleast]
  exact roundLoss_roundPlanFrom_one hV

end SafeAgents.TwoRates
