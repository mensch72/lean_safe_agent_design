import Trial.Power.Axioms.TwoRatesFixedStateStructure

/-!
# The two regimes of the two-round fixed-state optimum

The largest feasible date-one count is a minimum of a step bound and a stock
bound.  The two bounds cross at `x = a * R`.  This file makes that crossing
explicit, identifies the tight constraint on either side, and evaluates a
stock-limited numerical instance exactly.
-/

namespace SafeAgents.TwoRates

/-- The step bound is below the stock bound exactly when `x ≤ a * R`. -/
theorem roundFixedTwo_div_le_iff {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    x / a ≤ (R - x) / (1 - a) ↔ x ≤ a * R := by
  rw [div_le_div_iff₀ ha (sub_pos.mpr ha1)]
  constructor <;> intro h <;> nlinarith

/-- In the step-limited regime, the date-one count is `x / a`. -/
theorem roundFixedTwoNext_eq_div_of_le {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : x ≤ a * R) : roundFixedTwoNext a R x = x / a := by
  unfold roundFixedTwoNext
  exact min_eq_left ((roundFixedTwo_div_le_iff ha ha1).2 h)

/-- In the stock-limited regime, the date-one count is `(R - x) / (1 - a)`. -/
theorem roundFixedTwoNext_eq_stock_div_of_ge {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : a * R ≤ x) : roundFixedTwoNext a R x = (R - x) / (1 - a) := by
  unfold roundFixedTwoNext
  apply min_eq_right
  exact (div_le_div_iff₀ (sub_pos.mpr ha1) ha).2 (by nlinarith)

/-- At the crossing `x = a * R`, both bounds equal `R`. -/
theorem roundFixedTwoNext_eq_of_eq {a R : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    roundFixedTwoNext a R (a * R) = R := by
  rw [roundFixedTwoNext_eq_div_of_le ha ha1 (le_refl _)]
  field_simp [ha.ne']

/-- The step constraint is tight throughout the step-limited regime. -/
theorem roundFixedTwo_step_eq_of_le {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : x ≤ a * R) : a * roundFixedTwoNext a R x = x := by
  rw [roundFixedTwoNext_eq_div_of_le ha ha1 h]
  field_simp [ha.ne']

/-- The stock constraint is tight throughout the stock-limited regime. -/
theorem roundFixedTwo_stock_eq_of_ge {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : a * R ≤ x) :
    x + (1 - a) * roundFixedTwoNext a R x = R := by
  rw [roundFixedTwoNext_eq_stock_div_of_ge ha ha1 h]
  have hb : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hcancel : (1 - a) * ((R - x) / (1 - a)) = R - x := by
    field_simp [hb]
  rw [hcancel]
  ring

/-- Total use of the explicit two-round optimum, before splitting into regimes. -/
theorem roundTotalUse_roundFixedTwo (a R x : ℝ) :
    roundTotalUse a 2 (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) =
      x + (1 - a) * roundFixedTwoNext a R x := by
  rw [roundTotalUse_twoLevelPlan a (by norm_num : 0 < 2)]
  norm_num

/-- Strictly inside the step-limited regime, total use is strictly below the
stock bound: the stock constraint is slack. -/
theorem roundTotalUse_roundFixedTwo_lt_of_lt {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : x < a * R) :
    roundTotalUse a 2 (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) < R := by
  rw [roundTotalUse_roundFixedTwo, roundFixedTwoNext_eq_div_of_le ha ha1 h.le]
  have htotal : x + (1 - a) * (x / a) = x / a := by
    field_simp [ha.ne']
    ring
  rw [htotal]
  apply (div_lt_iff₀ ha).2
  simpa [mul_comm] using h

/-- Strictly inside the stock-limited regime, the step constraint is slack. -/
theorem roundFixedTwo_step_lt_of_gt {a R x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : a * R < x) : a * roundFixedTwoNext a R x < x := by
  rw [roundFixedTwoNext_eq_stock_div_of_ge ha ha1 h.le, ← mul_div_assoc]
  apply (div_lt_iff₀ (sub_pos.mpr ha1)).2
  calc
    a * (R - x) = a * R - a * x := by ring
    _ < x - a * x := sub_lt_sub_right h _
    _ = x * (1 - a) := by ring

/-- At the crossing, both constraints are tight. -/
theorem roundFixedTwo_boundary_tight {a R : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    a * roundFixedTwoNext a R (a * R) = a * R ∧
      a * R + (1 - a) * roundFixedTwoNext a R (a * R) = R := by
  rw [roundFixedTwoNext_eq_of_eq ha ha1]
  constructor
  · rfl
  · ring

/-- Closed form of the optimal two-round loss in the step-limited regime. -/
theorem roundLoss_roundFixedTwo_of_le {a R x g θ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) (h : x ≤ a * R) :
    roundLoss g θ 2 (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) =
      (1 + g * a ^ θ) * x ^ (-θ) := by
  rw [roundLoss_roundFixedTwo, roundFixedTwoNext_eq_div_of_le ha ha1 h]
  have hpow : (x / a) ^ (-θ) = a ^ θ * x ^ (-θ) := by
    rw [Real.div_rpow hx.le ha.le, Real.rpow_neg ha.le, div_inv_eq_mul]
    ring
  rw [hpow]
  ring

/-- Closed form of the optimal two-round loss in the stock-limited regime. -/
theorem roundLoss_roundFixedTwo_of_ge {a R x g θ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : a * R ≤ x) :
    roundLoss g θ 2 (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) =
      x ^ (-θ) + g * ((R - x) / (1 - a)) ^ (-θ) := by
  rw [roundLoss_roundFixedTwo, roundFixedTwoNext_eq_stock_div_of_ge ha ha1 h]

/-- A stock-limited numerical instance: `a = 1/2`, `R = 2`, `x = 3/2`,
`g = 1/4`, `θ = 1`.  The optimal date-one count is one and the stock constraint
is tight. -/
theorem roundFixedTwoNext_stockLimited_instance :
    roundFixedTwoNext (1 / 2) 2 (3 / 2) = 1 := by
  norm_num [roundFixedTwoNext, min_def]

/-- The explicit profile is optimal in the stock-limited numerical instance. -/
theorem roundLeastLossFrom_two_stockLimited_instance :
    RoundLeastLossFrom 2 (1 / 2) 2 (3 / 2) (1 / 4) 1
      (roundTwoLevelPlan 2 (3 / 2) 1) := by
  simpa only [roundFixedTwoNext_stockLimited_instance] using
    (roundLeastLossFrom_two (a := (1 / 2 : ℝ)) (R := (2 : ℝ)) (x := (3 / 2 : ℝ))
      (g := (1 / 4 : ℝ)) (θ := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

/-- Every optimal plan in the stock-limited numerical instance has loss `11/12`. -/
theorem roundLeastLossFrom_two_stockLimited_instance_loss_eq {V : ℕ → ℝ}
    (hV : RoundLeastLossFrom 2 (1 / 2) 2 (3 / 2) (1 / 4) 1 V) :
    roundLoss (1 / 4) 1 2 V = 11 / 12 := by
  rw [roundLeastLossFrom_two_loss_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hV,
    roundFixedTwoNext_stockLimited_instance]
  norm_num [Real.rpow_neg_one]

/-- The stock constraint is exactly tight in the numerical instance. -/
theorem roundTotalUse_two_stockLimited_instance :
    roundTotalUse (1 / 2) 2 (roundTwoLevelPlan 2 (3 / 2) 1) = 2 := by
  norm_num [roundTotalUse, Finset.sum_range_succ, roundTwoLevelPlan]

/-- A step-limited numerical instance with the same parameters except `x = 1/2`.
The optimal date-one count is again one, but now the stock constraint is slack. -/
theorem roundFixedTwoNext_stepLimited_instance :
    roundFixedTwoNext (1 / 2) 2 (1 / 2) = 1 := by
  norm_num [roundFixedTwoNext, min_def]

/-- The explicit profile is optimal in the step-limited numerical instance. -/
theorem roundLeastLossFrom_two_stepLimited_instance :
    RoundLeastLossFrom 2 (1 / 2) 2 (1 / 2) (1 / 4) 1
      (roundTwoLevelPlan 2 (1 / 2) 1) := by
  simpa only [roundFixedTwoNext_stepLimited_instance] using
    (roundLeastLossFrom_two (a := (1 / 2 : ℝ)) (R := (2 : ℝ)) (x := (1 / 2 : ℝ))
      (g := (1 / 4 : ℝ)) (θ := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

/-- Every optimal plan in the step-limited numerical instance has loss `9/4`. -/
theorem roundLeastLossFrom_two_stepLimited_instance_loss_eq {V : ℕ → ℝ}
    (hV : RoundLeastLossFrom 2 (1 / 2) 2 (1 / 2) (1 / 4) 1 V) :
    roundLoss (1 / 4) 1 2 V = 9 / 4 := by
  rw [roundLeastLossFrom_two_loss_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hV,
    roundFixedTwoNext_stepLimited_instance]
  norm_num [Real.rpow_neg_one]

/-- In the step-limited numerical instance the step constraint is tight and
total use is exactly one, strictly below the stock bound two. -/
theorem roundFixedTwo_stepLimited_instance_tightness :
    (1 / 2) * roundTwoLevelPlan 2 (1 / 2) 1 1 = 1 / 2 ∧
      roundTotalUse (1 / 2) 2 (roundTwoLevelPlan 2 (1 / 2) 1) = 1 := by
  constructor <;>
    norm_num [roundTotalUse, Finset.sum_range_succ, roundTwoLevelPlan]

end SafeAgents.TwoRates
