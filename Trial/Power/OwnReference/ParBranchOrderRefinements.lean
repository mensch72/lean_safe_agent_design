import Trial.Power.OwnReference.ParPenaltyBranchStrengthStatics

/-!
# Cross-branch order and symmetry refinements for the explicit `Par` references

The five explicit reference branches occupy three uniformly separated ranges.
This file records the remaining low/high comparisons and quantitative gaps.
It also upgrades the two opposite-parameter symmetry identities to exact sign
criteria: each sum is below, equal to, or above `1/2` according as the sum of
its parameters is negative, zero, or positive.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-! ### Universal low/high separation -/

/-- Every unpenalised low reference is below every unpenalised high reference. -/
theorem lowRef_lt_highRef (a b : ℝ) : lowRef a < highRef b := by
  linarith [lowRef_lt_neg_half a, one_lt_highRef b]

/-- Every unpenalised low reference is below every penalised high reference. -/
theorem lowRef_lt_penaltyHighRef (a b : ℝ) : lowRef a < penaltyHighRef b := by
  linarith [lowRef_lt_neg_half a, one_lt_penaltyHighRef b]

/-- Every penalised low reference is below every unpenalised high reference. -/
theorem penaltyLowRef_lt_highRef (a b : ℝ) : penaltyLowRef a < highRef b := by
  linarith [penaltyLowRef_lt_neg_half a, one_lt_highRef b]

/-- Every penalised low reference is below every penalised high reference. -/
theorem penaltyLowRef_lt_penaltyHighRef (a b : ℝ) :
    penaltyLowRef a < penaltyHighRef b := by
  linarith [penaltyLowRef_lt_neg_half a, one_lt_penaltyHighRef b]

/-! ### Quantitative separation gaps -/

/-- The unpenalised high and low ranges are separated by more than `3/2`. -/
theorem three_halves_lt_highRef_sub_lowRef (a b : ℝ) :
    3 / 2 < highRef a - lowRef b := by
  linarith [one_lt_highRef a, lowRef_lt_neg_half b]

/-- The penalised high and low ranges are separated by more than `3/2`. -/
theorem three_halves_lt_penaltyHighRef_sub_penaltyLowRef (a b : ℝ) :
    3 / 2 < penaltyHighRef a - penaltyLowRef b := by
  linarith [one_lt_penaltyHighRef a, penaltyLowRef_lt_neg_half b]

/-- Every high reference exceeds every middle reference by more than `1/2`. -/
theorem one_half_lt_highRef_sub_midRef (a t : ℝ) :
    1 / 2 < highRef a - midRef t := by
  linarith [one_lt_highRef a, midRef_lt_half t]

/-- Every middle reference exceeds every low reference by more than `1/2`. -/
theorem one_half_lt_midRef_sub_lowRef (t a : ℝ) :
    1 / 2 < midRef t - lowRef a := by
  linarith [midRef_pos t, lowRef_lt_neg_half a]

/-! ### Exact high/low symmetry signs -/

/-- The high/low reference sum is below `1/2` exactly when the parameters
have negative sum. -/
theorem highRef_add_lowRef_lt_half_iff (a b : ℝ) :
    highRef a + lowRef b < 1 / 2 ↔ a + b < 0 := by
  constructor
  · intro h
    by_contra! hab
    have hle : lowRef (-a) ≤ lowRef b :=
      lowRef_strictMono.monotone (show -a ≤ b by linarith)
    linarith [highRef_add_lowRef_neg a]
  · intro hab
    have hlt : lowRef b < lowRef (-a) :=
      lowRef_strictMono (show b < -a by linarith)
    linarith [highRef_add_lowRef_neg a]

/-- The high/low reference sum equals `1/2` exactly for opposite parameters. -/
theorem highRef_add_lowRef_eq_half_iff (a b : ℝ) :
    highRef a + lowRef b = 1 / 2 ↔ a + b = 0 := by
  constructor
  · intro h
    have heq : lowRef b = lowRef (-a) := by
      linarith [highRef_add_lowRef_neg a]
    have hb : b = -a := lowRef_strictMono.injective heq
    linarith
  · intro hab
    have hb : b = -a := by linarith
    rw [hb]
    exact highRef_add_lowRef_neg a

/-- The high/low reference sum is above `1/2` exactly when the parameters
have positive sum. -/
theorem half_lt_highRef_add_lowRef_iff (a b : ℝ) :
    1 / 2 < highRef a + lowRef b ↔ 0 < a + b := by
  constructor
  · intro h
    by_contra! hab
    have hle : lowRef b ≤ lowRef (-a) :=
      lowRef_strictMono.monotone (show b ≤ -a by linarith)
    linarith [highRef_add_lowRef_neg a]
  · intro hab
    have hlt : lowRef (-a) < lowRef b :=
      lowRef_strictMono (show -a < b by linarith)
    linarith [highRef_add_lowRef_neg a]

/-! ### Exact middle-branch symmetry signs -/

/-- The sum of two middle references is below `1/2` exactly when their
parameters have negative sum. -/
theorem midRef_add_midRef_lt_half_iff (s t : ℝ) :
    midRef s + midRef t < 1 / 2 ↔ s + t < 0 := by
  constructor
  · intro h
    by_contra! hst
    have hle : midRef (-s) ≤ midRef t :=
      midRef_strictMono.monotone (show -s ≤ t by linarith)
    linarith [midRef_add_midRef_neg s]
  · intro hst
    have hlt : midRef t < midRef (-s) :=
      midRef_strictMono (show t < -s by linarith)
    linarith [midRef_add_midRef_neg s]

/-- Two middle references sum to `1/2` exactly for opposite parameters. -/
theorem midRef_add_midRef_eq_half_iff (s t : ℝ) :
    midRef s + midRef t = 1 / 2 ↔ s + t = 0 := by
  constructor
  · intro h
    have heq : midRef t = midRef (-s) := by
      linarith [midRef_add_midRef_neg s]
    have ht : t = -s := midRef_strictMono.injective heq
    linarith
  · intro hst
    have ht : t = -s := by linarith
    rw [ht]
    exact midRef_add_midRef_neg s

/-- The sum of two middle references is above `1/2` exactly when their
parameters have positive sum. -/
theorem half_lt_midRef_add_midRef_iff (s t : ℝ) :
    1 / 2 < midRef s + midRef t ↔ 0 < s + t := by
  constructor
  · intro h
    by_contra! hst
    have hle : midRef t ≤ midRef (-s) :=
      midRef_strictMono.monotone (show t ≤ -s by linarith)
    linarith [midRef_add_midRef_neg s]
  · intro hst
    have hlt : midRef (-s) < midRef t :=
      midRef_strictMono (show -s < t by linarith)
    linarith [midRef_add_midRef_neg s]

end SafeAgents.Constrained.ParOwnBranch
