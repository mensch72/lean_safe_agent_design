import Trial.Power.OwnReference.ParBranchCollapseRefinements

/-!
# Mixed-branch symmetry laws for the explicit `Par` references

The merged branch-order files treat high/low, middle/middle, and
penalty-high/penalty-low sums separately.  This file gives the corresponding
exact sign criteria for the mixed pairs, using the unit parameter shifts and
the two normal forms of the middle reference.
-/

namespace SafeAgents.Constrained.ParOwnBranch

/-- A high reference and a penalised low reference sum to less than `1/2`
exactly when their shifted strengths have negative sum. -/
theorem highRef_add_penaltyLowRef_lt_half_iff (a b : ℝ) :
    highRef a + penaltyLowRef b < 1 / 2 ↔ a + b + 1 < 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, highRef_add_lowRef_lt_half_iff]
  constructor <;> intro h <;> linarith

/-- A high reference and a penalised low reference sum to `1/2` exactly when
their shifted strengths sum to zero. -/
theorem highRef_add_penaltyLowRef_eq_half_iff (a b : ℝ) :
    highRef a + penaltyLowRef b = 1 / 2 ↔ a + b + 1 = 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, highRef_add_lowRef_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- A high reference and a penalised low reference sum to more than `1/2`
exactly when their shifted strengths have positive sum. -/
theorem half_lt_highRef_add_penaltyLowRef_iff (a b : ℝ) :
    1 / 2 < highRef a + penaltyLowRef b ↔ 0 < a + b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, half_lt_highRef_add_lowRef_iff]
  constructor <;> intro h <;> linarith

/-- A penalised high reference and a low reference sum to less than `1/2`
exactly when their shifted strengths have negative sum. -/
theorem penaltyHighRef_add_lowRef_lt_half_iff (a b : ℝ) :
    penaltyHighRef a + lowRef b < 1 / 2 ↔ a + b + 1 < 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_add_lowRef_lt_half_iff]
  constructor <;> intro h <;> linarith

/-- A penalised high reference and a low reference sum to `1/2` exactly when
their shifted strengths sum to zero. -/
theorem penaltyHighRef_add_lowRef_eq_half_iff (a b : ℝ) :
    penaltyHighRef a + lowRef b = 1 / 2 ↔ a + b + 1 = 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_add_lowRef_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- A penalised high reference and a low reference sum to more than `1/2`
exactly when their shifted strengths have positive sum. -/
theorem half_lt_penaltyHighRef_add_lowRef_iff (a b : ℝ) :
    1 / 2 < penaltyHighRef a + lowRef b ↔ 0 < a + b + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, half_lt_highRef_add_lowRef_iff]
  constructor <;> intro h <;> linarith

/-- A high and a middle reference sum to less than `3/2` exactly when
`a + 2t` is negative. -/
theorem highRef_add_midRef_lt_three_halves_iff (a t : ℝ) :
    highRef a + midRef t < 3 / 2 ↔ a + 2 * t < 0 := by
  rw [midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : highRef a + lowRef (2 * t) < 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_lt_half_iff a (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : highRef a + lowRef (2 * t) < 1 / 2 :=
      (highRef_add_lowRef_lt_half_iff a (2 * t)).2 (by linarith)
    linarith

/-- A high and a middle reference sum to `3/2` exactly when `a + 2t` is zero. -/
theorem highRef_add_midRef_eq_three_halves_iff (a t : ℝ) :
    highRef a + midRef t = 3 / 2 ↔ a + 2 * t = 0 := by
  rw [midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : highRef a + lowRef (2 * t) = 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_eq_half_iff a (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : highRef a + lowRef (2 * t) = 1 / 2 :=
      (highRef_add_lowRef_eq_half_iff a (2 * t)).2 (by linarith)
    linarith

/-- A high and a middle reference sum to more than `3/2` exactly when
`a + 2t` is positive. -/
theorem three_halves_lt_highRef_add_midRef_iff (a t : ℝ) :
    3 / 2 < highRef a + midRef t ↔ 0 < a + 2 * t := by
  rw [midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : 1 / 2 < highRef a + lowRef (2 * t) := by linarith
    have ha := (half_lt_highRef_add_lowRef_iff a (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : 1 / 2 < highRef a + lowRef (2 * t) :=
      (half_lt_highRef_add_lowRef_iff a (2 * t)).2 (by linarith)
    linarith

/-- A middle and a low reference sum to less than `-1/2` exactly when
`2t + a` is negative. -/
theorem midRef_add_lowRef_lt_neg_half_iff (t a : ℝ) :
    midRef t + lowRef a < -1 / 2 ↔ 2 * t + a < 0 := by
  rw [midRef_eq_highRef_sub_one]
  constructor
  · intro h
    have hhigh : highRef (2 * t) + lowRef a < 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_lt_half_iff (2 * t) a).1 hhigh
    linarith
  · intro h
    have hhigh : highRef (2 * t) + lowRef a < 1 / 2 :=
      (highRef_add_lowRef_lt_half_iff (2 * t) a).2 (by linarith)
    linarith

/-- A middle and a low reference sum to `-1/2` exactly when `2t + a` is zero. -/
theorem midRef_add_lowRef_eq_neg_half_iff (t a : ℝ) :
    midRef t + lowRef a = -1 / 2 ↔ 2 * t + a = 0 := by
  rw [midRef_eq_highRef_sub_one]
  constructor
  · intro h
    have hhigh : highRef (2 * t) + lowRef a = 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_eq_half_iff (2 * t) a).1 hhigh
    linarith
  · intro h
    have hhigh : highRef (2 * t) + lowRef a = 1 / 2 :=
      (highRef_add_lowRef_eq_half_iff (2 * t) a).2 (by linarith)
    linarith

/-- A middle and a low reference sum to more than `-1/2` exactly when
`2t + a` is positive. -/
theorem neg_half_lt_midRef_add_lowRef_iff (t a : ℝ) :
    -1 / 2 < midRef t + lowRef a ↔ 0 < 2 * t + a := by
  rw [midRef_eq_highRef_sub_one]
  constructor
  · intro h
    have hhigh : 1 / 2 < highRef (2 * t) + lowRef a := by linarith
    have ha := (half_lt_highRef_add_lowRef_iff (2 * t) a).1 hhigh
    linarith
  · intro h
    have hhigh : 1 / 2 < highRef (2 * t) + lowRef a :=
      (half_lt_highRef_add_lowRef_iff (2 * t) a).2 (by linarith)
    linarith

/-- A penalised high and a middle reference sum to less than `3/2` exactly
when `a + 2t + 1` is negative. -/
theorem penaltyHighRef_add_midRef_lt_three_halves_iff (a t : ℝ) :
    penaltyHighRef a + midRef t < 3 / 2 ↔ a + 2 * t + 1 < 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : highRef (a + 1) + lowRef (2 * t) < 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_lt_half_iff (a + 1) (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : highRef (a + 1) + lowRef (2 * t) < 1 / 2 :=
      (highRef_add_lowRef_lt_half_iff (a + 1) (2 * t)).2 (by linarith)
    linarith

/-- A penalised high and a middle reference sum to `3/2` exactly when
`a + 2t + 1` is zero. -/
theorem penaltyHighRef_add_midRef_eq_three_halves_iff (a t : ℝ) :
    penaltyHighRef a + midRef t = 3 / 2 ↔ a + 2 * t + 1 = 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : highRef (a + 1) + lowRef (2 * t) = 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_eq_half_iff (a + 1) (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : highRef (a + 1) + lowRef (2 * t) = 1 / 2 :=
      (highRef_add_lowRef_eq_half_iff (a + 1) (2 * t)).2 (by linarith)
    linarith

/-- A penalised high and a middle reference sum to more than `3/2` exactly
when `a + 2t + 1` is positive. -/
theorem three_halves_lt_penaltyHighRef_add_midRef_iff (a t : ℝ) :
    3 / 2 < penaltyHighRef a + midRef t ↔ 0 < a + 2 * t + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, midRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hlow : 1 / 2 < highRef (a + 1) + lowRef (2 * t) := by linarith
    have ha := (half_lt_highRef_add_lowRef_iff (a + 1) (2 * t)).1 hlow
    linarith
  · intro h
    have hlow : 1 / 2 < highRef (a + 1) + lowRef (2 * t) :=
      (half_lt_highRef_add_lowRef_iff (a + 1) (2 * t)).2 (by linarith)
    linarith

/-- A middle and a penalised low reference sum to less than `-1/2` exactly
when `2t + a + 1` is negative. -/
theorem midRef_add_penaltyLowRef_lt_neg_half_iff (t a : ℝ) :
    midRef t + penaltyLowRef a < -1 / 2 ↔ 2 * t + a + 1 < 0 := by
  rw [midRef_eq_highRef_sub_one, penaltyLowRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hhigh : highRef (2 * t) + lowRef (a + 1) < 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_lt_half_iff (2 * t) (a + 1)).1 hhigh
    linarith
  · intro h
    have hhigh : highRef (2 * t) + lowRef (a + 1) < 1 / 2 :=
      (highRef_add_lowRef_lt_half_iff (2 * t) (a + 1)).2 (by linarith)
    linarith

/-- A middle and a penalised low reference sum to `-1/2` exactly when
`2t + a + 1` is zero. -/
theorem midRef_add_penaltyLowRef_eq_neg_half_iff (t a : ℝ) :
    midRef t + penaltyLowRef a = -1 / 2 ↔ 2 * t + a + 1 = 0 := by
  rw [midRef_eq_highRef_sub_one, penaltyLowRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hhigh : highRef (2 * t) + lowRef (a + 1) = 1 / 2 := by linarith
    have ha := (highRef_add_lowRef_eq_half_iff (2 * t) (a + 1)).1 hhigh
    linarith
  · intro h
    have hhigh : highRef (2 * t) + lowRef (a + 1) = 1 / 2 :=
      (highRef_add_lowRef_eq_half_iff (2 * t) (a + 1)).2 (by linarith)
    linarith

/-- A middle and a penalised low reference sum to more than `-1/2` exactly
when `2t + a + 1` is positive. -/
theorem neg_half_lt_midRef_add_penaltyLowRef_iff (t a : ℝ) :
    -1 / 2 < midRef t + penaltyLowRef a ↔ 0 < 2 * t + a + 1 := by
  rw [midRef_eq_highRef_sub_one, penaltyLowRef_eq_lowRef_add_one]
  constructor
  · intro h
    have hhigh : 1 / 2 < highRef (2 * t) + lowRef (a + 1) := by linarith
    have ha := (half_lt_highRef_add_lowRef_iff (2 * t) (a + 1)).1 hhigh
    linarith
  · intro h
    have hhigh : 1 / 2 < highRef (2 * t) + lowRef (a + 1) :=
      (half_lt_highRef_add_lowRef_iff (2 * t) (a + 1)).2 (by linarith)
    linarith

end SafeAgents.Constrained.ParOwnBranch
