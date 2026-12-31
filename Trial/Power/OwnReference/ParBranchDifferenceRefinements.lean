import Trial.Power.OwnReference.ParCrossBranchSymmetry

/-!
# Exact difference thresholds for the explicit `Par` references

The merged branch files record uniform lower bounds for reference gaps and
exact sign criteria for reference sums.  This file complements them with exact
sign criteria for reference differences.  A high/low difference crosses `2`
precisely when its two sigmoid arguments cross, while a high/middle or
middle/low difference crosses `1` in the same way.  The penalised branches
simply shift the corresponding sigmoid argument by one.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

private theorem add_half_sigmoid_sub_lt_self_iff (c a b : ℝ) :
    c + (Real.sigmoid a - Real.sigmoid b) / 2 < c ↔ a < b := by
  constructor
  · intro h
    have hs : Real.sigmoid a < Real.sigmoid b := by linarith
    exact Real.sigmoid_lt_iff.mp hs
  · intro h
    have hs : Real.sigmoid a < Real.sigmoid b := Real.sigmoid_lt_iff.mpr h
    linarith

private theorem add_half_sigmoid_sub_eq_self_iff (c a b : ℝ) :
    c + (Real.sigmoid a - Real.sigmoid b) / 2 = c ↔ a = b := by
  constructor
  · intro h
    have hs : Real.sigmoid a = Real.sigmoid b := by linarith
    exact Real.sigmoid_injective hs
  · intro h
    subst b
    ring

private theorem add_half_sigmoid_sub_gt_self_iff (c a b : ℝ) :
    c < c + (Real.sigmoid a - Real.sigmoid b) / 2 ↔ b < a := by
  constructor
  · intro h
    have hs : Real.sigmoid b < Real.sigmoid a := by linarith
    exact Real.sigmoid_lt_iff.mp hs
  · intro h
    have hs : Real.sigmoid b < Real.sigmoid a := Real.sigmoid_lt_iff.mpr h
    linarith

private theorem highRef_sub_lowRef_normal (a b : ℝ) :
    highRef a - lowRef b = 2 + (Real.sigmoid a - Real.sigmoid b) / 2 := by
  dsimp [highRef, lowRef]
  ring

private theorem highRef_sub_midRef_normal (a t : ℝ) :
    highRef a - midRef t = 1 + (Real.sigmoid a - Real.sigmoid (2 * t)) / 2 := by
  dsimp [highRef, midRef]
  ring

private theorem midRef_sub_lowRef_normal (t a : ℝ) :
    midRef t - lowRef a = 1 + (Real.sigmoid (2 * t) - Real.sigmoid a) / 2 := by
  dsimp [midRef, lowRef]
  ring

/-! ### High/low differences at threshold `2` -/

/-- The unpenalised high/low difference is below `2` exactly when the high
strength is below the low strength. -/
theorem highRef_sub_lowRef_lt_two_iff (a b : ℝ) :
    highRef a - lowRef b < 2 ↔ a < b := by
  rw [highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 2 a b

/-- The unpenalised high/low difference equals `2` exactly at equal strengths. -/
theorem highRef_sub_lowRef_eq_two_iff (a b : ℝ) :
    highRef a - lowRef b = 2 ↔ a = b := by
  rw [highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 2 a b

/-- The unpenalised high/low difference is above `2` exactly when the high
strength is above the low strength. -/
theorem two_lt_highRef_sub_lowRef_iff (a b : ℝ) :
    2 < highRef a - lowRef b ↔ b < a := by
  rw [highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 2 a b

/-- The two penalised references have difference below `2` exactly when their
unshifted strength parameters are ordered. -/
theorem penaltyHighRef_sub_penaltyLowRef_lt_two_iff (a b : ℝ) :
    penaltyHighRef a - penaltyLowRef b < 2 ↔ a < b := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    highRef_sub_lowRef_normal, add_half_sigmoid_sub_lt_self_iff]
  constructor <;> intro h <;> linarith

/-- The two penalised references have difference `2` exactly at equal unshifted
strength parameters. -/
theorem penaltyHighRef_sub_penaltyLowRef_eq_two_iff (a b : ℝ) :
    penaltyHighRef a - penaltyLowRef b = 2 ↔ a = b := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    highRef_sub_lowRef_normal, add_half_sigmoid_sub_eq_self_iff]
  constructor <;> intro h <;> linarith

/-- The two penalised references have difference above `2` exactly when their
unshifted strength parameters are strictly ordered in reverse. -/
theorem two_lt_penaltyHighRef_sub_penaltyLowRef_iff (a b : ℝ) :
    2 < penaltyHighRef a - penaltyLowRef b ↔ b < a := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    highRef_sub_lowRef_normal, add_half_sigmoid_sub_gt_self_iff]
  constructor <;> intro h <;> linarith

/-- A high reference minus a penalised low reference crosses `2` according to
the shifted comparison `a` versus `b + 1`. -/
theorem highRef_sub_penaltyLowRef_lt_two_iff (a b : ℝ) :
    highRef a - penaltyLowRef b < 2 ↔ a < b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 2 a (b + 1)

/-- A high reference minus a penalised low reference equals `2` exactly when
`a = b + 1`. -/
theorem highRef_sub_penaltyLowRef_eq_two_iff (a b : ℝ) :
    highRef a - penaltyLowRef b = 2 ↔ a = b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 2 a (b + 1)

/-- The reverse strict threshold law for a high reference minus a penalised low
reference. -/
theorem two_lt_highRef_sub_penaltyLowRef_iff (a b : ℝ) :
    2 < highRef a - penaltyLowRef b ↔ b + 1 < a := by
  rw [penaltyLowRef_eq_lowRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 2 a (b + 1)

/-- A penalised high reference minus a low reference crosses `2` according to
the shifted comparison `a + 1` versus `b`. -/
theorem penaltyHighRef_sub_lowRef_lt_two_iff (a b : ℝ) :
    penaltyHighRef a - lowRef b < 2 ↔ a + 1 < b := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 2 (a + 1) b

/-- A penalised high reference minus a low reference equals `2` exactly when
`a + 1 = b`. -/
theorem penaltyHighRef_sub_lowRef_eq_two_iff (a b : ℝ) :
    penaltyHighRef a - lowRef b = 2 ↔ a + 1 = b := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 2 (a + 1) b

/-- The reverse strict threshold law for a penalised high reference minus a low
reference. -/
theorem two_lt_penaltyHighRef_sub_lowRef_iff (a b : ℝ) :
    2 < penaltyHighRef a - lowRef b ↔ b < a + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 2 (a + 1) b

/-! ### High/middle and middle/low differences at threshold `1` -/

/-- A high/middle difference is below `1` exactly when `a < 2 * t`. -/
theorem highRef_sub_midRef_lt_one_iff (a t : ℝ) :
    highRef a - midRef t < 1 ↔ a < 2 * t := by
  rw [highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 1 a (2 * t)

/-- A high/middle difference equals `1` exactly when `a = 2 * t`. -/
theorem highRef_sub_midRef_eq_one_iff (a t : ℝ) :
    highRef a - midRef t = 1 ↔ a = 2 * t := by
  rw [highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 1 a (2 * t)

/-- A high/middle difference is above `1` exactly when `2 * t < a`. -/
theorem one_lt_highRef_sub_midRef_iff (a t : ℝ) :
    1 < highRef a - midRef t ↔ 2 * t < a := by
  rw [highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 1 a (2 * t)

/-- A penalised-high/middle difference is below `1` exactly when the shifted
high strength `a + 1` is below `2 * t`. -/
theorem penaltyHighRef_sub_midRef_lt_one_iff (a t : ℝ) :
    penaltyHighRef a - midRef t < 1 ↔ a + 1 < 2 * t := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 1 (a + 1) (2 * t)

/-- A penalised-high/middle difference equals `1` exactly when `a + 1 = 2 * t`. -/
theorem penaltyHighRef_sub_midRef_eq_one_iff (a t : ℝ) :
    penaltyHighRef a - midRef t = 1 ↔ a + 1 = 2 * t := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 1 (a + 1) (2 * t)

/-- A penalised-high/middle difference is above `1` exactly when `2 * t` is
below the shifted high strength `a + 1`. -/
theorem one_lt_penaltyHighRef_sub_midRef_iff (a t : ℝ) :
    1 < penaltyHighRef a - midRef t ↔ 2 * t < a + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_sub_midRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 1 (a + 1) (2 * t)

/-- A middle/low difference is below `1` exactly when `2 * t < a`. -/
theorem midRef_sub_lowRef_lt_one_iff (t a : ℝ) :
    midRef t - lowRef a < 1 ↔ 2 * t < a := by
  rw [midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 1 (2 * t) a

/-- A middle/low difference equals `1` exactly when `2 * t = a`. -/
theorem midRef_sub_lowRef_eq_one_iff (t a : ℝ) :
    midRef t - lowRef a = 1 ↔ 2 * t = a := by
  rw [midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 1 (2 * t) a

/-- A middle/low difference is above `1` exactly when `a < 2 * t`. -/
theorem one_lt_midRef_sub_lowRef_iff (t a : ℝ) :
    1 < midRef t - lowRef a ↔ a < 2 * t := by
  rw [midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 1 (2 * t) a

/-- A middle/penalised-low difference is below `1` exactly when `2 * t` is below
the shifted low strength `a + 1`. -/
theorem midRef_sub_penaltyLowRef_lt_one_iff (t a : ℝ) :
    midRef t - penaltyLowRef a < 1 ↔ 2 * t < a + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_lt_self_iff 1 (2 * t) (a + 1)

/-- A middle/penalised-low difference equals `1` exactly when `2 * t = a + 1`. -/
theorem midRef_sub_penaltyLowRef_eq_one_iff (t a : ℝ) :
    midRef t - penaltyLowRef a = 1 ↔ 2 * t = a + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_eq_self_iff 1 (2 * t) (a + 1)

/-- A middle/penalised-low difference is above `1` exactly when the shifted low
strength `a + 1` is below `2 * t`. -/
theorem one_lt_midRef_sub_penaltyLowRef_iff (t a : ℝ) :
    1 < midRef t - penaltyLowRef a ↔ a + 1 < 2 * t := by
  rw [penaltyLowRef_eq_lowRef_add_one, midRef_sub_lowRef_normal]
  exact add_half_sigmoid_sub_gt_self_iff 1 (2 * t) (a + 1)

end SafeAgents.Constrained.ParOwnBranch
