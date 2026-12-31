import Trial.Power.OwnReference.ParReferenceInflection

/-!
# Midpoint Jensen bounds at the explicit `Par` reference inflections

The merged inflection file gives strict convexity and concavity on half-lines.
This file records the resulting strict two-point midpoint inequalities for all
five explicit reference branches.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set

private theorem strictConvexOn_midpoint_lt {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConvexOn ℝ s f) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f ((a + b) / 2) < (f a + f b) / 2 := by
  have h := hf.2 ha hb hab
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have harg : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have hval : (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b = (f a + f b) / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [harg, hval] at h
  exact h

private theorem strictConcaveOn_midpoint_lt {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConcaveOn ℝ s f) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (f a + f b) / 2 < f ((a + b) / 2) := by
  have h := hf.2 ha hb hab
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have harg : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have hval : (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b = (f a + f b) / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [harg, hval] at h
  exact h

/-- The high reference lies strictly below its secant midpoint on the negative
strength half-line. -/
theorem highRef_midpoint_lt_average_of_nonpos {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hab : a ≠ b) :
    highRef ((a + b) / 2) < (highRef a + highRef b) / 2 := by
  exact strictConvexOn_midpoint_lt strictConvexOn_highRef_Iic_zero ha hb hab

/-- The high reference lies strictly above its secant midpoint on the positive
strength half-line. -/
theorem average_lt_highRef_midpoint_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (highRef a + highRef b) / 2 < highRef ((a + b) / 2) := by
  exact strictConcaveOn_midpoint_lt strictConcaveOn_highRef_Ici_zero ha hb hab

/-- The low reference lies strictly below its secant midpoint on the negative
strength half-line. -/
theorem lowRef_midpoint_lt_average_of_nonpos {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hab : a ≠ b) :
    lowRef ((a + b) / 2) < (lowRef a + lowRef b) / 2 := by
  exact strictConvexOn_midpoint_lt strictConvexOn_lowRef_Iic_zero ha hb hab

/-- The low reference lies strictly above its secant midpoint on the positive
strength half-line. -/
theorem average_lt_lowRef_midpoint_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (lowRef a + lowRef b) / 2 < lowRef ((a + b) / 2) := by
  exact strictConcaveOn_midpoint_lt strictConcaveOn_lowRef_Ici_zero ha hb hab

/-- The middle reference lies strictly below its secant midpoint on the
negative parameter half-line. -/
theorem midRef_midpoint_lt_average_of_nonpos {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hab : a ≠ b) :
    midRef ((a + b) / 2) < (midRef a + midRef b) / 2 := by
  exact strictConvexOn_midpoint_lt strictConvexOn_midRef_Iic_zero ha hb hab

/-- The middle reference lies strictly above its secant midpoint on the
positive parameter half-line. -/
theorem average_lt_midRef_midpoint_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (midRef a + midRef b) / 2 < midRef ((a + b) / 2) := by
  exact strictConcaveOn_midpoint_lt strictConcaveOn_midRef_Ici_zero ha hb hab

/-- The penalised high reference lies strictly below its secant midpoint below
its inflection at `-1`. -/
theorem penaltyHighRef_midpoint_lt_average_of_le_neg_one {a b : ℝ}
    (ha : a ≤ -1) (hb : b ≤ -1) (hab : a ≠ b) :
    penaltyHighRef ((a + b) / 2) < (penaltyHighRef a + penaltyHighRef b) / 2 := by
  exact strictConvexOn_midpoint_lt strictConvexOn_penaltyHighRef_Iic_neg_one ha hb hab

/-- The penalised high reference lies strictly above its secant midpoint above
its inflection at `-1`. -/
theorem average_lt_penaltyHighRef_midpoint_of_neg_one_le {a b : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hab : a ≠ b) :
    (penaltyHighRef a + penaltyHighRef b) / 2 < penaltyHighRef ((a + b) / 2) := by
  exact strictConcaveOn_midpoint_lt strictConcaveOn_penaltyHighRef_Ici_neg_one ha hb hab

/-- The penalised low reference lies strictly below its secant midpoint below
its inflection at `-1`. -/
theorem penaltyLowRef_midpoint_lt_average_of_le_neg_one {a b : ℝ}
    (ha : a ≤ -1) (hb : b ≤ -1) (hab : a ≠ b) :
    penaltyLowRef ((a + b) / 2) < (penaltyLowRef a + penaltyLowRef b) / 2 := by
  exact strictConvexOn_midpoint_lt strictConvexOn_penaltyLowRef_Iic_neg_one ha hb hab

/-- The penalised low reference lies strictly above its secant midpoint above
its inflection at `-1`. -/
theorem average_lt_penaltyLowRef_midpoint_of_neg_one_le {a b : ℝ}
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hab : a ≠ b) :
    (penaltyLowRef a + penaltyLowRef b) / 2 < penaltyLowRef ((a + b) / 2) := by
  exact strictConcaveOn_midpoint_lt strictConcaveOn_penaltyLowRef_Ici_neg_one ha hb hab

end SafeAgents.Constrained.ParOwnBranch
