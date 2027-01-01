import Trial.Rules.RoughHigherMoments

/-!
# Refined fourth moments of independent finite sums

The exact fourth-moment formula in `RoughHigherMoments` is combined with the
pointwise estimate `X⁴ ≤ b² X²` for `|X| ≤ b`.  Unlike the earlier corollary,
this keeps the actual coordinate variances and the negative diagonal correction.
-/

namespace SafeAgents.Events.HigherMomentsRefined

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BoundedDifferencesSharpness
open SafeAgents.Events.HigherMoments

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
variable {t : J → Finset Ξ} {w : J → Ξ → ℝ}

omit [Fintype J] [DecidableEq J] in
/-- For a coordinate bounded by `b`, its fourth moment is at most `b²` times
its second moment.  This is sharper than bounding the fourth moment by `b⁴`
when the second moment is small. -/
theorem axisMoment_four_le_sq_mul_axisMoment_two
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (j : J) :
    axisMoment t w X 4 j ≤ (b j) ^ 2 * axisMoment t w X 2 j := by
  unfold axisMoment
  calc
    (∑ x ∈ t j, w j x * X j x ^ 4) ≤
        ∑ x ∈ t j, w j x * ((b j) ^ 2 * X j x ^ 2) := by
      apply Finset.sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ ((hw j).1 x)
      have htwo : X j x ^ 2 ≤ (b j) ^ 2 :=
        sq_le_sq' (abs_le.mp (hbound j x hx)).1 (abs_le.mp (hbound j x hx)).2
      calc
        X j x ^ 4 = (X j x ^ 2) * (X j x ^ 2) := by ring
        _ ≤ (b j) ^ 2 * X j x ^ 2 :=
          mul_le_mul_of_nonneg_right htwo (sq_nonneg _)
    _ = (b j) ^ 2 * ∑ x ∈ t j, w j x * X j x ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- **Fourth-moment bound retaining every coordinate variance.**
If `V = ∑ μ₂,j`, the fourth moment is at most
`3V² + ∑ (b_j² μ₂,j - 3μ₂,j²)`.  For fair signed coordinates this inequality
is an equality. -/
theorem drawMean_coordinateSum_fourth_le_refined [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) ≤
      3 * (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 +
        ∑ j ∈ s, ((b j) ^ 2 * axisMoment t w X 2 j -
          3 * (axisMoment t w X 2 j) ^ 2) := by
  rw [drawMean_coordinateSum_fourth hw hcenter s]
  have hfour : (∑ j ∈ s, axisMoment t w X 4 j) ≤
      ∑ j ∈ s, (b j) ^ 2 * axisMoment t w X 2 j := by
    apply Finset.sum_le_sum
    intro j _
    exact axisMoment_four_le_sq_mul_axisMoment_two hw hbound j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Variance-sensitive fourth-moment bound with a small diagonal term.**
The quadratic inequality `b²v - 3v² ≤ b⁴/12` follows from
`(b² - 6v)² ≥ 0`. -/
theorem drawMean_coordinateSum_fourth_le_three_variance_sq_add_div_twelve
    [DecidableEq Ξ] (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) ≤
      3 * (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 +
        (∑ j ∈ s, (b j) ^ 4) / 12 := by
  refine (drawMean_coordinateSum_fourth_le_refined hw hcenter hbound s).trans ?_
  have hsum : (∑ j ∈ s, ((b j) ^ 2 * axisMoment t w X 2 j -
      3 * (axisMoment t w X 2 j) ^ 2)) ≤
      ∑ j ∈ s, (b j) ^ 4 / 12 := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg ((b j) ^ 2 - 6 * axisMoment t w X 2 j)]
  rw [Finset.sum_div]
  exact add_le_add (le_refl _) hsum

/-- **Bounded-coordinate refinement.**  Compared with
`drawMean_coordinateSum_fourth_le_bounds`, the final diagonal sum is divided
by twelve. -/
theorem drawMean_coordinateSum_fourth_le_bounds_refined [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) ≤
      3 * (∑ j ∈ s, (b j) ^ 2) ^ 2 + (∑ j ∈ s, (b j) ^ 4) / 12 := by
  refine (drawMean_coordinateSum_fourth_le_three_variance_sq_add_div_twelve
    hw hcenter hbound s).trans ?_
  have hsecond : (∑ j ∈ s, axisMoment t w X 2 j) ≤ ∑ j ∈ s, (b j) ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    exact axisMoment_two_le_sq hw hbound j
  have hnonneg : 0 ≤ ∑ j ∈ s, axisMoment t w X 2 j := by
    apply Finset.sum_nonneg
    intro j _
    exact axisMoment_two_nonneg hw X j
  have hsq : (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 ≤
      (∑ j ∈ s, (b j) ^ 2) ^ 2 := pow_le_pow_left₀ hnonneg hsecond 2
  exact add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) (le_refl _)

/-- **Refined fourth-moment tail bound.** -/
theorem drawMean_coordinateSum_rare_fourth_refined [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J)
    {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if a ≤ coordinateSum X s θ then 1 else 0) ≤
      (3 * (∑ j ∈ s, (b j) ^ 2) ^ 2 + (∑ j ∈ s, (b j) ^ 4) / 12) / a ^ 4 := by
  have hfourth := drawMean_coordinateSum_fourth_le_bounds_refined hw hcenter hbound s
  have hpoint : drawMean t w (fun θ => if a ≤ coordinateSum X s θ then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 4)⁻¹ * coordinateSum X s θ ^ 4 := by
    refine drawMean_mono hw fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hθ 4
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hfourth (by positivity)

end SafeAgents.Events.HigherMomentsRefined
