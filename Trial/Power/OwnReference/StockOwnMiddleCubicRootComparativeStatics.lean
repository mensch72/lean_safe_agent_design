import Trial.Power.OwnReference.StockOwnMiddleCubicRootRegimes

/-!
# Comparative statics of the three roots in the constant term

For a monic cubic with three ordered real roots, lowering only its constant
term moves the two outer roots to the right and the middle root to the left.
The proof evaluates the lowered cubic at each old root and uses the root
factorisation together with interlacing by the two critical points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootComparativeStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

/-- Lowering the constant term of a monic cubic with three ordered roots moves
the smallest and largest roots strictly upward and the middle root strictly
downward.  The quadratic and linear coefficients remain fixed. -/
theorem monicCubic_ordered_roots_lt_of_constantTerm_lt
    {A B C₁ C₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hC : C₂ < C₁)
    (hu₁ : u₁ ^ 3 + A * u₁ ^ 2 + B * u₁ + C₁ = 0)
    (hv₁ : v₁ ^ 3 + A * v₁ ^ 2 + B * v₁ + C₁ = 0)
    (hw₁ : w₁ ^ 3 + A * w₁ ^ 2 + B * w₁ + C₁ = 0)
    (hu₂ : u₂ ^ 3 + A * u₂ ^ 2 + B * u₂ + C₂ = 0)
    (hv₂ : v₂ ^ 3 + A * v₂ ^ 2 + B * v₂ + C₂ = 0)
    (hw₂ : w₂ ^ 3 + A * w₂ ^ 2 + B * w₂ + C₂ = 0)
    (huv₁ : u₁ < v₁) (hvw₁ : v₁ < w₁)
    (huv₂ : u₂ < v₂) (hvw₂ : v₂ < w₂) :
    u₁ < u₂ ∧ v₂ < v₁ ∧ w₁ < w₂ := by
  let l := monicCubicLowerCriticalPoint A B
  let r := monicCubicUpperCriticalPoint A B
  have hi₁ := monicCubic_criticalPoints_interlace_of_three_ordered_roots
    hu₁ hv₁ hw₁ huv₁ hvw₁
  have hi₂ := monicCubic_criticalPoints_interlace_of_three_ordered_roots
    hu₂ hv₂ hw₂ huv₂ hvw₂
  change 0 < A ^ 2 - 3 * B ∧ u₁ < l ∧ l < v₁ ∧ v₁ < r ∧ r < w₁ at hi₁
  change 0 < A ^ 2 - 3 * B ∧ u₂ < l ∧ l < v₂ ∧ v₂ < r ∧ r < w₂ at hi₂
  have hfactor (t : ℝ) : t ^ 3 + A * t ^ 2 + B * t + C₂ =
      (t - u₂) * (t - v₂) * (t - w₂) :=
    monicCubic_eq_root_factor_of_three_ordered_roots hu₂ hv₂ hw₂ huv₂ hvw₂
  have hvalue (t : ℝ) (ht : t ^ 3 + A * t ^ 2 + B * t + C₁ = 0) :
      t ^ 3 + A * t ^ 2 + B * t + C₂ = C₂ - C₁ := by
    calc
      t ^ 3 + A * t ^ 2 + B * t + C₂ =
          (t ^ 3 + A * t ^ 2 + B * t + C₁) + (C₂ - C₁) := by ring
      _ = C₂ - C₁ := by rw [ht]; ring
  have hneg (t : ℝ) (ht : t ^ 3 + A * t ^ 2 + B * t + C₁ = 0) :
      (t - u₂) * (t - v₂) * (t - w₂) < 0 := by
    rw [← hfactor, hvalue t ht]
    exact sub_neg.mpr hC
  have neg_left_of_mul_neg_right_pos {a b : ℝ} (h : a * b < 0) (hb : 0 < b) :
      a < 0 := by
    rcases mul_neg_iff.mp h with h' | h'
    · linarith [h'.2]
    · exact h'.1
  have neg_right_of_mul_neg_left_pos {a b : ℝ} (h : a * b < 0) (ha : 0 < a) :
      b < 0 := by
    rcases mul_neg_iff.mp h with h' | h'
    · exact h'.2
    · linarith [h'.1]
  have pos_right_of_mul_neg_left_neg {a b : ℝ} (h : a * b < 0) (ha : a < 0) :
      0 < b := by
    rcases mul_neg_iff.mp h with h' | h'
    · linarith [h'.1]
    · exact h'.2
  have hu₁v₂ : u₁ < v₂ := hi₁.2.1.trans hi₂.2.2.1
  have hu₁w₂ : u₁ < w₂ :=
    hu₁v₂.trans (hi₂.2.2.2.1.trans hi₂.2.2.2.2)
  have hu : u₁ < u₂ := by
    have h := hneg u₁ hu₁
    have hp : 0 < (u₁ - v₂) * (u₁ - w₂) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hu₁v₂) (sub_neg.mpr hu₁w₂)
    have h' : (u₁ - u₂) * ((u₁ - v₂) * (u₁ - w₂)) < 0 := by
      calc
        (u₁ - u₂) * ((u₁ - v₂) * (u₁ - w₂)) =
            (u₁ - u₂) * (u₁ - v₂) * (u₁ - w₂) := by ring
        _ < 0 := h
    have := neg_left_of_mul_neg_right_pos h' hp
    linarith
  have hu₂v₁ : u₂ < v₁ := hi₂.2.1.trans hi₁.2.2.1
  have hv₁w₂ : v₁ < w₂ := hi₁.2.2.2.1.trans hi₂.2.2.2.2
  have hv : v₂ < v₁ := by
    have h := hneg v₁ hv₁
    have hp : (v₁ - u₂) * (v₁ - w₂) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hu₂v₁) (sub_neg.mpr hv₁w₂)
    have h' : ((v₁ - u₂) * (v₁ - w₂)) * (v₁ - v₂) < 0 := by
      calc
        ((v₁ - u₂) * (v₁ - w₂)) * (v₁ - v₂) =
            (v₁ - u₂) * (v₁ - v₂) * (v₁ - w₂) := by ring
        _ < 0 := h
    have := pos_right_of_mul_neg_left_neg h' hp
    linarith
  have hrw₁ : r < w₁ := hi₁.2.2.2.2
  have hu₂w₁ : u₂ < w₁ :=
    (hi₂.2.1.trans (hi₂.2.2.1.trans hi₂.2.2.2.1)).trans hrw₁
  have hv₂w₁ : v₂ < w₁ := hi₂.2.2.2.1.trans hrw₁
  have hw : w₁ < w₂ := by
    have h := hneg w₁ hw₁
    have hp : 0 < (w₁ - u₂) * (w₁ - v₂) :=
      mul_pos (sub_pos.mpr hu₂w₁) (sub_pos.mpr hv₂w₁)
    have h' : ((w₁ - u₂) * (w₁ - v₂)) * (w₁ - w₂) < 0 := by
      calc
        ((w₁ - u₂) * (w₁ - v₂)) * (w₁ - w₂) =
            (w₁ - u₂) * (w₁ - v₂) * (w₁ - w₂) := by ring
        _ < 0 := h
    have := neg_right_of_mul_neg_left_pos h' hp
    linarith
  exact ⟨hu, hv, hw⟩

/-- For the middle-regime loss cubic
`L³ - U L² + V² L - H V²`, increasing `H` with `U` and `V` fixed moves the
smallest and largest loss roots strictly upward and the middle loss root
strictly downward. -/
theorem middleLossCubic_ordered_roots_lt_of_holdLoss_lt
    {U V H₁ H₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hV : V ≠ 0) (hH : H₁ < H₂)
    (hu₁ : u₁ ^ 3 - U * u₁ ^ 2 + V ^ 2 * u₁ - H₁ * V ^ 2 = 0)
    (hv₁ : v₁ ^ 3 - U * v₁ ^ 2 + V ^ 2 * v₁ - H₁ * V ^ 2 = 0)
    (hw₁ : w₁ ^ 3 - U * w₁ ^ 2 + V ^ 2 * w₁ - H₁ * V ^ 2 = 0)
    (hu₂ : u₂ ^ 3 - U * u₂ ^ 2 + V ^ 2 * u₂ - H₂ * V ^ 2 = 0)
    (hv₂ : v₂ ^ 3 - U * v₂ ^ 2 + V ^ 2 * v₂ - H₂ * V ^ 2 = 0)
    (hw₂ : w₂ ^ 3 - U * w₂ ^ 2 + V ^ 2 * w₂ - H₂ * V ^ 2 = 0)
    (huv₁ : u₁ < v₁) (hvw₁ : v₁ < w₁)
    (huv₂ : u₂ < v₂) (hvw₂ : v₂ < w₂) :
    u₁ < u₂ ∧ v₂ < v₁ ∧ w₁ < w₂ := by
  have hVsq : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have hC : -(H₂ * V ^ 2) < -(H₁ * V ^ 2) := by
    have := mul_lt_mul_of_pos_right hH hVsq
    linarith
  apply monicCubic_ordered_roots_lt_of_constantTerm_lt
    (A := -U) (B := V ^ 2) (C₁ := -(H₁ * V ^ 2)) (C₂ := -(H₂ * V ^ 2)) hC
  · linear_combination hu₁
  · linear_combination hv₁
  · linear_combination hw₁
  · linear_combination hu₂
  · linear_combination hv₂
  · linear_combination hw₂
  · exact huv₁
  · exact hvw₁
  · exact huv₂
  · exact hvw₂

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootComparativeStatics
