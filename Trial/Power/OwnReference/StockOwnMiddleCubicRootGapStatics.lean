import Trial.Power.OwnReference.StockOwnMiddleCubicRootCurvature

/-!
# Comparative statics and curvature of adjacent middle-cubic root gaps

Increasing only the constant term moves the smallest root down, the middle
root up and the largest root down.  Consequently the lower adjacent gap
strictly increases and the upper adjacent gap strictly decreases.  The ratio
of the lower gap to the upper gap therefore strictly increases.  The merged
root-curvature theorems also yield strict concavity of the lower gap below
the inflection point and of the upper gap above it.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootGapStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature

private theorem ordered_roots_lt_of_constantTerm_lt_of_isOrderedRootTriple
    {A B C₁ C₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hC : C₁ < C₂)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) :
    u₂ < u₁ ∧ v₁ < v₂ ∧ w₂ < w₁ := by
  exact monicCubic_ordered_roots_lt_of_constantTerm_lt
    (A := A) (B := B) (C₁ := C₂) (C₂ := C₁)
    (u₁ := u₂) (v₁ := v₂) (w₁ := w₂)
    (u₂ := u₁) (v₂ := v₁) (w₂ := w₁) hC
    (by simpa [monicCubicEval] using h₂.1)
    (by simpa [monicCubicEval] using h₂.2.1)
    (by simpa [monicCubicEval] using h₂.2.2.1)
    (by simpa [monicCubicEval] using h₁.1)
    (by simpa [monicCubicEval] using h₁.2.1)
    (by simpa [monicCubicEval] using h₁.2.2.1)
    h₂.2.2.2.1 h₂.2.2.2.2 h₁.2.2.2.1 h₁.2.2.2.2

/-- Increasing the constant term strictly increases the lower adjacent root
gap and strictly decreases the upper adjacent root gap. -/
theorem monicCubic_ordered_root_gaps_lt_of_constantTerm_lt
    {A B C₁ C₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hC : C₁ < C₂)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) :
    v₁ - u₁ < v₂ - u₂ ∧ w₂ - v₂ < w₁ - v₁ := by
  have h := ordered_roots_lt_of_constantTerm_lt_of_isOrderedRootTriple hC h₁ h₂
  constructor <;> linarith [h.1, h.2.1, h.2.2]

/-- Increasing the constant term strictly increases the ratio of the lower
adjacent root gap to the upper adjacent root gap. -/
theorem monicCubic_ordered_rootGapRatio_lt_of_constantTerm_lt
    {A B C₁ C₂ u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (hC : C₁ < C₂)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) :
    (v₁ - u₁) / (w₁ - v₁) < (v₂ - u₂) / (w₂ - v₂) := by
  have h := ordered_roots_lt_of_constantTerm_lt_of_isOrderedRootTriple hC h₁ h₂
  have hlower : v₁ - u₁ < v₂ - u₂ := by linarith [h.1, h.2.1]
  have hupper : w₂ - v₂ < w₁ - v₁ := by linarith [h.2.1, h.2.2]
  have hden₁ : 0 < w₁ - v₁ := sub_pos.mpr h₁.2.2.2.2
  have hden₂ : 0 < w₂ - v₂ := sub_pos.mpr h₂.2.2.2.2
  have hnum₂ : 0 < v₂ - u₂ := sub_pos.mpr h₂.2.2.2.1
  rw [div_lt_div_iff₀ hden₁ hden₂]
  exact (mul_lt_mul_of_pos_right hlower hden₂).trans
    (mul_lt_mul_of_pos_left hupper hnum₂)

/-- The lower adjacent root gap is strictly concave below the inflection
point: its value at a convex combination of constant terms lies strictly
above the same convex combination of the endpoint gaps. -/
theorem lowerRootGap_chord_lt_of_le
    {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv₁ : v₁ ≤ -A / 3) (hv₂ : v₂ ≤ -A / 3) :
    a * (v₁ - u₁) + b * (v₂ - u₂) < v - u := by
  have hu := leastRoot_lt_chord h h₁ h₂ hC hCne ha hb hab
  have hv := chord_lt_middleRoot_of_le h h₁ h₂ hC hCne ha hb hab hv₁ hv₂
  linarith

/-- The upper adjacent root gap is strictly concave above the inflection
point: its value at a convex combination of constant terms lies strictly
above the same convex combination of the endpoint gaps. -/
theorem upperRootGap_chord_lt_of_ge
    {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv₁ : -A / 3 ≤ v₁) (hv₂ : -A / 3 ≤ v₂) :
    a * (w₁ - v₁) + b * (w₂ - v₂) < w - v := by
  have hw := chord_lt_greatestRoot h h₁ h₂ hC hCne ha hb hab
  have hv := middleRoot_lt_chord_of_ge h h₁ h₂ hC hCne ha hb hab hv₁ hv₂
  linarith

/-- For the middle-regime loss cubic, increasing the hold loss strictly
 decreases the lower adjacent loss-root gap and strictly increases the upper
 adjacent loss-root gap. -/
theorem middleLossCubic_ordered_root_gaps_lt_of_holdLoss_lt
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
    v₂ - u₂ < v₁ - u₁ ∧ w₁ - v₁ < w₂ - v₂ := by
  have h := middleLossCubic_ordered_roots_lt_of_holdLoss_lt
    hV hH hu₁ hv₁ hw₁ hu₂ hv₂ hw₂ huv₁ hvw₁ huv₂ hvw₂
  constructor <;> linarith [h.1, h.2.1, h.2.2]

/-- For the middle-regime loss cubic, increasing the hold loss strictly
 decreases the ratio of the lower adjacent loss-root gap to the upper one. -/
theorem middleLossCubic_ordered_rootGapRatio_lt_of_holdLoss_lt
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
    (v₂ - u₂) / (w₂ - v₂) < (v₁ - u₁) / (w₁ - v₁) := by
  have h := middleLossCubic_ordered_roots_lt_of_holdLoss_lt
    hV hH hu₁ hv₁ hw₁ hu₂ hv₂ hw₂ huv₁ hvw₁ huv₂ hvw₂
  have hlower : v₂ - u₂ < v₁ - u₁ := by linarith [h.1, h.2.1]
  have hupper : w₁ - v₁ < w₂ - v₂ := by linarith [h.2.1, h.2.2]
  have hden₁ : 0 < w₁ - v₁ := sub_pos.mpr hvw₁
  have hden₂ : 0 < w₂ - v₂ := sub_pos.mpr hvw₂
  have hnum₁ : 0 < v₁ - u₁ := sub_pos.mpr huv₁
  rw [div_lt_div_iff₀ hden₂ hden₁]
  exact (mul_lt_mul_of_pos_right hlower hden₁).trans
    (mul_lt_mul_of_pos_left hupper hnum₁)

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootGapStatics
