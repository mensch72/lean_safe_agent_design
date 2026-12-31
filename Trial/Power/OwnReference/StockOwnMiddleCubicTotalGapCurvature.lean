import Trial.Power.OwnReference.StockOwnMiddleCubicRootCurvature

/-!
# Curvature of the total spread of ordered middle-cubic roots

The outer-root chord inequalities give a curvature statement for the whole
root interval, not just for its two endpoints separately.  If `u < v < w` are
the ordered roots, the total spread `w - u` is strictly concave in the constant
term.  This is the sum of the two adjacent gaps and needs no inflection-point
side condition on the middle root.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicTotalGapCurvature

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature

/-- The total spread is the sum of the two adjacent root gaps. -/
theorem totalRootGap_eq_adjacent_gaps {u v w : ℝ} :
    w - u = (v - u) + (w - v) := by
  ring

/-- **Strict concavity of the total root spread.**  At a strict convex
combination of two constant terms, the spread of the interpolated ordered
root triple is strictly larger than the corresponding combination of the
endpoint spreads. -/
theorem totalRootGap_chord_lt
    {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * (w₁ - u₁) + b * (w₂ - u₂) < w - u := by
  have hu := leastRoot_lt_chord h h₁ h₂ hC hCne ha hb hab
  have hw := chord_lt_greatestRoot h h₁ h₂ hC hCne ha hb hab
  linarith

/-- The total-spread branch is strictly concave on every convex parameter set
on which a full ordered root triple is specified. -/
theorem strictConcaveOn_totalRootGap {A B : ℝ} {s : Set ℝ} {u v w : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hroots : ∀ C ∈ s, IsOrderedRootTriple A B C (u C) (v C) (w C)) :
    StrictConcaveOn ℝ s (fun C => w C - u C) := by
  refine ⟨hs, ?_⟩
  intro C₁ hC₁ C₂ hC₂ hne a b ha hb hab
  simp only [smul_eq_mul]
  have hmem : a * C₁ + b * C₂ ∈ s := by
    simpa only [smul_eq_mul] using hs hC₁ hC₂ ha.le hb.le hab
  exact totalRootGap_chord_lt (hroots _ hmem) (hroots _ hC₁) (hroots _ hC₂)
    rfl hne ha hb hab

/-- Midpoint second-difference form of strict concavity of the total spread. -/
theorem totalRootGap_midpoint_second_order_lt
    {A B C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h : IsOrderedRootTriple A B ((C₁ + C₂) / 2) u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) (hCne : C₁ ≠ C₂) :
    ((w₁ - u₁) + (w₂ - u₂)) / 2 < w - u := by
  have h' := totalRootGap_chord_lt h h₁ h₂
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by ring) hCne
    (by norm_num) (by norm_num) (by norm_num)
  convert h' using 1 <;> ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicTotalGapCurvature
