import Trial.Power.OwnReference.StockOwnGammaRSmallStrength

/-!
# Equality cases for the small-strength loss-ratio bounds

For positive loss constants `S` and `c`, the sharp and planned uniform bounds
coincide exactly when `max S c = 1`.  Thus the nondegenerate own-reference
regime, where both constants are strictly below one, always gives a strict
improvement of the sharp bound over the planned bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SmallStrengthEquality

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

/-- For arbitrary positive `S` and `c`, equality of the sharp and planned
constants is equivalent to `max S c = 1`.  No upper-bound hypothesis on `S` or
`c` is needed. -/
lemma max_lossRatio_eq_planned_iff_max_eq_one
    {S c : ℝ} (hS : 0 < S) (hc : 0 < c) :
    max ((1 - S) / S) ((1 - c) / c) = (2 - S - c) / min S c ↔ max S c = 1 := by
  rcases le_total S c with hSc | hcS
  · have hratio : (1 - c) / c ≤ (1 - S) / S := by
      rw [div_le_div_iff₀ hc hS]
      nlinarith
    rw [max_eq_left hratio, min_eq_left hSc, max_eq_right hSc]
    constructor
    · intro heq
      rw [div_eq_div_iff hS.ne' hS.ne'] at heq
      have hfactor : (c - 1) * S = 0 := by
        nlinarith [heq]
      have hc' : c - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_right hS.ne'
      linarith
    · rintro rfl
      ring
  · have hratio : (1 - S) / S ≤ (1 - c) / c := by
      rw [div_le_div_iff₀ hS hc]
      nlinarith
    rw [max_eq_right hratio, min_eq_right hcS, max_eq_left hcS]
    constructor
    · intro heq
      rw [div_eq_div_iff hc.ne' hc.ne'] at heq
      have hfactor : (S - 1) * c = 0 := by
        nlinarith [heq]
      have hS' : S - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_right hc.ne'
      linarith
    · rintro rfl
      ring

/-- The actual sharp and planned small-strength constants are equal exactly
when the larger of `stockLossS` and `stockLossC` is one.  This includes all
degenerate parameter slices; only positivity of `γh` is needed for positivity
of the first loss constant. -/
lemma sharp_eq_planned_iff_max_eq_one {γh ζ η : ℝ} (hγh : 0 ≤ γh) :
    max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
        ((1 - stockLossC ζ η) / stockLossC ζ η) =
      (2 - stockLossS γh ζ η - stockLossC ζ η) /
        min (stockLossS γh ζ η) (stockLossC ζ η) ↔
      max (stockLossS γh ζ η) (stockLossC ζ η) = 1 :=
  max_lossRatio_eq_planned_iff_max_eq_one
    (stockLossS_pos hγh) (stockLossC_pos ζ η)

/-- In the nondegenerate regime `γh > 0` and `η / ζ > 0`, the sharp uniform
small-strength bound is strictly smaller than the planned bound. -/
lemma sharp_lt_planned {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
        ((1 - stockLossC ζ η) / stockLossC ζ η) <
      (2 - stockLossS γh ζ η - stockLossC ζ η) /
        min (stockLossS γh ζ η) (stockLossC ζ η) := by
  apply lt_of_le_of_ne (sharp_le_planned hγh hθ)
  intro heq
  have hmax : max (stockLossS γh ζ η) (stockLossC ζ η) = 1 :=
    (sharp_eq_planned_iff_max_eq_one hγh.le).mp heq
  have hlt : max (stockLossS γh ζ η) (stockLossC ζ η) < 1 :=
    max_lt (stockLossS_lt_one hγh hθ) (stockLossC_lt_one hθ)
  linarith

end SafeAgents.StockChain.OwnFixedPoint.SmallStrengthEquality
