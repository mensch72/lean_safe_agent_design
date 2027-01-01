import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral

/-!
# The exact horizon-three value at the centred state `h = G / 2`

This file develops a unit-gain certificate and then scales it.  The explicit
first offer has lot probability `1 / 2` and shift differences
`(sqrt 31 - 4) / 4` and `-1`.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredThree

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonStructure
  SafeAgents.Ledger.TwoPersonRadialTwo SafeAgents.Ledger.TwoPersonNormalForm
  SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
  SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-- The unit-gain horizon-three value at `(1/2, -1/2)`. -/
noncomputable def centeredThreeConstant : ℝ := (7 - Real.sqrt 31) / 2

local notation "R" => Real.sqrt 31

lemma sqrt_thirty_one_sq : R ^ 2 = 31 :=
  Real.sq_sqrt (by norm_num)

lemma one_le_sqrt_thirty_one : 1 ≤ R := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 31 by norm_num)
  simpa using h

lemma sqrt_thirty_one_le_eight : R ≤ 8 := by
  have h := Real.sqrt_le_sqrt (show (31 : ℝ) ≤ 8 ^ 2 by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at h

lemma sqrt_two_sub_sqrt_thirty_one_div_eight :
    Real.sqrt (2 - R / 8) = (R - 1) / 4 := by
  rw [show 2 - R / 8 = ((R - 1) / 4) ^ 2 by
    nlinarith [sqrt_thirty_one_sq]]
  exact Real.sqrt_sq (by linarith [one_le_sqrt_thirty_one])

lemma sqrt_two_add_sqrt_thirty_one_div_eight :
    Real.sqrt (2 + R / 8) = (R + 1) / 4 := by
  rw [show 2 + R / 8 = ((R + 1) / 4) ^ 2 by
    nlinarith [sqrt_thirty_one_sq]]
  exact Real.sqrt_sq (by positivity)

/-- An optimal first offer at the unit-gain state `(1/2, -1/2)`. -/
noncomputable def centeredThreeOffer : Offer Bool Bool :=
  shiftOffer (1 / 2) ((R - 4) / 8) ((4 - R) / 8) (-1 / 2) (1 / 2)

lemma centeredThreeOffer_weighted_x :
    (1 / 2 : ℝ) * ((R - 4) / 8) + (1 - 1 / 2) * ((4 - R) / 8) = 0 := by
  ring

lemma centeredThreeOffer_weighted_y :
    (1 / 2 : ℝ) * (-1 / 2) + (1 - 1 / 2) * (1 / 2) = 0 := by
  ring

lemma centeredThreeOffer_within : centeredThreeOffer.Within 1 := by
  unfold centeredThreeOffer
  apply shiftOffer_within (by norm_num) (by norm_num) (by norm_num)
    centeredThreeOffer_weighted_x centeredThreeOffer_weighted_y
  · linarith [sqrt_thirty_one_le_eight]
  · linarith [Real.sqrt_nonneg 31]
  · norm_num
  · norm_num

lemma centeredThreeOffer_move_false :
    move (1 / 2, -1 / 2) centeredThreeOffer false = (R / 8, -1) := by
  unfold centeredThreeOffer
  rw [move_shiftOffer_false _ centeredThreeOffer_weighted_x
    centeredThreeOffer_weighted_y]
  apply Prod.ext <;> dsimp only <;> ring

lemma centeredThreeOffer_move_true :
    move (1 / 2, -1 / 2) centeredThreeOffer true = (1 - R / 8, 0) := by
  unfold centeredThreeOffer
  rw [move_shiftOffer_true _ centeredThreeOffer_weighted_x
    centeredThreeOffer_weighted_y]
  apply Prod.ext <;> dsimp only <;> ring

lemma value_two_centeredThree_false :
    value 1 2 (R / 8, -1) = centeredThreeConstant := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hmid : mid (R / 8, -1) = (R - 8) / 16 := by
    simp only [mid]
    ring
  have hhalf : halfDiff (R / 8, -1) = (R + 8) / 16 := by
    simp only [halfDiff]
    ring
  rw [hmid, hhalf]
  have hh0 : 0 ≤ (R + 8) / 16 := by
    have := Real.sqrt_nonneg 31
    linarith
  have hh1 : (R + 8) / 16 ≤ 1 := by
    linarith [sqrt_thirty_one_le_eight]
  unfold radialTwoFormula
  rw [abs_of_nonneg hh0, if_pos hh1]
  rw [show 3 - 2 * ((R + 8) / 16 / 1) = 2 - R / 8 by ring,
    sqrt_two_sub_sqrt_thirty_one_div_eight]
  unfold centeredThreeConstant
  ring

lemma value_two_centeredThree_true :
    value 1 2 (1 - R / 8, 0) = centeredThreeConstant := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hmid : mid (1 - R / 8, 0) = (8 - R) / 16 := by
    simp only [mid]
    ring
  have hhalf : halfDiff (1 - R / 8, 0) = (8 - R) / 16 := by
    simp only [halfDiff]
    ring
  rw [hmid, hhalf]
  have hh0 : 0 ≤ (8 - R) / 16 := by
    linarith [sqrt_thirty_one_le_eight]
  have hh1 : (8 - R) / 16 ≤ 1 := by
    linarith [Real.sqrt_nonneg 31]
  unfold radialTwoFormula
  rw [abs_of_nonneg hh0, if_pos hh1]
  rw [show 3 - 2 * ((8 - R) / 16 / 1) = 2 + R / 8 by ring,
    sqrt_two_add_sqrt_thirty_one_div_eight]
  unfold centeredThreeConstant
  ring

/-- The explicit offer proves the unit-gain lower bound. -/
theorem centeredThreeConstant_le_value_three_half_unit :
    centeredThreeConstant ≤ value 1 3 (1 / 2, -1 / 2) := by
  change centeredThreeConstant ≤ sSup (nextValues 1 (value 1 2) (1 / 2, -1 / 2))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 (1 / 2, -1 / 2))
  refine ⟨centeredThreeOffer, centeredThreeOffer_within, ?_⟩
  rw [centeredThreeOffer_move_false, centeredThreeOffer_move_true,
    value_two_centeredThree_false, value_two_centeredThree_true, min_self]

end SafeAgents.Ledger.TwoPersonCenteredThree
