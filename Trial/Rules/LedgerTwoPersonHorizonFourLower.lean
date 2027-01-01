import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral
import Trial.Rules.LedgerTwoPersonThreeExact

/-!
# An explicit horizon-four lower bound

The fair first offer followed by an explicit second offer at either centred
state certifies the algebraic constant `(7 - sqrt 31) / 2`.  All continuation
values are evaluated by the exact horizon-two formula.
-/

namespace SafeAgents.Ledger.TwoPersonHorizonFourLower

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonSmallHorizons SafeAgents.Ledger.TwoPersonStructure
open SafeAgents.Ledger.TwoPersonRadialTwo SafeAgents.Ledger.TwoPersonRadialExact
open SafeAgents.Ledger.TwoPersonThreeStep SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-- The constant certified by the explicit four-offer construction. -/
noncomputable def fourCandidate : ℝ := (7 - Real.sqrt 31) / 2

/-- The horizontal shift difference in the second offer. -/
noncomputable def fourB : ℝ := (Real.sqrt 31 - 4) / 4

/-- The second offer used at `(1/2, -1/2)` with unit gain bound. -/
noncomputable def fourOffer : Offer Bool Bool :=
  shiftOffer (1 / 2) (fourB / 2) (-fourB / 2) (-1 / 2) (1 / 2)

lemma sqrt_31_gt_five : 5 < Real.sqrt 31 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

lemma sqrt_31_lt_six : Real.sqrt 31 < 6 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 6)]
  norm_num

lemma sqrt_31_sq : (Real.sqrt 31) ^ 2 = 31 :=
  Real.sq_sqrt (by norm_num)

lemma fourB_nonneg : 0 ≤ fourB := by
  dsimp [fourB]
  linarith [sqrt_31_gt_five]

lemma fourB_le_one : fourB ≤ 1 := by
  dsimp [fourB]
  linarith [sqrt_31_lt_six]

lemma fourOffer_within : fourOffer.Within 1 := by
  unfold fourOffer
  apply shiftOffer_within (by norm_num) (by norm_num) (by norm_num)
  · dsimp [fourB]
    ring
  · ring
  · linarith [fourB_le_one]
  · linarith [fourB_nonneg]
  · norm_num
  · norm_num

lemma fourOffer_move_false :
    move (1 / 2, -1 / 2) fourOffer false = ((1 + fourB) / 2, -1) := by
  unfold fourOffer
  rw [move_shiftOffer_false]
  · apply Prod.ext <;> dsimp [fourB] <;> ring
  · dsimp [fourB]
    ring
  · ring

lemma fourOffer_move_true :
    move (1 / 2, -1 / 2) fourOffer true = ((1 - fourB) / 2, 0) := by
  unfold fourOffer
  rw [move_shiftOffer_true]
  · apply Prod.ext <;> dsimp [fourB] <;> ring
  · dsimp [fourB]
    ring
  · ring

lemma value_two_fourOffer_false :
    value 1 2 ((1 + fourB) / 2, -1) = fourCandidate := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hmid : mid ((1 + fourB) / 2, -1) = (fourB - 1) / 4 := by
    simp only [mid]
    ring
  have hhalf : halfDiff ((1 + fourB) / 2, -1) = (3 + fourB) / 4 := by
    simp only [halfDiff]
    ring
  rw [hmid, hhalf]
  have hh0 : 0 ≤ (3 + fourB) / 4 := by linarith [fourB_nonneg]
  have hh1 : (3 + fourB) / 4 ≤ 1 := by linarith [fourB_le_one]
  rw [radialTwoFormula, abs_of_nonneg hh0, if_pos hh1]
  norm_num only [div_one, mul_one]
  have harg : 3 - 2 * ((3 + fourB) / 4) = ((Real.sqrt 31 - 1) / 4) ^ 2 := by
    dsimp [fourB]
    nlinarith [sqrt_31_sq]
  rw [harg]
  rw [Real.sqrt_sq (by linarith [sqrt_31_gt_five] : 0 ≤ (Real.sqrt 31 - 1) / 4)]
  dsimp [fourCandidate]
  ring

lemma value_two_fourOffer_true :
    value 1 2 ((1 - fourB) / 2, 0) = fourCandidate := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hmid : mid ((1 - fourB) / 2, 0) = (1 - fourB) / 4 := by
    simp only [mid]
    ring
  have hhalf : halfDiff ((1 - fourB) / 2, 0) = (1 - fourB) / 4 := by
    simp only [halfDiff]
    ring
  rw [hmid, hhalf]
  have hh0 : 0 ≤ (1 - fourB) / 4 := by linarith [fourB_le_one]
  have hh1 : (1 - fourB) / 4 ≤ 1 := by linarith [fourB_nonneg]
  rw [radialTwoFormula, abs_of_nonneg hh0, if_pos hh1]
  norm_num only [div_one, mul_one]
  have harg : 3 - 2 * ((1 - fourB) / 4) = ((Real.sqrt 31 + 1) / 4) ^ 2 := by
    dsimp [fourB]
    nlinarith [sqrt_31_sq]
  rw [harg]
  rw [Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 31 + 1) / 4)]
  dsimp [fourCandidate]
  ring

/-- The explicit second offer certifies the candidate at the positive centred
state with three offers remaining. -/
lemma fourCandidate_le_value_three_center :
    fourCandidate ≤ value 1 3 (1 / 2, -1 / 2) := by
  change fourCandidate ≤ sSup (nextValues 1 (value 1 2) (1 / 2, -1 / 2))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 (1 / 2, -1 / 2))
  refine ⟨fourOffer, fourOffer_within, ?_⟩
  rw [fourOffer_move_false, fourOffer_move_true,
    value_two_fourOffer_false, value_two_fourOffer_true, min_self]

lemma fourCandidate_le_value_three_center_mirror :
    fourCandidate ≤ value 1 3 (-1 / 2, 1 / 2) := by
  rw [value_swapState]
  exact fourCandidate_le_value_three_center

/-- The unit-gain horizon-four origin value is at least the explicit candidate. -/
theorem fourCandidate_le_value_four_origin_unit :
    fourCandidate ≤ value 1 4 (0, 0) := by
  change fourCandidate ≤ sSup (nextValues 1 (value 1 3) (0, 0))
  have hmem : min (value 1 3 (move (0, 0) (extreme 1) false))
      (value 1 3 (move (0, 0) (extreme 1) true)) ∈
      nextValues 1 (value 1 3) (0, 0) :=
    ⟨extreme 1, extreme_within (by norm_num), rfl⟩
  apply (le_min ?_ ?_).trans (le_csSup (nextValues_bddAbove (by norm_num) 3 (0, 0)) hmem)
  · rw [extreme_move_origin_false]
    exact fourCandidate_le_value_three_center
  · rw [extreme_move_origin_true]
    exact fourCandidate_le_value_three_center_mirror

/-- The explicit horizon-four lower bound at every nonnegative gain bound. -/
theorem fourCandidate_le_value_four_origin {G : ℝ} (hG : 0 ≤ G) :
    fourCandidate * G ≤ value G 4 (0, 0) := by
  rcases hG.eq_or_lt with hzero | hpos
  · have hG0 : G = 0 := hzero.symm
    subst G
    simpa using (max_le_value (G := 0) (by norm_num) 4 (0, 0))
  · calc
      fourCandidate * G = G * fourCandidate := by ring
      _ ≤ G * value 1 4 (0, 0) :=
        mul_le_mul_of_nonneg_left fourCandidate_le_value_four_origin_unit hG
      _ = value (G * 1) 4 (0, 0) := by
        symm
        simpa using (value_scale_origin (G := 1) (by norm_num) 4 (c := G) hpos)
      _ = value G 4 (0, 0) := by rw [mul_one]

end SafeAgents.Ledger.TwoPersonHorizonFourLower
