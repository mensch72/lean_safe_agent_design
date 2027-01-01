import Trial.Rules.LedgerTwoPersonCenteredThreeExact
import Trial.Rules.LedgerTwoPersonHorizonFourLower

/-!
# The optimal second offer after a fair centered first offer

After the fair first offer, the state is `(1/2, -1/2)` (or its mirror).
The exact centered horizon-three theorem identifies the remaining value, and
the explicit `fourOffer` attains it.  Thus this offer is optimal among **all**
valid second offers, not merely among the explicit family used for the lower
bound.  This does not assert that the fair first offer is optimal at horizon
four.
-/

namespace SafeAgents.Ledger.ExactFour.Offer.M7

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonCenteredThreeExact
open SafeAgents.Ledger.TwoPersonHorizonFourLower

noncomputable section

/-- The exact remaining value at the positive centered state. -/
lemma value_three_center_eq_fourCandidate :
    value 1 3 ((1 / 2, -1 / 2) : ℝ × ℝ) = fourCandidate := by
  have h := radialValue_three_half_eq_centeredThreeConstant
  simpa only [radialValue, fourCandidate, neg_div] using h

/-- The explicit second offer attains the exact centered remaining value. -/
lemma fourOffer_attains_value_three_center :
    min (value 1 2 (move (1 / 2, -1 / 2) fourOffer false))
      (value 1 2 (move (1 / 2, -1 / 2) fourOffer true)) =
    value 1 3 ((1 / 2, -1 / 2) : ℝ × ℝ) := by
  rw [fourOffer_move_false, fourOffer_move_true,
    value_two_fourOffer_false, value_two_fourOffer_true, min_self,
    value_three_center_eq_fourCandidate]

/-- No valid second offer improves on `fourOffer` at the centered state. -/
lemma second_offer_le_fourOffer (o : Offer Bool Bool) (ho : o.Within 1) :
    min (value 1 2 (move (1 / 2, -1 / 2) o false))
      (value 1 2 (move (1 / 2, -1 / 2) o true)) ≤
    min (value 1 2 (move (1 / 2, -1 / 2) fourOffer false))
      (value 1 2 (move (1 / 2, -1 / 2) fourOffer true)) := by
  have hle : min (value 1 2 (move (1 / 2, -1 / 2) o false))
      (value 1 2 (move (1 / 2, -1 / 2) o true)) ≤
      value 1 3 ((1 / 2, -1 / 2) : ℝ × ℝ) := by
    apply le_csSup (nextValues_bddAbove (by norm_num) 2 ((1 / 2, -1 / 2) : ℝ × ℝ))
    exact ⟨o, ho, rfl⟩
  rw [value_three_center_eq_fourCandidate] at hle
  simpa only [fourOffer_move_false, fourOffer_move_true,
    value_two_fourOffer_false, value_two_fourOffer_true, min_self] using hle

/-- **Optimality of the explicit second offer.**  The first component is
attainment and the second is the universal comparison with every valid offer. -/
theorem fourOffer_optimal_second :
    min (value 1 2 (move (1 / 2, -1 / 2) fourOffer false))
      (value 1 2 (move (1 / 2, -1 / 2) fourOffer true)) =
      value 1 3 ((1 / 2, -1 / 2) : ℝ × ℝ) ∧
    ∀ o : Offer Bool Bool, o.Within 1 →
      min (value 1 2 (move (1 / 2, -1 / 2) o false))
        (value 1 2 (move (1 / 2, -1 / 2) o true)) ≤
      min (value 1 2 (move (1 / 2, -1 / 2) fourOffer false))
        (value 1 2 (move (1 / 2, -1 / 2) fourOffer true)) :=
  ⟨fourOffer_attains_value_three_center,
    fun _ ho => second_offer_le_fourOffer _ ho⟩

/-- A rational upper bound for the surd in the offer formula. -/
lemma sqrt_31_lt_28_5 : Real.sqrt 31 < 28 / 5 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 28 / 5)]
  norm_num

/-- The horizontal shift difference lies in an explicit rational interval. -/
lemma fourB_rational_interval : 1 / 4 < fourB ∧ fourB < 2 / 5 := by
  constructor <;> dsimp only [fourB] <;>
    linarith [sqrt_31_gt_five, sqrt_31_lt_28_5]

/-- The actual horizontal shift parameter `fourB / 2` also has a rational
interval certificate. -/
lemma fourOffer_horizontal_parameter_interval :
    1 / 8 < fourB / 2 ∧ fourB / 2 < 1 / 5 := by
  constructor <;> linarith [fourB_rational_interval.1, fourB_rational_interval.2]

/-- The optimal second offer uses the explicit fair lot `1/2, 1/2`. -/
lemma fourOffer_lot_rational_witness :
    fourOffer.lot true = 1 / 2 ∧ fourOffer.lot false = 1 / 2 := by
  constructor <;> norm_num [fourOffer, SafeAgents.Ledger.TwoPersonRadialTwo.shiftOffer]

end
end SafeAgents.Ledger.ExactFour.Offer.M7
