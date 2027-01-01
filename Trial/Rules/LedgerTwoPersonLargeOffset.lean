import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral

/-!
# A rational exact-value candidate on the large-offset centred line

The offer below is the `p = 1/3` member of a one-parameter family of
horizon-three candidates.  All of its continuation values are rational.
-/

namespace SafeAgents.Ledger.TwoPersonLargeOffset

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral

/-- The explicit first offer at the rational large-offset test point. -/
noncomputable def largeOffsetOffer : Offer Bool Bool :=
  shiftOffer (1 / 3) (-2 / 27) (1 / 27) (2 / 3) (-1 / 3)

lemma largeOffsetOffer_within : largeOffsetOffer.Within 1 := by
  unfold largeOffsetOffer
  apply shiftOffer_within (by norm_num) <;> norm_num

lemma largeOffsetOffer_move_false :
    move (53 / 54, -53 / 54) largeOffsetOffer false = (49 / 54, -17 / 54) := by
  unfold largeOffsetOffer
  rw [move_shiftOffer_false (p := (1 / 3 : ℝ)) (xf := (-2 / 27 : ℝ))
    (xt := (1 / 27 : ℝ)) (yf := (2 / 3 : ℝ)) (yt := (-1 / 3 : ℝ))
    (D := (53 / 54, -53 / 54)) (by norm_num) (by norm_num)]
  norm_num

lemma largeOffsetOffer_move_true :
    move (53 / 54, -53 / 54) largeOffsetOffer true = (55 / 54, -71 / 54) := by
  unfold largeOffsetOffer
  rw [move_shiftOffer_true (p := (1 / 3 : ℝ)) (xf := (-2 / 27 : ℝ))
    (xt := (1 / 27 : ℝ)) (yf := (2 / 3 : ℝ)) (yt := (-1 / 3 : ℝ))
    (D := (53 / 54, -53 / 54)) (by norm_num) (by norm_num)]
  norm_num

lemma value_two_largeOffset_false :
    value 1 2 (49 / 54, -17 / 54) = 55 / 54 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hsqrt : Real.sqrt (3 - 2 * ((11 / 18 : ℝ) / 1)) = 4 / 3 := by
    rw [show 3 - 2 * ((11 / 18 : ℝ) / 1) = (4 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [mid, halfDiff, radialTwoFormula, hsqrt]

lemma value_two_largeOffset_true :
    value 1 2 (55 / 54, -71 / 54) = 55 / 54 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  norm_num [mid, halfDiff, radialTwoFormula]

/-- The explicit offer proves the large-offset lower bound. -/
theorem value_three_largeOffset_lower :
    (55 / 54 : ℝ) ≤ value 1 3 (53 / 54, -53 / 54) := by
  change (55 / 54 : ℝ) ≤ sSup (nextValues 1 (value 1 2) (53 / 54, -53 / 54))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 _)
  refine ⟨largeOffsetOffer, largeOffsetOffer_within, ?_⟩
  rw [largeOffsetOffer_move_false, largeOffsetOffer_move_true,
    value_two_largeOffset_false, value_two_largeOffset_true, min_self]

lemma abs_le_radialTwoFormula_one (x : ℝ) : |x| ≤ radialTwoFormula 1 x := by
  have h := max_le_value (G := 1) (by norm_num) 2 (x, -x)
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)] at h
  norm_num [mid, halfDiff] at h
  simpa [abs_eq_max_neg] using h

lemma radialTwoFormula_one_le_one {x : ℝ} (hx : |x| ≤ 1) :
    radialTwoFormula 1 x ≤ 1 := by
  have h := radialTwoFormula_abs_mono (G := 1) (by norm_num)
    (x := x) (y := 1) (by simpa using hx)
  have h1 : radialTwoFormula 1 1 = 1 := by
    norm_num [radialTwoFormula]
  rwa [h1] at h

lemma min_le_weighted {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : min a b ≤ p * a + q * b := by
  calc
    min a b = (p + q) * min a b := by rw [hpq, one_mul]
    _ = p * min a b + q * min a b := by ring
    _ ≤ p * a + q * b := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hq)

/-- The factored scalar estimate at the boundary of the large-offset case. -/
lemma boundary_u_le {u : ℝ} (hu : 1 ≤ u) :
    ((5 - 2 * u - 2 * (53 / 54 : ℝ)) / (1 + (u - 1) ^ 2)) * (u - 1) ^ 2 ≤
      1 / 27 := by
  have hden : 0 < 1 + (u - 1) ^ 2 := by positivity
  have h6 : 0 ≤ 6 * u - 5 := by linarith
  have hfac : 1 / 27 -
      ((5 - 2 * u - 2 * (53 / 54 : ℝ)) / (1 + (u - 1) ^ 2)) * (u - 1) ^ 2 =
      (3 * u - 4) ^ 2 * (6 * u - 5) / (27 * (1 + (u - 1) ^ 2)) := by
    field_simp [hden.ne']
    ring
  have hn : 0 ≤ (3 * u - 4) ^ 2 * (6 * u - 5) /
      (27 * (1 + (u - 1) ^ 2)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) h6) (by positivity)
  linarith

end SafeAgents.Ledger.TwoPersonLargeOffset
