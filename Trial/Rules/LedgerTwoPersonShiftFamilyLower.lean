import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral

/-!
# A three-parameter offer family and explicit horizon-three lower bounds

Every offer in this file has shifts `(1-p)x, -px` in the first coordinate and
`(1-p)y, -py` in the second.  The validity conditions are just `0 ≤ p ≤ 1`
and `|x|, |y| ≤ 1`.  Rational members give new lower bounds at `h = 1` and at
larger offsets; the final section propagates them by one-Lipschitz continuity.
-/

namespace SafeAgents.Ledger.TwoPersonShiftFamilyLower

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonRadialExact
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral

/-- The canonical offer with action shifts `(1-p)x, -px` and `(1-p)y, -py`. -/
noncomputable def familyOffer (p x y : ℝ) : Offer Bool Bool :=
  shiftOffer p ((1 - p) * x) (-(p * x)) ((1 - p) * y) (-(p * y))

lemma familyOffer_within {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (familyOffer p x y).Within 1 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  unfold familyOffer
  apply shiftOffer_within (by norm_num) hp0 hp1 (by ring) (by ring)
  · rw [show (1 - p) * x - (-(p * x)) = x by ring]
    exact hx'.2
  · rw [show (-(p * x)) - (1 - p) * x = -x by ring]
    linarith [hx'.1]
  · rw [show (1 - p) * y - (-(p * y)) = y by ring]
    exact hy'.2
  · rw [show (-(p * y)) - (1 - p) * y = -y by ring]
    linarith [hy'.1]

lemma familyOffer_move_false (h p x y : ℝ) :
    move (h, -h) (familyOffer p x y) false =
      (h + (1 - p) * x, -h + (1 - p) * y) := by
  unfold familyOffer
  rw [move_shiftOffer_false (p := p) (xf := (1 - p) * x) (xt := -(p * x))
    (yf := (1 - p) * y) (yt := -(p * y)) (D := (h, -h)) (by ring) (by ring)]

lemma familyOffer_move_true (h p x y : ℝ) :
    move (h, -h) (familyOffer p x y) true =
      (h - p * x, -h - p * y) := by
  unfold familyOffer
  rw [move_shiftOffer_true (p := p) (xf := (1 - p) * x) (xt := -(p * x))
    (yf := (1 - p) * y) (yt := -(p * y)) (D := (h, -h)) (by ring) (by ring)]
  apply Prod.ext <;> dsimp only <;> try ring

/-- The two continuations of every family member belong to `nextValues`. -/
lemma min_value_two_family_mem_nextValues (h p x y : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    min (value 1 2 (h + (1 - p) * x, -h + (1 - p) * y))
      (value 1 2 (h - p * x, -h - p * y)) ∈
        nextValues 1 (value 1 2) (h, -h) := by
  refine ⟨familyOffer p x y, familyOffer_within hp0 hp1 hx hy, ?_⟩
  rw [familyOffer_move_false, familyOffer_move_true]

/-- Every family member gives a horizon-three lower bound. -/
lemma min_value_two_family_le_radialValue_three (h p x y : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    min (value 1 2 (h + (1 - p) * x, -h + (1 - p) * y))
      (value 1 2 (h - p * x, -h - p * y)) ≤ radialValue 1 3 h := by
  exact le_csSup (nextValues_bddAbove (by norm_num) 2 (h, -h))
    (min_value_two_family_mem_nextValues h p x y hp0 hp1 hx hy)

/-- A lower bound at one radial point propagates with the exact Lipschitz
error `|h-a|`. -/
lemma sub_abs_le_radialValue_three_of_point_le {a c h : ℝ}
    (ha : c ≤ radialValue 1 3 a) : c - |h - a| ≤ radialValue 1 3 h := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 a h
  have hd := (le_abs_self (radialValue 1 3 a - radialValue 1 3 h)).trans hlip
  have habs : |a - h| = |h - a| := abs_sub_comm _ _
  rw [habs] at hd
  linarith

/-! ## The unit offset `h = 1` -/

/-- A rational family member at `h = 1`. -/
noncomputable def unitOffsetOffer : Offer Bool Bool :=
  familyOffer (25 / 32) (7 / 50) (-1)

lemma unitOffsetOffer_within : unitOffsetOffer.Within 1 := by
  unfold unitOffsetOffer
  apply familyOffer_within <;> norm_num

lemma unitOffsetOffer_move_false :
    move ((1 : ℝ), -1) unitOffsetOffer false = (1649 / 1600, -39 / 32) := by
  unfold unitOffsetOffer
  convert familyOffer_move_false 1 (25 / 32) (7 / 50) (-1) using 1 <;> norm_num

lemma unitOffsetOffer_move_true :
    move ((1 : ℝ), -1) unitOffsetOffer true = (57 / 64, -7 / 32) := by
  unfold unitOffsetOffer
  convert familyOffer_move_true 1 (25 / 32) (7 / 50) (-1) using 1 <;> norm_num

lemma value_two_unitOffsetOffer_false :
    value 1 2 (1649 / 1600, -39 / 32) = 1649 / 1600 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  norm_num [mid, halfDiff, radialTwoFormula]

lemma value_two_unitOffsetOffer_true :
    value 1 2 (57 / 64, -7 / 32) = 33 / 32 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hsqrt : Real.sqrt (3 - 2 * ((71 / 128 : ℝ) / 1)) = 11 / 8 := by
    rw [show 3 - 2 * ((71 / 128 : ℝ) / 1) = (11 / 8) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [mid, halfDiff, radialTwoFormula, hsqrt]

/-- The unit-offset rational certificate. -/
theorem unitOffset_lower : (1649 / 1600 : ℝ) ≤ radialValue 1 3 1 := by
  change (1649 / 1600 : ℝ) ≤ sSup (nextValues 1 (value 1 2) ((1 : ℝ), -1))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 _)
  refine ⟨unitOffsetOffer, unitOffsetOffer_within, ?_⟩
  rw [unitOffsetOffer_move_false, unitOffsetOffer_move_true,
    value_two_unitOffsetOffer_false, value_two_unitOffsetOffer_true]
  rw [min_eq_left (by norm_num : (1649 / 1600 : ℝ) ≤ 33 / 32)]

/-- At `h = 1`, horizon three is strictly larger than both the terminal value
and the exact horizon-two value. -/
theorem one_lt_radialValue_three_one : (1 : ℝ) < radialValue 1 3 1 := by
  linarith [unitOffset_lower]

theorem radialValue_two_lt_radialValue_three_one :
    radialValue 1 2 1 < radialValue 1 3 1 := by
  have htwo : radialValue 1 2 1 = 1 := by
    simpa using (radialValue_two_eq_of_ge (G := 1) (h := 1) (by norm_num) (by norm_num))
  rw [htwo]
  exact one_lt_radialValue_three_one

end SafeAgents.Ledger.TwoPersonShiftFamilyLower
