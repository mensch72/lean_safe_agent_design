import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral
import Trial.Rules.LedgerTwoPersonCenteredScaling

/-!
# Explicit lower bounds at the horizon-three joining point

The fair one-parameter offer family below is expressed directly in shortfall
shift coordinates. Its member `t = 1/8` certifies the rational lower bound
`13/16` at `h = 11/16`; the final lemmas propagate that bound by scaling and
by the one-Lipschitz property of the radial value.
-/

namespace SafeAgents.Ledger.TwoPersonJoinLower

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonRadialExact
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonCenteredScaling

/-- A fair offer with horizontal shifts `t, -t` and vertical shifts `-1/2, 1/2`. -/
noncomputable def fairFamilyOffer (t : ℝ) : Offer Bool Bool :=
  shiftOffer (1 / 2) t (-t) (-1 / 2) (1 / 2)

lemma fairFamilyOffer_within {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (fairFamilyOffer t).Within 1 := by
  have ht' := abs_le.mp ht
  unfold fairFamilyOffer
  apply shiftOffer_within (by norm_num) (by norm_num) (by norm_num)
    (by ring) (by norm_num)
  · linarith [ht'.1, ht'.2]
  · linarith [ht'.1, ht'.2]
  · norm_num
  · norm_num

lemma fairFamilyOffer_move_false (h t : ℝ) :
    move (h, -h) (fairFamilyOffer t) false = (h + t, -h - 1 / 2) := by
  unfold fairFamilyOffer
  rw [move_shiftOffer_false (p := (1 / 2 : ℝ)) (xf := t) (xt := -t)
    (yf := (-1 / 2 : ℝ)) (yt := (1 / 2 : ℝ)) (D := (h, -h))
    (by ring) (by norm_num)]
  apply Prod.ext <;> dsimp only <;> ring

lemma fairFamilyOffer_move_true (h t : ℝ) :
    move (h, -h) (fairFamilyOffer t) true = (h - t, -h + 1 / 2) := by
  unfold fairFamilyOffer
  rw [move_shiftOffer_true (p := (1 / 2 : ℝ)) (xf := t) (xt := -t)
    (yf := (-1 / 2 : ℝ)) (yt := (1 / 2 : ℝ)) (D := (h, -h))
    (by ring) (by norm_num)]
  apply Prod.ext <;> dsimp only <;> ring

/-- Every member of the fair family gives a horizon-three lower bound. -/
lemma min_value_two_fairFamily_le_radialValue_three (h t : ℝ) (ht : |t| ≤ 1 / 2) :
    min (value 1 2 (h + t, -h - 1 / 2)) (value 1 2 (h - t, -h + 1 / 2)) ≤
      radialValue 1 3 h := by
  change min (value 1 2 (h + t, -h - 1 / 2)) (value 1 2 (h - t, -h + 1 / 2)) ≤
    sSup (nextValues 1 (value 1 2) (h, -h))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 (h, -h))
  refine ⟨fairFamilyOffer t, fairFamilyOffer_within ht, ?_⟩
  rw [fairFamilyOffer_move_false, fairFamilyOffer_move_true]

/-- The rational offer at the joining point `h = 11/16`. -/
noncomputable def joinOffer : Offer Bool Bool := fairFamilyOffer (1 / 8)

lemma joinOffer_within : joinOffer.Within 1 := by
  unfold joinOffer
  apply fairFamilyOffer_within
  norm_num

lemma joinOffer_move_false :
    move ((11 / 16 : ℝ), -(11 / 16 : ℝ)) joinOffer false = (13 / 16, -19 / 16) := by
  unfold joinOffer fairFamilyOffer
  rw [move_shiftOffer_false (p := (1 / 2 : ℝ)) (xf := (1 / 8 : ℝ))
    (xt := (-(1 / 8) : ℝ)) (yf := (-1 / 2 : ℝ)) (yt := (1 / 2 : ℝ))
    (D := ((11 / 16 : ℝ), -(11 / 16 : ℝ))) (by norm_num) (by norm_num)]
  apply Prod.ext <;> norm_num

lemma joinOffer_move_true :
    move ((11 / 16 : ℝ), -(11 / 16 : ℝ)) joinOffer true = (9 / 16, -3 / 16) := by
  unfold joinOffer fairFamilyOffer
  rw [move_shiftOffer_true (p := (1 / 2 : ℝ)) (xf := (1 / 8 : ℝ))
    (xt := (-(1 / 8) : ℝ)) (yf := (-1 / 2 : ℝ)) (yt := (1 / 2 : ℝ))
    (D := ((11 / 16 : ℝ), -(11 / 16 : ℝ))) (by norm_num) (by norm_num)]
  apply Prod.ext <;> norm_num

lemma value_two_joinOffer_false : value 1 2 (13 / 16, -19 / 16) = 13 / 16 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  norm_num [mid, halfDiff, radialTwoFormula]

lemma value_two_joinOffer_true : value 1 2 (9 / 16, -3 / 16) = 13 / 16 := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hsqrt : Real.sqrt (3 - 2 * ((3 / 8 : ℝ) / 1)) = 3 / 2 := by
    rw [show 3 - 2 * ((3 / 8 : ℝ) / 1) = (3 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [mid, halfDiff, radialTwoFormula, hsqrt]

/-- The explicit rational offer proves `13/16 ≤ radialValue 1 3 (11/16)`. -/
theorem thirteen_sixteenths_le_radialValue_three_eleven_sixteenths :
    (13 / 16 : ℝ) ≤ radialValue 1 3 (11 / 16) := by
  change (13 / 16 : ℝ) ≤ sSup (nextValues 1 (value 1 2)
    ((11 / 16 : ℝ), -(11 / 16 : ℝ)))
  apply le_csSup (nextValues_bddAbove (by norm_num) 2 _)
  refine ⟨joinOffer, joinOffer_within, ?_⟩
  rw [joinOffer_move_false, joinOffer_move_true,
    value_two_joinOffer_false, value_two_joinOffer_true, min_self]

/-- In particular, the horizon-three value strictly exceeds the terminal
lower bound `|h|` at the joining point. -/
theorem eleven_sixteenths_lt_radialValue_three_eleven_sixteenths :
    (11 / 16 : ℝ) < radialValue 1 3 (11 / 16) := by
  linarith [thirteen_sixteenths_le_radialValue_three_eleven_sixteenths]

/-- The same explicit offer also gives a strict improvement over the exact
horizon-two value at this point. -/
theorem radialValue_two_lt_radialValue_three_eleven_sixteenths :
    radialValue 1 2 (11 / 16) < radialValue 1 3 (11 / 16) := by
  have heq : radialValue 1 2 (11 / 16) = 53 / 16 - 2 * Real.sqrt (13 / 8) := by
    rw [radialValue_two_eq_of_nonneg_of_le (by norm_num) (by norm_num) (by norm_num)]
    have harg : 3 - 2 * ((11 / 16 : ℝ) / 1) = 13 / 8 := by norm_num
    rw [harg]
    ring
  have hs : (5 / 4 : ℝ) < Real.sqrt (13 / 8) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    norm_num
  rw [heq]
  linarith [thirteen_sixteenths_le_radialValue_three_eleven_sixteenths]

/-- Lipschitz propagation to the left of the joining point. -/
theorem add_one_eighth_le_radialValue_three_of_le {h : ℝ} (hh : h ≤ 11 / 16) :
    h + 1 / 8 ≤ radialValue 1 3 h := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 (11 / 16) h
  have hd := (le_abs_self (radialValue 1 3 (11 / 16) - radialValue 1 3 h)).trans hlip
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hd
  linarith [thirteen_sixteenths_le_radialValue_three_eleven_sixteenths]

/-- Lipschitz propagation to the right of the joining point. -/
theorem three_halves_sub_le_radialValue_three_of_le {h : ℝ} (hh : 11 / 16 ≤ h) :
    3 / 2 - h ≤ radialValue 1 3 h := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 (11 / 16) h
  have hd := (le_abs_self (radialValue 1 3 (11 / 16) - radialValue 1 3 h)).trans hlip
  rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hd
  linarith [thirteen_sixteenths_le_radialValue_three_eleven_sixteenths]

/-- On the positive interval below `3/4`, these quantitative bounds imply
strictly more than the terminal value `h`. -/
theorem lt_radialValue_three_of_nonneg_of_lt_three_quarters {h : ℝ}
    (_hh0 : 0 ≤ h) (hh : h < 3 / 4) : h < radialValue 1 3 h := by
  by_cases hle : h ≤ 11 / 16
  · linarith [add_one_eighth_le_radialValue_three_of_le hle]
  · have hge : 11 / 16 ≤ h := le_of_not_ge hle
    linarith [three_halves_sub_le_radialValue_three_of_le hge]

/-- Positive homogeneity carries the rational joining-point bound to every
positive gain bound. -/
theorem scaled_thirteen_sixteenths_le_radialValue_three {G : ℝ} (hG : 0 < G) :
    (13 / 16 : ℝ) * G ≤ radialValue G 3 (G * (11 / 16)) := by
  have hs := radialValue_scale (G := 1) (c := G) (by norm_num) hG 3 (11 / 16)
  rw [mul_one] at hs
  rw [hs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    thirteen_sixteenths_le_radialValue_three_eleven_sixteenths hG.le

end SafeAgents.Ledger.TwoPersonJoinLower
