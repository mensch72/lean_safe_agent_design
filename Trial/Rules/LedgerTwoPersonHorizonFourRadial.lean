import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral
import Trial.Rules.LedgerTwoPersonThreeExact
import Trial.Rules.LedgerTwoPersonQuadraticEnvelope
import Trial.Rules.LedgerTwoPersonSlack

/-!
# Certified horizon-four radial values

This file gives an explicit rational lower certificate at offset `1 / 2`,
the matching quadratic upper enclosure, and the exact saturated value on the
large-offset ray.  The lower witness uses the exact horizon-three origin value
on one continuation and the exact horizon-two formula on the other.
-/

namespace SafeAgents.Ledger.ExactFour.RadialM10

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonStructure
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonThreeStep SafeAgents.Ledger.TwoPersonThreeExact
open SafeAgents.Ledger.TwoPersonQuadraticEnvelope SafeAgents.Ledger.TwoPersonSlack

/-- A unit-gain offer in reduced coordinates `(p, a, b)`. -/
noncomputable def radialOffer (p a b : ℝ) : Offer Bool Bool :=
  shiftOffer p ((1 - p) * a) (-(p * a)) ((1 - p) * b) (-(p * b))

lemma radialOffer_within {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    (radialOffer p a b).Within 1 := by
  unfold radialOffer
  refine shiftOffer_within (by norm_num) hp0 hp1 (by ring) (by ring) ?_ ?_ ?_ ?_
  · have h : (1 - p) * a - -(p * a) = a := by ring
    rw [h]
    exact ha1
  · have h : -(p * a) - (1 - p) * a = -a := by ring
    rw [h]
    linarith
  · have h : (1 - p) * b - -(p * b) = b := by ring
    rw [h]
    exact hb1
  · have h : -(p * b) - (1 - p) * b = -b := by ring
    rw [h]
    linarith

lemma radialOffer_move_false (D : ℝ × ℝ) (p a b : ℝ) :
    move D (radialOffer p a b) false =
      (D.1 + (1 - p) * a, D.2 + (1 - p) * b) := by
  unfold radialOffer
  exact move_shiftOffer_false D (by ring) (by ring)

lemma radialOffer_move_true (D : ℝ × ℝ) (p a b : ℝ) :
    move D (radialOffer p a b) true =
      (D.1 + -(p * a), D.2 + -(p * b)) := by
  unfold radialOffer
  exact move_shiftOffer_true D (by ring) (by ring)

/-- Any valid reduced offer gives a lower certificate for the horizon-four
radial value. -/
theorem le_radialValue_four_of_radialOffer {h K p a b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : -1 ≤ a) (ha1 : a ≤ 1)
    (hb0 : -1 ≤ b) (hb1 : b ≤ 1)
    (hK : K ≤ min (value 1 3 (move (h, -h) (radialOffer p a b) false))
      (value 1 3 (move (h, -h) (radialOffer p a b) true))) :
    K ≤ radialValue 1 4 h := by
  change K ≤ sSup (nextValues 1 (value 1 3) (h, -h))
  apply hK.trans
  apply le_csSup (nextValues_bddAbove (by norm_num) 3 (h, -h))
  exact ⟨radialOffer p a b,
    radialOffer_within hp0 hp1 ha0 ha1 hb0 hb1, rfl⟩

/-- The explicit rational reduced offer used at offset `1 / 2`. -/
noncomputable def halfWitnessOffer : Offer Bool Bool :=
  radialOffer (11 / 28) (-11 / 17) 1

lemma halfWitnessOffer_within : halfWitnessOffer.Within 1 := by
  unfold halfWitnessOffer
  apply radialOffer_within <;> norm_num

lemma halfWitnessOffer_move_false :
    move (1 / 2, -1 / 2) halfWitnessOffer false = (3 / 28, 3 / 28) := by
  rw [show halfWitnessOffer = radialOffer (11 / 28) (-11 / 17) 1 from rfl,
    radialOffer_move_false]
  apply Prod.ext <;> norm_num

lemma halfWitnessOffer_move_true :
    move (1 / 2, -1 / 2) halfWitnessOffer true = (359 / 476, -25 / 28) := by
  rw [show halfWitnessOffer = radialOffer (11 / 28) (-11 / 17) 1 from rfl,
    radialOffer_move_true]
  apply Prod.ext <;> norm_num

lemma sqrt_two_witness_bound : 2 * Real.sqrt 2 ≤ 713 / 252 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (713 / 252 : ℝ) ^ 2 := by
    rw [mul_pow, hs]
    norm_num
  exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hsq

lemma sqrt_23_17_witness_bound : 2 * Real.sqrt (23 / 17) ≤ 587 / 252 := by
  have hs : (Real.sqrt (23 / 17 : ℝ)) ^ 2 = 23 / 17 :=
    Real.sq_sqrt (by norm_num)
  have hsq : (2 * Real.sqrt (23 / 17 : ℝ)) ^ 2 ≤ (587 / 252 : ℝ) ^ 2 := by
    rw [mul_pow, hs]
    norm_num
  exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hsq

lemma false_continuation_value :
    value 1 3 (3 / 28, 3 / 28) = 101 / 28 - 2 * Real.sqrt 2 := by
  have h := value_add_const (G := 1) (by norm_num) 3 (0, 0) (3 / 28)
  norm_num only [zero_add] at h
  rw [h, value_three_origin_eq_unit]
  unfold threeConstant
  ring

lemma true_continuation_two_value :
    value 1 2 (359 / 476, -25 / 28) = 87 / 28 - 2 * Real.sqrt (23 / 17) := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  have hmid : mid (359 / 476, -25 / 28) = -33 / 476 := by
    simp only [mid]
    ring
  have hhalf : halfDiff (359 / 476, -25 / 28) = 14 / 17 := by
    simp only [halfDiff]
    ring
  rw [hmid, hhalf]
  have hh0 : (0 : ℝ) ≤ 14 / 17 := by norm_num
  have hh1 : (14 / 17 : ℝ) ≤ 1 := by norm_num
  rw [radialTwoFormula, abs_of_nonneg hh0, if_pos hh1]
  norm_num only [div_one, mul_one]
  ring

set_option maxHeartbeats 1000000 in
/-- The rational endpoint `7 / 9` is certified at radial offset `1 / 2`. -/
theorem seven_ninths_le_radialValue_four_half :
    7 / 9 ≤ radialValue 1 4 (1 / 2) := by
  have hmf : move (1 / 2, -(1 / 2)) (radialOffer (11 / 28) (-11 / 17) 1) false =
      (3 / 28, 3 / 28) := by
    rw [radialOffer_move_false]
    apply Prod.ext <;> norm_num
  have hmt : move (1 / 2, -(1 / 2)) (radialOffer (11 / 28) (-11 / 17) 1) true =
      (359 / 476, -25 / 28) := by
    rw [radialOffer_move_true]
    apply Prod.ext <;> norm_num
  have hfalse : 7 / 9 ≤
      value 1 3 (move (1 / 2, -(1 / 2)) (radialOffer (11 / 28) (-11 / 17) 1) false) := by
    rw [hmf, false_continuation_value]
    linarith [sqrt_two_witness_bound]
  have htrue : 7 / 9 ≤
      value 1 3 (move (1 / 2, -(1 / 2)) (radialOffer (11 / 28) (-11 / 17) 1) true) := by
    rw [hmt]
    calc
      7 / 9 ≤ 87 / 28 - 2 * Real.sqrt (23 / 17) := by
        linarith [sqrt_23_17_witness_bound]
      _ = value 1 2 (359 / 476, -25 / 28) := true_continuation_two_value.symm
      _ ≤ value 1 3 (359 / 476, -25 / 28) := by
        simpa using (value_horizon_mono (G := 1) (by norm_num) 2
          (359 / 476, -25 / 28))
  refine le_radialValue_four_of_radialOffer (h := 1 / 2) (K := 7 / 9)
    (p := 11 / 28) (a := -11 / 17) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  exact le_min hfalse htrue

/-- The recursive quadratic envelope supplies the rational upper endpoint. -/
theorem radialValue_four_half_le_43_48 :
    radialValue 1 4 (1 / 2) ≤ 43 / 48 := by
  have h := value_le_quadraticEnvelope 4 (by norm_num) (1 / 2, -1 / 2)
  norm_num [radialBound, mid, halfDiff] at h
  exact h

/-- A rational two-sided enclosure at a nontrivial radial offset. -/
theorem radialValue_four_half_bounds :
    7 / 9 ≤ radialValue 1 4 (1 / 2) ∧
      radialValue 1 4 (1 / 2) ≤ 43 / 48 :=
  ⟨seven_ninths_le_radialValue_four_half, radialValue_four_half_le_43_48⟩

/-- Horizon four is exactly saturated once `2 ≤ |h|`. -/
theorem radialValue_four_eq_abs_of_two_le {h : ℝ} (hh : 2 ≤ |h|) :
    radialValue 1 4 h = |h| := by
  apply radialValue_eq_abs_of_slack (by norm_num) 4 h
  norm_num only [Nat.cast_ofNat, mul_one]
  linarith

/-- An explicit exact evaluation away from the origin. -/
theorem radialValue_four_two : radialValue 1 4 2 = 2 := by
  rw [radialValue_four_eq_abs_of_two_le (by norm_num)]
  norm_num

end SafeAgents.Ledger.ExactFour.RadialM10
