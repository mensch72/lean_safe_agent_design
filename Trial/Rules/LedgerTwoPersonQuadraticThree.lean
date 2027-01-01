import Trial.Rules.LedgerTwoPersonDeficitThree

/-!
# A quadratic variance certificate at horizon three

The exact horizon-two radial formula has a global quadratic majorant. Combining
it with the two-action mean and variance identities gives a new upper envelope
for the horizon-three radial value. At `h = 1/2` the envelope is `113 / 144`,
strictly below the previous `29 / 32` bound.
-/

namespace SafeAgents.Ledger.TwoPersonQuadraticThree

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonValue.SqrtHalf
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
  SafeAgents.Ledger.TwoPersonDeficitBound

/-- The nonsaturated horizon-two branch is below `(4 / 9) * t² + 9 / 16`.
After clearing the square root, the difference factors with the nonnegative
factor `(8 * t - 3)² * (423 - 336 * t - 64 * t²)`. -/
lemma radialTwoUnit_le_quadratic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 - t - 2 * Real.sqrt (3 - 2 * t) ≤ 4 / 9 * t ^ 2 + 9 / 16 := by
  let R : ℝ := 55 / 16 - t - 4 / 9 * t ^ 2
  have ht_sq : t ^ 2 ≤ t := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hR : 0 ≤ R := by
    dsimp only [R]
    nlinarith
  have hsecond : 0 ≤ 423 - 336 * t - 64 * t ^ 2 := by
    nlinarith
  have hfactor : 0 ≤ (8 * t - 3) ^ 2 * (423 - 336 * t - 64 * t ^ 2) :=
    mul_nonneg (sq_nonneg _) hsecond
  have hP : R ^ 2 ≤ 4 * (3 - 2 * t) := by
    have hid : 4 * (3 - 2 * t) - R ^ 2 =
        (8 * t - 3) ^ 2 * (423 - 336 * t - 64 * t ^ 2) / 20736 := by
      dsimp only [R]
      ring
    have hn : 0 ≤ 4 * (3 - 2 * t) - R ^ 2 := by
      rw [hid]
      exact div_nonneg hfactor (by norm_num)
    linarith
  have hs0 : 0 ≤ 3 - 2 * t := by linarith
  have hsq : (Real.sqrt (3 - 2 * t)) ^ 2 = 3 - 2 * t := Real.sq_sqrt hs0
  have hRs : R ≤ 2 * Real.sqrt (3 - 2 * t) := by
    apply (sq_le_sq₀ hR (by positivity)).1
    nlinarith
  dsimp only [R] at hRs
  linarith

/-- The saturated branch is below the same quadratic; the difference is a
square, `(8 * t - 9)² / 144`. -/
lemma abs_le_quadratic (t : ℝ) : t ≤ 4 / 9 * t ^ 2 + 9 / 16 := by
  nlinarith [sq_nonneg (8 * t - 9)]

/-- A global quadratic majorant for the exact unit-gain horizon-two formula. -/
lemma radialTwoFormula_le_quadratic (x : ℝ) :
    radialTwoFormula 1 x ≤ 4 / 9 * x ^ 2 + 9 / 16 := by
  unfold radialTwoFormula
  split_ifs with hx
  · norm_num only [mul_one, div_one]
    have h := radialTwoUnit_le_quadratic (abs_nonneg x) hx
    rwa [sq_abs] at h
  · norm_num only [mul_one, div_one]
    have h := abs_le_quadratic |x|
    rwa [sq_abs] at h

/-- One offer-averaged horizon-two step, bounded by the exact variance
identity and the range `1` of the two half-difference increments. -/
lemma actionAvg_radialTwo_le_quadratic {o : Offer Bool Bool} (ho : o.Within 1)
    (D : ℝ × ℝ) :
    actionAvg o (fun a => radialTwoFormula 1 (halfDiff (move D o a))) ≤
      4 / 9 * (halfDiff D) ^ 2 + 97 / 144 := by
  have hpoint (a : Bool) : radialTwoFormula 1 (halfDiff (move D o a)) ≤
      4 / 9 * (halfDiff (move D o a)) ^ 2 + 9 / 16 :=
    radialTwoFormula_le_quadratic _
  have havg : actionAvg o (fun a => radialTwoFormula 1 (halfDiff (move D o a))) ≤
      actionAvg o (fun a => 4 / 9 * (halfDiff (move D o a)) ^ 2 + 9 / 16) := by
    unfold actionAvg
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hpoint true) (ho.law.1 true))
      (mul_le_mul_of_nonneg_left (hpoint false) (ho.law.1 false))
  refine havg.trans ?_
  have hsq := actionAvg_sq_halfDiff_move ho D
  have hrange := halfDiff_move_range (G := 1) ho D
  have hrange_sq : (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ 1 := by
    rw [abs_le] at hrange
    nlinarith [mul_nonneg
      (by linarith : 0 ≤ 1 - (halfDiff (move D o true) - halfDiff (move D o false)))
      (by linarith : 0 ≤ 1 + (halfDiff (move D o true) - halfDiff (move D o false)))]
  have hpq : o.lot true * o.lot false ≤ 1 / 4 := by
    have hlaw := lot_sum ho
    nlinarith [sq_nonneg (o.lot true - o.lot false)]
  have hvar : o.lot true * o.lot false *
      (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul hpq hrange_sq (sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  calc
    actionAvg o (fun a => 4 / 9 * (halfDiff (move D o a)) ^ 2 + 9 / 16) =
        4 / 9 * actionAvg o (fun a => (halfDiff (move D o a)) ^ 2) + 9 / 16 := by
      rw [actionAvg_add_const ho]
      unfold actionAvg
      ring
    _ = 4 / 9 * ((halfDiff D) ^ 2 + o.lot true * o.lot false *
        (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2) + 9 / 16 := by
      rw [hsq]
    _ ≤ 4 / 9 * (halfDiff D) ^ 2 + 97 / 144 := by
      have hvar' := mul_le_mul_of_nonneg_left hvar
        (by norm_num : (0 : ℝ) ≤ 4 / 9)
      nlinarith

/-- The exact horizon-two value at an arbitrary state obeys the quadratic
majorant, with its midpoint preserved. -/
lemma value_two_le_quadratic (D : ℝ × ℝ) :
    value 1 2 D ≤ mid D + (4 / 9 * (halfDiff D) ^ 2 + 9 / 16) := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  exact add_le_add le_rfl (radialTwoFormula_le_quadratic _)

/-- A quadratic upper certificate for every horizon-three state. -/
theorem value_three_le_quadratic (D : ℝ × ℝ) :
    value 1 3 D ≤ mid D + (4 / 9 * (halfDiff D) ^ 2 + 97 / 144) := by
  change sSup (nextValues 1 (value 1 2) D) ≤ _
  apply csSup_le (nextValues_nonempty (by norm_num) _ _)
  rintro x ⟨o, ho, rfl⟩
  have hmin : min (value 1 2 (move D o false)) (value 1 2 (move D o true)) ≤
      actionAvg o (fun a => value 1 2 (move D o a)) := by
    simpa only [actionAvg, min_comm] using
      (min_le_actionAvg ho (fun a => value 1 2 (move D o a)))
  refine hmin.trans ?_
  simp_rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  rw [actionAvg_add, actionAvg_mid_move ho]
  exact add_le_add le_rfl (actionAvg_radialTwo_le_quadratic ho D)

/-- The new radial upper envelope, valid at every offset. -/
theorem radialValue_three_le_quadratic (h : ℝ) :
    radialValue 1 3 h ≤ 4 / 9 * h ^ 2 + 97 / 144 := by
  have H := value_three_le_quadratic (h, -h)
  simpa [radialValue, mid, halfDiff] using H

/-- At `h = 1 / 2`, the quadratic certificate improves `29 / 32` to
`113 / 144`. -/
theorem radialValue_three_half_le_113_144 :
    radialValue 1 3 (1 / 2) ≤ 113 / 144 := by
  convert radialValue_three_le_quadratic (1 / 2) using 1 <;> norm_num

/-- The new endpoint is strictly below the previous upper bound. -/
theorem radialValue_three_half_lt_29_32 :
    radialValue 1 3 (1 / 2) < 29 / 32 :=
  lt_of_le_of_lt radialValue_three_half_le_113_144 (by norm_num)

/-- The improved two-sided estimate at the centred half-state. -/
theorem radialValue_three_half_bounds_113_144 :
    (7 - Real.sqrt 31) / 2 ≤ radialValue 1 3 (1 / 2) ∧
      radialValue 1 3 (1 / 2) ≤ 113 / 144 := by
  constructor
  · simpa only [SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant] using
      SafeAgents.Ledger.TwoPersonDeficitThree.centeredThreeConstant_le_radialValue_three_half_aux
  · exact radialValue_three_half_le_113_144

/-- The same envelope at the existing joining point `h = 11 / 16`. -/
theorem radialValue_three_eleven_sixteenths_le_509_576 :
    radialValue 1 3 (11 / 16) ≤ 509 / 576 := by
  convert radialValue_three_le_quadratic (11 / 16) using 1 <;> norm_num

/-- The same envelope at unit offset. -/
theorem radialValue_three_one_le_161_144 :
    radialValue 1 3 1 ≤ 161 / 144 := by
  convert radialValue_three_le_quadratic 1 using 1 <;> norm_num

end SafeAgents.Ledger.TwoPersonQuadraticThree
