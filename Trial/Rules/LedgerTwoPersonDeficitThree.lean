import Trial.Rules.LedgerTwoPersonDeficitBound
import Trial.Rules.LedgerTwoPersonCenteredScaling
import Trial.Rules.LedgerTwoPersonThreeExact
import Trial.Rules.LedgerTwoPersonLargeOffsetExact
import Trial.Rules.LedgerTwoPersonSlackSharpness

/-!
# A stronger square-root deficit at horizon three

This file develops a rational improvement of the additive deficit in
`LedgerTwoPersonDeficitBound`, specialised to the horizon-three step.
-/

namespace SafeAgents.Ledger.TwoPersonDeficitThree

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonValue.SqrtHalf
  SafeAgents.Ledger.TwoPersonSmallHorizons SafeAgents.Ledger.TwoPersonMetric
  SafeAgents.Ledger.TwoPersonHorizonTwoGeneral SafeAgents.Ledger.TwoPersonSlack
  SafeAgents.Ledger.TwoPersonDeficitBound SafeAgents.Ledger.TwoPersonThreeStep
  SafeAgents.Ledger.TwoPersonCenteredThree SafeAgents.Ledger.TwoPersonThreeExact
  SafeAgents.Ledger.TwoPersonLargeOffsetExact SafeAgents.Ledger.TwoPersonSlackSharpness

/-- The exact two-step formula is below the square-root bound with deficit
`3 / 32` on its nonsaturated branch. -/
lemma radialTwoUnit_le_deficit_3_32 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 - t - 2 * Real.sqrt (3 - 2 * t) ≤
      Real.sqrt (t ^ 2 + (2 : ℝ) / 4) - 3 / 32 := by
  let A := Real.sqrt (3 - 2 * t)
  let B := Real.sqrt (t ^ 2 + (2 : ℝ) / 4)
  have hA0 : 0 ≤ 3 - 2 * t := by linarith
  have hB0 : 0 ≤ t ^ 2 + (2 : ℝ) / 4 := by positivity
  have hAsq : A ^ 2 = 3 - 2 * t := Real.sq_sqrt hA0
  have hBsq : B ^ 2 = t ^ 2 + (2 : ℝ) / 4 := Real.sq_sqrt hB0
  have hP : (10 / 9 : ℝ) ^ 2 ≤ (3 - 2 * t) * (t ^ 2 + 1 / 2) := by
    have ht3 : t ^ 3 ≤ t ^ 2 := by
      have h := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)
      nlinarith
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hAB : (10 / 9 : ℝ) ≤ A * B := by
    rw [← Real.sqrt_mul hA0]
    have hs := Real.sqrt_le_sqrt hP
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 9)] at hs
    convert hs using 1 <;> norm_num [A, B]
  have hleft0 : 0 ≤ 4 - t + 3 / 32 := by linarith
  have hright0 : 0 ≤ B + 2 * A := by
    dsimp only [A, B]
    positivity
  have hsq : (4 - t + 3 / 32) ^ 2 ≤ (B + 2 * A) ^ 2 := by
    norm_num only [Nat.cast_ofNat] at hBsq ⊢
    nlinarith [hAsq, hBsq, hAB, ht0]
  have hmain : 4 - t + 3 / 32 ≤ B + 2 * A :=
    (sq_le_sq₀ hleft0 hright0).1 hsq
  dsimp only [A, B] at hmain
  norm_num only [Nat.cast_ofNat] at hmain ⊢
  linarith

/-- The full exact two-step radial formula obeys the `3 / 32` deficit bound. -/
lemma radialTwoFormula_le_deficit_3_32 (h : ℝ) :
    radialTwoFormula 1 h ≤ max |h| (Real.sqrt (h ^ 2 + (2 : ℝ) / 4) - 3 / 32) := by
  unfold radialTwoFormula
  split_ifs with hh
  · have ht0 : 0 ≤ |h| := abs_nonneg h
    have hmain := radialTwoUnit_le_deficit_3_32 ht0 hh
    norm_num [abs_abs, div_one] at hmain ⊢
    linarith [le_max_right |h| (Real.sqrt (h ^ 2 + 1 / 2) - 3 / 32)]
  · exact le_max_left _ _

/-- The horizon-two square-root bound with deficit `3 / 32`. -/
noncomputable def deficitTwo_3_32 (h : ℝ) : ℝ :=
  max |h| (deficitSqrt 2 h - 3 / 32)

/-- The horizon-three square-root bound with deficit `3 / 32`. -/
noncomputable def deficitThree_3_32 (h : ℝ) : ℝ :=
  max |h| (deficitSqrt 3 h - 3 / 32)

lemma value_two_le_deficitTwo_3_32 (D : ℝ × ℝ) :
    value 1 2 D ≤ mid D + deficitTwo_3_32 (halfDiff D) := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  apply add_le_add le_rfl
  simpa [deficitTwo_3_32, deficitSqrt] using
    radialTwoFormula_le_deficit_3_32 (halfDiff D)

/-- On the radius needed for the horizon-three step, the square-root branch
of the horizon-two bound dominates the absolute-value branch. -/
lemma abs_le_deficitSqrt_two_sub_3_32 {x : ℝ} (hx : |x| ≤ 5 / 2) :
    |x| ≤ deficitSqrt 2 x - 3 / 32 := by
  have hsqrt : |x| + 3 / 32 ≤ deficitSqrt 2 x := by
    rw [deficitSqrt, Real.le_sqrt (by positivity) (by positivity)]
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    norm_num only [Nat.cast_ofNat]
    nlinarith [abs_nonneg x]
  linarith

lemma deficitTwo_3_32_eq_of_le {x : ℝ} (hx : |x| ≤ 5 / 2) :
    deficitTwo_3_32 x = deficitSqrt 2 x - 3 / 32 := by
  unfold deficitTwo_3_32
  exact max_eq_right (abs_le_deficitSqrt_two_sub_3_32 hx)

/-- One offer-averaged step for the strengthened horizon-two bound. -/
lemma actionAvg_deficitTwo_3_32_le {o : Offer Bool Bool} (ho : o.Within 1)
    (D : ℝ × ℝ) (hsmall : |halfDiff D| ≤ 3 / 2) :
    actionAvg o (fun a => deficitTwo_3_32 (halfDiff (move D o a))) ≤
      deficitSqrt 3 (halfDiff D) - 3 / 32 := by
  have hf := abs_halfDiff_move_sub_le ho D false
  have ht := abs_halfDiff_move_sub_le ho D true
  have hf' : |halfDiff (move D o false)| ≤ 5 / 2 := by
    have h := abs_sub_abs_le_abs_sub (halfDiff (move D o false)) (halfDiff D)
    linarith
  have ht' : |halfDiff (move D o true)| ≤ 5 / 2 := by
    have h := abs_sub_abs_le_abs_sub (halfDiff (move D o true)) (halfDiff D)
    linarith
  have hfrw := deficitTwo_3_32_eq_of_le hf'
  have htrw := deficitTwo_3_32_eq_of_le ht'
  simp only [actionAvg, hfrw, htrw]
  have havg := actionAvg_deficitSqrt_le ho 2 D
  have hpq : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  simp only [actionAvg] at havg ⊢
  push_cast at havg ⊢
  norm_num only [Nat.cast_ofNat] at havg ⊢
  linarith [havg, hpq]

/-- The strengthened square-root upper bound at horizon three, at an
arbitrary state. -/
theorem value_three_le_deficit_3_32 (D : ℝ × ℝ) :
    value 1 3 D ≤ mid D + deficitThree_3_32 (halfDiff D) := by
  by_cases hlarge : (3 : ℝ) ≤ 2 * |halfDiff D|
  · rw [value_eq_mid_add_radialValue (by norm_num) 3 D,
      radialValue_eq_abs_of_slack (by norm_num) 3 _ (by simpa using hlarge)]
    exact add_le_add le_rfl (le_max_left _ _)
  · have hsmall : |halfDiff D| ≤ 3 / 2 := by linarith
    change sSup (nextValues 1 (value 1 2) D) ≤ _
    apply csSup_le (nextValues_nonempty (by norm_num) _ _)
    rintro x ⟨o, ho, rfl⟩
    have hmin : min (value 1 2 (move D o false)) (value 1 2 (move D o true)) ≤
        actionAvg o (fun a => value 1 2 (move D o a)) := by
      simpa only [actionAvg, min_comm] using
        (min_le_actionAvg ho (fun a => value 1 2 (move D o a)))
    have hvals : actionAvg o (fun a => value 1 2 (move D o a)) ≤
        actionAvg o (fun a => mid (move D o a) +
          deficitTwo_3_32 (halfDiff (move D o a))) := by
      unfold actionAvg
      exact add_le_add
        (mul_le_mul_of_nonneg_left (value_two_le_deficitTwo_3_32 (move D o true))
          (ho.law.1 true))
        (mul_le_mul_of_nonneg_left (value_two_le_deficitTwo_3_32 (move D o false))
          (ho.law.1 false))
    rw [actionAvg_add, actionAvg_mid_move ho] at hvals
    have havg := actionAvg_deficitTwo_3_32_le ho D hsmall
    have hmax := le_max_right |halfDiff D|
      (deficitSqrt 3 (halfDiff D) - 3 / 32)
    unfold deficitThree_3_32
    linarith

/-- The strengthened horizon-three radial upper bound. -/
theorem radialValue_three_le_deficit_3_32 (h : ℝ) :
    radialValue 1 3 h ≤ max |h| (Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32) := by
  have hmain := value_three_le_deficit_3_32 (h, -h)
  simpa [radialValue, deficitThree_3_32, deficitSqrt, mid, halfDiff] using hmain

/-- At the centred half-state the new upper endpoint is `29 / 32`, improving
the `31 / 32` endpoint obtained from the repository's `1 / 32` deficit. -/
theorem radialValue_three_half_le_29_32 :
    radialValue 1 3 (1 / 2) ≤ 29 / 32 := by
  have h := radialValue_three_le_deficit_3_32 (1 / 2)
  norm_num at h ⊢
  exact h

/-- The existing explicit-offer lower bound in radial notation. -/
theorem centeredThreeConstant_le_radialValue_three_half_aux :
    SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant ≤
      radialValue 1 3 (1 / 2) := by
  simpa only [radialValue, neg_div] using
    (SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant_le_value_three_half_unit)

/-- The improved two-sided estimate at `h = 1 / 2`. -/
theorem radialValue_three_half_bounds_3_32 :
    SafeAgents.Ledger.TwoPersonCenteredThree.centeredThreeConstant ≤
        radialValue 1 3 (1 / 2) ∧
      radialValue 1 3 (1 / 2) ≤ 29 / 32 :=
  ⟨centeredThreeConstant_le_radialValue_three_half_aux,
    radialValue_three_half_le_29_32⟩

/-- A lower envelope built only from terminal cost, the exact horizon-two
formula, and Lipschitz cones around the two known horizon-three points. -/
noncomputable def radialThreeLowerEnvelope (h : ℝ) : ℝ :=
  max (max |h| (radialTwoFormula 1 h))
    (max (threeConstant - |h|) (centeredThreeConstant - |h - 1 / 2|))

/-- An upper envelope combining the strengthened deficit bound with Lipschitz
cones around the exact origin and large-offset values. -/
noncomputable def radialThreeUpperEnvelope (h : ℝ) : ℝ :=
  min (threeConstant + |h|)
    (min (max |h| (Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32))
      (3 / 2 + |h - 3 / 2|))

lemma abs_le_radialValue_three_aux (h : ℝ) : |h| ≤ radialValue 1 3 h := by
  have hmax := max_le_value (G := 1) (by norm_num) 3 (h, -h)
  simpa only [radialValue, abs_eq_max_neg] using hmax

lemma radialTwoFormula_le_radialValue_three_aux (h : ℝ) :
    radialTwoFormula 1 h ≤ radialValue 1 3 h := by
  have hle := radialValue_two_le_radialValue_of_two_le
    (G := 1) (by norm_num) (n := 3) (by norm_num) h
  rwa [radialValue_two_eq (by norm_num : (0 : ℝ) < 1) h] at hle

lemma radialValue_three_zero_aux : radialValue 1 3 0 = threeConstant := by
  simpa [radialValue] using (value_three_origin_eq_unit)

lemma threeConstant_sub_abs_le_radialValue_three_aux (h : ℝ) :
    threeConstant - |h| ≤ radialValue 1 3 h := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 h 0
  rw [radialValue_three_zero_aux] at hlip
  have hlow := (abs_le.mp hlip).1
  simp only [sub_zero] at hlow
  linarith

lemma radialValue_three_le_threeConstant_add_abs_aux (h : ℝ) :
    radialValue 1 3 h ≤ threeConstant + |h| := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 h 0
  rw [radialValue_three_zero_aux] at hlip
  have hup := (abs_le.mp hlip).2
  simp only [sub_zero] at hup
  linarith

lemma radialValue_three_three_half_aux : radialValue 1 3 (3 / 2) = 3 / 2 :=
  radialValue_three_eq_of_three_half_le le_rfl

lemma radialValue_three_le_largeOffset_envelope_aux (h : ℝ) :
    radialValue 1 3 h ≤ 3 / 2 + |h - 3 / 2| := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 h (3 / 2)
  rw [radialValue_three_three_half_aux] at hlip
  have hup := (abs_le.mp hlip).2
  linarith

lemma centeredThreeConstant_sub_dist_le_radialValue_three_aux (h : ℝ) :
    centeredThreeConstant - |h - 1 / 2| ≤ radialValue 1 3 h := by
  have hlip := radialValue_abs_sub_le (G := 1) (by norm_num) 3 h (1 / 2)
  have hlow := (abs_le.mp hlip).1
  have hcenter := centeredThreeConstant_le_radialValue_three_half_aux
  linarith

lemma radialThreeLowerEnvelope_le_radialValue_three (h : ℝ) :
    radialThreeLowerEnvelope h ≤ radialValue 1 3 h := by
  unfold radialThreeLowerEnvelope
  exact max_le
    (max_le (abs_le_radialValue_three_aux h) (radialTwoFormula_le_radialValue_three_aux h))
    (max_le (threeConstant_sub_abs_le_radialValue_three_aux h)
      (centeredThreeConstant_sub_dist_le_radialValue_three_aux h))

lemma radialValue_three_le_radialThreeUpperEnvelope (h : ℝ) :
    radialValue 1 3 h ≤ radialThreeUpperEnvelope h := by
  unfold radialThreeUpperEnvelope
  exact le_min (radialValue_three_le_threeConstant_add_abs_aux h)
    (le_min (radialValue_three_le_deficit_3_32 h)
      (radialValue_three_le_largeOffset_envelope_aux h))

/-- The square-root branch dominates the absolute-value branch throughout the
requested interval (in fact on a much larger interval). -/
lemma abs_le_sqrt_three_sub_3_32_aux {x : ℝ} (hx : |x| ≤ 3 / 2) :
    |x| ≤ Real.sqrt (x ^ 2 + 3 / 4) - 3 / 32 := by
  have hsqrt : |x| + 3 / 32 ≤ Real.sqrt (x ^ 2 + 3 / 4) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  linarith

/-- Explicit two-sided bounds on `0 ≤ h ≤ 3 / 2`.  The lower envelope retains
the exact horizon-two formula; the upper envelope is entirely explicit. -/
theorem radialValue_three_bounds_of_nonneg_of_le_three_half {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 3 / 2) :
    radialThreeLowerEnvelope h ≤ radialValue 1 3 h ∧
      radialValue 1 3 h ≤ min (threeConstant + h)
        (min (Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32) (3 - h)) := by
  constructor
  · exact radialThreeLowerEnvelope_le_radialValue_three h
  · have horigin : radialValue 1 3 h ≤ threeConstant + h := by
      have hle := radialValue_three_le_threeConstant_add_abs_aux h
      rwa [abs_of_nonneg hh0] at hle
    have hdef : radialValue 1 3 h ≤ Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32 := by
      have hle := radialValue_three_le_deficit_3_32 h
      have hbranch : max |h| (Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32) =
          Real.sqrt (h ^ 2 + 3 / 4) - 3 / 32 := by
        apply max_eq_right
        apply abs_le_sqrt_three_sub_3_32_aux
        rwa [abs_of_nonneg hh0]
      rwa [hbranch] at hle
    have hlarge : radialValue 1 3 h ≤ 3 - h := by
      have hle := radialValue_three_le_largeOffset_envelope_aux h
      rw [abs_of_nonpos (by linarith : h - 3 / 2 ≤ 0)] at hle
      linarith
    exact le_min horigin (le_min hdef hlarge)

end SafeAgents.Ledger.TwoPersonDeficitThree
