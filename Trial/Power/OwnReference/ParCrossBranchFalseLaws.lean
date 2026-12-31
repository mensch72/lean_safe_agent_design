import Trial.Power.OwnReference.ParAggregationRigidity

/-!
# Complementary cross-branch laws for the explicit `Par` references

The merged cross-branch thresholds compare the own-reference probabilities of
`true`.  Since each probability of `false` is one minus a logistic value, the
same five branches also have exact complementary thresholds, with the two
logistic arguments interchanged.  This file proves all ten strict pairwise
laws.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

private theorem one_sub_sigmoid_lt_one_sub_sigmoid_iff (x y : ℝ) :
    1 - Real.sigmoid x < 1 - Real.sigmoid y ↔ y < x := by
  constructor
  · intro h
    have hs : Real.sigmoid y < Real.sigmoid x := by linarith
    exact Real.sigmoid_lt_iff.mp hs
  · intro h
    have hs : Real.sigmoid y < Real.sigmoid x := Real.sigmoid_lt_iff.mpr h
    linarith

/-- The high-branch probability of `false` is below the low-branch one exactly
when the low branch's power strength is below the high branch's assistance
strength. -/
theorem high_own_law_false_lt_low_own_law_false_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false <
      (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') false ↔
      betaP' < betaA := by
  rw [high_own_law_false, low_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The high-branch probability of `false` is below the middle-branch one
exactly when `2t < β_A`. -/
theorem high_own_law_false_lt_mid_own_law_false_iff
    (betaA betaP t : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false <
      (midFamily t).law midPoint (midRef t) false ↔
      2 * t < betaA := by
  rw [high_own_law_false, mid_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The high-branch probability of `false` is below the penalised low-branch
one exactly when `β_P' + 1 < β_A`. -/
theorem high_own_law_false_lt_penaltyLow_own_law_false_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') false ↔ betaP' + 1 < betaA := by
  rw [high_own_law_false, penaltyLow_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The low-branch probability of `false` is below the middle-branch one
exactly when `2t < β_P`. -/
theorem low_own_law_false_lt_mid_own_law_false_iff
    (betaA betaP t : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false <
      (midFamily t).law midPoint (midRef t) false ↔
      2 * t < betaP := by
  rw [low_own_law_false, mid_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The low-branch probability of `false` is below the penalised high-branch
one exactly when `β_A' + 1 < β_P`. -/
theorem low_own_law_false_lt_penaltyHigh_own_law_false_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false <
      (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
        (penaltyHighRef betaA') false ↔ betaA' + 1 < betaP := by
  rw [low_own_law_false, penaltyHigh_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The middle-branch probability of `false` is below the penalised high-branch
one exactly when `β_A + 1 < 2t`. -/
theorem mid_own_law_false_lt_penaltyHigh_own_law_false_iff
    (t betaA betaP : ℝ) :
    (midFamily t).law midPoint (midRef t) false <
      (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) false ↔ betaA + 1 < 2 * t := by
  rw [mid_own_law_false, penaltyHigh_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The middle-branch probability of `false` is below the penalised low-branch
one exactly when `β_P + 1 < 2t`. -/
theorem mid_own_law_false_lt_penaltyLow_own_law_false_iff
    (t betaA betaP : ℝ) :
    (midFamily t).law midPoint (midRef t) false <
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) false ↔ betaP + 1 < 2 * t := by
  rw [mid_own_law_false, penaltyLow_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The penalised high-branch probability of `false` is below the penalised
low-branch one exactly when `β_P' < β_A`. -/
theorem penaltyHigh_own_law_false_lt_penaltyLow_own_law_false_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) false <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') false ↔ betaP' < betaA := by
  rw [penaltyHigh_own_law_false, penaltyLow_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]
  constructor <;> intro h <;> linarith

/-- The unpenalised high-branch probability of `false` is below the penalised
high-branch one exactly when `β_A' + 1 < β_A`. -/
theorem high_own_law_false_lt_penaltyHigh_own_law_false_iff
    (betaA betaA' betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false <
      (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
        (penaltyHighRef betaA') false ↔ betaA' + 1 < betaA := by
  rw [high_own_law_false, penaltyHigh_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

/-- The unpenalised low-branch probability of `false` is below the penalised
low-branch one exactly when `β_P' + 1 < β_P`. -/
theorem low_own_law_false_lt_penaltyLow_own_law_false_iff
    (betaA betaA' betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') false ↔ betaP' + 1 < betaP := by
  rw [low_own_law_false, penaltyLow_own_law_false,
    one_sub_sigmoid_lt_one_sub_sigmoid_iff]

end SafeAgents.Constrained.ParOwnBranch
