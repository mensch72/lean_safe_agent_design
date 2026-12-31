import Trial.Power.OwnReference.ParOwnLawSumComparison

/-!
# Further sum comparisons on the explicit `Par` branches

The merged sum-comparison file treats high/low and high/penalised-low.
Here the same logistic argument-sum criterion is instantiated on every
remaining unordered pair of distinct explicit branches. For probabilities
of `false`, the two strict inequalities reverse as in the merged file.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-- High and middle own-law probabilities of `true` compare their sum with
one using `β_A + 2t`. -/
theorem high_own_law_true_add_mid_own_law_true_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) true < 1 ↔ betaA + 2 * t < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) true = 1 ↔ betaA + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) true ↔ 0 < betaA + 2 * t) := by
  exact own_law_true_add_compare_one
    (high_own_law_true betaA betaP) (mid_own_law_true t)

/-- The complementary high/middle sum comparison. -/
theorem high_own_law_false_add_mid_own_law_false_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (midFamily t).law midPoint (midRef t) false < 1 ↔ 0 < betaA + 2 * t) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (midFamily t).law midPoint (midRef t) false = 1 ↔ betaA + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (midFamily t).law midPoint (midRef t) false ↔ betaA + 2 * t < 0) := by
  exact own_law_false_add_compare_one
    (high_own_law_false betaA betaP) (mid_own_law_false t)

/-- High and penalised-high own-law probabilities of `true` compare their
sum with one using the shifted argument sum. -/
theorem high_own_law_true_add_penaltyHigh_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true < 1 ↔ betaA + (betaA' + 1) < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true = 1 ↔ betaA + (betaA' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true ↔ 0 < betaA + (betaA' + 1)) := by
  exact own_law_true_add_compare_one
    (high_own_law_true betaA betaP) (penaltyHigh_own_law_true betaA' betaP')

/-- The complementary high/penalised-high sum comparison. -/
theorem high_own_law_false_add_penaltyHigh_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false < 1 ↔ 0 < betaA + (betaA' + 1)) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false = 1 ↔ betaA + (betaA' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false ↔ betaA + (betaA' + 1) < 0) := by
  exact own_law_false_add_compare_one
    (high_own_law_false betaA betaP) (penaltyHigh_own_law_false betaA' betaP')

/-- Low and middle own-law probabilities of `true` compare their sum with
one using `β_P + 2t`. -/
theorem low_own_law_true_add_mid_own_law_true_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (midFamily t).law midPoint (midRef t) true < 1 ↔ betaP + 2 * t < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (midFamily t).law midPoint (midRef t) true = 1 ↔ betaP + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (midFamily t).law midPoint (midRef t) true ↔ 0 < betaP + 2 * t) := by
  exact own_law_true_add_compare_one
    (low_own_law_true betaA betaP) (mid_own_law_true t)

/-- The complementary low/middle sum comparison. -/
theorem low_own_law_false_add_mid_own_law_false_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (midFamily t).law midPoint (midRef t) false < 1 ↔ 0 < betaP + 2 * t) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (midFamily t).law midPoint (midRef t) false = 1 ↔ betaP + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (midFamily t).law midPoint (midRef t) false ↔ betaP + 2 * t < 0) := by
  exact own_law_false_add_compare_one
    (low_own_law_false betaA betaP) (mid_own_law_false t)

/-- Low and penalised-high own-law probabilities of `true` compare their
sum with one using the shifted argument sum. -/
theorem low_own_law_true_add_penaltyHigh_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true < 1 ↔ betaP + (betaA' + 1) < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true = 1 ↔ betaP + (betaA' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') true ↔ 0 < betaP + (betaA' + 1)) := by
  exact own_law_true_add_compare_one
    (low_own_law_true betaA betaP) (penaltyHigh_own_law_true betaA' betaP')

/-- The complementary low/penalised-high sum comparison. -/
theorem low_own_law_false_add_penaltyHigh_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false < 1 ↔ 0 < betaP + (betaA' + 1)) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false = 1 ↔ betaP + (betaA' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
          (penaltyHighRef betaA') false ↔ betaP + (betaA' + 1) < 0) := by
  exact own_law_false_add_compare_one
    (low_own_law_false betaA betaP) (penaltyHigh_own_law_false betaA' betaP')

/-- Low and penalised-low own-law probabilities of `true` compare their
sum with one using the shifted argument sum. -/
theorem low_own_law_true_add_penaltyLow_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true < 1 ↔ betaP + (betaP' + 1) < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true = 1 ↔ betaP + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true ↔ 0 < betaP + (betaP' + 1)) := by
  exact own_law_true_add_compare_one
    (low_own_law_true betaA betaP) (penaltyLow_own_law_true betaA' betaP')

/-- The complementary low/penalised-low sum comparison. -/
theorem low_own_law_false_add_penaltyLow_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false < 1 ↔ 0 < betaP + (betaP' + 1)) ∧
      ((strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false = 1 ↔ betaP + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false ↔ betaP + (betaP' + 1) < 0) := by
  exact own_law_false_add_compare_one
    (low_own_law_false betaA betaP) (penaltyLow_own_law_false betaA' betaP')

/-- Penalised-high and middle own-law probabilities of `true` compare their
sum with one using `(β_A + 1) + 2t`. -/
theorem penaltyHigh_own_law_true_add_mid_own_law_true_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (midFamily t).law midPoint (midRef t) true < 1 ↔ (betaA + 1) + 2 * t < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (midFamily t).law midPoint (midRef t) true = 1 ↔ (betaA + 1) + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (midFamily t).law midPoint (midRef t) true ↔ 0 < (betaA + 1) + 2 * t) := by
  exact own_law_true_add_compare_one
    (penaltyHigh_own_law_true betaA betaP) (mid_own_law_true t)

/-- The complementary penalised-high/middle sum comparison. -/
theorem penaltyHigh_own_law_false_add_mid_own_law_false_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (midFamily t).law midPoint (midRef t) false < 1 ↔ 0 < (betaA + 1) + 2 * t) ∧
      ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (midFamily t).law midPoint (midRef t) false = 1 ↔ (betaA + 1) + 2 * t = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (midFamily t).law midPoint (midRef t) false ↔ (betaA + 1) + 2 * t < 0) := by
  exact own_law_false_add_compare_one
    (penaltyHigh_own_law_false betaA betaP) (mid_own_law_false t)

/-- Middle and penalised-low own-law probabilities of `true` compare their
sum with one using `2t + (β_P + 1)`. -/
theorem mid_own_law_true_add_penaltyLow_own_law_true_compare_one
    (t betaA betaP : ℝ) :
    ((midFamily t).law midPoint (midRef t) true +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) true < 1 ↔ 2 * t + (betaP + 1) < 0) ∧
      ((midFamily t).law midPoint (midRef t) true +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) true = 1 ↔ 2 * t + (betaP + 1) = 0) ∧
      (1 < (midFamily t).law midPoint (midRef t) true +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) true ↔ 0 < 2 * t + (betaP + 1)) := by
  exact own_law_true_add_compare_one
    (mid_own_law_true t) (penaltyLow_own_law_true betaA betaP)

/-- The complementary middle/penalised-low sum comparison. -/
theorem mid_own_law_false_add_penaltyLow_own_law_false_compare_one
    (t betaA betaP : ℝ) :
    ((midFamily t).law midPoint (midRef t) false +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false < 1 ↔ 0 < 2 * t + (betaP + 1)) ∧
      ((midFamily t).law midPoint (midRef t) false +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false = 1 ↔ 2 * t + (betaP + 1) = 0) ∧
      (1 < (midFamily t).law midPoint (midRef t) false +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false ↔ 2 * t + (betaP + 1) < 0) := by
  exact own_law_false_add_compare_one
    (mid_own_law_false t) (penaltyLow_own_law_false betaA betaP)

/-- The two penalised own-law probabilities of `true` compare their sum
with one using `(β_A + 1) + (β_P' + 1)`. -/
theorem penaltyHigh_own_law_true_add_penaltyLow_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true < 1 ↔ (betaA + 1) + (betaP' + 1) < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true = 1 ↔ (betaA + 1) + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true ↔ 0 < (betaA + 1) + (betaP' + 1)) := by
  exact own_law_true_add_compare_one
    (penaltyHigh_own_law_true betaA betaP) (penaltyLow_own_law_true betaA' betaP')

/-- The complementary sum comparison for the two penalised branches. -/
theorem penaltyHigh_own_law_false_add_penaltyLow_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false < 1 ↔ 0 < (betaA + 1) + (betaP' + 1)) ∧
      ((strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false = 1 ↔ (betaA + 1) + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false ↔ (betaA + 1) + (betaP' + 1) < 0) := by
  exact own_law_false_add_compare_one
    (penaltyHigh_own_law_false betaA betaP) (penaltyLow_own_law_false betaA' betaP')

end SafeAgents.Constrained.ParOwnBranch
