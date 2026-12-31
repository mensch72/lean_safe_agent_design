import Trial.Power.OwnReference.ParCrossBranchFalseLaws

/-!
# Sum comparisons for own-reference laws on the explicit `Par` branches

The merged cross-branch files compare two own-law probabilities directly.
This file compares their **sum** with one.  For logistic probabilities the
threshold is exactly the sum of the two sigmoid arguments; for complementary
probabilities the two strict inequalities reverse.  The first two theorems
are general and apply to any two constrained Boolean choice points whose
own-law probabilities have logistic forms.  The remaining theorems instantiate
them on unpenalised and penalised explicit `Par` branches.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

private theorem sigmoid_add_compare_one_aux (x y : ℝ) :
    (Real.sigmoid x + Real.sigmoid y < 1 ↔ x + y < 0) ∧
      (Real.sigmoid x + Real.sigmoid y = 1 ↔ x + y = 0) ∧
      (1 < Real.sigmoid x + Real.sigmoid y ↔ 0 < x + y) := by
  have hneg : Real.sigmoid (-x) = 1 - Real.sigmoid x := Real.sigmoid_neg x
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hlt : Real.sigmoid y < Real.sigmoid (-x) := by
        rw [hneg]
        linarith
      have hxy : y < -x := Real.sigmoid_lt_iff.mp hlt
      linarith
    · intro h
      have hxy : y < -x := by linarith
      have hlt := Real.sigmoid_lt_iff.mpr hxy
      rw [hneg] at hlt
      linarith
  · constructor
    · intro h
      have heq : Real.sigmoid y = Real.sigmoid (-x) := by
        rw [hneg]
        linarith
      have hy : y = -x := Real.sigmoid_inj.mp heq
      linarith
    · intro h
      have hy : y = -x := by linarith
      rw [hy, Real.sigmoid_neg]
      ring
  · have h : 1 < Real.sigmoid x + Real.sigmoid y ↔
        Real.sigmoid (-x) < Real.sigmoid y := by
      rw [hneg]
      constructor <;> intro h' <;> linarith
    rw [h, Real.sigmoid_lt_iff]
    constructor <;> intro h' <;> linarith

/-- Two own-law probabilities of `true` sum to less than, exactly, or more
than one according as the sum of their logistic arguments is negative, zero,
or positive.  No relation between the two choice points is needed. -/
theorem own_law_true_add_compare_one
    {P Q : Par} {c d : ChoicePoint Bool} {r s x y : ℝ}
    (hP : P.law c r true = Real.sigmoid x)
    (hQ : Q.law d s true = Real.sigmoid y) :
    (P.law c r true + Q.law d s true < 1 ↔ x + y < 0) ∧
      (P.law c r true + Q.law d s true = 1 ↔ x + y = 0) ∧
      (1 < P.law c r true + Q.law d s true ↔ 0 < x + y) := by
  rw [hP, hQ]
  exact sigmoid_add_compare_one_aux x y

/-- The corresponding sum comparison for two complementary own-law
probabilities.  Equality still occurs at zero argument sum, while the strict
inequalities reverse. -/
theorem own_law_false_add_compare_one
    {P Q : Par} {c d : ChoicePoint Bool} {r s x y : ℝ}
    (hP : P.law c r false = 1 - Real.sigmoid x)
    (hQ : Q.law d s false = 1 - Real.sigmoid y) :
    (P.law c r false + Q.law d s false < 1 ↔ 0 < x + y) ∧
      (P.law c r false + Q.law d s false = 1 ↔ x + y = 0) ∧
      (1 < P.law c r false + Q.law d s false ↔ x + y < 0) := by
  rw [hP, hQ]
  have h := sigmoid_add_compare_one_aux x y
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsum
      have hs : 1 < Real.sigmoid x + Real.sigmoid y := by linarith
      exact h.2.2.mp hs
    · intro hxy
      have hs : 1 < Real.sigmoid x + Real.sigmoid y :=
        h.2.2.mpr hxy
      linarith
  · constructor
    · intro hsum
      have hs : Real.sigmoid x + Real.sigmoid y = 1 := by linarith
      exact h.2.1.mp hs
    · intro hxy
      have hs : Real.sigmoid x + Real.sigmoid y = 1 := h.2.1.mpr hxy
      linarith
  · constructor
    · intro hsum
      have hs : Real.sigmoid x + Real.sigmoid y < 1 := by linarith
      exact h.1.mp hs
    · intro hxy
      have hs : Real.sigmoid x + Real.sigmoid y < 1 := h.1.mpr hxy
      linarith

/-- The high and low own-law probabilities of `true` have sum below, equal
to, or above one exactly when `β_A + β_P'` is negative, zero, or positive. -/
theorem high_own_law_true_add_low_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') true < 1 ↔
          betaA + betaP' < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') true = 1 ↔
          betaA + betaP' = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') true ↔
          0 < betaA + betaP') := by
  exact own_law_true_add_compare_one
    (high_own_law_true betaA betaP) (low_own_law_true betaA' betaP')

/-- The complementary high/low sum comparison, with reversed strict signs. -/
theorem high_own_law_false_add_low_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') false < 1 ↔
          0 < betaA + betaP') ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') false = 1 ↔
          betaA + betaP' = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') false ↔
          betaA + betaP' < 0) := by
  exact own_law_false_add_compare_one
    (high_own_law_false betaA betaP) (low_own_law_false betaA' betaP')

/-- A high and a penalised-low own-law probability of `true` compare their
sum with one using the shifted argument sum `β_A + (β_P' + 1)`. -/
theorem high_own_law_true_add_penaltyLow_own_law_true_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true < 1 ↔ betaA + (betaP' + 1) < 0) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true = 1 ↔ betaA + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') true ↔ 0 < betaA + (betaP' + 1)) := by
  exact own_law_true_add_compare_one
    (high_own_law_true betaA betaP) (penaltyLow_own_law_true betaA' betaP')

/-- The complementary high/penalised-low sum comparison. -/
theorem high_own_law_false_add_penaltyLow_own_law_false_compare_one
    (betaA betaP betaA' betaP' : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false < 1 ↔ 0 < betaA + (betaP' + 1)) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false = 1 ↔ betaA + (betaP' + 1) = 0) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false +
        (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
          (penaltyLowRef betaP') false ↔ betaA + (betaP' + 1) < 0) := by
  exact own_law_false_add_compare_one
    (high_own_law_false betaA betaP) (penaltyLow_own_law_false betaA' betaP')

end SafeAgents.Constrained.ParOwnBranch
