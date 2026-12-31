import Trial.Power.OwnReference.ParAggregationGlobalSeparation
import Trial.Power.OwnReference.AggregationSigmoidSumLaws

/-!
# Sigmoid-sum laws for totalised aggregations and explicit `Par` laws

The scalar fixed-point sum criteria are transported to the totalised extrema,
and to sums of an aggregated value with an explicit constrained own-law
probability.  The latter interface is used below for the constant aggregation
regimes and the middle and penalised `Par` branches.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- The any/dual fixed-point sum criterion, transported to the least
 totalised extrema at nonnegative strengths. -/
theorem anyLeastTotal_add_dualLeastTotal_compare_one
    (stop stop' : Bool → Bool → Bool → Bool) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (κ κ' : ℕ) {ε ε' : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hε' : 0 < ε') (hε'1 : ε' ≤ 1) :
    (anyLeastTotal stop b κ hε hε1 +
        dualLeastTotal stop' c κ' hε' hε'1 < 1 ↔ 0 <
      b * delta (gap κ ε (firstCan stop false || secondCan stop false))
          (gap κ ε (firstCan stop true || secondCan stop true))
          (anyMeasure stop κ ε) (anyLeastTotal stop b κ hε hε1) +
        c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
          (gap κ' ε' (firstCan stop' true && secondCan stop' true))
          (dualMeasure stop' κ' ε') (dualLeastTotal stop' c κ' hε' hε'1)) ∧
      (anyLeastTotal stop b κ hε hε1 +
        dualLeastTotal stop' c κ' hε' hε'1 = 1 ↔
        b * delta (gap κ ε (firstCan stop false || secondCan stop false))
            (gap κ ε (firstCan stop true || secondCan stop true))
            (anyMeasure stop κ ε) (anyLeastTotal stop b κ hε hε1) +
          c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
            (gap κ' ε' (firstCan stop' true && secondCan stop' true))
            (dualMeasure stop' κ' ε') (dualLeastTotal stop' c κ' hε' hε'1) = 0) ∧
      (1 < anyLeastTotal stop b κ hε hε1 +
        dualLeastTotal stop' c κ' hε' hε'1 ↔
        b * delta (gap κ ε (firstCan stop false || secondCan stop false))
            (gap κ ε (firstCan stop true || secondCan stop true))
            (anyMeasure stop κ ε) (anyLeastTotal stop b κ hε hε1) +
          c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
            (gap κ' ε' (firstCan stop' true && secondCan stop' true))
            (dualMeasure stop' κ' ε') (dualLeastTotal stop' c κ' hε' hε'1) < 0) := by
  rw [anyLeastTotal_of_nonneg stop hb κ hε hε1,
    dualLeastTotal_of_nonneg stop' hc κ' hε' hε'1]
  exact anyFixedPoint_add_dualFixedPoint_compare_one
    (anyLeast_fixedPoint stop hb κ hε hε1)
    (dualLeast_fixedPoint stop' hc κ' hε' hε'1)

/-- Add an explicit `Par` true-probability to any real aggregated value known
to be logistic.  The sum compares with one by the sum of the two arguments. -/
theorem add_parOwnLaw_true_compare_one_of_eq_sigmoid
    {Q : Par} {d : ChoicePoint Bool} {s x y z : ℝ}
    (hz : z = Real.sigmoid x) (hQ : Q.law d s true = Real.sigmoid y) :
    (z + Q.law d s true < 1 ↔ x + y < 0) ∧
      (z + Q.law d s true = 1 ↔ x + y = 0) ∧
      (1 < z + Q.law d s true ↔ 0 < x + y) := by
  have h := own_law_true_add_compare_one (high_own_law_true x 0) hQ
  rw [high_own_law_true] at h
  rw [hz]
  exact h

/-- Add an explicit `Par` false-probability to any real aggregated value known
to be logistic.  This mixed sum compares with one by the order of the two
logistic arguments. -/
theorem add_parOwnLaw_false_compare_one_of_eq_sigmoid
    {Q : Par} {d : ChoicePoint Bool} {s x y z : ℝ}
    (hz : z = Real.sigmoid x) (hQ : Q.law d s false = 1 - Real.sigmoid y) :
    (z + Q.law d s false < 1 ↔ x < y) ∧
      (z + Q.law d s false = 1 ↔ x = y) ∧
      (1 < z + Q.law d s false ↔ y < x) := by
  have h := own_law_true_add_false_compare_one (high_own_law_true x 0) hQ
  rw [high_own_law_true] at h
  rw [hz]
  exact h

/-- Equal first-overseer endpoints put both the general and minimum-dual
 totalised extrema in the constant regime, under endpoint dominance. -/
theorem generalDualExtremaTotal_eq_half_of_firstCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : firstCan stop false = firstCan stop true) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      dualLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rcases generalExtremaTotal_eq_half_of_firstCan_eq stop b κ hε hε1 h with ⟨hGL, hGG⟩
  refine ⟨hGL, hGG, ?_, ?_⟩
  · rw [dualLeastTotal_eq_generalLeastTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
    exact hGL
  · rw [dualGreatestTotal_eq_generalGreatestTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
    exact hGG

/-- Equal second-overseer endpoints put both the maximum-aggregation and
 second-overseer totalised extrema in the constant regime. -/
theorem anySecondExtremaTotal_eq_half_of_secondCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : secondCan stop false = secondCan stop true) :
    anyLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      anyGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      generalLeastTotal (secondStop stop) b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 / 2 := by
  have hs : firstCan (secondStop stop) false = firstCan (secondStop stop) true := by
    simpa only [firstCan_secondStop] using h
  rcases generalExtremaTotal_eq_half_of_firstCan_eq
    (secondStop stop) b κ hε hε1 hs with ⟨hSL, hSG⟩
  refine ⟨?_, ?_, hSL, hSG⟩
  · rw [anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
    exact hSL
  · rw [anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
    exact hSG

/-- In the general/minimum-dual constant regime, cross-class aggregated true
 probabilities and their complements sum to one. -/
theorem generalDualTotal_add_eq_one_of_firstCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : firstCan stop false = firstCan stop true) :
    generalLeastTotal stop b κ hε hε1 + dualGreatestTotal stop b κ hε hε1 = 1 ∧
      generalGreatestTotal stop b κ hε hε1 + dualLeastTotal stop b κ hε hε1 = 1 ∧
      (1 - generalLeastTotal stop b κ hε hε1) +
        (1 - dualGreatestTotal stop b κ hε hε1) = 1 := by
  rcases generalDualExtremaTotal_eq_half_of_firstCan_eq_of_endpoint_le
    stop b κ hε hε1 h0 h1 h with ⟨hGL, hGG, hDL, hDG⟩
  rw [hGL, hGG, hDL, hDG]
  norm_num

/-- In the maximum-aggregation/second-overseer constant regime, cross-class
 aggregated true probabilities sum to one. -/
theorem anySecondTotal_add_eq_one_of_secondCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : secondCan stop false = secondCan stop true) :
    anyLeastTotal stop b κ hε hε1 +
        generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 ∧
      anyGreatestTotal stop b κ hε hε1 +
        generalLeastTotal (secondStop stop) b κ hε hε1 = 1 := by
  rcases anySecondExtremaTotal_eq_half_of_secondCan_eq_of_endpoint_le
    stop b κ hε hε1 h0 h1 h with ⟨hAL, hAG, hSL, hSG⟩
  rw [hAL, hAG, hSL, hSG]
  norm_num

/-- Strict endpoint dominance forces one of the two cross-class aggregation
 families to obey the constant-regime sum-to-one laws at every strength. -/
theorem generalDualOrAnySecondTotal_add_eq_one_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (generalLeastTotal stop b κ hε hε1 + dualGreatestTotal stop b κ hε hε1 = 1 ∧
      generalGreatestTotal stop b κ hε hε1 + dualLeastTotal stop b κ hε hε1 = 1) ∨
    (anyLeastTotal stop b κ hε hε1 +
        generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 ∧
      anyGreatestTotal stop b κ hε hε1 +
        generalLeastTotal (secondStop stop) b κ hε hε1 = 1) := by
  rcases firstCan_eq_or_secondCan_eq_of_endpoint_lt h0 h1 hstrict with h | h
  · left
    have hsums := generalDualTotal_add_eq_one_of_firstCan_eq_of_endpoint_le
      stop b κ hε hε1 h0 h1 h
    exact ⟨hsums.1, hsums.2.1⟩
  · right
    exact anySecondTotal_add_eq_one_of_secondCan_eq_of_endpoint_le
      stop b κ hε hε1 h0 h1 h

private theorem eq_sigmoid_zero_of_eq_half {z : ℝ} (hz : z = 1 / 2) :
    z = Real.sigmoid 0 := by
  rw [hz]
  norm_num [Real.sigmoid]

/-- In the general constant regime, adding the middle `Par` true-probability
to the least totalised extremum compares with one exactly at `t = 0`. -/
theorem generalLeastTotal_add_mid_own_law_true_compare_one_of_firstCan_eq
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : firstCan stop false = firstCan stop true) (t : ℝ) :
    (generalLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) true < 1 ↔ 2 * t < 0) ∧
      (generalLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) true = 1 ↔ 2 * t = 0) ∧
      (1 < generalLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) true ↔ 0 < 2 * t) := by
  simpa only [zero_add] using
    (add_parOwnLaw_true_compare_one_of_eq_sigmoid
      (eq_sigmoid_zero_of_eq_half
        (generalExtremaTotal_eq_half_of_firstCan_eq stop b κ hε hε1 h).1)
      (mid_own_law_true t))

/-- In the general constant regime, adding the penalised-high `Par`
true-probability to the greatest totalised extremum has threshold `β_A = -1`. -/
theorem generalGreatestTotal_add_penaltyHigh_own_law_true_compare_one_of_firstCan_eq
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : firstCan stop false = firstCan stop true) (betaA betaP : ℝ) :
    (generalGreatestTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true < 1 ↔ betaA + 1 < 0) ∧
      (generalGreatestTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true = 1 ↔ betaA + 1 = 0) ∧
      (1 < generalGreatestTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true ↔ 0 < betaA + 1) := by
  simpa only [zero_add] using
    (add_parOwnLaw_true_compare_one_of_eq_sigmoid
      (eq_sigmoid_zero_of_eq_half
        (generalExtremaTotal_eq_half_of_firstCan_eq stop b κ hε hε1 h).2)
      (penaltyHigh_own_law_true betaA betaP))

/-- In the general/minimum-dual constant regime, the mixed sum of the least
 dual extremum and the penalised-low false-probability has threshold
 `β_P = -1`. -/
theorem dualLeastTotal_add_penaltyLow_own_law_false_compare_one_of_firstCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : firstCan stop false = firstCan stop true) (betaA betaP : ℝ) :
    (dualLeastTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false < 1 ↔ 0 < betaP + 1) ∧
      (dualLeastTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false = 1 ↔ 0 = betaP + 1) ∧
      (1 < dualLeastTotal stop b κ hε hε1 +
        (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
          (penaltyLowRef betaP) false ↔ betaP + 1 < 0) := by
  exact add_parOwnLaw_false_compare_one_of_eq_sigmoid
    (eq_sigmoid_zero_of_eq_half
      (generalDualExtremaTotal_eq_half_of_firstCan_eq_of_endpoint_le
        stop b κ hε hε1 h0 h1 h).2.2.1)
    (penaltyLow_own_law_false betaA betaP)

/-- In the maximum-aggregation/second-overseer constant regime, the mixed sum
 of the least maximum-aggregation extremum and the middle false-probability
 compares with one exactly at `t = 0`. -/
theorem anyLeastTotal_add_mid_own_law_false_compare_one_of_secondCan_eq_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (h : secondCan stop false = secondCan stop true) (t : ℝ) :
    (anyLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) false < 1 ↔ 0 < 2 * t) ∧
      (anyLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) false = 1 ↔ 0 = 2 * t) ∧
      (1 < anyLeastTotal stop b κ hε hε1 +
        (midFamily t).law midPoint (midRef t) false ↔ 2 * t < 0) := by
  exact add_parOwnLaw_false_compare_one_of_eq_sigmoid
    (eq_sigmoid_zero_of_eq_half
      (anySecondExtremaTotal_eq_half_of_secondCan_eq_of_endpoint_le
        stop b κ hε hε1 h0 h1 h).1)
    (mid_own_law_false t)

end SafeAgents.Constrained.SwitchOwn.Aggregations
