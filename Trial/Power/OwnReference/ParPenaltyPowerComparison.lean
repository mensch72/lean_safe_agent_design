import Trial.Power.OwnReference.ParBranchOrder
import Trial.Power.OwnReference.ParPowerLawComparison
import Trial.Power.OwnReference.AggregationDominance

/-!
# Finite-strength power-law comparisons on the active-penalty branches

The three explicit active-penalty choice points also have explicit pure-power
laws.  At `penaltyHighPoint` the constrained and power-only references are
ordered exactly by `2 * β_P ≤ β_A + 1`.  At `penaltyLowPoint` the constrained
law strictly dominates the pure-power law at every finite strength.  Along
`midFamily` the two laws and their reference fibres agree exactly.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-- On a Boolean two-action menu, equality of the `true` probabilities implies
equality of the complete constrained and pure-power laws. -/
private theorem law_eq_powerChoice_of_true_eq {P : Par} (hP : 0 < P.beta)
    (c : ChoicePoint Bool) (hm : c.menu = [true, false]) (r : ℝ)
    (h : P.law c r true = powerChoice P c true) :
    P.law c r = powerChoice P c := by
  funext a
  cases a
  · rw [law_false_eq_one_sub_true hP c hm r,
      powerChoice_false_eq_one_sub_true P c hm, h]
  · exact h

/-! ### The active-penalty high branch -/

/-- The pure-power probability at `penaltyHighPoint` is `sigmoid (2 * β_P)`. -/
theorem penaltyHigh_powerChoice_true (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint true =
      Real.sigmoid (2 * betaP) := by
  rw [powerChoice_two _ (by decide) rfl]
  congr 1
  simp [penaltyHighPoint, strengthPar, Par.withStrengths]
  ring

/-- The complementary pure-power probability at `penaltyHighPoint`. -/
theorem penaltyHigh_powerChoice_false (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint false =
      1 - Real.sigmoid (2 * betaP) := by
  rw [powerChoice_false_eq_one_sub_true _ penaltyHighPoint rfl,
    penaltyHigh_powerChoice_true]

/-- The pure-power reference at `penaltyHighPoint` is the original high branch
at strength `2 * β_P`. -/
theorem penaltyHigh_powerOnly_reference (betaA betaP : ℝ) :
    penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) =
      highRef (2 * betaP) := by
  change 1 + powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint true / 2 = _
  rw [penaltyHigh_powerChoice_true]
  rfl

/-- The pure-power fibre at `penaltyHighPoint` is exactly `highRef (2 * β_P)`. -/
theorem penaltyHigh_powerOnly_iff (betaA betaP r : ℝ) :
    powerOnly (strengthPar.withStrengths betaA betaP) penaltyHighPoint r ↔
      r = highRef (2 * betaP) := by
  change r = penaltyHighPoint.present
    (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) ↔ _
  rw [penaltyHigh_powerOnly_reference]

/-- At `penaltyHighPoint`, the pure-power reference is at most the constrained
own reference exactly when `2 * β_P ≤ β_A + 1`. -/
theorem penaltyHighRef_powerOnly_compare (betaA betaP : ℝ) :
    penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) ≤
      penaltyHighRef betaA ↔ 2 * betaP ≤ betaA + 1 := by
  rw [penaltyHigh_powerOnly_reference, penaltyHighRef_eq_highRef_add_one,
    highRef_le_highRef_iff]

/-- The strict form of the active-penalty high reference comparison. -/
theorem penaltyHighRef_powerOnly_strictCompare (betaA betaP : ℝ) :
    penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) <
      penaltyHighRef betaA ↔ 2 * betaP < betaA + 1 := by
  rw [penaltyHigh_powerOnly_reference, penaltyHighRef_eq_highRef_add_one,
    highRef_lt_highRef_iff]

/-- The reverse strict comparison of the active-penalty high references. -/
theorem penaltyHighRef_lt_powerOnly_iff (betaA betaP : ℝ) :
    penaltyHighRef betaA < penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) ↔
      betaA + 1 < 2 * betaP := by
  rw [penaltyHigh_powerOnly_reference, penaltyHighRef_eq_highRef_add_one,
    highRef_lt_highRef_iff]

/-- The two active-penalty high references agree exactly on the affine
threshold `β_A + 1 = 2 * β_P`. -/
theorem penaltyHighRef_eq_powerOnly_iff (betaA betaP : ℝ) :
    penaltyHighRef betaA = penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint) ↔
      betaA + 1 = 2 * betaP := by
  rw [penaltyHigh_powerOnly_reference, penaltyHighRef_eq_highRef_add_one,
    highRef_strictMono.injective.eq_iff]

/-- At the active-penalty high own reference, the constrained `true`
probability dominates the pure-power probability exactly when
`2 * β_P ≤ β_A + 1`. -/
theorem penaltyHigh_own_law_powerChoice_compare (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint true ≤
        (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true ↔ 2 * betaP ≤ betaA + 1 := by
  rw [penaltyHigh_powerChoice_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_le_iff

/-- The strict active-penalty high law comparison. -/
theorem penaltyHigh_own_law_powerChoice_strictCompare (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint true <
        (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
          (penaltyHighRef betaA) true ↔ 2 * betaP < betaA + 1 := by
  rw [penaltyHigh_powerChoice_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_lt_iff

/-- The reverse strict comparison of the active-penalty high `true`
probabilities. -/
theorem penaltyHigh_own_law_true_lt_powerChoice_iff (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) true <
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint true ↔
        betaA + 1 < 2 * betaP := by
  rw [penaltyHigh_powerChoice_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_lt_iff

/-- On the complementary action the active-penalty high law ordering reverses. -/
theorem penaltyHigh_own_law_false_powerChoice_compare (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) false ≤
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint false ↔
        2 * betaP ≤ betaA + 1 := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) penaltyHighPoint rfl,
    powerChoice_false_eq_one_sub_true _ penaltyHighPoint rfl]
  have h := penaltyHigh_own_law_powerChoice_compare betaA betaP
  constructor
  · intro hf
    apply h.mp
    linarith
  · intro hβ
    have ht := h.mpr hβ
    linarith

/-- The strict complementary-action form of the active-penalty high comparison. -/
theorem penaltyHigh_own_law_false_powerChoice_strictCompare (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) false <
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint false ↔
        2 * betaP < betaA + 1 := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) penaltyHighPoint rfl,
    powerChoice_false_eq_one_sub_true _ penaltyHighPoint rfl]
  have h := penaltyHigh_own_law_powerChoice_strictCompare betaA betaP
  constructor
  · intro hf
    apply h.mp
    linarith
  · intro hβ
    have ht := h.mpr hβ
    linarith

/-- The complete constrained and pure-power laws at the active-penalty high own
reference agree exactly on `β_A + 1 = 2 * β_P`. -/
theorem penaltyHigh_own_law_eq_powerChoice_iff (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) =
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyHighPoint ↔
        betaA + 1 = 2 * betaP := by
  constructor
  · intro h
    have ht := congrFun h true
    rw [penaltyHigh_own_law_true, penaltyHigh_powerChoice_true] at ht
    exact Real.sigmoid_injective ht
  · intro hβ
    apply law_eq_powerChoice_of_true_eq (strengthPar_beta_pos betaA betaP)
      penaltyHighPoint rfl
    rw [penaltyHigh_own_law_true, penaltyHigh_powerChoice_true, hβ]

/-- At equal finite strengths the active-penalty high reference comparison has
the exact threshold `t = 1`. -/
theorem penaltyHighRef_powerOnly_compare_equal_strength (t : ℝ) :
    penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths t t) penaltyHighPoint) ≤
      penaltyHighRef t ↔ t ≤ 1 := by
  rw [penaltyHighRef_powerOnly_compare]
  constructor <;> intro h <;> linarith

/-- At equal finite strengths the constrained high reference is strictly above
the pure-power reference exactly below strength one. -/
theorem penaltyHighRef_powerOnly_strictCompare_equal_strength (t : ℝ) :
    penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths t t) penaltyHighPoint) <
      penaltyHighRef t ↔ t < 1 := by
  rw [penaltyHighRef_powerOnly_strictCompare]
  constructor <;> intro h <;> linarith

/-- At equal finite strengths the constrained high reference is strictly below
the pure-power reference exactly above strength one. -/
theorem penaltyHighRef_lt_powerOnly_iff_equal_strength (t : ℝ) :
    penaltyHighRef t < penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths t t) penaltyHighPoint) ↔ 1 < t := by
  rw [penaltyHighRef_lt_powerOnly_iff]
  constructor <;> intro h <;> linarith

/-- At equal finite strengths the two high references agree exactly at one. -/
theorem penaltyHighRef_eq_powerOnly_iff_equal_strength (t : ℝ) :
    penaltyHighRef t = penaltyHighPoint.present
        (powerChoice (strengthPar.withStrengths t t) penaltyHighPoint) ↔ t = 1 := by
  rw [penaltyHighRef_eq_powerOnly_iff]
  constructor <;> intro h <;> linarith

/-! ### The active-penalty low branch -/

/-- The pure-power probability at `penaltyLowPoint` is `sigmoid β_P`. -/
theorem penaltyLow_powerChoice_true (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint true =
      Real.sigmoid betaP := by
  rw [powerChoice_two _ (by decide) rfl]
  congr 1
  simp [penaltyLowPoint, strengthPar, Par.withStrengths]
  ring

/-- The complementary pure-power probability at `penaltyLowPoint`. -/
theorem penaltyLow_powerChoice_false (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint false =
      1 - Real.sigmoid betaP := by
  rw [powerChoice_false_eq_one_sub_true _ penaltyLowPoint rfl,
    penaltyLow_powerChoice_true]

/-- The pure-power reference at `penaltyLowPoint` is the original low branch at
strength `β_P`. -/
theorem penaltyLow_powerOnly_reference (betaA betaP : ℝ) :
    penaltyLowPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint) =
      lowRef betaP := by
  change -1 + powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint true / 2 = _
  rw [penaltyLow_powerChoice_true]
  rfl

/-- The pure-power fibre at `penaltyLowPoint` is exactly `lowRef β_P`. -/
theorem penaltyLow_powerOnly_iff (betaA betaP r : ℝ) :
    powerOnly (strengthPar.withStrengths betaA betaP) penaltyLowPoint r ↔
      r = lowRef betaP := by
  change r = penaltyLowPoint.present
    (powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint) ↔ _
  rw [penaltyLow_powerOnly_reference]

/-- At every finite strength the active-penalty low own reference is strictly
above the pure-power reference. -/
theorem penaltyLow_powerOnly_reference_lt_own (betaA betaP : ℝ) :
    penaltyLowPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint) <
      penaltyLowRef betaP := by
  rw [penaltyLow_powerOnly_reference]
  exact lowRef_lt_penaltyLowRef_self betaP

/-- The non-strict form of the active-penalty low reference dominance. -/
theorem penaltyLow_powerOnly_reference_le_own (betaA betaP : ℝ) :
    penaltyLowPoint.present
        (powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint) ≤
      penaltyLowRef betaP :=
  (penaltyLow_powerOnly_reference_lt_own betaA betaP).le

/-- At every finite strength the active-penalty low constrained law assigns
strictly more probability to `true` than the pure-power law. -/
theorem penaltyLow_powerChoice_true_lt_own_law (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint true <
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) true := by
  rw [penaltyLow_powerChoice_true, penaltyLow_own_law_true]
  exact Real.sigmoid_lt (by linarith)

/-- On the complementary action the active-penalty low strict dominance
reverses. -/
theorem penaltyLow_own_law_false_lt_powerChoice (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) false <
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint false := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) penaltyLowPoint rfl,
    powerChoice_false_eq_one_sub_true _ penaltyLowPoint rfl]
  have h := penaltyLow_powerChoice_true_lt_own_law betaA betaP
  linarith

/-- The complete active-penalty low constrained and pure-power laws are
distinct at every finite strength. -/
theorem penaltyLow_own_law_ne_powerChoice (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) ≠
      powerChoice (strengthPar.withStrengths betaA betaP) penaltyLowPoint := by
  intro h
  have ht := congrFun h true
  exact (ne_of_lt (penaltyLow_powerChoice_true_lt_own_law betaA betaP)) ht.symm

/-! ### The active-penalty middle branch -/

/-- Along `midFamily`, the pure-power probability at `midPoint` is exactly the
constrained own-law probability `sigmoid (2 * t)`. -/
theorem mid_powerChoice_true (t : ℝ) :
    powerChoice (midFamily t) midPoint true = Real.sigmoid (2 * t) := by
  rw [powerChoice_two _ (by decide) rfl]
  congr 1
  simp [midPoint, midFamily, strengthPar, Par.withStrengths]
  ring

/-- The complementary pure-power probability along `midFamily`. -/
theorem mid_powerChoice_false (t : ℝ) :
    powerChoice (midFamily t) midPoint false = 1 - Real.sigmoid (2 * t) := by
  rw [powerChoice_false_eq_one_sub_true _ midPoint rfl, mid_powerChoice_true]

/-- Along `midFamily`, the pure-power reference is exactly `midRef t`. -/
theorem mid_powerOnly_reference (t : ℝ) :
    midPoint.present (powerChoice (midFamily t) midPoint) = midRef t := by
  change powerChoice (midFamily t) midPoint true / 2 = midRef t
  rw [mid_powerChoice_true]
  rfl

/-- Along `midFamily`, the pure-power fibre is exactly `r = midRef t`. -/
theorem mid_powerOnly_iff (t r : ℝ) :
    powerOnly (midFamily t) midPoint r ↔ r = midRef t := by
  change r = midPoint.present (powerChoice (midFamily t) midPoint) ↔ _
  rw [mid_powerOnly_reference]

/-- Along `midFamily`, the constrained own-reference and pure-power fibres
coincide at every finite parameter value. -/
theorem mid_own_iff_powerOnly (t r : ℝ) :
    own (midFamily t) midPoint r ↔ powerOnly (midFamily t) midPoint r := by
  rw [mid_own_iff, mid_powerOnly_iff]

/-- At the middle own reference, the constrained and pure-power `true`
probabilities agree exactly. -/
theorem mid_own_law_eq_powerChoice_true (t : ℝ) :
    (midFamily t).law midPoint (midRef t) true =
      powerChoice (midFamily t) midPoint true := by
  rw [mid_own_law_true, mid_powerChoice_true]

/-- Along `midFamily`, the complete constrained and pure-power laws agree at
the own reference for every finite parameter value. -/
theorem mid_own_law_eq_powerChoice (t : ℝ) :
    (midFamily t).law midPoint (midRef t) = powerChoice (midFamily t) midPoint := by
  apply law_eq_powerChoice_of_true_eq (P := midFamily t)
    (strengthPar_beta_pos (2 * t - 1) t) midPoint rfl
  exact mid_own_law_eq_powerChoice_true t

end SafeAgents.Constrained.ParOwnBranch


/-! ### Cross-law aggregation at the middle Par pure-power reference -/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open Set
open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch

/-- The middle Par own/pure-power reference is a legitimate state for the
switch aggregations. -/
private theorem parMidRef_mem_Icc (t : ℝ) : midRef t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (midRef_pos t).le
  · linarith [midRef_lt_half t]

/-- At the middle Par pure-power reference, endpoint dominance collapses the
maximum aggregation capability to the second overseer. -/
theorem anyCapability_eq_secondCapability_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    anyCapability stop (midRef t) = secondCapability stop (midRef t) := by
  exact anyCapability_eq_secondCapability_of_endpoint_le h0 h1 (parMidRef_mem_Icc t)

/-- At the middle Par pure-power reference, endpoint dominance collapses the
minimum-dual capability to the first overseer. -/
theorem dualCapability_eq_capability_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualCapability stop (midRef t) = capability stop (midRef t) := by
  exact dualCapability_eq_capability_of_endpoint_le h0 h1 (parMidRef_mem_Icc t)

/-- If the dominating second overseer agrees with the middle Par pure-power
reference, the maximum aggregation inherits that exact value. -/
theorem anyCapability_eq_parMidPowerOnly_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hsecond : secondCapability stop (midRef t) = midRef t) :
    anyCapability stop (midRef t) = midRef t := by
  rw [anyCapability_eq_secondCapability_at_parMidPowerOnly stop t h0 h1, hsecond]

/-- If the dominated first overseer agrees with the middle Par pure-power
reference, the minimum-dual aggregation inherits that exact value. -/
theorem dualCapability_eq_parMidPowerOnly_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hcap : capability stop (midRef t) = midRef t) :
    dualCapability stop (midRef t) = midRef t := by
  rw [dualCapability_eq_capability_at_parMidPowerOnly stop t h0 h1, hcap]

/-- The maximum-aggregation measure collapses to the second overseer at the
middle Par pure-power reference. -/
theorem anyMeasure_eq_secondMeasure_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (κ : ℕ) {ε : ℝ} :
    anyMeasure stop κ ε (midRef t) = secondMeasure stop κ ε (midRef t) := by
  exact anyMeasure_eq_secondMeasure_of_endpoint_le h0 h1 κ (parMidRef_mem_Icc t) ε

/-- The minimum-dual measure collapses to the first overseer at the middle Par
pure-power reference. -/
theorem dualMeasure_eq_measure_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (κ : ℕ) {ε : ℝ} :
    dualMeasure stop κ ε (midRef t) = measure stop κ ε (midRef t) := by
  exact dualMeasure_eq_measure_of_endpoint_le h0 h1 κ (parMidRef_mem_Icc t) ε

/-- A cross-law dominance inequality: at the middle Par pure-power reference,
the maximum-aggregation measure is at most the first overseer's measure. -/
theorem anyMeasure_le_measure_at_parMidPowerOnly_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    anyMeasure stop κ ε (midRef t) ≤ measure stop κ ε (midRef t) := by
  have h := anyMeasure_le_dualMeasure stop κ hε (midRef t)
  rwa [dualMeasure_eq_measure_of_endpoint_le h0 h1 κ (parMidRef_mem_Icc t) ε] at h

/-- The same measure dominance inequality for the second overseer, using the
maximum-aggregation collapse at the Par reference. -/
theorem secondMeasure_le_measure_at_parMidPowerOnly_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    secondMeasure stop κ ε (midRef t) ≤ measure stop κ ε (midRef t) := by
  rw [← anyMeasure_eq_secondMeasure_at_parMidPowerOnly stop t h0 h1 κ (ε := ε)]
  exact anyMeasure_le_measure_at_parMidPowerOnly_of_endpoint_le stop t h0 h1 κ hε

/-- **Cross-law fixed-point collapse at the Par power branch.**  The middle Par
pure-power fibre holds at `midRef t`, and at that same reference endpoint
dominance identifies the maximum-aggregation fixed-point equation with the
second overseer and the minimum-dual equation with the first overseer. -/
theorem parMidPowerOnly_aggregation_fixedPoint_collapse
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) (b : ℝ) (κ : ℕ) (ε : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    powerOnly (midFamily t) midPoint (midRef t) ∧
      (AnyFixedPoint stop b κ ε (midRef t) ↔
        SecondFixedPoint stop b κ ε (midRef t)) ∧
      (DualFixedPoint stop b κ ε (midRef t) ↔
        GeneralFixedPoint stop b κ ε (midRef t)) := by
  refine ⟨(mid_powerOnly_iff t (midRef t)).2 rfl, ?_, ?_⟩
  · exact anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε (midRef t)
  · exact dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε (midRef t)

end SafeAgents.Constrained.SwitchOwn.Aggregations
