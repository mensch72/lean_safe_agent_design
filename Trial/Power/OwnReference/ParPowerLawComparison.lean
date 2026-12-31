import Trial.Power.OwnReference.ParOwnBranch
import Trial.Power.OwnReference.CandidatePolicyHomotopy
import SafeAgents.Rules.ReferenceFacts

/-!
# Finite-strength comparison of the pure-power and constrained laws

`powerChoice` is the Boltzmann law for long-term power alone, whereas `Par.law`
uses the constrained net scores.  On the two explicit choice points of
`ParOwnBranch`, their probabilities and reference fibres can be compared exactly
at every real strength, not only in an infinite-strength limit.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-- On a two-action Boolean menu, the second constrained probability is the
complement of the first. -/
theorem law_false_eq_one_sub_true {P : Par} (hP : 0 < P.beta)
    (c : ChoicePoint Bool) (hm : c.menu = [true, false]) (r : ℝ) :
    P.law c r false = 1 - P.law c r true := by
  have hmem := law_mem hP (c := c) (by rw [hm]; simp) (by rw [hm]; simp) r
  have hsum := hmem.2.2
  rw [hm] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  linarith

/-- On a two-action Boolean menu, the second pure-power Boltzmann probability
is the complement of the first, without any sign assumptions on `P`. -/
theorem powerChoice_false_eq_one_sub_true (P : Par) (c : ChoicePoint Bool)
    (hm : c.menu = [true, false]) :
    powerChoice P c false = 1 - powerChoice P c true := by
  have hmem : powerChoice P c ∈ lawsOn c.menu := by
    exact boltz_mem (by rw [hm]; simp) (by rw [hm]; simp) _
  have hsum := hmem.2.2
  rw [hm] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  linarith

/-- At `highPoint` the two continuation powers agree, so the pure-power
Boltzmann law is uniform for every strength. -/
theorem high_powerChoice_true (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint true = 1 / 2 := by
  rw [powerChoice_two _ (by decide) rfl]
  simp [highPoint, strengthPar, Par.withStrengths, Real.sigmoid_zero]

/-- At `lowPoint` the pure-power Boltzmann probability of `true` is
`sigmoid β_P`, for every real strength. -/
theorem low_powerChoice_true (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) lowPoint true =
      Real.sigmoid betaP := by
  rw [powerChoice_two _ (by decide) rfl]
  simp [lowPoint, strengthPar, Par.withStrengths]

/-- The pure-power law at `highPoint` also gives `false` probability `1/2`. -/
theorem high_powerChoice_false (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint false = 1 / 2 := by
  rw [powerChoice_false_eq_one_sub_true _ highPoint rfl, high_powerChoice_true]
  norm_num

/-- The pure-power law at `lowPoint` gives `false` probability
`1 - sigmoid β_P`. -/
theorem low_powerChoice_false (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) lowPoint false =
      1 - Real.sigmoid betaP := by
  rw [powerChoice_false_eq_one_sub_true _ lowPoint rfl, low_powerChoice_true]

/-- The pure-power reference at `highPoint` is the constant `5/4`. -/
theorem high_powerOnly_reference (betaA betaP : ℝ) :
    highPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) highPoint) = 5 / 4 := by
  change 1 + powerChoice (strengthPar.withStrengths betaA betaP) highPoint true / 2 = 5 / 4
  rw [high_powerChoice_true]
  norm_num

/-- The `powerOnly` fibre at `highPoint` is exactly `r = 5/4`. -/
theorem high_powerOnly_iff (betaA betaP r : ℝ) :
    powerOnly (strengthPar.withStrengths betaA betaP) highPoint r ↔ r = 5 / 4 := by
  change r = highPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) highPoint) ↔ _
  rw [high_powerOnly_reference]

/-- The pure-power reference at `lowPoint` is exactly `lowRef β_P`. -/
theorem low_powerOnly_reference (betaA betaP : ℝ) :
    lowPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) lowPoint) =
      lowRef betaP := by
  change -1 + powerChoice (strengthPar.withStrengths betaA betaP) lowPoint true / 2 = lowRef betaP
  rw [low_powerChoice_true]
  rfl

/-- The `powerOnly` fibre at `lowPoint` is exactly `r = lowRef β_P`. -/
theorem low_powerOnly_iff (betaA betaP r : ℝ) :
    powerOnly (strengthPar.withStrengths betaA betaP) lowPoint r ↔ r = lowRef betaP := by
  change r = lowPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) lowPoint) ↔ _
  rw [low_powerOnly_reference]

/-- At `lowPoint`, the own-reference and pure-power reference fibres coincide
for all real strengths. -/
theorem low_own_iff_powerOnly (betaA betaP r : ℝ) :
    own (strengthPar.withStrengths betaA betaP) lowPoint r ↔
      powerOnly (strengthPar.withStrengths betaA betaP) lowPoint r := by
  rw [low_own_iff, low_powerOnly_iff]

/-- The high own reference is above the pure-power reference exactly when the
assistance strength is positive; equality occurs at strength zero. -/
theorem highRef_powerOnly_compare (betaA betaP : ℝ) :
    highPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) highPoint) ≤
        highRef betaA ↔ 0 ≤ betaA := by
  rw [high_powerOnly_reference]
  constructor
  · intro h
    have hs : Real.sigmoid 0 ≤ Real.sigmoid betaA := by
      dsimp [highRef] at h
      norm_num at h ⊢
      linarith
    exact Real.sigmoid_le_iff.mp hs
  · intro h
    have hs := Real.sigmoid_le h
    rw [Real.sigmoid_zero] at hs
    dsimp [highRef]
    norm_num at hs ⊢
    linarith

/-- The high own reference is strictly above the pure-power reference exactly
when the assistance strength is strictly positive. -/
theorem highRef_powerOnly_strictCompare (betaA betaP : ℝ) :
    highPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) highPoint) <
        highRef betaA ↔ 0 < betaA := by
  rw [high_powerOnly_reference]
  constructor
  · intro h
    have hs : Real.sigmoid 0 < Real.sigmoid betaA := by
      dsimp [highRef] at h
      norm_num at h ⊢
      linarith
    exact Real.sigmoid_lt_iff.mp hs
  · intro h
    have hs := Real.sigmoid_lt h
    rw [Real.sigmoid_zero] at hs
    dsimp [highRef]
    norm_num at hs ⊢
    linarith

/-- The high own and pure-power references are equal exactly at zero
assistance strength. -/
theorem highRef_eq_powerOnly_iff (betaA betaP : ℝ) :
    highRef betaA =
        highPoint.present (powerChoice (strengthPar.withStrengths betaA betaP) highPoint) ↔
      betaA = 0 := by
  rw [high_powerOnly_reference]
  constructor
  · intro h
    have hs : Real.sigmoid betaA = Real.sigmoid 0 := by
      dsimp [highRef] at h
      norm_num at h ⊢
      linarith
    exact Real.sigmoid_injective hs
  · intro h
    subst betaA
    norm_num [highRef, Real.sigmoid_zero]

/-- At every reference in the high-weight region, the constrained law prefers
`true` to the pure-power law exactly when `β_A` is nonnegative. -/
theorem high_law_powerChoice_compare (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint true ≤
        (strengthPar.withStrengths betaA betaP).law highPoint r true ↔ 0 ≤ betaA := by
  rw [high_powerChoice_true, high_law_true betaA betaP r hr]
  have hzero : (1 / 2 : ℝ) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hzero]
  exact Real.sigmoid_le_iff

/-- In the high-weight region the constrained `true` probability is strictly
above the pure-power probability exactly for positive assistance strength. -/
theorem high_law_powerChoice_strictCompare (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint true <
        (strengthPar.withStrengths betaA betaP).law highPoint r true ↔ 0 < betaA := by
  rw [high_powerChoice_true, high_law_true betaA betaP r hr]
  have hzero : (1 / 2 : ℝ) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hzero]
  exact Real.sigmoid_lt_iff

/-- On the high branch the complementary action has the reverse ordering:
the constrained `false` probability is at most the pure-power one exactly for
nonnegative assistance strength. -/
theorem high_law_false_powerChoice_compare (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    (strengthPar.withStrengths betaA betaP).law highPoint r false ≤
        powerChoice (strengthPar.withStrengths betaA betaP) highPoint false ↔
      0 ≤ betaA := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) highPoint rfl,
    powerChoice_false_eq_one_sub_true _ highPoint rfl]
  have h := high_law_powerChoice_compare betaA betaP r hr
  constructor
  · intro hf
    apply h.mp
    linarith
  · intro hβ
    have ht := h.mpr hβ
    linarith

/-- On the high branch the constrained `false` probability is strictly below
the pure-power one exactly for positive assistance strength. -/
theorem high_law_false_powerChoice_strictCompare (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    (strengthPar.withStrengths betaA betaP).law highPoint r false <
        powerChoice (strengthPar.withStrengths betaA betaP) highPoint false ↔
      0 < betaA := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) highPoint rfl,
    powerChoice_false_eq_one_sub_true _ highPoint rfl]
  have h := high_law_powerChoice_strictCompare betaA betaP r hr
  constructor
  · intro hf
    apply h.mp
    linarith
  · intro hβ
    have ht := h.mpr hβ
    linarith

/-- The high own-reference law has the same finite-strength threshold as the
reference comparison: its `true` probability dominates the pure-power law
exactly for nonnegative assistance strength. -/
theorem high_own_law_powerChoice_compare (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint true ≤
        (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true ↔
      0 ≤ betaA := by
  apply high_law_powerChoice_compare
  dsimp [highRef]
  linarith [Real.sigmoid_nonneg betaA]

/-- The high own-reference `true` probability is strictly above the pure-power
probability exactly for positive assistance strength. -/
theorem high_own_law_powerChoice_strictCompare (betaA betaP : ℝ) :
    powerChoice (strengthPar.withStrengths betaA betaP) highPoint true <
        (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true ↔
      0 < betaA := by
  apply high_law_powerChoice_strictCompare
  dsimp [highRef]
  linarith [Real.sigmoid_nonneg betaA]

/-- At the high own reference, the `true` probabilities of the constrained and
pure-power laws agree exactly at zero assistance strength. -/
theorem high_own_law_true_eq_powerChoice_iff (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true =
        powerChoice (strengthPar.withStrengths betaA betaP) highPoint true ↔
      betaA = 0 := by
  rw [high_law_true betaA betaP (highRef betaA) (by
    dsimp [highRef]
    linarith [Real.sigmoid_nonneg betaA]), high_powerChoice_true]
  have hzero : (1 / 2 : ℝ) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hzero]
  exact Real.sigmoid_inj

/-- The complete high own-reference law equals the pure-power law exactly at
zero assistance strength; away from zero the two action orderings are strict
in opposite directions. -/
theorem high_own_law_eq_powerChoice_iff (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) =
        powerChoice (strengthPar.withStrengths betaA betaP) highPoint ↔
      betaA = 0 := by
  constructor
  · intro h
    exact (high_own_law_true_eq_powerChoice_iff betaA betaP).mp (congrFun h true)
  · intro hβ
    have ht := (high_own_law_true_eq_powerChoice_iff betaA betaP).mpr hβ
    funext a
    cases a
    · rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) highPoint rfl,
        powerChoice_false_eq_one_sub_true _ highPoint rfl, ht]
    · exact ht

/-- At the low own reference, the constrained and pure-power laws give `true`
exactly the same probability at every finite strength. -/
theorem low_own_law_eq_powerChoice_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true =
      powerChoice (strengthPar.withStrengths betaA betaP) lowPoint true := by
  rw [low_law_true betaA betaP (lowRef betaP) (by
    dsimp [lowRef]
    linarith [Real.sigmoid_le_one betaP]), low_powerChoice_true]

/-- At the low own reference the constrained and pure-power laws are equal as
whole functions on `Bool`, including the complementary action. -/
theorem low_own_law_eq_powerChoice (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) =
      powerChoice (strengthPar.withStrengths betaA betaP) lowPoint := by
  funext a
  cases a
  · rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) lowPoint rfl,
      powerChoice_false_eq_one_sub_true _ lowPoint rfl,
      low_own_law_eq_powerChoice_true]
  · exact low_own_law_eq_powerChoice_true betaA betaP

end SafeAgents.Constrained.ParOwnBranch
