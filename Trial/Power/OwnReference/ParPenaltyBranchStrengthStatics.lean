import Trial.Power.OwnReference.ParPenaltyBranchFineStructure
import Trial.Power.OwnReference.ParPenaltyPowerComparison

/-!
# Strength statics and separation of the explicit `Par` branches

The own-reference laws on the five explicit branches are logistic in one
strength and independent of the other.  This file records the resulting strict
monotonicity, the reverse monotonicity of the complementary probability, and
invariance of the complete law under changes of the irrelevant strength.  It
also proves uniform separation of the low, middle and high reference branches.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-! ### Complementary own-reference probabilities -/

/-- The high own-reference law selects `false` with probability `1 - σ β_A`. -/
theorem high_own_law_false (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false =
      1 - Real.sigmoid betaA := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) highPoint rfl,
    high_own_law_true]

/-- The low own-reference law selects `false` with probability `1 - σ β_P`. -/
theorem low_own_law_false (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false =
      1 - Real.sigmoid betaP := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) lowPoint rfl,
    low_own_law_true]

/-- The penalised high own-reference law has complementary probability
`1 - σ (β_A + 1)`. -/
theorem penaltyHigh_own_law_false (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
      (penaltyHighRef betaA) false = 1 - Real.sigmoid (betaA + 1) := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) penaltyHighPoint rfl,
    penaltyHigh_own_law_true]

/-- The penalised low own-reference law has complementary probability
`1 - σ (β_P + 1)`. -/
theorem penaltyLow_own_law_false (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
      (penaltyLowRef betaP) false = 1 - Real.sigmoid (betaP + 1) := by
  rw [law_false_eq_one_sub_true (strengthPar_beta_pos betaA betaP) penaltyLowPoint rfl,
    penaltyLow_own_law_true]

/-- The middle own-reference law selects `false` with probability `1 - σ (2t)`. -/
theorem mid_own_law_false (t : ℝ) :
    (midFamily t).law midPoint (midRef t) false = 1 - Real.sigmoid (2 * t) := by
  have hβ : 0 < (midFamily t).beta := strengthPar_beta_pos (2 * t - 1) t
  rw [law_false_eq_one_sub_true hβ midPoint rfl, mid_own_law_true]

/-! ### Strict strength monotonicity of the own-reference laws -/

/-- On the high branch, the probability of `true` is strictly increasing in
`β_A`, for every fixed `β_P`. -/
theorem high_own_law_true_strictMono_betaA (betaP : ℝ) :
    StrictMono (fun betaA : ℝ =>
      (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true) := by
  intro a b hab
  dsimp only
  rw [high_own_law_true, high_own_law_true]
  exact Real.sigmoid_strictMono hab

/-- On the low branch, the probability of `true` is strictly increasing in
`β_P`, for every fixed `β_A`. -/
theorem low_own_law_true_strictMono_betaP (betaA : ℝ) :
    StrictMono (fun betaP : ℝ =>
      (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true) := by
  intro a b hab
  dsimp only
  rw [low_own_law_true, low_own_law_true]
  exact Real.sigmoid_strictMono hab

/-- On the penalised high branch, the probability of `true` is strictly
increasing in `β_A`, for every fixed `β_P`. -/
theorem penaltyHigh_own_law_true_strictMono_betaA (betaP : ℝ) :
    StrictMono (fun betaA : ℝ =>
      (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) true) := by
  intro a b hab
  dsimp only
  rw [penaltyHigh_own_law_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_strictMono (by linarith)

/-- On the penalised low branch, the probability of `true` is strictly
increasing in `β_P`, for every fixed `β_A`. -/
theorem penaltyLow_own_law_true_strictMono_betaP (betaA : ℝ) :
    StrictMono (fun betaP : ℝ =>
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) true) := by
  intro a b hab
  dsimp only
  rw [penaltyLow_own_law_true, penaltyLow_own_law_true]
  exact Real.sigmoid_strictMono (by linarith)

/-- Along the middle family, the probability of `true` is strictly increasing
in the curve parameter. -/
theorem mid_own_law_true_strictMono :
    StrictMono (fun t : ℝ => (midFamily t).law midPoint (midRef t) true) := by
  intro a b hab
  dsimp only
  rw [mid_own_law_true, mid_own_law_true]
  exact Real.sigmoid_strictMono (by linarith)

/-- The complementary high-branch probability is strictly decreasing in `β_A`. -/
theorem high_own_law_false_strictAnti_betaA (betaP : ℝ) :
    StrictAnti (fun betaA : ℝ =>
      (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) false) := by
  intro a b hab
  dsimp only
  rw [high_own_law_false, high_own_law_false]
  linarith [Real.sigmoid_strictMono hab]

/-- The complementary low-branch probability is strictly decreasing in `β_P`. -/
theorem low_own_law_false_strictAnti_betaP (betaA : ℝ) :
    StrictAnti (fun betaP : ℝ =>
      (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) false) := by
  intro a b hab
  dsimp only
  rw [low_own_law_false, low_own_law_false]
  linarith [Real.sigmoid_strictMono hab]

/-- The complementary penalised-high probability is strictly decreasing in
`β_A`. -/
theorem penaltyHigh_own_law_false_strictAnti_betaA (betaP : ℝ) :
    StrictAnti (fun betaA : ℝ =>
      (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) false) := by
  intro a b hab
  dsimp only
  rw [penaltyHigh_own_law_false, penaltyHigh_own_law_false]
  have h := Real.sigmoid_strictMono (show a + 1 < b + 1 by linarith)
  linarith

/-- The complementary penalised-low probability is strictly decreasing in
`β_P`. -/
theorem penaltyLow_own_law_false_strictAnti_betaP (betaA : ℝ) :
    StrictAnti (fun betaP : ℝ =>
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) false) := by
  intro a b hab
  dsimp only
  rw [penaltyLow_own_law_false, penaltyLow_own_law_false]
  have h := Real.sigmoid_strictMono (show a + 1 < b + 1 by linarith)
  linarith

/-- The complementary middle-branch probability is strictly decreasing in the
curve parameter. -/
theorem mid_own_law_false_strictAnti :
    StrictAnti (fun t : ℝ => (midFamily t).law midPoint (midRef t) false) := by
  intro a b hab
  dsimp only
  rw [mid_own_law_false, mid_own_law_false]
  have h := Real.sigmoid_strictMono (show 2 * a < 2 * b by linarith)
  linarith

/-! ### Independence of the irrelevant strength -/

/-- The complete high own-reference law is unchanged when only `β_P` changes. -/
theorem high_own_law_betaP_independent (betaA betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) =
      (strengthPar.withStrengths betaA betaP').law highPoint (highRef betaA) := by
  funext action
  cases action
  · rw [high_own_law_false betaA betaP, high_own_law_false betaA betaP']
  · rw [high_own_law_true betaA betaP, high_own_law_true betaA betaP']

/-- The complete penalised-high own-reference law is unchanged when only `β_P`
changes. -/
theorem penaltyHigh_own_law_betaP_independent (betaA betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint (penaltyHighRef betaA) =
      (strengthPar.withStrengths betaA betaP').law penaltyHighPoint
        (penaltyHighRef betaA) := by
  funext action
  cases action
  · rw [penaltyHigh_own_law_false betaA betaP, penaltyHigh_own_law_false betaA betaP']
  · rw [penaltyHigh_own_law_true betaA betaP, penaltyHigh_own_law_true betaA betaP']

/-- The complete low own-reference law is unchanged when only `β_A` changes. -/
theorem low_own_law_betaA_independent (betaA betaA' betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) =
      (strengthPar.withStrengths betaA' betaP).law lowPoint (lowRef betaP) := by
  funext action
  cases action
  · rw [low_own_law_false betaA betaP, low_own_law_false betaA' betaP]
  · rw [low_own_law_true betaA betaP, low_own_law_true betaA' betaP]

/-- The complete penalised-low own-reference law is unchanged when only `β_A`
changes. -/
theorem penaltyLow_own_law_betaA_independent (betaA betaA' betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint (penaltyLowRef betaP) =
      (strengthPar.withStrengths betaA' betaP).law penaltyLowPoint
        (penaltyLowRef betaP) := by
  funext action
  cases action
  · rw [penaltyLow_own_law_false betaA betaP, penaltyLow_own_law_false betaA' betaP]
  · rw [penaltyLow_own_law_true betaA betaP, penaltyLow_own_law_true betaA' betaP]

/-! ### Cross-branch probability thresholds -/

/-- The unpenalised high law is below the penalised high law exactly when the
assistance strength lies below the other strength shifted by one.  The power
strengths are arbitrary. -/
theorem high_own_law_true_lt_penaltyHigh_own_law_true_iff
    (betaA betaA' betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true <
      (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
        (penaltyHighRef betaA') true ↔ betaA < betaA' + 1 := by
  rw [high_own_law_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_lt_iff

/-- The unpenalised low law is below the penalised low law exactly when the
power strength lies below the other strength shifted by one.  The assistance
strengths are arbitrary. -/
theorem low_own_law_true_lt_penaltyLow_own_law_true_iff
    (betaA betaA' betaP betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') true ↔ betaP < betaP' + 1 := by
  rw [low_own_law_true, penaltyLow_own_law_true]
  exact Real.sigmoid_lt_iff

/-! ### Uniform range bounds and branch separation -/

/-- Every high reference lies strictly above one. -/
theorem one_lt_highRef (a : ℝ) : 1 < highRef a := by
  dsimp [highRef]
  linarith [Real.sigmoid_pos a]

/-- Every high reference lies strictly below `3/2`. -/
theorem highRef_lt_three_halves (a : ℝ) : highRef a < 3 / 2 := by
  dsimp [highRef]
  linarith [Real.sigmoid_lt_one a]

/-- Every low reference lies strictly above `-1`. -/
theorem neg_one_lt_lowRef (a : ℝ) : -1 < lowRef a := by
  dsimp [lowRef]
  linarith [Real.sigmoid_pos a]

/-- Every low reference lies strictly below `-1/2`. -/
theorem lowRef_lt_neg_half (a : ℝ) : lowRef a < -1 / 2 := by
  dsimp [lowRef]
  linarith [Real.sigmoid_lt_one a]

/-- Every penalised high reference lies strictly above one. -/
theorem one_lt_penaltyHighRef (a : ℝ) : 1 < penaltyHighRef a := by
  rw [penaltyHighRef_eq_highRef_add_one]
  exact one_lt_highRef _

/-- Every penalised high reference lies strictly below `3/2`. -/
theorem penaltyHighRef_lt_three_halves (a : ℝ) : penaltyHighRef a < 3 / 2 := by
  rw [penaltyHighRef_eq_highRef_add_one]
  exact highRef_lt_three_halves _

/-- Every penalised low reference lies strictly above `-1`. -/
theorem neg_one_lt_penaltyLowRef (a : ℝ) : -1 < penaltyLowRef a := by
  rw [penaltyLowRef_eq_lowRef_add_one]
  exact neg_one_lt_lowRef _

/-- Every penalised low reference lies strictly below `-1/2`. -/
theorem penaltyLowRef_lt_neg_half (a : ℝ) : penaltyLowRef a < -1 / 2 := by
  rw [penaltyLowRef_eq_lowRef_add_one]
  exact lowRef_lt_neg_half _

/-- The low reference is uniformly below every middle reference. -/
theorem lowRef_lt_midRef (a t : ℝ) : lowRef a < midRef t := by
  linarith [lowRef_lt_neg_half a, midRef_pos t]

/-- Every middle reference is uniformly below every high reference. -/
theorem midRef_lt_highRef (t a : ℝ) : midRef t < highRef a := by
  linarith [midRef_lt_half t, one_lt_highRef a]

/-- The penalised low reference is uniformly below every middle reference. -/
theorem penaltyLowRef_lt_midRef (a t : ℝ) : penaltyLowRef a < midRef t := by
  linarith [penaltyLowRef_lt_neg_half a, midRef_pos t]

/-- Every middle reference is uniformly below every penalised high reference. -/
theorem midRef_lt_penaltyHighRef (t a : ℝ) : midRef t < penaltyHighRef a := by
  linarith [midRef_lt_half t, one_lt_penaltyHighRef a]

/-- The low, middle and high reference levels are strictly ordered,
independently of all strength parameters. -/
theorem low_mid_highRef_strict_order (a t b : ℝ) :
    lowRef a < midRef t ∧ midRef t < highRef b :=
  ⟨lowRef_lt_midRef a t, midRef_lt_highRef t b⟩

/-- The three active-penalty/middle reference levels are strictly ordered,
independently of all strength parameters; in particular the penalised high
branch is dominant and the penalised low branch is dominated. -/
theorem penaltyLow_mid_penaltyHighRef_strict_order (a t b : ℝ) :
    penaltyLowRef a < midRef t ∧ midRef t < penaltyHighRef b :=
  ⟨penaltyLowRef_lt_midRef a t, midRef_lt_penaltyHighRef t b⟩

end SafeAgents.Constrained.ParOwnBranch
