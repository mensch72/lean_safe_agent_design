import Trial.Power.OwnReference.ParTotalAggregationOffHalf
import Trial.Power.OwnReference.ParPenaltyBranchStrengthStatics

/-!
# Totalised aggregation rigidity and remaining `Par` cross-branch comparisons

The merged totalised separation theorems forbid the two endpoint-dominance
collapse classes from sharing a fixed-point value away from `1 / 2`.  This
file records the resulting coincidence rigidity for the totalised extrema:
any cross-class equality of extremal values forces the common value to be
`1 / 2`, at every real strength (below zero all totalised extrema default to
`1 / 2`).

It also collects two remaining kinds of explicit `Par` branch comparisons:
same-sign branch sum signs (high/high, low/low and their penalised mixed
partners) and the exact strength thresholds comparing the own-reference law
of `true` across the five explicit branches.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn

/-! ### Totalised extrema at nonpositive strength -/

/-- Below zero strength the totalised least general-stop fixed point is the
default value `1 / 2`. -/
theorem generalLeastTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · simp [generalLeastTotal, not_le.mpr hlt]
  · rw [generalLeastTotal_of_nonneg stop le_rfl κ hε hε1]
    exact generalLeast_zero stop κ hε hε1

/-- Below zero strength the totalised greatest general-stop fixed point is the
default value `1 / 2`. -/
theorem generalGreatestTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · simp [generalGreatestTotal, not_le.mpr hlt]
  · rw [generalGreatestTotal_of_nonneg stop le_rfl κ hε hε1]
    exact generalGreatest_zero stop κ hε hε1

/-- Below zero strength the totalised least maximum-aggregation fixed point
is the default value `1 / 2`. -/
theorem anyLeastTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyLeastTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · unfold anyLeastTotal
    exact generalLeastTotal_eq_half_of_nonpos (anyStop stop) hb κ hε hε1
  · rw [anyLeastTotal_of_nonneg stop le_rfl κ hε hε1]
    exact anyLeast_zero stop κ hε hε1

/-- Below zero strength the totalised greatest maximum-aggregation fixed point
is the default value `1 / 2`. -/
theorem anyGreatestTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · unfold anyGreatestTotal
    exact generalGreatestTotal_eq_half_of_nonpos (anyStop stop) hb κ hε hε1
  · rw [anyGreatestTotal_of_nonneg stop le_rfl κ hε hε1]
    exact anyGreatest_zero stop κ hε hε1

/-- Below zero strength the totalised least minimum-dual fixed point is the
default value `1 / 2`. -/
theorem dualLeastTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualLeastTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · unfold dualLeastTotal
    exact generalLeastTotal_eq_half_of_nonpos (dualStop stop) hb κ hε hε1
  · rw [dualLeastTotal_of_nonneg stop le_rfl κ hε hε1]
    exact dualLeast_zero stop κ hε hε1

/-- Below zero strength the totalised greatest minimum-dual fixed point is the
default value `1 / 2`. -/
theorem dualGreatestTotal_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rcases lt_or_eq_of_le hb with hlt | rfl
  · unfold dualGreatestTotal
    exact generalGreatestTotal_eq_half_of_nonpos (dualStop stop) hb κ hε hε1
  · rw [dualGreatestTotal_of_nonneg stop le_rfl κ hε hε1]
    exact dualGreatest_zero stop κ hε hε1

/-- At nonpositive strength all eight totalised extremal selections, including
the second-overseer extrema (written as the general extrema of `secondStop`),
equal the default value `1 / 2`. -/
theorem allTotalisedExtrema_eq_half_of_nonpos
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b ≤ 0) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      anyLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      anyGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      dualLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      dualGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      generalLeastTotal (secondStop stop) b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 / 2 :=
  ⟨generalLeastTotal_eq_half_of_nonpos stop hb κ hε hε1,
    generalGreatestTotal_eq_half_of_nonpos stop hb κ hε hε1,
    anyLeastTotal_eq_half_of_nonpos stop hb κ hε hε1,
    anyGreatestTotal_eq_half_of_nonpos stop hb κ hε hε1,
    dualLeastTotal_eq_half_of_nonpos stop hb κ hε hε1,
    dualGreatestTotal_eq_half_of_nonpos stop hb κ hε hε1,
    generalLeastTotal_eq_half_of_nonpos (secondStop stop) hb κ hε hε1,
    generalGreatestTotal_eq_half_of_nonpos (secondStop stop) hb κ hε hε1⟩

/-! ### Coincidence rigidity of the two endpoint-dominance classes -/

/-- A separated pair of extremal values can only coincide at `1 / 2`: if the
two pairs avoid common points other than `1 / 2`, any cross-pair equality
forces the common value to be `1 / 2`. -/
private theorem eq_half_imp_of_totalised_separation
    {L G L' G' : ℝ}
    (hsep : ∀ x : ℝ, x ≠ 1 / 2 →
      ¬ ((L = x ∨ G = x) ∧ (L' = x ∨ G' = x))) :
    (L = L' → L = 1 / 2) ∧ (L = G' → L = 1 / 2) ∧
      (G = L' → G = 1 / 2) ∧ (G = G' → G = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    by_contra hx
    exact hsep L hx ⟨Or.inl rfl, Or.inl h.symm⟩
  · intro h
    by_contra hx
    exact hsep L hx ⟨Or.inl rfl, Or.inr h.symm⟩
  · intro h
    by_contra hx
    exact hsep G hx ⟨Or.inr rfl, Or.inl h.symm⟩
  · intro h
    by_contra hx
    exact hsep G hx ⟨Or.inr rfl, Or.inr h.symm⟩

/-- Under strict endpoint dominance, any equality between a totalised general
extremum and a totalised maximum-aggregation extremum forces the common value
to be `1 / 2`, at every real strength. -/
theorem generalExtremumTotal_eq_anyExtremumTotal_imp_eq_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (generalLeastTotal stop b κ hε hε1 = anyLeastTotal stop b κ hε hε1 →
        generalLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalLeastTotal stop b κ hε hε1 = anyGreatestTotal stop b κ hε hε1 →
        generalLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalGreatestTotal stop b κ hε hε1 = anyLeastTotal stop b κ hε hε1 →
        generalGreatestTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalGreatestTotal stop b κ hε hε1 = anyGreatestTotal stop b κ hε hε1 →
        generalGreatestTotal stop b κ hε hε1 = 1 / 2) := by
  by_cases hb : 0 < b
  · exact eq_half_imp_of_totalised_separation
      (fun x hx =>
        not_generalExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
          stop b x κ hb hε hε1 hx h0 h1 hstrict)
  · have hL := generalLeastTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    have hG := generalGreatestTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    exact ⟨fun _ => hL, fun _ => hL, fun _ => hG, fun _ => hG⟩

/-- Under strict endpoint dominance, any equality between a totalised
minimum-dual extremum and a totalised maximum-aggregation extremum forces the
common value to be `1 / 2`, at every real strength. -/
theorem dualExtremumTotal_eq_anyExtremumTotal_imp_eq_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (dualLeastTotal stop b κ hε hε1 = anyLeastTotal stop b κ hε hε1 →
        dualLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualLeastTotal stop b κ hε hε1 = anyGreatestTotal stop b κ hε hε1 →
        dualLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualGreatestTotal stop b κ hε hε1 = anyLeastTotal stop b κ hε hε1 →
        dualGreatestTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualGreatestTotal stop b κ hε hε1 = anyGreatestTotal stop b κ hε hε1 →
        dualGreatestTotal stop b κ hε hε1 = 1 / 2) := by
  by_cases hb : 0 < b
  · exact eq_half_imp_of_totalised_separation
      (fun x hx =>
        not_dualExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
          stop b x κ hb hε hε1 hx h0 h1 hstrict)
  · have hL := dualLeastTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    have hG := dualGreatestTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    exact ⟨fun _ => hL, fun _ => hL, fun _ => hG, fun _ => hG⟩

/-- Under strict endpoint dominance, any equality between a totalised general
extremum and a totalised second-overseer extremum forces the common value to
be `1 / 2`, at every real strength. -/
theorem generalExtremumTotal_eq_secondExtremumTotal_imp_eq_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (generalLeastTotal stop b κ hε hε1 =
        generalLeastTotal (secondStop stop) b κ hε hε1 →
      generalLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalLeastTotal stop b κ hε hε1 =
        generalGreatestTotal (secondStop stop) b κ hε hε1 →
      generalLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalGreatestTotal stop b κ hε hε1 =
        generalLeastTotal (secondStop stop) b κ hε hε1 →
      generalGreatestTotal stop b κ hε hε1 = 1 / 2) ∧
      (generalGreatestTotal stop b κ hε hε1 =
        generalGreatestTotal (secondStop stop) b κ hε hε1 →
      generalGreatestTotal stop b κ hε hε1 = 1 / 2) := by
  by_cases hb : 0 < b
  · exact eq_half_imp_of_totalised_separation
      (fun x hx =>
        not_generalExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt
          stop b x κ hb hε hε1 hx h0 h1 hstrict)
  · have hL := generalLeastTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    have hG := generalGreatestTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    exact ⟨fun _ => hL, fun _ => hL, fun _ => hG, fun _ => hG⟩

/-- Under strict endpoint dominance, any equality between a totalised
minimum-dual extremum and a totalised second-overseer extremum forces the
common value to be `1 / 2`, at every real strength. -/
theorem dualExtremumTotal_eq_secondExtremumTotal_imp_eq_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (dualLeastTotal stop b κ hε hε1 =
        generalLeastTotal (secondStop stop) b κ hε hε1 →
      dualLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualLeastTotal stop b κ hε hε1 =
        generalGreatestTotal (secondStop stop) b κ hε hε1 →
      dualLeastTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualGreatestTotal stop b κ hε hε1 =
        generalLeastTotal (secondStop stop) b κ hε hε1 →
      dualGreatestTotal stop b κ hε hε1 = 1 / 2) ∧
      (dualGreatestTotal stop b κ hε hε1 =
        generalGreatestTotal (secondStop stop) b κ hε hε1 →
      dualGreatestTotal stop b κ hε hε1 = 1 / 2) := by
  by_cases hb : 0 < b
  · exact eq_half_imp_of_totalised_separation
      (fun x hx =>
        not_dualExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt
          stop b x κ hb hε hε1 hx h0 h1 hstrict)
  · have hL := dualLeastTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    have hG := dualGreatestTotal_eq_half_of_nonpos stop (le_of_not_gt hb) κ hε hε1
    exact ⟨fun _ => hL, fun _ => hL, fun _ => hG, fun _ => hG⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-! ### Same-sign branch sum signs -/

/-- The sum of two logistic values is below one exactly when their arguments
have negative sum. -/
private theorem sigmoid_add_lt_one_iff (x y : ℝ) :
    Real.sigmoid x + Real.sigmoid y < 1 ↔ x + y < 0 := by
  have hneg : Real.sigmoid (-x) = 1 - Real.sigmoid x := Real.sigmoid_neg x
  constructor
  · intro h
    have hlt : Real.sigmoid y < Real.sigmoid (-x) := by
      rw [hneg]
      linarith
    have hxy : y < -x := Real.sigmoid_lt_iff.mp hlt
    linarith
  · intro h
    have hlt : y < -x := by linarith
    have hs := Real.sigmoid_lt_iff.mpr hlt
    rw [hneg] at hs
    linarith

/-- The sum of two logistic values is one exactly when their arguments sum to
zero. -/
private theorem sigmoid_add_eq_one_iff (x y : ℝ) :
    Real.sigmoid x + Real.sigmoid y = 1 ↔ x + y = 0 := by
  constructor
  · intro h
    have h' : Real.sigmoid y = Real.sigmoid (-x) := by
      rw [Real.sigmoid_neg]
      linarith
    have hy : y = -x := Real.sigmoid_inj.mp h'
    linarith
  · intro h
    have hy : y = -x := by linarith
    rw [hy, Real.sigmoid_neg]
    ring

/-- The sum of two logistic values exceeds one exactly when their arguments
have positive sum. -/
private theorem one_lt_sigmoid_add_iff (x y : ℝ) :
    1 < Real.sigmoid x + Real.sigmoid y ↔ 0 < x + y := by
  have h : 1 < Real.sigmoid x + Real.sigmoid y ↔
      Real.sigmoid (-x) < Real.sigmoid y := by
    rw [Real.sigmoid_neg]
    constructor <;> intro h' <;> linarith
  rw [h, Real.sigmoid_lt_iff]
  constructor <;> intro h' <;> linarith

/-- Two unpenalised high references sum to less than `5 / 2` exactly when their
strength parameters have negative sum. -/
theorem highRef_add_highRef_lt_five_halves_iff (a b : ℝ) :
    highRef a + highRef b < 5 / 2 ↔ a + b < 0 := by
  rw [← sigmoid_add_lt_one_iff a b]
  dsimp [highRef]
  constructor <;> intro h <;> linarith

/-- Two unpenalised high references sum to `5 / 2` exactly when their strength
parameters have zero sum. -/
theorem highRef_add_highRef_eq_five_halves_iff (a b : ℝ) :
    highRef a + highRef b = 5 / 2 ↔ a + b = 0 := by
  rw [← sigmoid_add_eq_one_iff a b]
  dsimp [highRef]
  constructor <;> intro h <;> linarith

/-- Two unpenalised high references sum to more than `5 / 2` exactly when
their strength parameters have positive sum. -/
theorem five_halves_lt_highRef_add_highRef_iff (a b : ℝ) :
    5 / 2 < highRef a + highRef b ↔ 0 < a + b := by
  rw [← one_lt_sigmoid_add_iff a b]
  dsimp [highRef]
  constructor <;> intro h <;> linarith

/-- Two penalised high references sum to less than `5 / 2` exactly when their
shifted strength parameters have negative sum. -/
theorem penaltyHighRef_add_penaltyHighRef_lt_five_halves_iff (a b : ℝ) :
    penaltyHighRef a + penaltyHighRef b < 5 / 2 ↔ a + b + 2 < 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyHighRef_eq_highRef_add_one,
    highRef_add_highRef_lt_five_halves_iff]
  constructor <;> intro h <;> linarith

/-- Two penalised high references sum to `5 / 2` exactly when their shifted
strength parameters have zero sum. -/
theorem penaltyHighRef_add_penaltyHighRef_eq_five_halves_iff (a b : ℝ) :
    penaltyHighRef a + penaltyHighRef b = 5 / 2 ↔ a + b + 2 = 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyHighRef_eq_highRef_add_one,
    highRef_add_highRef_eq_five_halves_iff]
  constructor <;> intro h <;> linarith

/-- Two penalised high references sum to more than `5 / 2` exactly when their
shifted strength parameters have positive sum. -/
theorem five_halves_lt_penaltyHighRef_add_penaltyHighRef_iff (a b : ℝ) :
    5 / 2 < penaltyHighRef a + penaltyHighRef b ↔ 0 < a + b + 2 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyHighRef_eq_highRef_add_one,
    five_halves_lt_highRef_add_highRef_iff]
  constructor <;> intro h <;> linarith

/-- A high and a penalised high reference sum to less than `5 / 2` exactly
when their shifted strength parameters have negative sum. -/
theorem highRef_add_penaltyHighRef_lt_five_halves_iff (a b : ℝ) :
    highRef a + penaltyHighRef b < 5 / 2 ↔ a + b + 1 < 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_add_highRef_lt_five_halves_iff]
  constructor <;> intro h <;> linarith

/-- A high and a penalised high reference sum to `5 / 2` exactly when their
shifted strength parameters have zero sum. -/
theorem highRef_add_penaltyHighRef_eq_five_halves_iff (a b : ℝ) :
    highRef a + penaltyHighRef b = 5 / 2 ↔ a + b + 1 = 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_add_highRef_eq_five_halves_iff]
  constructor <;> intro h <;> linarith

/-- A high and a penalised high reference sum to more than `5 / 2` exactly
when their shifted strength parameters have positive sum. -/
theorem five_halves_lt_highRef_add_penaltyHighRef_iff (a b : ℝ) :
    5 / 2 < highRef a + penaltyHighRef b ↔ 0 < a + b + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, five_halves_lt_highRef_add_highRef_iff]
  constructor <;> intro h <;> linarith

/-- Two unpenalised low references sum to less than `-3 / 2` exactly when
their strength parameters have negative sum. -/
theorem lowRef_add_lowRef_lt_neg_three_halves_iff (a b : ℝ) :
    lowRef a + lowRef b < -3 / 2 ↔ a + b < 0 := by
  rw [← sigmoid_add_lt_one_iff a b]
  dsimp [lowRef]
  constructor <;> intro h <;> linarith

/-- Two unpenalised low references sum to `-3 / 2` exactly when their strength
parameters have zero sum. -/
theorem lowRef_add_lowRef_eq_neg_three_halves_iff (a b : ℝ) :
    lowRef a + lowRef b = -3 / 2 ↔ a + b = 0 := by
  rw [← sigmoid_add_eq_one_iff a b]
  dsimp [lowRef]
  constructor <;> intro h <;> linarith

/-- Two unpenalised low references sum to more than `-3 / 2` exactly when
their strength parameters have positive sum. -/
theorem neg_three_halves_lt_lowRef_add_lowRef_iff (a b : ℝ) :
    -3 / 2 < lowRef a + lowRef b ↔ 0 < a + b := by
  rw [← one_lt_sigmoid_add_iff a b]
  dsimp [lowRef]
  constructor <;> intro h <;> linarith

/-- Two penalised low references sum to less than `-3 / 2` exactly when their
shifted strength parameters have negative sum. -/
theorem penaltyLowRef_add_penaltyLowRef_lt_neg_three_halves_iff (a b : ℝ) :
    penaltyLowRef a + penaltyLowRef b < -3 / 2 ↔ a + b + 2 < 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    lowRef_add_lowRef_lt_neg_three_halves_iff]
  constructor <;> intro h <;> linarith

/-- Two penalised low references sum to `-3 / 2` exactly when their shifted
strength parameters have zero sum. -/
theorem penaltyLowRef_add_penaltyLowRef_eq_neg_three_halves_iff (a b : ℝ) :
    penaltyLowRef a + penaltyLowRef b = -3 / 2 ↔ a + b + 2 = 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    lowRef_add_lowRef_eq_neg_three_halves_iff]
  constructor <;> intro h <;> linarith

/-- Two penalised low references sum to more than `-3 / 2` exactly when their
shifted strength parameters have positive sum. -/
theorem neg_three_halves_lt_penaltyLowRef_add_penaltyLowRef_iff (a b : ℝ) :
    -3 / 2 < penaltyLowRef a + penaltyLowRef b ↔ 0 < a + b + 2 := by
  rw [penaltyLowRef_eq_lowRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    neg_three_halves_lt_lowRef_add_lowRef_iff]
  constructor <;> intro h <;> linarith

/-- A low and a penalised low reference sum to less than `-3 / 2` exactly
when their shifted strength parameters have negative sum. -/
theorem lowRef_add_penaltyLowRef_lt_neg_three_halves_iff (a b : ℝ) :
    lowRef a + penaltyLowRef b < -3 / 2 ↔ a + b + 1 < 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_add_lowRef_lt_neg_three_halves_iff]
  constructor <;> intro h <;> linarith

/-- A low and a penalised low reference sum to `-3 / 2` exactly when their
shifted strength parameters have zero sum. -/
theorem lowRef_add_penaltyLowRef_eq_neg_three_halves_iff (a b : ℝ) :
    lowRef a + penaltyLowRef b = -3 / 2 ↔ a + b + 1 = 0 := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_add_lowRef_eq_neg_three_halves_iff]
  constructor <;> intro h <;> linarith

/-- A low and a penalised low reference sum to more than `-3 / 2` exactly
when their shifted strength parameters have positive sum. -/
theorem neg_three_halves_lt_lowRef_add_penaltyLowRef_iff (a b : ℝ) :
    -3 / 2 < lowRef a + penaltyLowRef b ↔ 0 < a + b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, neg_three_halves_lt_lowRef_add_lowRef_iff]
  constructor <;> intro h <;> linarith

/-! ### Cross-branch own-law thresholds for the probability of `true` -/

/-- The high-branch own-law probability of `true` is below the low-branch one
exactly when the assistance strength is below the power strength. -/
theorem high_own_law_true_lt_low_own_law_true_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true <
      (strengthPar.withStrengths betaA' betaP').law lowPoint (lowRef betaP') true ↔
      betaA < betaP' := by
  rw [high_own_law_true, low_own_law_true, Real.sigmoid_lt_iff]

/-- The high-branch own-law probability of `true` is below the middle-branch
one exactly when `β_A < 2 t`. -/
theorem high_own_law_true_lt_mid_own_law_true_iff
    (betaA betaP t : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true <
      (midFamily t).law midPoint (midRef t) true ↔
      betaA < 2 * t := by
  rw [high_own_law_true, mid_own_law_true, Real.sigmoid_lt_iff]

/-- The high-branch own-law probability of `true` is below the penalised
low-branch one exactly when `β_A < β_P' + 1`. -/
theorem high_own_law_true_lt_penaltyLow_own_law_true_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') true ↔ betaA < betaP' + 1 := by
  rw [high_own_law_true, penaltyLow_own_law_true, Real.sigmoid_lt_iff]

/-- The low-branch own-law probability of `true` is below the middle-branch
one exactly when `β_P < 2 t`. -/
theorem low_own_law_true_lt_mid_own_law_true_iff
    (betaA betaP t : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true <
      (midFamily t).law midPoint (midRef t) true ↔
      betaP < 2 * t := by
  rw [low_own_law_true, mid_own_law_true, Real.sigmoid_lt_iff]

/-- The low-branch own-law probability of `true` is below the penalised
high-branch one exactly when `β_P < β_A' + 1`. -/
theorem low_own_law_true_lt_penaltyHigh_own_law_true_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true <
      (strengthPar.withStrengths betaA' betaP').law penaltyHighPoint
        (penaltyHighRef betaA') true ↔ betaP < betaA' + 1 := by
  rw [low_own_law_true, penaltyHigh_own_law_true, Real.sigmoid_lt_iff]

/-- The middle-branch own-law probability of `true` is below the penalised
high-branch one exactly when `2 t < β_A + 1`. -/
theorem mid_own_law_true_lt_penaltyHigh_own_law_true_iff
    (t betaA betaP : ℝ) :
    (midFamily t).law midPoint (midRef t) true <
      (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) true ↔ 2 * t < betaA + 1 := by
  rw [mid_own_law_true, penaltyHigh_own_law_true, Real.sigmoid_lt_iff]

/-- The middle-branch own-law probability of `true` is below the penalised
low-branch one exactly when `2 t < β_P + 1`. -/
theorem mid_own_law_true_lt_penaltyLow_own_law_true_iff
    (t betaA betaP : ℝ) :
    (midFamily t).law midPoint (midRef t) true <
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) true ↔ 2 * t < betaP + 1 := by
  rw [mid_own_law_true, penaltyLow_own_law_true, Real.sigmoid_lt_iff]

/-- The penalised high-branch own-law probability of `true` is below the
penalised low-branch one exactly when `β_A < β_P'`. -/
theorem penaltyHigh_own_law_true_lt_penaltyLow_own_law_true_iff
    (betaA betaP betaA' betaP' : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) true <
      (strengthPar.withStrengths betaA' betaP').law penaltyLowPoint
        (penaltyLowRef betaP') true ↔ betaA < betaP' := by
  rw [penaltyHigh_own_law_true, penaltyLow_own_law_true, Real.sigmoid_lt_iff]
  constructor <;> intro h <;> linarith

end SafeAgents.Constrained.ParOwnBranch
