import Trial.Power.OwnReference.ParZeroStrengthBridge

/-!
# Ordering of the explicit constrained branches and residual zero-strength laws

The active-penalty branches are unit shifts of the original high and low branches.
This file makes that shift, the resulting order and equality criteria, and the
middle-branch normal forms explicit.  It also gives a sign criterion for the
residual shortfall law at zero assistance and power strength.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy

variable {A : Type}

/-! ### Order criteria for the unshifted branches -/

/-- The high reference inherits the exact order of its assistance strength. -/
theorem highRef_le_highRef_iff {a b : ℝ} : highRef a ≤ highRef b ↔ a ≤ b := by
  constructor
  · intro h
    apply Real.sigmoid_le_iff.mp
    dsimp [highRef] at h
    linarith
  · intro h
    dsimp [highRef]
    linarith [Real.sigmoid_le h]

/-- The strict high-reference order is exactly the strict strength order. -/
theorem highRef_lt_highRef_iff {a b : ℝ} : highRef a < highRef b ↔ a < b := by
  constructor
  · intro h
    apply Real.sigmoid_lt_iff.mp
    dsimp [highRef] at h
    linarith
  · intro h
    dsimp [highRef]
    linarith [Real.sigmoid_lt h]

/-- The low reference inherits the exact order of its power strength. -/
theorem lowRef_le_lowRef_iff {a b : ℝ} : lowRef a ≤ lowRef b ↔ a ≤ b := by
  constructor
  · intro h
    apply Real.sigmoid_le_iff.mp
    dsimp [lowRef] at h
    linarith
  · intro h
    dsimp [lowRef]
    linarith [Real.sigmoid_le h]

/-- The strict low-reference order is exactly the strict strength order. -/
theorem lowRef_lt_lowRef_iff {a b : ℝ} : lowRef a < lowRef b ↔ a < b := by
  constructor
  · intro h
    apply Real.sigmoid_lt_iff.mp
    dsimp [lowRef] at h
    linarith
  · intro h
    dsimp [lowRef]
    linarith [Real.sigmoid_lt h]

/-! ### The active-penalty branches are unit shifts -/

/-- The penalised high branch is the original high branch evaluated at `β_A + 1`. -/
theorem penaltyHighRef_eq_highRef_add_one (a : ℝ) :
    penaltyHighRef a = highRef (a + 1) := by
  rfl

/-- The penalised low branch is the original low branch evaluated at `β_P + 1`. -/
theorem penaltyLowRef_eq_lowRef_add_one (a : ℝ) :
    penaltyLowRef a = lowRef (a + 1) := by
  unfold penaltyLowRef lowRef
  rw [add_comm a 1]

/-- Ordering a penalised high reference against an original high reference is
 exactly ordering their shifted strength arguments. -/
theorem penaltyHighRef_le_highRef_iff (a b : ℝ) :
    penaltyHighRef a ≤ highRef b ↔ a + 1 ≤ b := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_le_highRef_iff]

/-- Strict ordering of the penalised and original high branches. -/
theorem penaltyHighRef_lt_highRef_iff (a b : ℝ) :
    penaltyHighRef a < highRef b ↔ a + 1 < b := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_lt_highRef_iff]

/-- The reverse non-strict comparison of the original and penalised high branches. -/
theorem highRef_le_penaltyHighRef_iff (a b : ℝ) :
    highRef a ≤ penaltyHighRef b ↔ a ≤ b + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_le_highRef_iff]

/-- The reverse strict comparison of the original and penalised high branches. -/
theorem highRef_lt_penaltyHighRef_iff (a b : ℝ) :
    highRef a < penaltyHighRef b ↔ a < b + 1 := by
  rw [penaltyHighRef_eq_highRef_add_one, highRef_lt_highRef_iff]

/-- At equal strength the active shortfall penalty strictly raises the high branch. -/
theorem highRef_lt_penaltyHighRef_self (a : ℝ) : highRef a < penaltyHighRef a := by
  exact (highRef_lt_penaltyHighRef_iff a a).2 (by linarith)

/-- Ordering a penalised low reference against an original low reference is
 exactly ordering their shifted strength arguments. -/
theorem penaltyLowRef_le_lowRef_iff (a b : ℝ) :
    penaltyLowRef a ≤ lowRef b ↔ a + 1 ≤ b := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_le_lowRef_iff]

/-- Strict ordering of the penalised and original low branches. -/
theorem penaltyLowRef_lt_lowRef_iff (a b : ℝ) :
    penaltyLowRef a < lowRef b ↔ a + 1 < b := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_lt_lowRef_iff]

/-- The reverse non-strict comparison of the original and penalised low branches. -/
theorem lowRef_le_penaltyLowRef_iff (a b : ℝ) :
    lowRef a ≤ penaltyLowRef b ↔ a ≤ b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_le_lowRef_iff]

/-- The reverse strict comparison of the original and penalised low branches. -/
theorem lowRef_lt_penaltyLowRef_iff (a b : ℝ) :
    lowRef a < penaltyLowRef b ↔ a < b + 1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, lowRef_lt_lowRef_iff]

/-- At equal strength the active shortfall penalty strictly raises the low branch. -/
theorem lowRef_lt_penaltyLowRef_self (a : ℝ) : lowRef a < penaltyLowRef a := by
  exact (lowRef_lt_penaltyLowRef_iff a a).2 (by linarith)

/-- The penalised high branch equals its zero-strength uniform value `5/4`
 exactly at strength `-1`. -/
theorem penaltyHighRef_eq_five_quarters_iff (a : ℝ) :
    penaltyHighRef a = 5 / 4 ↔ a = -1 := by
  rw [penaltyHighRef_eq_highRef_add_one, ← highRef_zero,
    highRef_strictMono.injective.eq_iff]
  constructor <;> intro h <;> linarith

/-- The penalised low branch equals its zero-strength uniform value `-3/4`
 exactly at strength `-1`. -/
theorem penaltyLowRef_eq_neg_three_quarters_iff (a : ℝ) :
    penaltyLowRef a = -3 / 4 ↔ a = -1 := by
  rw [penaltyLowRef_eq_lowRef_add_one, ← lowRef_zero,
    lowRef_strictMono.injective.eq_iff]
  constructor <;> intro h <;> linarith

/-! ### Middle-branch normal forms and symmetry -/

/-- The middle reference is the high branch at `2t`, translated down by one. -/
theorem midRef_eq_highRef_sub_one (t : ℝ) : midRef t = highRef (2 * t) - 1 := by
  dsimp [midRef, highRef]
  ring

/-- The middle reference is the low branch at `2t`, translated up by one. -/
theorem midRef_eq_lowRef_add_one (t : ℝ) : midRef t = lowRef (2 * t) + 1 := by
  dsimp [midRef, lowRef]
  ring

/-- Opposite high and low strengths have references summing to `1/2`. -/
theorem highRef_add_lowRef_neg (a : ℝ) : highRef a + lowRef (-a) = 1 / 2 := by
  dsimp [highRef, lowRef]
  rw [Real.sigmoid_neg]
  ring

/-- Opposite parameters on the middle branch have references summing to `1/2`. -/
theorem midRef_add_midRef_neg (t : ℝ) : midRef t + midRef (-t) = 1 / 2 := by
  dsimp [midRef]
  have harg : 2 * (-t) = -(2 * t) := by ring
  rw [harg, Real.sigmoid_neg]
  ring

/-- The middle branch crosses its zero-parameter value `1/4` exactly at zero. -/
theorem midRef_eq_quarter_iff (t : ℝ) : midRef t = 1 / 4 ↔ t = 0 := by
  rw [← midRef_zero, midRef_strictMono.injective.eq_iff]

/-- The middle branch lies below `1/4` exactly for negative parameters. -/
theorem midRef_lt_quarter_iff (t : ℝ) : midRef t < 1 / 4 ↔ t < 0 := by
  rw [← midRef_zero]
  exact midRef_strictMono.lt_iff_lt

/-- The middle branch lies above `1/4` exactly for positive parameters. -/
theorem quarter_lt_midRef_iff (t : ℝ) : 1 / 4 < midRef t ↔ 0 < t := by
  rw [← midRef_zero]
  exact midRef_strictMono.lt_iff_lt

/-! ### Laws evaluated at the explicit own references -/

/-- The high own-reference law selects `true` with probability `sigmoid β_A`. -/
theorem high_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true =
      Real.sigmoid betaA := by
  apply high_law_true
  dsimp [highRef]
  linarith [Real.sigmoid_nonneg betaA]

/-- The low own-reference law selects `true` with probability `sigmoid β_P`. -/
theorem low_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true =
      Real.sigmoid betaP := by
  apply low_law_true
  dsimp [lowRef]
  linarith [Real.sigmoid_le_one betaP]

/-- The penalised high own-reference law selects `true` with probability
`sigmoid (β_A + 1)`. -/
theorem penaltyHigh_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
      (penaltyHighRef betaA) true = Real.sigmoid (betaA + 1) := by
  apply penaltyHigh_law_true
  · dsimp [penaltyHighRef]
    linarith [Real.sigmoid_nonneg (betaA + 1)]
  · dsimp [penaltyHighRef]
    linarith [Real.sigmoid_le_one (betaA + 1)]

/-- The penalised low own-reference law selects `true` with probability
`sigmoid (β_P + 1)`. -/
theorem penaltyLow_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
      (penaltyLowRef betaP) true = Real.sigmoid (betaP + 1) := by
  have hcomm : betaP + 1 = 1 + betaP := by ring
  rw [hcomm]
  apply penaltyLow_law_true
  · dsimp [penaltyLowRef]
    linarith [Real.sigmoid_nonneg (1 + betaP)]
  · dsimp [penaltyLowRef]
    linarith [Real.sigmoid_le_one (1 + betaP)]

/-- The middle own-reference law selects `true` with probability `sigmoid (2t)`. -/
theorem mid_own_law_true (t : ℝ) :
    (midFamily t).law midPoint (midRef t) true = Real.sigmoid (2 * t) := by
  exact mid_law_true t (midRef t) (midRef_pos t).le (midRef_lt_half t).le

/-- At equal strengths the penalised high own-reference law strictly increases
the probability of `true`. -/
theorem high_own_law_true_lt_penaltyHigh_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true <
      (strengthPar.withStrengths betaA betaP).law penaltyHighPoint
        (penaltyHighRef betaA) true := by
  rw [high_own_law_true, penaltyHigh_own_law_true]
  exact Real.sigmoid_lt (by linarith)

/-- At equal strengths the penalised low own-reference law strictly increases
the probability of `true`. -/
theorem low_own_law_true_lt_penaltyLow_own_law_true (betaA betaP : ℝ) :
    (strengthPar.withStrengths betaA betaP).law lowPoint (lowRef betaP) true <
      (strengthPar.withStrengths betaA betaP).law penaltyLowPoint
        (penaltyLowRef betaP) true := by
  rw [low_own_law_true, penaltyLow_own_law_true]
  exact Real.sigmoid_lt (by linarith)

/-! ### Sign algebra for a residual sigmoid -/

private theorem one_half_eq_sigmoid_zero : (1 / 2 : ℝ) = Real.sigmoid 0 := by
  norm_num [Real.sigmoid_zero]

/-- Multiplying the displacement of a sigmoid from `1/2` by `δ` has the same
 strict positive sign as multiplying its argument by `δ`. -/
theorem zero_lt_mul_sigmoid_sub_half_iff (δ x : ℝ) :
    0 < δ * (Real.sigmoid x - 1 / 2) ↔ 0 < δ * x := by
  simp only [mul_pos_iff, sub_pos, sub_neg, one_half_eq_sigmoid_zero,
    Real.sigmoid_lt_iff]

/-- The corresponding strict negative-sign criterion. -/
theorem mul_sigmoid_sub_half_neg_iff (δ x : ℝ) :
    δ * (Real.sigmoid x - 1 / 2) < 0 ↔ δ * x < 0 := by
  simp only [mul_neg_iff, sub_pos, sub_neg, one_half_eq_sigmoid_zero,
    Real.sigmoid_lt_iff]

/-- The residual sigmoid displacement vanishes after multiplication by `δ`
 exactly when the multiplied residual argument vanishes. -/
theorem mul_sigmoid_sub_half_eq_zero_iff (δ x : ℝ) :
    δ * (Real.sigmoid x - 1 / 2) = 0 ↔ δ * x = 0 := by
  simp only [mul_eq_zero, sub_eq_zero, one_half_eq_sigmoid_zero, Real.sigmoid_inj]

/-! ### Exact affine-sigmoid comparisons -/

/-- An affine present value is below its uniform-law value exactly when the
 product of its slope and the residual score is negative. -/
theorem affine_sigmoid_lt_half_iff (α δ x : ℝ) :
    α + δ * Real.sigmoid x < α + δ / 2 ↔ δ * x < 0 := by
  constructor
  · intro h
    apply (mul_sigmoid_sub_half_neg_iff δ x).mp
    have h' : α + δ * Real.sigmoid x - (α + δ / 2) < 0 := sub_neg.mpr h
    convert h' using 1 <;> ring
  · intro h
    have h' : δ * (Real.sigmoid x - 1 / 2) < 0 :=
      (mul_sigmoid_sub_half_neg_iff δ x).mpr h
    apply sub_neg.mp
    convert h' using 1 <;> ring

/-- An affine present value is above its uniform-law value exactly when the
 product of its slope and the residual score is positive. -/
theorem half_lt_affine_sigmoid_iff (α δ x : ℝ) :
    α + δ / 2 < α + δ * Real.sigmoid x ↔ 0 < δ * x := by
  constructor
  · intro h
    apply (zero_lt_mul_sigmoid_sub_half_iff δ x).mp
    have h' : 0 < α + δ * Real.sigmoid x - (α + δ / 2) := sub_pos.mpr h
    convert h' using 1 <;> ring
  · intro h
    have h' : 0 < δ * (Real.sigmoid x - 1 / 2) :=
      (zero_lt_mul_sigmoid_sub_half_iff δ x).mpr h
    apply sub_pos.mp
    convert h' using 1 <;> ring

/-- Equality of an affine sigmoid value with its uniform-law value is exactly
 vanishing of the product of its slope and the residual score. -/
theorem affine_sigmoid_eq_half_iff (α δ x : ℝ) :
    α + δ * Real.sigmoid x = α + δ / 2 ↔ δ * x = 0 := by
  constructor
  · intro h
    apply (mul_sigmoid_sub_half_eq_zero_iff δ x).mp
    have h' : α + δ * Real.sigmoid x - (α + δ / 2) = 0 := sub_eq_zero.mpr h
    convert h' using 1 <;> ring
  · intro h
    have h' : δ * (Real.sigmoid x - 1 / 2) = 0 :=
      (mul_sigmoid_sub_half_eq_zero_iff δ x).mpr h
    apply sub_eq_zero.mp
    convert h' using 1 <;> ring

/-! ### Residual zero-strength law and present-value signs -/

/-- On a two-action menu, scaling only assistance and power to zero leaves the
explicit residual-shortfall sigmoid as the probability of the first action. -/
theorem parScale_zero_law_pair_apply {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    (parScale P 0).law c r a = Real.sigmoid (-P.penalty r *
      (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  rw [law_two hβ0 hab hm r]
  have hnet : (parScale P 0).net c r a - (parScale P 0).net c r b =
      -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) := by
    rw [parScale_zero_net, parScale_zero_net]
    ring
  rw [hnet]

/-- The residual zero-strength probability is below the uniform probability
exactly when its residual net-score difference is negative. -/
theorem parScale_zero_law_pair_lt_half_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    (parScale P 0).law c r a < 1 / 2 ↔
      -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) < 0 := by
  rw [parScale_zero_law_pair_apply hβ hab hm r, one_half_eq_sigmoid_zero,
    Real.sigmoid_lt_iff]

/-- The residual zero-strength probability is at most the uniform probability
exactly when its residual net-score difference is nonpositive. -/
theorem parScale_zero_law_pair_le_half_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    (parScale P 0).law c r a ≤ 1 / 2 ↔
      -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) ≤ 0 := by
  rw [parScale_zero_law_pair_apply hβ hab hm r, one_half_eq_sigmoid_zero,
    Real.sigmoid_le_iff]

/-- The residual zero-strength probability is above the uniform probability
exactly when its residual net-score difference is positive. -/
theorem parScale_zero_law_pair_gt_half_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    1 / 2 < (parScale P 0).law c r a ↔
      0 < -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) := by
  rw [parScale_zero_law_pair_apply hβ hab hm r, one_half_eq_sigmoid_zero,
    Real.sigmoid_lt_iff]

/-- The residual zero-strength probability equals the uniform probability
exactly when its residual net-score difference vanishes. -/
theorem parScale_zero_law_pair_eq_half_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    (parScale P 0).law c r a = 1 / 2 ↔
      -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) = 0 := by
  rw [parScale_zero_law_pair_apply hβ hab hm r, one_half_eq_sigmoid_zero,
    Real.sigmoid_inj]

/-- At a fully zeroed own reference, the residual present value is strictly
below that reference exactly when slope times residual net score is negative. -/
theorem parScale_zero_present_lt_full_zero_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hfull : own (P.withStrengthScale 0) c r) :
    c.present ((parScale P 0).law c r) < r ↔
      δ * (-P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b))) < 0 := by
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  have hmem := law_mem (P := parScale P 0) (c := c) hβ0
    (by rw [hm]; simp) (by rw [hm]; simp [hab]) r
  have hfull' := (own_withStrengthScale_zero_pair_affine_iff
    hβ hab hm α δ hpres r).1 hfull
  have hpresent : c.present ((parScale P 0).law c r) =
      α + δ * Real.sigmoid (-P.penalty r *
        (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
    rw [hpres _ hmem, parScale_zero_law_pair_apply hβ hab hm r]
  rw [hpresent, hfull']
  apply affine_sigmoid_lt_half_iff

/-- At a fully zeroed own reference, the residual present value is strictly
above that reference exactly when slope times residual net score is positive. -/
theorem parScale_zero_present_gt_full_zero_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hfull : own (P.withStrengthScale 0) c r) :
    r < c.present ((parScale P 0).law c r) ↔
      0 < δ * (-P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  have hmem := law_mem (P := parScale P 0) (c := c) hβ0
    (by rw [hm]; simp) (by rw [hm]; simp [hab]) r
  have hfull' := (own_withStrengthScale_zero_pair_affine_iff
    hβ hab hm α δ hpres r).1 hfull
  have hpresent : c.present ((parScale P 0).law c r) =
      α + δ * Real.sigmoid (-P.penalty r *
        (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
    rw [hpres _ hmem, parScale_zero_law_pair_apply hβ hab hm r]
  rw [hpresent, hfull']
  apply half_lt_affine_sigmoid_iff

/-- At a fully zeroed own reference, the residual present value equals that
reference exactly when slope times residual net score vanishes. -/
theorem parScale_zero_present_eq_full_zero_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hfull : own (P.withStrengthScale 0) c r) :
    c.present ((parScale P 0).law c r) = r ↔
      δ * (-P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b))) = 0 := by
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  have hmem := law_mem (P := parScale P 0) (c := c) hβ0
    (by rw [hm]; simp) (by rw [hm]; simp [hab]) r
  have hfull' := (own_withStrengthScale_zero_pair_affine_iff
    hβ hab hm α δ hpres r).1 hfull
  have hpresent : c.present ((parScale P 0).law c r) =
      α + δ * Real.sigmoid (-P.penalty r *
        (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
    rw [hpres _ hmem, parScale_zero_law_pair_apply hβ hab hm r]
  rw [hpresent, hfull']
  apply affine_sigmoid_eq_half_iff

/-- A product-form equality bridge for the residual own fibre, valid without a
nonzero-slope assumption. -/
theorem own_parScale_zero_pair_affine_iff_of_full_zero_mul_eq_zero
    {P : Par} (hβ : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hfull : own (P.withStrengthScale 0) c r) :
    own (parScale P 0) c r ↔
      δ * (-P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b))) = 0 := by
  exact parScale_zero_present_eq_full_zero_iff hβ hab hm α δ hpres r hfull

end SafeAgents.Constrained.ParOwnBranch
