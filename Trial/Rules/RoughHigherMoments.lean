import Trial.Rules.RoughBoundedDifferences

/-!
# Higher moments of independent finite sums

For coordinate functions centred under their own finite laws, this file proves
exact second- and fourth-moment formulas for their sum under the independent
product law `drawMean`.  The fourth-moment formula keeps the excess-kurtosis
correction rather than hiding it in a boundedness estimate.  Bounded-coordinate
corollaries and a fourth-moment tail bound follow below.
-/

namespace SafeAgents.Events.HigherMoments

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BoundedDifferencesSharpness

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
variable {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- The `n`-th moment of one coordinate under its finite law. -/
def axisMoment (t : J → Finset Ξ) (w : J → Ξ → ℝ) (X : J → Ξ → ℝ)
    (n : ℕ) (j : J) : ℝ :=
  ∑ x ∈ t j, w j x * X j x ^ n

/-- The sum of the coordinate functions on a finite set of coordinates. -/
def coordinateSum (X : J → Ξ → ℝ) (s : Finset J) (θ : J → Ξ) : ℝ :=
  ∑ j ∈ s, X j (θ j)

omit [Fintype J] in
/-- A sum over coordinates not containing `i` is unchanged by updating `i`. -/
theorem coordinateSum_update_of_notMem {X : J → Ξ → ℝ} {s : Finset J} {i : J}
    (hi : i ∉ s) (θ : J → Ξ) (x : Ξ) :
    coordinateSum X s (Function.update θ i x) = coordinateSum X s θ := by
  unfold coordinateSum
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact hi hj
  rw [Function.update_of_ne hji]

/-- A function independent of one product coordinate factorises from a function
of that coordinate.  This is the only independence lemma needed for the moment
recursions. -/
theorem drawMean_mul_coord_of_update [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {i : J} (F : (J → Ξ) → ℝ) (g : Ξ → ℝ)
    (hF : ∀ θ x, F (Function.update θ i x) = F θ) :
    drawMean t w (fun θ => F θ * g (θ i)) =
      drawMean t w F * ∑ x ∈ t i, w i x * g x := by
  calc
    _ = ∑ x ∈ t i, w i x * drawMean t w
        (fun θ => F (Function.update θ i x) * g (Function.update θ i x i)) :=
      drawMean_split hw i (fun θ => F θ * g (θ i))
    _ = ∑ x ∈ t i, w i x * (drawMean t w F * g x) := by
      apply Finset.sum_congr rfl
      intro x _
      have hterm : drawMean t w
          (fun θ => F (Function.update θ i x) * g (Function.update θ i x i)) =
          drawMean t w F * g x := by
        rw [show (fun θ => F (Function.update θ i x) *
            g (Function.update θ i x i)) = (fun θ => g x * F θ) by
          funext θ
          rw [Function.update_self, hF]
          ring]
        rw [drawMean_mul]
        ring
      rw [hterm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Powers of a partial coordinate sum factorise from powers of a new coordinate. -/
theorem drawMean_coordinateSum_pow_mul_coord_pow [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {s : Finset J} {i : J}
    (hi : i ∉ s) (p q : ℕ) :
    drawMean t w (fun θ => coordinateSum X s θ ^ p * X i (θ i) ^ q) =
      drawMean t w (fun θ => coordinateSum X s θ ^ p) * axisMoment t w X q i := by
  simpa only [axisMoment] using
    (drawMean_mul_coord_of_update hw (i := i)
      (F := fun θ => coordinateSum X s θ ^ p) (g := fun x => X i x ^ q)
      (by
        intro θ x
        rw [coordinateSum_update_of_notMem hi]))

/-- A sum of coordinatewise centred functions is centred under the product law. -/
theorem drawMean_coordinateSum (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0) (s : Finset J) :
    drawMean t w (coordinateSum X s) = 0 := by
  unfold coordinateSum
  rw [drawMean_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [drawMean_coord hw (fun k x => X k x) j]
  simpa only [axisMoment, pow_one] using hcenter j

/-- **Exact second moment of a sum of independent centred coordinates.** -/
theorem drawMean_coordinateSum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 2) =
      ∑ j ∈ s, axisMoment t w X 2 j := by
  induction s using Finset.induction_on with
  | empty => simp [coordinateSum, drawMean_const hw]
  | @insert i s hi ih =>
      have hcross : drawMean t w
          (fun θ => coordinateSum X s θ * X i (θ i)) = 0 := by
        have hfactor := drawMean_coordinateSum_pow_mul_coord_pow
          (X := X) hw hi 1 1
        simp only [pow_one] at hfactor
        rw [hfactor, hcenter i, mul_zero]
      have hnew : drawMean t w (fun θ => X i (θ i) ^ 2) =
          axisMoment t w X 2 i := by
        simpa only [axisMoment] using
          (drawMean_coord hw (fun k x => X k x ^ 2) i)
      have hfun : (fun θ => coordinateSum X (insert i s) θ ^ 2) =
          (fun θ => coordinateSum X s θ ^ 2 +
            (2 * (coordinateSum X s θ * X i (θ i)) + X i (θ i) ^ 2)) := by
        funext θ
        rw [show coordinateSum X (insert i s) θ =
          coordinateSum X s θ + X i (θ i) by
          simp [coordinateSum, Finset.sum_insert, hi, add_comm]]
        ring
      rw [hfun, drawMean_add, drawMean_add, drawMean_mul, hcross, ih, hnew,
        Finset.sum_insert hi]
      ring

/-- **Exact variance of a sum of independent centred coordinates.** -/
theorem drawMean_coordinateSum_variance [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0) (s : Finset J) :
    drawMean t w (fun θ =>
      (coordinateSum X s θ - drawMean t w (coordinateSum X s)) ^ 2) =
      ∑ j ∈ s, axisMoment t w X 2 j := by
  rw [drawMean_coordinateSum hw hcenter s]
  simpa only [sub_zero] using drawMean_coordinateSum_sq hw hcenter s

/-- **Exact fourth moment of a sum of independent centred coordinates.**
The term `3 * ((∑ μ₂)² - ∑ μ₂²)` is the contribution of pairs of distinct
coordinates; the remaining diagonal terms are the fourth moments themselves. -/
theorem drawMean_coordinateSum_fourth [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) =
      (∑ j ∈ s, axisMoment t w X 4 j) +
        3 * ((∑ j ∈ s, axisMoment t w X 2 j) ^ 2 -
          ∑ j ∈ s, (axisMoment t w X 2 j) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [coordinateSum, drawMean_const hw]
  | @insert i s hi ih =>
      have hmean : drawMean t w (coordinateSum X s) = 0 :=
        drawMean_coordinateSum hw hcenter s
      have hsecond : drawMean t w (fun θ => coordinateSum X s θ ^ 2) =
          ∑ j ∈ s, axisMoment t w X 2 j :=
        drawMean_coordinateSum_sq hw hcenter s
      have hcross31 : drawMean t w
          (fun θ => coordinateSum X s θ ^ 3 * X i (θ i) ^ 1) = 0 := by
        have hfactor := drawMean_coordinateSum_pow_mul_coord_pow
          (X := X) hw hi 3 1
        rw [hcenter i, mul_zero] at hfactor
        exact hfactor
      have hcross22 : drawMean t w
          (fun θ => coordinateSum X s θ ^ 2 * X i (θ i) ^ 2) =
          (∑ j ∈ s, axisMoment t w X 2 j) * axisMoment t w X 2 i := by
        rw [drawMean_coordinateSum_pow_mul_coord_pow hw hi 2 2, hsecond]
      have hcross13 : drawMean t w
          (fun θ => coordinateSum X s θ ^ 1 * X i (θ i) ^ 3) = 0 := by
        have hfactor := drawMean_coordinateSum_pow_mul_coord_pow
          (X := X) hw hi 1 3
        simp only [pow_one] at hfactor
        rw [hmean, zero_mul] at hfactor
        simpa only [pow_one] using hfactor
      have hnew : drawMean t w (fun θ => X i (θ i) ^ 4) =
          axisMoment t w X 4 i := by
        simpa only [axisMoment] using
          (drawMean_coord hw (fun k x => X k x ^ 4) i)
      have hfun : (fun θ => coordinateSum X (insert i s) θ ^ 4) =
          (fun θ => coordinateSum X s θ ^ 4 +
            (4 * (coordinateSum X s θ ^ 3 * X i (θ i) ^ 1) +
              (6 * (coordinateSum X s θ ^ 2 * X i (θ i) ^ 2) +
                (4 * (coordinateSum X s θ ^ 1 * X i (θ i) ^ 3) +
                  X i (θ i) ^ 4)))) := by
        funext θ
        rw [show coordinateSum X (insert i s) θ =
          coordinateSum X s θ + X i (θ i) by
          simp [coordinateSum, Finset.sum_insert, hi, add_comm]]
        ring
      rw [hfun]
      simp only [drawMean_add, drawMean_mul, hcross31, hcross22, hcross13,
        ih, hnew, Finset.sum_insert hi]
      ring

/-- **Centred fourth moment.**  Coordinatewise centring makes the product mean
zero, so the raw and centred fourth moments coincide. -/
theorem drawMean_coordinateSum_centered_fourth [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0) (s : Finset J) :
    drawMean t w (fun θ =>
      (coordinateSum X s θ - drawMean t w (coordinateSum X s)) ^ 4) =
      (∑ j ∈ s, axisMoment t w X 4 j) +
        3 * ((∑ j ∈ s, axisMoment t w X 2 j) ^ 2 -
          ∑ j ∈ s, (axisMoment t w X 2 j) ^ 2) := by
  rw [drawMean_coordinateSum hw hcenter s]
  simpa only [sub_zero] using drawMean_coordinateSum_fourth hw hcenter s

omit [Fintype J] [DecidableEq J] in
/-- The second moment of one coordinate is nonnegative. -/
theorem axisMoment_two_nonneg (hw : w ∈ lawsOf t) (X : J → Ξ → ℝ) (j : J) :
    0 ≤ axisMoment t w X 2 j := by
  unfold axisMoment
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg ((hw j).1 x) (sq_nonneg _)

omit [Fintype J] [DecidableEq J] in
/-- A coordinate bounded by `b j` has second moment at most `b j²`. -/
theorem axisMoment_two_le_sq (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (j : J) :
    axisMoment t w X 2 j ≤ (b j) ^ 2 := by
  calc
    _ ≤ ∑ x ∈ t j, w j x * (b j) ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ ((hw j).1 x)
      exact sq_le_sq' (abs_le.mp (hbound j x hx)).1 (abs_le.mp (hbound j x hx)).2
    _ = (b j) ^ 2 := by
      rw [← Finset.sum_mul, lawsOf_sum hw j, one_mul]

omit [Fintype J] [DecidableEq J] in
/-- A coordinate bounded by `b j` has fourth moment at most `b j⁴`. -/
theorem axisMoment_four_le_pow (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (j : J) :
    axisMoment t w X 4 j ≤ (b j) ^ 4 := by
  calc
    _ ≤ ∑ x ∈ t j, w j x * (b j) ^ 4 := by
      apply Finset.sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ ((hw j).1 x)
      have htwo : X j x ^ 2 ≤ (b j) ^ 2 :=
        sq_le_sq' (abs_le.mp (hbound j x hx)).1 (abs_le.mp (hbound j x hx)).2
      calc
        X j x ^ 4 = (X j x ^ 2) ^ 2 := by ring
        _ ≤ ((b j) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) htwo 2
        _ = (b j) ^ 4 := by ring
    _ = (b j) ^ 4 := by
      rw [← Finset.sum_mul, lawsOf_sum hw j, one_mul]

/-- **Fourth-moment inequality retaining the actual second moments.**
The exact diagonal correction `-3 * ∑ μ₂²` is nonpositive and can be discarded. -/
theorem drawMean_coordinateSum_fourth_le [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) ≤
      3 * (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 + ∑ j ∈ s, (b j) ^ 4 := by
  rw [drawMean_coordinateSum_fourth hw hcenter s]
  have hfour : (∑ j ∈ s, axisMoment t w X 4 j) ≤ ∑ j ∈ s, (b j) ^ 4 := by
    apply Finset.sum_le_sum
    intro j _
    exact axisMoment_four_le_pow hw hbound j
  have hsquares : 0 ≤ ∑ j ∈ s, (axisMoment t w X 2 j) ^ 2 := by
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  linarith

/-- **Bounded-coordinate fourth-moment bound.**  If `|X j| ≤ b j` on the
support of coordinate `j`, then the fourth moment is at most
`3 * (∑ b j²)² + ∑ b j⁴`. -/
theorem drawMean_coordinateSum_fourth_le_bounds [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ => coordinateSum X s θ ^ 4) ≤
      3 * (∑ j ∈ s, (b j) ^ 2) ^ 2 + ∑ j ∈ s, (b j) ^ 4 := by
  have hsecond : (∑ j ∈ s, axisMoment t w X 2 j) ≤ ∑ j ∈ s, (b j) ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    exact axisMoment_two_le_sq hw hbound j
  have hnonneg : 0 ≤ ∑ j ∈ s, axisMoment t w X 2 j := by
    apply Finset.sum_nonneg
    intro j _
    exact axisMoment_two_nonneg hw X j
  have hsq : (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 ≤
      (∑ j ∈ s, (b j) ^ 2) ^ 2 := pow_le_pow_left₀ hnonneg hsecond 2
  refine (drawMean_coordinateSum_fourth_le hw hcenter hbound s).trans ?_
  have hmul : 3 * (∑ j ∈ s, axisMoment t w X 2 j) ^ 2 ≤
      3 * (∑ j ∈ s, (b j) ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ (3 : ℝ) by norm_num)
  exact add_le_add hmul (le_refl _)

/-- The exact second moment also gives the bounded-coordinate variance bound. -/
theorem drawMean_coordinateSum_variance_le_bounds [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J) :
    drawMean t w (fun θ =>
      (coordinateSum X s θ - drawMean t w (coordinateSum X s)) ^ 2) ≤
      ∑ j ∈ s, (b j) ^ 2 := by
  rw [drawMean_coordinateSum_variance hw hcenter s]
  apply Finset.sum_le_sum
  intro j _
  exact axisMoment_two_le_sq hw hbound j

/-- **Fourth-moment tail bound.**  For a positive excess `a`, the upper-tail
mass is at most `(3 * (∑ b j²)² + ∑ b j⁴) / a⁴`. -/
theorem drawMean_coordinateSum_rare_fourth [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {X : J → Ξ → ℝ} {b : J → ℝ}
    (hcenter : ∀ j, axisMoment t w X 1 j = 0)
    (hbound : ∀ j x, x ∈ t j → |X j x| ≤ b j) (s : Finset J)
    {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if a ≤ coordinateSum X s θ then 1 else 0) ≤
      (3 * (∑ j ∈ s, (b j) ^ 2) ^ 2 + ∑ j ∈ s, (b j) ^ 4) / a ^ 4 := by
  have hfourth := drawMean_coordinateSum_fourth_le_bounds hw hcenter hbound s
  have hpoint : drawMean t w (fun θ => if a ≤ coordinateSum X s θ then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 4)⁻¹ * coordinateSum X s θ ^ 4 := by
    refine drawMean_mono hw fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le hθ 4
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hfourth (by positivity)

/-- One scaled centred fair sign, packaged as a coordinate function. -/
noncomputable def fairCoordinate (J : Type) [Fintype J] (c : J → ℝ) : J → Bool → ℝ :=
  fun j x => c j * fairSign x

/-- The general coordinate sum specialises to the existing fair signed sum. -/
theorem coordinateSum_fairCoordinate {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (θ : J → Bool) :
    coordinateSum (fairCoordinate J c) Finset.univ θ = fairSignedSum c θ := by
  rfl

/-- A scaled fair sign is centred. -/
theorem fairCoordinate_axisMoment_one {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (j : J) :
    axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 1 j = 0 := by
  simpa only [axisMoment, fairCoordinate, pow_one] using
    (fairScaledSign_weighted_mean (J := J) (c j) j)

/-- The second moment of a scaled fair sign is `c² / 4`. -/
theorem fairCoordinate_axisMoment_two {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (j : J) :
    axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 2 j =
      c j ^ 2 / 4 := by
  simpa only [axisMoment, fairCoordinate] using
    (fairSign_weighted_sq (J := J) (c j) j)

/-- The fourth moment of a scaled fair sign is `c⁴ / 16`. -/
theorem fairCoordinate_axisMoment_four {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (j : J) :
    axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 4 j =
      c j ^ 4 / 16 := by
  norm_num [axisMoment, fairCoordinate, fairSupport, fairWeight, fairSign, Fintype.sum_bool]
  ring

/-- The existing exact fair-sign variance, written as a sum of coordinate
second moments. -/
theorem fairSignedSum_variance_eq_sum_div {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ => fairSignedSum c θ ^ 2) =
      ∑ j, c j ^ 2 / 4 := by
  rw [fairSignedSum_secondMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Exact fourth moment of independent fair signed sums.**
If `V = ∑ c j² / 4` is the variance, the fourth moment is
`3 * V² - 2 * ∑ (c j² / 4)²`; thus these coordinates have negative excess
kurtosis and, in particular, fourth moment at most `3 * V²`. -/
theorem fairSignedSum_fourthMoment {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ => fairSignedSum c θ ^ 4) =
      3 * (∑ j, c j ^ 2 / 4) ^ 2 - 2 * ∑ j, (c j ^ 2 / 4) ^ 2 := by
  calc
    _ = drawMean (fairSupport J) (fairWeight J)
        (fun θ => coordinateSum (fairCoordinate J c) Finset.univ θ ^ 4) := by
      apply drawMean_congr
      intro θ _
      rw [coordinateSum_fairCoordinate]
    _ = (∑ j, axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 4 j) +
        3 * ((∑ j, axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 2 j) ^ 2 -
          ∑ j, (axisMoment (fairSupport J) (fairWeight J) (fairCoordinate J c) 2 j) ^ 2) :=
      drawMean_coordinateSum_fourth (fairWeight_mem J)
        (fairCoordinate_axisMoment_one c) Finset.univ
    _ = _ := by
      simp only [fairCoordinate_axisMoment_two, fairCoordinate_axisMoment_four]
      ring

/-- **Kurtosis bound for fair signed sums.**  The exact variance is `V`, and
the fourth moment is at most `3 * V²`. -/
theorem fairSignedSum_fourthMoment_le_three_variance_sq
    {J : Type} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ => fairSignedSum c θ ^ 4) ≤
      3 * (drawMean (fairSupport J) (fairWeight J)
        (fun θ => fairSignedSum c θ ^ 2)) ^ 2 := by
  rw [fairSignedSum_variance_eq_sum_div, fairSignedSum_fourthMoment]
  have hnonneg : 0 ≤ ∑ j, (c j ^ 2 / 4) ^ 2 := by
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  linarith

end SafeAgents.Events.HigherMoments
