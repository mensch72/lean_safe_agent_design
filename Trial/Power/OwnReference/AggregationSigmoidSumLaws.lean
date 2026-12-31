import Trial.Power.OwnReference.ParOwnLawSumComparison
import Trial.Power.OwnReference.DualAggregation

namespace SafeAgents.SwitchOwnTopological

open SafeAgents.Constrained.ParOwnBranch

/-- The scalar own-reference map is a sigmoid of the negated exponent gap. -/
theorem next_eq_sigmoid_neg (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) :
    next b A₀ A₁ M x = Real.sigmoid (-(b * delta A₀ A₁ M x)) := by
  simp [next, Real.sigmoid, div_eq_mul_inv]

/-- Two scalar own-reference values compare their sum with one according to
the sign of the sum of their exponent gaps. -/
theorem next_add_compare_one (b c A₀ A₁ B₀ B₁ x y : ℝ) (M N : ℝ → ℝ) :
    (next b A₀ A₁ M x + next c B₀ B₁ N y < 1 ↔
      0 < b * delta A₀ A₁ M x + c * delta B₀ B₁ N y) ∧
    (next b A₀ A₁ M x + next c B₀ B₁ N y = 1 ↔
      b * delta A₀ A₁ M x + c * delta B₀ B₁ N y = 0) ∧
    (1 < next b A₀ A₁ M x + next c B₀ B₁ N y ↔
      b * delta A₀ A₁ M x + c * delta B₀ B₁ N y < 0) := by
  have sigmoid_compare (u v : ℝ) :
      (Real.sigmoid u + Real.sigmoid v < 1 ↔ u + v < 0) ∧
        (Real.sigmoid u + Real.sigmoid v = 1 ↔ u + v = 0) ∧
        (1 < Real.sigmoid u + Real.sigmoid v ↔ 0 < u + v) := by
    simpa only [high_own_law_true] using
      (own_law_true_add_compare_one (high_own_law_true u 0) (high_own_law_true v 0))
  simp only [next_eq_sigmoid_neg]
  have h := sigmoid_compare (-(b * delta A₀ A₁ M x)) (-(c * delta B₀ B₁ N y))
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsum
      have h' := h.1.mp hsum
      linarith
    · intro hsum
      apply h.1.mpr
      linarith
  · constructor
    · intro hsum
      have h' := h.2.1.mp hsum
      linarith
    · intro hsum
      apply h.2.1.mpr
      linarith
  · constructor
    · intro hsum
      have h' := h.2.2.mp hsum
      linarith
    · intro hsum
      apply h.2.2.mpr
      linarith

/-- Two scalar fixed points are ordered exactly oppositely to their exponent
gaps, with equality exactly when the gaps agree. -/
theorem fixedPoint_compare {b c A₀ A₁ B₀ B₁ x y : ℝ} {M N : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) (hy : FixedPoint c B₀ B₁ N y) :
    (x < y ↔ c * delta B₀ B₁ N y < b * delta A₀ A₁ M x) ∧
      (x = y ↔ b * delta A₀ A₁ M x = c * delta B₀ B₁ N y) ∧
      (y < x ↔ b * delta A₀ A₁ M x < c * delta B₀ B₁ N y) := by
  change x = next b A₀ A₁ M x at hx
  change y = next c B₀ B₁ N y at hy
  have hlt : next b A₀ A₁ M x < next c B₀ B₁ N y ↔
      -(b * delta A₀ A₁ M x) < -(c * delta B₀ B₁ N y) := by
    simp only [next_eq_sigmoid_neg, Real.sigmoid_lt_iff]
  have heq : next b A₀ A₁ M x = next c B₀ B₁ N y ↔
      -(b * delta A₀ A₁ M x) = -(c * delta B₀ B₁ N y) := by
    simp only [next_eq_sigmoid_neg, Real.sigmoid_inj]
  have hgt : next c B₀ B₁ N y < next b A₀ A₁ M x ↔
      -(c * delta B₀ B₁ N y) < -(b * delta A₀ A₁ M x) := by
    simp only [next_eq_sigmoid_neg, Real.sigmoid_lt_iff]
  rw [← hx, ← hy] at hlt heq
  rw [← hy, ← hx] at hgt
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h'
    · have h'' := hlt.mp h'
      linarith
    · apply hlt.mpr
      linarith
  · constructor <;> intro h'
    · have h'' := heq.mp h'
      linarith
    · apply heq.mpr
      linarith
  · constructor <;> intro h'
    · have h'' := hgt.mp h'
      linarith
    · apply hgt.mpr
      linarith

/-- The sum-of-probabilities criterion transported to two arbitrary scalar
fixed points.  This applies in particular to general, second-overseer,
maximum-aggregation, minimum-dual and joint aggregation fixed points. -/
theorem fixedPoint_add_compare_one {b c A₀ A₁ B₀ B₁ x y : ℝ} {M N : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) (hy : FixedPoint c B₀ B₁ N y) :
    (x + y < 1 ↔ 0 < b * delta A₀ A₁ M x + c * delta B₀ B₁ N y) ∧
      (x + y = 1 ↔ b * delta A₀ A₁ M x + c * delta B₀ B₁ N y = 0) ∧
      (1 < x + y ↔ b * delta A₀ A₁ M x + c * delta B₀ B₁ N y < 0) := by
  have h := next_add_compare_one b c A₀ A₁ B₀ B₁ x y M N
  change x = next b A₀ A₁ M x at hx
  change y = next c B₀ B₁ N y at hy
  rw [← hx, ← hy] at h
  exact h

/-- The complementary probabilities of two scalar fixed points obey the
same criterion with the two strict signs reversed. -/
theorem fixedPoint_false_add_compare_one {b c A₀ A₁ B₀ B₁ x y : ℝ} {M N : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) (hy : FixedPoint c B₀ B₁ N y) :
    (1 - x + (1 - y) < 1 ↔
      b * delta A₀ A₁ M x + c * delta B₀ B₁ N y < 0) ∧
      (1 - x + (1 - y) = 1 ↔
        b * delta A₀ A₁ M x + c * delta B₀ B₁ N y = 0) ∧
      (1 < 1 - x + (1 - y) ↔
        0 < b * delta A₀ A₁ M x + c * delta B₀ B₁ N y) := by
  have h := fixedPoint_add_compare_one hx hy
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsum
      apply h.2.2.mp
      linarith
    · intro hsum
      have h' := h.2.2.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply h.2.1.mp
      linarith
    · intro hsum
      have h' := h.2.1.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply h.1.mp
      linarith
    · intro hsum
      have h' := h.1.mpr hsum
      linarith

/-- A mixed true/false sum compares with one exactly as the two fixed points
compare with each other. -/
theorem fixedPoint_true_add_false_compare_one
    {b c A₀ A₁ B₀ B₁ x y : ℝ} {M N : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) (hy : FixedPoint c B₀ B₁ N y) :
    (x + (1 - y) < 1 ↔ c * delta B₀ B₁ N y < b * delta A₀ A₁ M x) ∧
      (x + (1 - y) = 1 ↔ b * delta A₀ A₁ M x = c * delta B₀ B₁ N y) ∧
      (1 < x + (1 - y) ↔ b * delta A₀ A₁ M x < c * delta B₀ B₁ N y) := by
  have h := fixedPoint_compare hx hy
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsum
      apply h.1.mp
      linarith
    · intro hsum
      have h' := h.1.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply h.2.1.mp
      linarith
    · intro hsum
      have h' := h.2.1.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply h.2.2.mp
      linarith
    · intro hsum
      have h' := h.2.2.mpr hsum
      linarith

end SafeAgents.SwitchOwnTopological

namespace SafeAgents.Constrained.ParOwnBranch

open SafeAgents.Constrained

/-- The missing mixed own-law sum criterion: a true probability plus another
choice point's false probability compares with one exactly as the two
logistic arguments compare with each other. -/
theorem own_law_true_add_false_compare_one
    {P Q : Par} {c d : ChoicePoint Bool} {r s x y : ℝ}
    (hP : P.law c r true = Real.sigmoid x)
    (hQ : Q.law d s false = 1 - Real.sigmoid y) :
    (P.law c r true + Q.law d s false < 1 ↔ x < y) ∧
      (P.law c r true + Q.law d s false = 1 ↔ x = y) ∧
      (1 < P.law c r true + Q.law d s false ↔ y < x) := by
  rw [hP, hQ]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsum
      apply Real.sigmoid_lt_iff.mp
      linarith
    · intro hsum
      have h' := Real.sigmoid_lt_iff.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply Real.sigmoid_inj.mp
      linarith
    · intro hsum
      have h' := Real.sigmoid_inj.mpr hsum
      linarith
  · constructor
    · intro hsum
      apply Real.sigmoid_lt_iff.mp
      linarith
    · intro hsum
      have h' := Real.sigmoid_lt_iff.mpr hsum
      linarith

/-- The mixed high/middle instance on the explicit `Par` branches. -/
theorem high_own_law_true_add_mid_own_law_false_compare_one
    (betaA betaP t : ℝ) :
    ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) false < 1 ↔ betaA < 2 * t) ∧
      ((strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) false = 1 ↔ betaA = 2 * t) ∧
      (1 < (strengthPar.withStrengths betaA betaP).law highPoint (highRef betaA) true +
        (midFamily t).law midPoint (midRef t) false ↔ 2 * t < betaA) := by
  exact own_law_true_add_false_compare_one
    (high_own_law_true betaA betaP) (mid_own_law_false t)

end SafeAgents.Constrained.ParOwnBranch

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- The general sum criterion specialised to a maximum-aggregation fixed
point and a minimum-dual fixed point, potentially for different stop rules
and parameters. -/
theorem anyFixedPoint_add_dualFixedPoint_compare_one
    {stop stop' : Bool → Bool → Bool → Bool} {b c : ℝ} {κ κ' : ℕ}
    {ε ε' x y : ℝ}
    (hx : AnyFixedPoint stop b κ ε x)
    (hy : DualFixedPoint stop' c κ' ε' y) :
    (x + y < 1 ↔ 0 <
      b * delta (gap κ ε (firstCan stop false || secondCan stop false))
          (gap κ ε (firstCan stop true || secondCan stop true))
          (anyMeasure stop κ ε) x +
        c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
          (gap κ' ε' (firstCan stop' true && secondCan stop' true))
          (dualMeasure stop' κ' ε') y) ∧
      (x + y = 1 ↔
        b * delta (gap κ ε (firstCan stop false || secondCan stop false))
            (gap κ ε (firstCan stop true || secondCan stop true))
            (anyMeasure stop κ ε) x +
          c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
            (gap κ' ε' (firstCan stop' true && secondCan stop' true))
            (dualMeasure stop' κ' ε') y = 0) ∧
      (1 < x + y ↔
        b * delta (gap κ ε (firstCan stop false || secondCan stop false))
            (gap κ ε (firstCan stop true || secondCan stop true))
            (anyMeasure stop κ ε) x +
          c * delta (gap κ' ε' (firstCan stop' false && secondCan stop' false))
            (gap κ' ε' (firstCan stop' true && secondCan stop' true))
            (dualMeasure stop' κ' ε') y < 0) := by
  exact fixedPoint_add_compare_one hx hy

end SafeAgents.Constrained.SwitchOwn.Aggregations
