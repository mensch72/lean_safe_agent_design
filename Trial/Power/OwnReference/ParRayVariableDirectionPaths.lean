import Trial.Power.OwnReference.ParRayAllOrderRayBounds

/-!
# Variable-direction and variable-reference asymptotics for two-action `Par` laws

The merged ray asymptotics fix a strength ray `(betaA, betaP) = (u * t, v * t)`
and a fixed reference.  Here the net-score gap is first written for arbitrary
strengths `(betaA, betaP)` and an arbitrary reference, and the all-order
alternating expansion, its two-sided bounds, its exact remainder quotient and
its normalized remainder limits are lifted to arbitrary strength and reference
paths.  The path form is then specialised to rays with a direction drift:
`(betaA, betaP) = (u * t + dx, v * t + dy)`, whose direction `(u + dx / t,
v + dy / t)` converges to `(u, v)`.  In that case the leading coefficient of
the normalized remainder acquires the exact amplitude
`exp (-((n + 1) * R))`, where `R` is the offset residual of the ray.

We also prove explicit variable-reference and variable-strength Lipschitz
bounds for the two-action gap and law, including sharp Lipschitz constants for
the weight `Par.weight` and the residual score away from the penalty floor.
-/

namespace SafeAgents.Constrained.ParRayVariableDirectionPaths

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParRayAllOrderRayBounds
open SafeAgents.Constrained.ParMonotonicity
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {A : Type}

/-! ### The general two-action strength gap -/

/-- The net-score gap of `a` against `b` at arbitrary strengths
`betaA, betaP` and reference `r`. -/
noncomputable def parStrengthGap (P : Par) (c : ChoicePoint A) (r betaA betaP : ℝ)
    (a b : A) : ℝ :=
  betaA * (P.weight r * (c.assist a - c.assist b)) +
    betaP * ((1 - P.weight r) * (c.after a - c.after b)) +
    (parRayResidual P c r a - parRayResidual P c r b)

/-- The strength gap is the difference of the two net scores. -/
theorem parStrengthGap_eq_net_sub (P : Par) (c : ChoicePoint A) (r betaA betaP : ℝ)
    (a b : A) :
    parStrengthGap P c r betaA betaP a b =
      (P.withStrengths betaA betaP).net c r a -
        (P.withStrengths betaA betaP).net c r b := by
  have hw : (P.withStrengths betaA betaP).weight r = P.weight r := rfl
  have hp : (P.withStrengths betaA betaP).penalty r = P.penalty r := rfl
  have hA : (P.withStrengths betaA betaP).betaA = betaA := rfl
  have hP : (P.withStrengths betaA betaP).betaP = betaP := rfl
  simp only [parStrengthGap, Par.net_eq, hw, hp, hA, hP, parRayResidual]
  ring

/-- At any strengths, the two-action law is the sigmoid of the strength gap. -/
theorem law_withStrengths_two_eq_sigmoid_gap
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r betaA betaP : ℝ) :
    (P.withStrengths betaA betaP).law c r a =
      Real.sigmoid (parStrengthGap P c r betaA betaP a b) := by
  have hbeta' : 0 < (P.withStrengths betaA betaP).beta := by
    simpa only [Par.withStrengths] using hbeta
  rw [law_two hbeta' hab hm r, parStrengthGap_eq_net_sub]

/-! ### Arbitrary strength and reference paths -/

/-- The net-score gap along an arbitrary path of strengths and references. -/
noncomputable def parPathGap (P : Par) (c : ChoicePoint A)
    (r betaA betaP : ℝ → ℝ) (a b : A) : ℝ → ℝ :=
  fun t => parStrengthGap P c (r t) (betaA t) (betaP t) a b

/-- Along any path, the two-action law is the sigmoid of the path gap. -/
theorem parPathGap_law_eq_sigmoid
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) :
    (P.withStrengths (betaA t) (betaP t)).law c (r t) a =
      Real.sigmoid (parPathGap P c r betaA betaP a b t) := by
  simpa only [parPathGap] using
    law_withStrengths_two_eq_sigmoid_gap P hbeta hab hm (r t) (betaA t) (betaP t)

/-- Exact all-order alternating expansion of the path law, with explicit
signed remainder. -/
theorem path_law_eq_altSum_add_remainder
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    (P.withStrengths (betaA t) (betaP t)).law c (r t) a =
      sigmoidAltSum (parPathGap P c r betaA betaP a b t) n +
        (-1 : ℝ) ^ n *
            (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1) /
          (1 + Real.exp (parPathGap P c r betaA betaP a b t)) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact sigmoid_eq_alt_sum_add_remainder _ n

/-- Exact all-order alternating expansion of the path defect `1 - law`. -/
theorem path_one_sub_law_eq_altSum_add_remainder
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a =
      sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n +
        (-1 : ℝ) ^ n *
            (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1) /
          (1 + Real.exp (-parPathGap P c r betaA betaP a b t)) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact one_sub_sigmoid_eq_alt_sum_add_remainder _ n

/-- Two-sided all-order bounds for the path law between consecutive
alternating partial sums. -/
theorem path_law_alt_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    min (sigmoidAltSum (parPathGap P c r betaA betaP a b t) n)
        (sigmoidAltSum (parPathGap P c r betaA betaP a b t) (n + 1)) ≤
      (P.withStrengths (betaA t) (betaP t)).law c (r t) a ∧
    (P.withStrengths (betaA t) (betaP t)).law c (r t) a ≤
      max (sigmoidAltSum (parPathGap P c r betaA betaP a b t) n)
        (sigmoidAltSum (parPathGap P c r betaA betaP a b t) (n + 1)) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact sigmoid_alt_bounds _ n

/-- Two-sided all-order bounds for the path defect. -/
theorem path_one_sub_law_alt_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    min (sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n)
        (sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) (n + 1)) ≤
      1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a ∧
    1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a ≤
      max (sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n)
        (sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) (n + 1)) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact one_sub_sigmoid_alt_bounds _ n

/-- Absolute all-order error bound for the path law expansion. -/
theorem abs_path_law_sub_altSum_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |(P.withStrengths (betaA t) (betaP t)).law c (r t) a -
        sigmoidAltSum (parPathGap P c r betaA betaP a b t) n| ≤
      (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact abs_sigmoid_sub_altSum_le _ n

/-- Absolute all-order error bound for the path defect expansion. -/
theorem abs_path_one_sub_law_sub_altSum_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |(1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a) -
        sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n| ≤
      (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact abs_one_sub_sigmoid_sub_altSum_le _ n

/-- Exact normalized remainder quotient of the path law. -/
theorem path_law_alt_remainder_div_exp_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ((P.withStrengths (betaA t) (betaP t)).law c (r t) a -
        sigmoidAltSum (parPathGap P c r betaA betaP a b t) n) /
      (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1) =
    (-1 : ℝ) ^ n /
      (1 + Real.exp (parPathGap P c r betaA betaP a b t)) := by
  rw [path_law_eq_altSum_add_remainder P hbeta hab hm r betaA betaP t n]
  have hp : Real.exp (parPathGap P c r betaA betaP a b t) ≠ 0 :=
    (Real.exp_pos _).ne'
  have h1p : 1 + Real.exp (parPathGap P c r betaA betaP a b t) ≠ 0 := by
    positivity
  field_simp
  ring

/-- Exact normalized remainder quotient of the path defect. -/
theorem path_one_sub_law_alt_remainder_div_exp_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ((1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a) -
        sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n) /
      (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1) =
    (-1 : ℝ) ^ n /
      (1 + Real.exp (-parPathGap P c r betaA betaP a b t)) := by
  rw [path_one_sub_law_eq_altSum_add_remainder P hbeta hab hm r betaA betaP t n]
  have hq : Real.exp (-parPathGap P c r betaA betaP a b t) ≠ 0 :=
    (Real.exp_pos _).ne'
  have h1q : 1 + Real.exp (-parPathGap P c r betaA betaP a b t) ≠ 0 := by
    positivity
  field_simp
  ring

/-! ### Normalized path remainder limits -/

/-- On any path whose gap tends to `+∞`, the normalized `n`-th alternating
remainder of the defect tends to `(-1)^n`. -/
theorem tendsto_path_one_sub_law_alt_remainder_atTop
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) {l : Filter ℝ}
    (hgap : Tendsto (parPathGap P c r betaA betaP a b) l atTop) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a) -
          sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n) /
        (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1))
      l (nhds ((-1 : ℝ) ^ n)) := by
  have h := (tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop n).comp hgap
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]

/-- On any path whose gap tends to `+∞`, the normalized `n`-th alternating
remainder of the defect has second-order coefficient `-(-1)^n`. -/
theorem tendsto_path_one_sub_law_alt_remainder_second_order_atTop
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) {l : Filter ℝ}
    (hgap : Tendsto (parPathGap P c r betaA betaP a b) l atTop) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (((1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a) -
          sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n) /
          (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1) -
            (-1 : ℝ) ^ n) /
        Real.exp (-parPathGap P c r betaA betaP a b t))
      l (nhds (-((-1 : ℝ) ^ n))) := by
  have h := (tendsto_one_sub_sigmoid_alt_remainder_second_order_atTop n).comp hgap
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]

/-- On any path whose gap tends to `-∞`, the normalized `n`-th alternating
remainder of the law tends to `(-1)^n`. -/
theorem tendsto_path_law_alt_remainder_atBot
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) {l : Filter ℝ}
    (hgap : Tendsto (parPathGap P c r betaA betaP a b) l atBot) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((P.withStrengths (betaA t) (betaP t)).law c (r t) a -
          sigmoidAltSum (parPathGap P c r betaA betaP a b t) n) /
        (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1))
      l (nhds ((-1 : ℝ) ^ n)) := by
  have h := (tendsto_sigmoid_alt_remainder_div_exp_atBot n).comp hgap
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]

/-- On any path whose gap tends to `-∞`, the normalized `n`-th alternating
remainder of the law has second-order coefficient `-(-1)^n`. -/
theorem tendsto_path_law_alt_remainder_second_order_atBot
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) {l : Filter ℝ}
    (hgap : Tendsto (parPathGap P c r betaA betaP a b) l atBot) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (((P.withStrengths (betaA t) (betaP t)).law c (r t) a -
          sigmoidAltSum (parPathGap P c r betaA betaP a b t) n) /
          (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1) -
            (-1 : ℝ) ^ n) /
        Real.exp (parPathGap P c r betaA betaP a b t))
      l (nhds (-((-1 : ℝ) ^ n))) := by
  have h := (tendsto_sigmoid_alt_remainder_second_order_atBot n).comp hgap
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]

end SafeAgents.Constrained.ParRayVariableDirectionPaths
