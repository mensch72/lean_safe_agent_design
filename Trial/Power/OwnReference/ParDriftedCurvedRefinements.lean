import Trial.Power.OwnReference.ParRayDriftedCurvedPaths

/-!
# Drifted and curved two-action `Par` strength paths

The merged `ParRayDriftedCurvedPaths` file records the scalar third-order
normalized sigmoid remainder limits.  This file develops the drifted and
curved path refinements announced there:

* the assistance and continuation-power direction coefficients;
* drifted strength rays `(betaA, betaP) = (u * t + p, v * t + q)` and the
  exact offset `R = parDriftedResidual P c r p q a b`;
* the exact amplitude `(-1)^n * exp (-((n + 1) * R))` of the unshifted
  normalized remainder quotient, its limit and its next coefficient;
* curved strength paths `(betaA, betaP) = (u * t + p + alpha / t,
  v * t + q + delta / t)` with curvature coefficient `C`, where the amplitude
  expansion has second-order coefficient `-((n + 1) * C)`;
* uniform normalized remainder bounds along arbitrary strength and reference
  paths, in particular along drifted and curved paths.
-/

namespace SafeAgents.Constrained.ParRayDriftedCurvedRefinements

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParRayAllOrderRayBounds
open SafeAgents.Constrained.ParRayVariableDirectionPaths
open SafeAgents.Constrained.ParRayVariableDirectionBounds
open SafeAgents.Constrained.ParRayDriftedCurvedPaths

variable {A : Type}

/-! ### Direction and offset coefficients -/

/-- The assistance-direction coefficient of a pair of actions. -/
noncomputable def parAssistDir (P : Par) (c : ChoicePoint A) (r : ℝ) (a b : A) : ℝ :=
  P.weight r * (c.assist a - c.assist b)

/-- The continuation-power direction coefficient of a pair of actions. -/
noncomputable def parPowerDir (P : Par) (c : ChoicePoint A) (r : ℝ) (a b : A) : ℝ :=
  (1 - P.weight r) * (c.after a - c.after b)

/-- The drift offset contributed by the constants `p` and `q` of a drifted
strength ray. -/
noncomputable def parDriftOffset (P : Par) (c : ChoicePoint A) (r p q : ℝ) (a b : A) : ℝ :=
  p * parAssistDir P c r a b + q * parPowerDir P c r a b

/-- The curvature coefficient contributed by the `1 / t` coefficients `alpha`
and `delta` of a curved strength path. -/
noncomputable def parCurveCoefficient (P : Par) (c : ChoicePoint A) (r α δ : ℝ)
    (a b : A) : ℝ :=
  α * parAssistDir P c r a b + δ * parPowerDir P c r a b

/-- The total offset of a drifted strength ray: the fixed residual-score gap
plus the drift offset. -/
noncomputable def parDriftedResidual (P : Par) (c : ChoicePoint A) (r p q : ℝ)
    (a b : A) : ℝ :=
  parRayResidual P c r a - parRayResidual P c r b + parDriftOffset P c r p q a b

/-- The slope difference of a ray direction is the direction combination of
the assistance and continuation-power coefficients. -/
theorem parRaySlope_sub_eq (P : Par) (c : ChoicePoint A) (r u v : ℝ) (a b : A) :
    parRaySlope P c r u v a - parRaySlope P c r u v b =
      u * parAssistDir P c r a b + v * parPowerDir P c r a b := by
  simp only [parRaySlope, parAssistDir, parPowerDir]
  ring

/-- The strength gap in direction coefficients. -/
theorem parStrengthGap_eq_dirs (P : Par) (c : ChoicePoint A) (r betaA betaP : ℝ)
    (a b : A) :
    parStrengthGap P c r betaA betaP a b =
      betaA * parAssistDir P c r a b + betaP * parPowerDir P c r a b +
        (parRayResidual P c r a - parRayResidual P c r b) := by
  simp only [parStrengthGap, parAssistDir, parPowerDir]

/-- The affine ray gap in direction coefficients. -/
theorem parRayAffineGap_eq_dirs (P : Par) (c : ChoicePoint A) (r u v : ℝ)
    (a b : A) (t : ℝ) :
    parRayAffineGap P c r u v a b t =
      t * (u * parAssistDir P c r a b + v * parPowerDir P c r a b) +
        (parRayResidual P c r a - parRayResidual P c r b) := by
  simp only [parRayAffineGap, parRaySlope, parAssistDir, parPowerDir]
  ring

/-- The gap along a drifted strength ray is the affine ray gap plus the drift
offset. -/
theorem parStrengthGap_drift_eq (P : Par) (c : ChoicePoint A) (r u v p q : ℝ)
    (a b : A) (t : ℝ) :
    parStrengthGap P c r (u * t + p) (v * t + q) a b =
      parRayAffineGap P c r u v a b t + parDriftOffset P c r p q a b := by
  simp only [parStrengthGap, parRayAffineGap, parRaySlope, parDriftOffset,
    parAssistDir, parPowerDir, parRayResidual]
  ring

/-- The drifted gap written as `t * S + R`, with the slope gap `S` and the
drifted residual `R`. -/
theorem parStrengthGap_drift_eq_affine (P : Par) (c : ChoicePoint A) (r u v p q : ℝ)
    (a b : A) (t : ℝ) :
    parStrengthGap P c r (u * t + p) (v * t + q) a b =
      t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
        parDriftedResidual P c r p q a b := by
  simp only [parStrengthGap, parRaySlope, parDriftedResidual, parDriftOffset,
    parAssistDir, parPowerDir, parRayResidual]
  ring

/-- The gap along a curved strength path is the drifted gap plus the curvature
term divided by `t`. -/
theorem parStrengthGap_curve_eq (P : Par) (c : ChoicePoint A) (r u v p q α δ : ℝ)
    (a b : A) (t : ℝ) :
    parStrengthGap P c r (u * t + p + α / t) (v * t + q + δ / t) a b =
      parStrengthGap P c r (u * t + p) (v * t + q) a b +
        parCurveCoefficient P c r α δ a b / t := by
  simp only [parStrengthGap, parCurveCoefficient, parAssistDir, parPowerDir]
  ring

/-- The curved gap written as `t * S + R + C / t`. -/
theorem parStrengthGap_curve_eq_affine (P : Par) (c : ChoicePoint A)
    (r u v p q α δ : ℝ) (a b : A) (t : ℝ) :
    parStrengthGap P c r (u * t + p + α / t) (v * t + q + δ / t) a b =
      t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
        parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t := by
  rw [parStrengthGap_curve_eq, parStrengthGap_drift_eq_affine]

/-- The slope gap of a ray direction: the difference of the two slope values. -/
noncomputable def parSlopeGap (P : Par) (c : ChoicePoint A) (r u v : ℝ) (a b : A) : ℝ :=
  parRaySlope P c r u v a - parRaySlope P c r u v b

/-- The affine ray gap plus the drift offset is the drifted gap in affine form. -/
theorem parRayAffineGap_add_parDriftOffset_eq (P : Par) (c : ChoicePoint A)
    (r u v p q : ℝ) (a b : A) (t : ℝ) :
    parRayAffineGap P c r u v a b t + parDriftOffset P c r p q a b =
      t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b := by
  simp only [parRayAffineGap, parSlopeGap, parDriftedResidual, parDriftOffset,
    parAssistDir, parPowerDir, parRaySlope, parRayResidual]
  ring

/-- The law on a drifted strength ray is the sigmoid of the drifted affine gap. -/
theorem law_withStrengths_drift_eq_sigmoid
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q t : ℝ) :
    (P.withStrengths (u * t + p) (v * t + q)).law c r a =
      Real.sigmoid (parRayAffineGap P c r u v a b t +
        parDriftOffset P c r p q a b) := by
  rw [law_withStrengths_two_eq_sigmoid_gap P hbeta hab hm
    r (u * t + p) (v * t + q), parStrengthGap_drift_eq]

/-- The law on a drifted ray is the sigmoid of `t * S + R`. -/
theorem law_withStrengths_drift_eq_sigmoid_affine
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q t : ℝ) :
    (P.withStrengths (u * t + p) (v * t + q)).law c r a =
      Real.sigmoid (t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b) := by
  rw [law_withStrengths_drift_eq_sigmoid P hbeta hab hm r u v p q t,
    parRayAffineGap_add_parDriftOffset_eq]

/-- The law on a curved strength path is the sigmoid of the curved gap. -/
theorem law_withStrengths_curve_eq_sigmoid
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q α δ t : ℝ) :
    (P.withStrengths (u * t + p + α / t) (v * t + q + δ / t)).law c r a =
      Real.sigmoid (parRayAffineGap P c r u v a b t +
        parDriftOffset P c r p q a b +
          parCurveCoefficient P c r α δ a b / t) := by
  rw [law_withStrengths_two_eq_sigmoid_gap P hbeta hab hm
    r (u * t + p + α / t) (v * t + q + δ / t),
    parStrengthGap_curve_eq, parStrengthGap_drift_eq]

/-- The law on a curved path is the sigmoid of `t * S + R + C / t`. -/
theorem law_withStrengths_curve_eq_sigmoid_affine
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q α δ t : ℝ) :
    (P.withStrengths (u * t + p + α / t) (v * t + q + δ / t)).law c r a =
      Real.sigmoid (t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t) := by
  rw [law_withStrengths_curve_eq_sigmoid P hbeta hab hm r u v p q α δ t,
    parRayAffineGap_add_parDriftOffset_eq]

/-! ### Uniform normalized remainder bounds along arbitrary paths -/

/-- Uniform bound on the normalized alternating remainder quotient of the
sigmoid defect along any strength and reference path. -/
theorem abs_path_one_sub_law_alt_remainder_quotient_sub_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |((1 - (P.withStrengths (betaA t) (betaP t)).law c (r t) a) -
          sigmoidDefectAltSum (parPathGap P c r betaA betaP a b t) n) /
        (Real.exp (-parPathGap P c r betaA betaP a b t)) ^ (n + 1) -
        (-1 : ℝ) ^ n| ≤
      Real.exp (-parPathGap P c r betaA betaP a b t) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact abs_one_sub_sigmoid_alt_remainder_quotient_sub_le _ n

/-- Uniform bound on the normalized alternating remainder quotient of the
sigmoid law along any strength and reference path. -/
theorem abs_path_law_alt_remainder_quotient_sub_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r betaA betaP : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |((P.withStrengths (betaA t) (betaP t)).law c (r t) a -
          sigmoidAltSum (parPathGap P c r betaA betaP a b t) n) /
        (Real.exp (parPathGap P c r betaA betaP a b t)) ^ (n + 1) -
        (-1 : ℝ) ^ n| ≤
      Real.exp (parPathGap P c r betaA betaP a b t) := by
  rw [parPathGap_law_eq_sigmoid P hbeta hab hm r betaA betaP t]
  exact abs_sigmoid_alt_remainder_quotient_sub_le _ n

/-- Scalar quarter-Lipschitz comparison of normalized defect remainder
quotients: the quotient is `(-1)^n` times the sigmoid. -/
theorem abs_defect_quotient_value_sub_le_quarter (x y : ℝ) (n : ℕ) :
    |(-1 : ℝ) ^ n / (1 + Real.exp (-x)) -
        (-1 : ℝ) ^ n / (1 + Real.exp (-y))| ≤
      (1 / 4 : ℝ) * |x - y| := by
  have hx : (-1 : ℝ) ^ n / (1 + Real.exp (-x)) =
      (-1 : ℝ) ^ n * Real.sigmoid x := by
    rw [Real.sigmoid_def]
    ring
  have hy : (-1 : ℝ) ^ n / (1 + Real.exp (-y)) =
      (-1 : ℝ) ^ n * Real.sigmoid y := by
    rw [Real.sigmoid_def]
    ring
  rw [hx, hy]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [← mul_sub, abs_mul, hsign, one_mul]
  have hquarter := SafeAgents.StockChain.OwnFixedPoint.Contraction.abs_stockLogistic_sub_le_quarter x y
  simpa only [SafeAgents.StockChain.OwnFixedPoint.Contraction.stockLogistic_eq_sigmoid] using hquarter

/-- Scalar quarter-Lipschitz comparison of normalized law remainder quotients. -/
theorem abs_law_quotient_value_sub_le_quarter (x y : ℝ) (n : ℕ) :
    |(-1 : ℝ) ^ n / (1 + Real.exp x) -
        (-1 : ℝ) ^ n / (1 + Real.exp y)| ≤
      (1 / 4 : ℝ) * |x - y| := by
  have hsigx : 1 - Real.sigmoid x = 1 / (1 + Real.exp x) := by
    have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [hx]
    ring
  have hsigy : 1 - Real.sigmoid y = 1 / (1 + Real.exp y) := by
    have hy : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [hy]
    ring
  have hx : (-1 : ℝ) ^ n / (1 + Real.exp x) =
      (-1 : ℝ) ^ n * (1 - Real.sigmoid x) := by
    rw [hsigx]
    ring
  have hy : (-1 : ℝ) ^ n / (1 + Real.exp y) =
      (-1 : ℝ) ^ n * (1 - Real.sigmoid y) := by
    rw [hsigy]
    ring
  rw [hx, hy]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [← mul_sub, abs_mul, hsign, one_mul]
  have hdiff : (1 - Real.sigmoid x) - (1 - Real.sigmoid y) =
      -(Real.sigmoid x - Real.sigmoid y) := by ring
  rw [hdiff, abs_neg]
  have hquarter := SafeAgents.StockChain.OwnFixedPoint.Contraction.abs_stockLogistic_sub_le_quarter x y
  simpa only [SafeAgents.StockChain.OwnFixedPoint.Contraction.stockLogistic_eq_sigmoid] using hquarter

/-- Uniform variable-direction comparison of normalized defect remainder
quotients along any two strength and reference paths. -/
theorem abs_path_one_sub_law_alt_remainder_quotient_sub_le_quarter
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r₁ betaA₁ betaP₁ r₂ betaA₂ betaP₂ : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |((1 - (P.withStrengths (betaA₁ t) (betaP₁ t)).law c (r₁ t) a) -
          sigmoidDefectAltSum
            (parPathGap P c r₁ betaA₁ betaP₁ a b t) n) /
        (Real.exp (-parPathGap P c r₁ betaA₁ betaP₁ a b t)) ^ (n + 1) -
        ((1 - (P.withStrengths (betaA₂ t) (betaP₂ t)).law c (r₂ t) a) -
          sigmoidDefectAltSum
            (parPathGap P c r₂ betaA₂ betaP₂ a b t) n) /
        (Real.exp (-parPathGap P c r₂ betaA₂ betaP₂ a b t)) ^ (n + 1)| ≤
      (1 / 4 : ℝ) *
        |parPathGap P c r₁ betaA₁ betaP₁ a b t -
          parPathGap P c r₂ betaA₂ betaP₂ a b t| := by
  rw [path_one_sub_law_alt_remainder_div_exp_eq P hbeta hab hm
      r₁ betaA₁ betaP₁ t n,
    path_one_sub_law_alt_remainder_div_exp_eq P hbeta hab hm
      r₂ betaA₂ betaP₂ t n]
  exact abs_defect_quotient_value_sub_le_quarter _ _ n

/-- Uniform variable-direction comparison of normalized law remainder
quotients along any two strength and reference paths. -/
theorem abs_path_law_alt_remainder_quotient_sub_le_quarter
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r₁ betaA₁ betaP₁ r₂ betaA₂ betaP₂ : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    |((P.withStrengths (betaA₁ t) (betaP₁ t)).law c (r₁ t) a -
          sigmoidAltSum (parPathGap P c r₁ betaA₁ betaP₁ a b t) n) /
        (Real.exp (parPathGap P c r₁ betaA₁ betaP₁ a b t)) ^ (n + 1) -
        ((P.withStrengths (betaA₂ t) (betaP₂ t)).law c (r₂ t) a -
          sigmoidAltSum (parPathGap P c r₂ betaA₂ betaP₂ a b t) n) /
        (Real.exp (parPathGap P c r₂ betaA₂ betaP₂ a b t)) ^ (n + 1)| ≤
      (1 / 4 : ℝ) *
        |parPathGap P c r₁ betaA₁ betaP₁ a b t -
          parPathGap P c r₂ betaA₂ betaP₂ a b t| := by
  rw [path_law_alt_remainder_div_exp_eq P hbeta hab hm
      r₁ betaA₁ betaP₁ t n,
    path_law_alt_remainder_div_exp_eq P hbeta hab hm
      r₂ betaA₂ betaP₂ t n]
  exact abs_law_quotient_value_sub_le_quarter _ _ n

/-! ### Drifted strength rays -/

/-- The amplitude of the unshifted normalized remainder quotient on a drifted
ray with offset `R`. -/
noncomputable def parDriftAmplitude (n : ℕ) (R : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * R))

/-- Exact unshifted normalized remainder quotient of the defect on a drifted
strength ray.  The `exp (-(n + 1) * t * S)` normalization is stripped,
leaving the amplitude `(-1)^n * exp (-(n + 1) * R)` over the denominator. -/
theorem drift_one_sub_law_alt_remainder_div_unshifted_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q : ℝ) (t : ℝ) (n : ℕ) :
    ((1 - (P.withStrengths (u * t + p) (v * t + q)).law c r a) -
        sigmoidDefectAltSum
          (t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b) n) /
      (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1) =
    parDriftAmplitude n (parDriftedResidual P c r p q a b) /
      (1 + Real.exp (-(t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b))) := by
  let S := parSlopeGap P c r u v a b
  let R := parDriftedResidual P c r p q a b
  have hlaw : (P.withStrengths (u * t + p) (v * t + q)).law c r a =
      Real.sigmoid (t * S + R) := by
    simpa only [S, R] using law_withStrengths_drift_eq_sigmoid_affine
      P hbeta hab hm r u v p q t
  have hnum : (1 - Real.sigmoid (t * S + R)) -
        sigmoidDefectAltSum (t * S + R) n =
      (-1 : ℝ) ^ n * (Real.exp (-(t * S + R))) ^ (n + 1) /
        (1 + Real.exp (-(t * S + R))) := by
    have h := one_sub_sigmoid_eq_alt_sum_add_remainder (t * S + R) n
    rw [show 1 - Real.sigmoid (t * S + R) =
        sigmoidDefectAltSum (t * S + R) n +
          (-1 : ℝ) ^ n *
            (Real.exp (-(t * S + R))) ^ (n + 1) /
              (1 + Real.exp (-(t * S + R))) by
      simpa [sigmoidDefectAltSum] using h]
    ring
  rw [hlaw, hnum, exp_neg_pow_eq (t * S + R) n, exp_neg_pow_eq (t * S) n]
  unfold parDriftAmplitude
  have hE : Real.exp (-(((n : ℝ) + 1) * (t * S + R))) /
        Real.exp (-(((n : ℝ) + 1) * (t * S))) =
      Real.exp (-(((n : ℝ) + 1) * R)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    (((-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * (t * S + R))) /
          (1 + Real.exp (-(t * S + R)))) /
        Real.exp (-(((n : ℝ) + 1) * (t * S))))
        = ((-1 : ℝ) ^ n *
              (Real.exp (-(((n : ℝ) + 1) * (t * S + R))) /
                Real.exp (-(((n : ℝ) + 1) * (t * S))))) /
            (1 + Real.exp (-(t * S + R))) := by ring
    _ = ((-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * R))) /
            (1 + Real.exp (-(t * S + R))) := by rw [hE]

/-- Limit of the unshifted normalized `n`-th alternating remainder quotient of
the defect on a drifted ray with positive slope gap: the explicit amplitude
`(-1)^n * exp (-(n + 1) * R)`. -/
theorem tendsto_drift_one_sub_law_alt_remainder_unshifted_atTop
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((1 - (P.withStrengths (u * t + p) (v * t + q)).law c r a) -
        sigmoidDefectAltSum
          (t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b) n) /
        (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1))
      atTop (nhds (parDriftAmplitude n (parDriftedResidual P c r p q a b))) := by
  let S := parSlopeGap P c r u v a b
  let R := parDriftedResidual P c r p q a b
  let A := parDriftAmplitude n R
  have hSpos : 0 < S := by simpa only [S] using hgap
  have hlin : Tendsto (fun t : ℝ => t * S + R) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop R
      ((tendsto_mul_const_atTop_of_pos hSpos).2 tendsto_id)
  have hden : Tendsto (fun t : ℝ => 1 + Real.exp (-(t * S + R)))
      atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin)
  have hinv := hden.inv₀ (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  have hlim := hinv.const_mul A
  have hlim' : Tendsto (fun t : ℝ => A / (1 + Real.exp (-(t * S + R))))
      atTop (nhds A) := by
    simpa [div_eq_mul_inv] using hlim
  apply hlim'.congr'
  filter_upwards [] with t
  simpa only [S, R, A] using
    (drift_one_sub_law_alt_remainder_div_unshifted_eq
      P hbeta hab hm r u v p q t n).symm

/-- Exact second-order deviation of the unshifted normalized defect remainder
quotient on a drifted ray. -/
theorem drift_one_sub_law_alt_remainder_second_order_div_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q : ℝ) (t : ℝ) (n : ℕ) :
    (((1 - (P.withStrengths (u * t + p) (v * t + q)).law c r a) -
        sigmoidDefectAltSum
          (t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b) n) /
        (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1) -
        parDriftAmplitude n (parDriftedResidual P c r p q a b)) /
      Real.exp (-(t * parSlopeGap P c r u v a b)) =
    -(parDriftAmplitude n (parDriftedResidual P c r p q a b) *
        Real.exp (-(parDriftedResidual P c r p q a b))) /
      (1 + Real.exp (-(t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b))) := by
  let S := parSlopeGap P c r u v a b
  let R := parDriftedResidual P c r p q a b
  let A := parDriftAmplitude n R
  have hQ := drift_one_sub_law_alt_remainder_div_unshifted_eq
    P hbeta hab hm r u v p q t n
  have hE : Real.exp (-(t * S + R)) = Real.exp (-(t * S)) * Real.exp (-R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hF : Real.exp (-(t * S)) ≠ 0 := (Real.exp_pos _).ne'
  have hD : 1 + Real.exp (-(t * S)) * Real.exp (-R) ≠ 0 := by positivity
  have hQ' : ((1 - (P.withStrengths (u * t + p) (v * t + q)).law c r a) -
        sigmoidDefectAltSum
          (t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b) n) /
        (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1) =
      A / (1 + Real.exp (-(t * S + R))) := by
    simpa only [S, R, A] using hQ
  rw [hQ', hE]
  field_simp [hF, hD]
  ring

/-- Second-order coefficient of the unshifted normalized defect remainder
quotient on a drifted ray: it is `-A * exp (-R)`. -/
theorem tendsto_drift_one_sub_law_alt_remainder_unshifted_second_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v p q : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (((1 - (P.withStrengths (u * t + p) (v * t + q)).law c r a) -
          sigmoidDefectAltSum
            (t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b) n) /
          (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1) -
          parDriftAmplitude n (parDriftedResidual P c r p q a b)) /
        Real.exp (-(t * parSlopeGap P c r u v a b)))
      atTop (nhds (-(parDriftAmplitude n (parDriftedResidual P c r p q a b) *
        Real.exp (-(parDriftedResidual P c r p q a b))))) := by
  let S := parSlopeGap P c r u v a b
  let R := parDriftedResidual P c r p q a b
  let A := parDriftAmplitude n R
  have hSpos : 0 < S := by simpa only [S] using hgap
  have hlin : Tendsto (fun t : ℝ => t * S + R) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop R
      ((tendsto_mul_const_atTop_of_pos hSpos).2 tendsto_id)
  have hden : Tendsto (fun t : ℝ => 1 + Real.exp (-(t * S + R)))
      atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin)
  have hinv := hden.inv₀ (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  have hlim := hinv.const_mul (-(A * Real.exp (-R)))
  have hlim' : Tendsto
      (fun t : ℝ => -(A * Real.exp (-R)) / (1 + Real.exp (-(t * S + R))))
      atTop (nhds (-(A * Real.exp (-R)))) := by
    simpa [div_eq_mul_inv] using hlim
  apply hlim'.congr'
  filter_upwards [] with t
  simpa only [S, R, A] using
    (drift_one_sub_law_alt_remainder_second_order_div_eq
      P hbeta hab hm r u v p q t n).symm

end SafeAgents.Constrained.ParRayDriftedCurvedRefinements
