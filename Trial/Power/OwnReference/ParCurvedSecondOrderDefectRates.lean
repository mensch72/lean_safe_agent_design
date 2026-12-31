import Trial.Power.OwnReference.ParRayCurvedRemainderRates

/-!
# Second-order defect rates along curved two-action `Par` paths

For a curved gap `x t = t * S + R + C / t` with `S > 0`, the defect
`1 - sigmoid (x t)`, normalized by `exp (-(t * S + R))`, has first-order
curvature coefficient `-C` and second-order coefficient `C ^ 2 / 2`.
This file proves the second-order limit for the scalar sigmoid, lifts it to
an arbitrary two-action constrained-family path, and specializes it to the
explicit high-point example.
-/

namespace SafeAgents.Constrained.ParCurvedSecondOrderDefectRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParRayVariableDirectionPaths
open SafeAgents.Constrained.ParRayDriftedCurvedPaths
open SafeAgents.Constrained.ParRayDriftedCurvedRefinements
open SafeAgents.Constrained.ParRayCurvedRemainderRates
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-- The exact second-order curvature rate of the normalized sigmoid defect. -/
theorem tendsto_curved_sigmoid_defect_second_order
    (S R C : ℝ) (hS : 0 < S) :
    Tendsto (fun t : ℝ =>
      t ^ 2 * ((1 - Real.sigmoid (t * S + R + C / t)) /
        Real.exp (-(t * S + R)) - 1 + C / t))
      atTop (nhds (C ^ 2 / 2)) := by
  let E : ℝ → ℝ := fun t => Real.exp (-(t * S + R))
  let Z : ℝ → ℝ := fun t => Real.exp (-(C / t))
  let X : ℝ → ℝ := fun t => t * S + R + C / t
  have hE (t : ℝ) : Real.exp (-(X t)) = E t * Z t := by
    dsimp [E, Z, X]
    rw [show -(t * S + R + C / t) = (-(t * S + R)) + (-(C / t)) by ring,
      Real.exp_add]
  have hlin : Tendsto (fun t : ℝ => t * S + R) atTop atTop :=
    tendsto_atTop_add_const_right atTop R
      ((tendsto_mul_const_atTop_of_pos hS).2 tendsto_id)
  have hCt : Tendsto (fun t : ℝ => C / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hX : Tendsto X atTop atTop := by
    simpa only [X] using hlin.atTop_add hCt
  have hZ : Tendsto Z atTop (nhds 1) := by
    have hneg : Tendsto (fun t : ℝ => -(C / t)) atTop (nhds 0) := by
      simpa using hCt.neg
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
    simpa [Z, Function.comp_def] using h
  have hexpX : Tendsto (fun t : ℝ => Real.exp (-(X t))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hX
  have hden : Tendsto (fun t : ℝ => 1 + Real.exp (-(X t))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexpX
  have hmain : Tendsto (fun t : ℝ => t ^ 2 * (Z t - 1 + C / t))
      atTop (nhds (C ^ 2 / 2)) := by
    have h := tendsto_mul_sq_exp_div_sub_one_sub (-C)
    have hEq : (fun t : ℝ => t ^ 2 * (Z t - 1 + C / t)) =
        (fun t : ℝ => t ^ 2 * (Real.exp ((-C) / t) - 1 - (-C) / t)) := by
      funext t
      dsimp [Z]
      rw [show -(C / t) = (-C) / t by ring]
      ring
    rw [hEq]
    simpa only [neg_sq] using h
  have hEpow : Tendsto (fun t : ℝ => t ^ 2 * E t) atTop (nhds 0) := by
    have h := tendsto_pow_mul_exp_neg_curve S R 0 hS 2
    apply h.congr'
    filter_upwards [] with t
    simp [E]
  have hsecond : Tendsto (fun t : ℝ => (t ^ 2 * E t) * (Z t) ^ 2)
      atTop (nhds 0) := by
    have h := hEpow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 2)
      atTop (nhds 1) by simpa using hZ.pow 2)
    simpa using h
  have hE2pow : Tendsto (fun t : ℝ => t ^ 2 * (E t) ^ 2) atTop (nhds 0) := by
    have h := tendsto_pow_mul_exp_neg_curve (2 * S) (2 * R) 0 (by linarith) 2
    apply h.congr'
    filter_upwards [] with t
    dsimp [E]
    rw [show -(t * (2 * S) + 2 * R + 0 / t) =
      (-(t * S + R)) + (-(t * S + R)) by ring, Real.exp_add]
    ring
  have hfactor : Tendsto
      (fun t : ℝ => (Z t) ^ 3 / (1 + Real.exp (-(X t)))) atTop (nhds 1) := by
    have hnum : Tendsto (fun t : ℝ => (Z t) ^ 3) atTop (nhds 1) := by
      simpa using hZ.pow 3
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hthird : Tendsto
      (fun t : ℝ => (t ^ 2 * (E t) ^ 2) *
        ((Z t) ^ 3 / (1 + Real.exp (-(X t))))) atTop (nhds 0) := by
    have h := hE2pow.mul hfactor
    simpa using h
  have hsum := (hmain.sub hsecond).add hthird
  simp only [sub_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : t ≠ 0 := by linarith
  change (t ^ 2 * (Z t - 1 + C / t) - (t ^ 2 * E t) * (Z t) ^ 2) +
      (t ^ 2 * (E t) ^ 2) * ((Z t) ^ 3 / (1 + Real.exp (-(X t)))) =
    t ^ 2 * ((1 - Real.sigmoid (X t)) / E t - 1 + C / t)
  have hD := one_sub_sigmoid_eq_exp_sub_sq_add_cube_div (X t)
  rw [hE t] at hD ⊢
  rw [hD]
  have hEpos : 0 < E t := by dsimp [E]; positivity
  have hZpos : 0 < Z t := by dsimp [Z]; positivity
  have hden0 : 1 + E t * Z t ≠ 0 := by positivity
  field_simp [ht0, hEpos.ne', hden0]
  ring

/-- The second-order curvature rate of the defect on any two-action curved
`Par` strength path with positive slope gap. -/
theorem tendsto_curve_one_sub_law_defect_second_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) :
    Tendsto (fun t : ℝ =>
      t ^ 2 * ((1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a) /
        Real.exp (-(t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b)) - 1 +
        parCurveCoefficient P c r α δ a b / t))
      atTop (nhds ((parCurveCoefficient P c r α δ a b) ^ 2 / 2)) := by
  have h := tendsto_curved_sigmoid_defect_second_order
    (parSlopeGap P c r u v a b) (parDriftedResidual P c r p q a b)
    (parCurveCoefficient P c r α δ a b) hgap
  apply h.congr'
  filter_upwards [] with t
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]

/-- On the explicit high-point path `β_A = t + C / t`, the normalized defect
has second-order curvature coefficient `C ^ 2 / 2`. -/
theorem tendsto_high_law_curved_defect_second_order (C : ℝ) :
    Tendsto (fun t : ℝ =>
      t ^ 2 * ((1 - (strengthPar.withStrengths (t + C / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + C / t))
      atTop (nhds (C ^ 2 / 2)) := by
  have h := tendsto_curved_sigmoid_defect_second_order 1 0 C (by norm_num)
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1),
    mul_one, add_zero] using h

end SafeAgents.Constrained.ParCurvedSecondOrderDefectRates
