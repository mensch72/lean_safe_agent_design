import Trial.Power.OwnReference.ParCurvedSecondOrderDefectRates

/-!
# Third-order defect rates along curved two-action `Par` paths

For a curved gap `x t = t * S + R + C / t` with `S > 0`, the defect
`1 - sigmoid (x t)`, normalized by `exp (-(t * S + R))`, has curvature
coefficients `-C`, `C ^ 2 / 2` and `-C ^ 3 / 6` in orders one, two and three.
This file proves the third-order limit for the scalar sigmoid, lifts it to an
arbitrary two-action constrained-family path, and specializes it to the
explicit high-point example.
-/

namespace SafeAgents.Constrained.ParCurvedThirdOrderDefectRates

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

/-- Third-order exponential expansion along `t → ∞`:
`t ^ 3 * (exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2) → a ^ 3 / 6`. -/
theorem tendsto_mul_cube_exp_div_sub_one_sub_sub (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ 3 *
      (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2))
      atTop (nhds (a ^ 3 / 6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖t ^ 3 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2) - a ^ 3 / 6‖ ≤
        (5 / 96 : ℝ) * |a| ^ 4 / t := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hx : |a / t| ≤ 1 := by
      rw [abs_div, abs_of_pos htpos, div_le_one htpos]
      linarith [abs_nonneg a]
    have hb := Real.exp_bound (x := a / t) hx (n := 4) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 4, (a / t) ^ m / (m.factorial : ℝ)) =
        1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hb
    have harg : Real.exp (a / t) -
        (1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6) =
        Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 := by
      ring
    rw [harg] at hb
    have hb' : |Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6| ≤
        (5 / 96 : ℝ) * |a / t| ^ 4 := by
      refine hb.trans ?_
      have hcoef : ((Nat.succ 4 : ℕ) : ℝ) /
          (((Nat.factorial 4 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) =
          (5 / 96 : ℝ) := by norm_num
      rw [hcoef]
      exact le_of_eq (mul_comm _ _)
    have hrewrite :
        t ^ 3 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2) - a ^ 3 / 6 =
          t ^ 3 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6) := by
      field_simp [htpos.ne']
    rw [hrewrite, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < t ^ 3)]
    refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ t ^ 3)).trans_eq ?_
    rw [abs_div, abs_of_pos htpos]
    field_simp [htpos.ne']
  have hlim : Tendsto (fun t : ℝ => (5 / 96 : ℝ) * |a| ^ 4 / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-- The exact third-order curvature rate of the normalized sigmoid defect. -/
theorem tendsto_curved_sigmoid_defect_third_order
    (S R C : ℝ) (hS : 0 < S) :
    Tendsto (fun t : ℝ =>
      t ^ 3 * ((1 - Real.sigmoid (t * S + R + C / t)) /
        Real.exp (-(t * S + R)) - 1 + C / t - (C / t) ^ 2 / 2))
      atTop (nhds (-(C ^ 3) / 6)) := by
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
  have hmain : Tendsto (fun t : ℝ =>
      t ^ 3 * (Z t - 1 + C / t - (C / t) ^ 2 / 2))
      atTop (nhds (-(C ^ 3) / 6)) := by
    have h := tendsto_mul_cube_exp_div_sub_one_sub_sub (-C)
    have hEq : (fun t : ℝ => t ^ 3 * (Z t - 1 + C / t - (C / t) ^ 2 / 2)) =
        (fun t : ℝ => t ^ 3 * (Real.exp ((-C) / t) - 1 - (-C) / t -
          ((-C) / t) ^ 2 / 2)) := by
      funext t
      dsimp [Z]
      rw [show -(C / t) = (-C) / t by ring]
      ring
    rw [hEq]
    simpa only [show (-C) ^ 3 / 6 = -(C ^ 3) / 6 by ring] using h
  have hEpow : Tendsto (fun t : ℝ => t ^ 3 * E t) atTop (nhds 0) := by
    have h := tendsto_pow_mul_exp_neg_curve S R 0 hS 3
    apply h.congr'
    filter_upwards [] with t
    simp [E]
  have hsecond : Tendsto (fun t : ℝ => (t ^ 3 * E t) * (Z t) ^ 2)
      atTop (nhds 0) := by
    have h := hEpow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 2)
      atTop (nhds 1) by simpa using hZ.pow 2)
    simpa using h
  have hE2pow : Tendsto (fun t : ℝ => t ^ 3 * (E t) ^ 2) atTop (nhds 0) := by
    have h := tendsto_pow_mul_exp_neg_curve (2 * S) (2 * R) 0 (by linarith) 3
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
      (fun t : ℝ => (t ^ 3 * (E t) ^ 2) *
        ((Z t) ^ 3 / (1 + Real.exp (-(X t))))) atTop (nhds 0) := by
    have h := hE2pow.mul hfactor
    simpa using h
  have hsum := (hmain.sub hsecond).add hthird
  simp only [sub_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : t ≠ 0 := by linarith
  change (t ^ 3 * (Z t - 1 + C / t - (C / t) ^ 2 / 2) -
      (t ^ 3 * E t) * (Z t) ^ 2) +
      (t ^ 3 * (E t) ^ 2) * ((Z t) ^ 3 / (1 + Real.exp (-(X t)))) =
    t ^ 3 * ((1 - Real.sigmoid (X t)) / E t - 1 + C / t - (C / t) ^ 2 / 2)
  have hD := one_sub_sigmoid_eq_exp_sub_sq_add_cube_div (X t)
  rw [hE t] at hD ⊢
  rw [hD]
  have hEpos : 0 < E t := by dsimp [E]; positivity
  have hZpos : 0 < Z t := by dsimp [Z]; positivity
  have hden0 : 1 + E t * Z t ≠ 0 := by positivity
  field_simp [ht0, hEpos.ne', hden0]
  ring

/-- The third-order curvature rate of the defect on any two-action curved
`Par` strength path with positive slope gap. -/
theorem tendsto_curve_one_sub_law_defect_third_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) :
    Tendsto (fun t : ℝ =>
      t ^ 3 * ((1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a) /
        Real.exp (-(t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b)) - 1 +
        parCurveCoefficient P c r α δ a b / t -
        (parCurveCoefficient P c r α δ a b / t) ^ 2 / 2))
      atTop (nhds (-((parCurveCoefficient P c r α δ a b) ^ 3) / 6)) := by
  have h := tendsto_curved_sigmoid_defect_third_order
    (parSlopeGap P c r u v a b) (parDriftedResidual P c r p q a b)
    (parCurveCoefficient P c r α δ a b) hgap
  apply h.congr'
  filter_upwards [] with t
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]

/-- On the explicit high-point path `β_A = t + C / t`, the normalized defect
has third-order curvature coefficient `-C ^ 3 / 6`. -/
theorem tendsto_high_law_curved_defect_third_order (C : ℝ) :
    Tendsto (fun t : ℝ =>
      t ^ 3 * ((1 - (strengthPar.withStrengths (t + C / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + C / t - (C / t) ^ 2 / 2))
      atTop (nhds (-(C ^ 3) / 6)) := by
  have h := tendsto_curved_sigmoid_defect_third_order 1 0 C (by norm_num)
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1),
    mul_one, add_zero] using h

end SafeAgents.Constrained.ParCurvedThirdOrderDefectRates
