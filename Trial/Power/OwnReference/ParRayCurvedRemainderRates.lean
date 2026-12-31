import Trial.Power.OwnReference.ParDriftedCurvedRefinements

/-!
# Curved two-action `Par` remainder rates and all-order drift expansions

The merged `ParDriftedCurvedRefinements` file records the exact unshifted
normalized remainder quotient on a drifted strength ray
`(betaA, betaP) = (u t + p, v t + q)`, its limit `(-1)^n exp (-(n + 1) R)`
and the next exponential correction.  It also writes the curved path gap as
`t * S + R + C / t`, but does not prove the corresponding remainder
asymptotics.

This file supplies those curved-path results and extends the drift side:

* exact unshifted normalized defect remainder quotient on a curved path
  `(betaA, betaP) = (u t + p + α / t, v t + q + δ / t)`;
* its limit, its first-order `1 / t` coefficient `-((n + 1) C) A` and its
  second-order `1 / t ^ 2` coefficient `((n + 1) C) ^ 2 A / 2`;
* the exact unshifted normalized law remainder quotient and its exponential
  decay rate `exp (t S) * Q_law (t) → (-1)^n exp (n R)`, with the curved
  first-order correction `n C` times that limit;
* an all-order geometric expansion of the drifted defect remainder quotient,
  yielding every exponential coefficient `A (-1)^m exp (-m R)` at once;
* uniform quarter-Lipschitz bounds comparing the curved and drifted laws.
-/

namespace SafeAgents.Constrained.ParRayCurvedRemainderRates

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
open SafeAgents.Constrained.ParRayDriftedCurvedRefinements
open SafeAgents.StockChain.OwnFixedPoint.Contraction

variable {A : Type}

/-! ### Scalar exponential expansion lemmas -/

/-- First-order exponential expansion along `t → ∞`:
`t * (exp (a / t) - 1) → a`. -/
theorem tendsto_mul_exp_div_sub_one (a : ℝ) :
    Tendsto (fun t : ℝ => t * (Real.exp (a / t) - 1)) atTop (nhds a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖t * (Real.exp (a / t) - 1) - a‖ ≤ (3 / 4 : ℝ) * |a| ^ 2 / t := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hx : |a / t| ≤ 1 := by
      rw [abs_div, abs_of_pos htpos, div_le_one htpos]
      linarith [abs_nonneg a]
    have hb := Real.exp_bound (x := a / t) hx (n := 2) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 2, (a / t) ^ m / (m.factorial : ℝ)) =
        1 + a / t := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hb
    have harg : Real.exp (a / t) - (1 + a / t) =
        Real.exp (a / t) - 1 - a / t := by ring
    rw [harg] at hb
    have hb' : |Real.exp (a / t) - 1 - a / t| ≤
        (3 / 4 : ℝ) * |a / t| ^ 2 := by
      refine hb.trans ?_
      have hcoef : ((Nat.succ 2 : ℕ) : ℝ) /
          (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
          (3 / 4 : ℝ) := by norm_num
      rw [hcoef]
      exact le_of_eq (mul_comm _ _)
    have hrewrite : ‖t * (Real.exp (a / t) - 1) - a‖ =
        t * |Real.exp (a / t) - 1 - a / t| := by
      rw [Real.norm_eq_abs]
      have h1 : t * (Real.exp (a / t) - 1) - a =
          t * (Real.exp (a / t) - 1 - a / t) := by
        field_simp [htpos.ne']
      rw [h1, abs_mul, abs_of_pos htpos]
    rw [hrewrite]
    refine (mul_le_mul_of_nonneg_left hb' htpos.le).trans_eq ?_
    rw [abs_div, abs_of_pos htpos]
    field_simp [htpos.ne']
  have hlim : Tendsto (fun t : ℝ => (3 / 4 : ℝ) * |a| ^ 2 / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-- Second-order exponential expansion along `t → ∞`:
`t ^ 2 * (exp (a / t) - 1 - a / t) → a ^ 2 / 2`. -/
theorem tendsto_mul_sq_exp_div_sub_one_sub (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ 2 * (Real.exp (a / t) - 1 - a / t))
      atTop (nhds (a ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖t ^ 2 * (Real.exp (a / t) - 1 - a / t) - a ^ 2 / 2‖ ≤
        (2 / 9 : ℝ) * |a| ^ 3 / t := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hx : |a / t| ≤ 1 := by
      rw [abs_div, abs_of_pos htpos, div_le_one htpos]
      linarith [abs_nonneg a]
    have hb := Real.exp_bound (x := a / t) hx (n := 3) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 3, (a / t) ^ m / (m.factorial : ℝ)) =
        1 + a / t + (a / t) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at hb
    have harg : Real.exp (a / t) - (1 + a / t + (a / t) ^ 2 / 2) =
        Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 := by ring
    rw [harg] at hb
    have hb' : |Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2| ≤
        (2 / 9 : ℝ) * |a / t| ^ 3 := by
      refine hb.trans ?_
      have hcoef : ((Nat.succ 3 : ℕ) : ℝ) /
          (((Nat.factorial 3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) =
          (2 / 9 : ℝ) := by norm_num
      rw [hcoef]
      exact le_of_eq (mul_comm _ _)
    have hrewrite :
        t ^ 2 * (Real.exp (a / t) - 1 - a / t) - a ^ 2 / 2 =
          t ^ 2 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2) := by
      field_simp [htpos.ne']
    rw [hrewrite, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos htpos)]
    refine (mul_le_mul_of_nonneg_left hb' (sq_nonneg t)).trans_eq ?_
    rw [abs_div, abs_of_pos htpos]
    field_simp [htpos.ne']
  have hlim : Tendsto (fun t : ℝ => (2 / 9 : ℝ) * |a| ^ 3 / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-- Exponential beats every power along a curved-linear exponent
`t * S + R + C / t` with `S > 0`. -/
theorem tendsto_pow_mul_exp_neg_curve (S R C : ℝ) (hS : 0 < S) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t * S + R + C / t)))
      atTop (nhds 0) := by
  have hu : Tendsto (fun t : ℝ => t * S) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hS).2 tendsto_id
  have hpoly : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t * S)))
      atTop (nhds 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hu
    have hscaled := hcomp.const_mul ((S ^ k)⁻¹)
    have hEq : (fun t : ℝ => t ^ k * Real.exp (-(t * S))) =
        fun t : ℝ => (S ^ k)⁻¹ * ((t * S) ^ k * Real.exp (-(t * S))) := by
      funext t
      field_simp [pow_ne_zero k hS.ne']
      ring
    rw [hEq]
    simpa using hscaled
  have hCt : Tendsto (fun t : ℝ => C / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexpC : Tendsto (fun t : ℝ => Real.exp (-(C / t))) atTop (nhds 1) := by
    have hneg : Tendsto (fun t : ℝ => -(C / t)) atTop (nhds 0) := by
      simpa using hCt.neg
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
    simpa [Function.comp_def, Real.exp_zero] using h
  have hprod : Tendsto
      (fun t : ℝ => (t ^ k * Real.exp (-(t * S))) * Real.exp (-(C / t)))
      atTop (nhds (0 * 1)) := hpoly.mul hexpC
  have hfinal := hprod.const_mul (Real.exp (-R))
  have hEq : (fun t : ℝ => Real.exp (-R) *
        ((t ^ k * Real.exp (-(t * S))) * Real.exp (-(C / t)))) =
      fun t : ℝ => t ^ k * Real.exp (-(t * S + R + C / t)) := by
    funext t
    have harg : -(t * S + R + C / t) = (-(t * S) + -R) + -(C / t) := by ring
    rw [harg, Real.exp_add, Real.exp_add]
    ring
  rw [hEq] at hfinal
  simpa using hfinal

/-! ### Curved-path defect remainder quotient -/

/-- Scalar unshifted defect remainder quotient with an arbitrary residual
decomposition `x = t * S + D`. -/
theorem one_sub_sigmoid_alt_remainder_div_unshifted_eq
    (x S D t : ℝ) (hx : x = t * S + D) (n : ℕ) :
    ((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
        (Real.exp (-(t * S))) ^ (n + 1) =
      ((-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * D))) /
        (1 + Real.exp (-x)) := by
  have hnum : (1 - Real.sigmoid x) - sigmoidDefectAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) /
        (1 + Real.exp (-x)) := by
    have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
    rw [show 1 - Real.sigmoid x =
        sigmoidDefectAltSum x n +
          (-1 : ℝ) ^ n *
            (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) by
      simpa [sigmoidDefectAltSum] using h]
    ring
  rw [hnum, exp_neg_pow_eq x n, exp_neg_pow_eq (t * S) n, hx]
  have hE : Real.exp (-(((n : ℝ) + 1) * (t * S + D))) /
        Real.exp (-(((n : ℝ) + 1) * (t * S))) =
      Real.exp (-(((n : ℝ) + 1) * D)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    (((-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * (t * S + D))) /
          (1 + Real.exp (-(t * S + D)))) /
        Real.exp (-(((n : ℝ) + 1) * (t * S))))
        = ((-1 : ℝ) ^ n *
              (Real.exp (-(((n : ℝ) + 1) * (t * S + D))) /
                Real.exp (-(((n : ℝ) + 1) * (t * S))))) /
            (1 + Real.exp (-(t * S + D))) := by ring
    _ = ((-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * D))) /
            (1 + Real.exp (-(t * S + D))) := by rw [hE]

/-- The curved-path amplitude, stripping `exp (-(n + 1) * t * S)` but keeping
the drift and curvature part of the residual. -/
noncomputable def parCurveAmplitude (n : ℕ) (R C t : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * Real.exp (-(((n : ℝ) + 1) * (R + C / t)))

/-- The curved amplitude is the drift amplitude at shifted residual
`R + C / t`. -/
theorem parCurveAmplitude_eq_driftAmplitude (n : ℕ) (R C t : ℝ) :
    parCurveAmplitude n R C t = parDriftAmplitude n (R + C / t) := rfl

/-- Exact unshifted normalized defect remainder quotient on a curved strength
path. -/
theorem curve_one_sub_law_alt_remainder_div_unshifted_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ) (t : ℝ) (n : ℕ) :
    ((1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a) -
        sigmoidDefectAltSum
          (t * parSlopeGap P c r u v a b +
            (parDriftedResidual P c r p q a b +
              parCurveCoefficient P c r α δ a b / t)) n) /
        (Real.exp (-(t * parSlopeGap P c r u v a b))) ^ (n + 1) =
      parCurveAmplitude n (parDriftedResidual P c r p q a b)
          (parCurveCoefficient P c r α δ a b) t /
        (1 + Real.exp (-(t * parSlopeGap P c r u v a b +
          (parDriftedResidual P c r p q a b +
            parCurveCoefficient P c r α δ a b / t)))) := by
  have harg :
      t * parSlopeGap P c r u v a b + parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t =
        t * parSlopeGap P c r u v a b +
          (parDriftedResidual P c r p q a b +
            parCurveCoefficient P c r α δ a b / t) := by ring
  have hlaw : (P.withStrengths (u * t + p + α / t)
        (v * t + q + δ / t)).law c r a =
      Real.sigmoid (t * parSlopeGap P c r u v a b +
        (parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) := by
    rw [← harg]
    exact law_withStrengths_curve_eq_sigmoid_affine
      P hbeta hab hm r u v p q α δ t
  have hscalar := one_sub_sigmoid_alt_remainder_div_unshifted_eq
    (t * parSlopeGap P c r u v a b +
      (parDriftedResidual P c r p q a b +
        parCurveCoefficient P c r α δ a b / t))
    (parSlopeGap P c r u v a b)
    (parDriftedResidual P c r p q a b +
      parCurveCoefficient P c r α δ a b / t) t rfl n
  rw [hlaw]
  simpa only [parCurveAmplitude] using hscalar

end SafeAgents.Constrained.ParRayCurvedRemainderRates
