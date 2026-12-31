import Trial.Power.OwnReference.ParCurvedNinthOrderRates

/-!
# Tenth-order defect rates along curved two-action `Par` paths

For a curved gap `x t = t * S + R + C / t` with `S > 0`, the normalized
defect `1 - sigmoid (x t)` divided by `exp (-(t * S + R))` has curvature
coefficients `-C`, `C ^ 2 / 2`, `-C ^ 3 / 6`, ..., `C ^ 9 / 362880` and
`C ^ 10 / 3628800` in orders one through ten.  This file proves the decic
exponential Taylor remainder bound, the tenth-order limit for the scalar
sigmoid, its lift to an arbitrary two-action constrained-family path with
positive slope gap and its specialization to the explicit high-point path.
It also records the exact tenth-order alternating expansion, the
corresponding two-sided bounds, and exact rational values along fresh rational
constants.
-/

namespace SafeAgents.Constrained.ParCurvedTenthOrderRates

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

/-! ### Scalar decic exponential expansion -/

/-- Explicit quantitative decic exponential Taylor bound:
for `t ≥ max 1 (2 * |a|)`, the tenth-order tail of `exp (a / t)`
after degree ten is at most `(1 / 36590400) * |a| ^ 11 / t`. -/
theorem mul_pow10_exp_div_taylor_error_bound (a : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      ‖t ^ 10 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880) -
          a ^ 10 / 3628800‖ ≤
        ((1 : ℝ) / 36590400) * |a| ^ 11 / t := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hx : |a / t| ≤ 1 := by
    rw [abs_div, abs_of_pos htpos, div_le_one htpos]
    linarith [abs_nonneg a]
  have hb := Real.exp_bound (x := a / t) hx (n := 11) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 11, (a / t) ^ m / (m.factorial : ℝ)) =
      1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 +
        (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 +
        (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 +
        (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at hb
  have harg : Real.exp (a / t) -
      (1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 +
        (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 +
        (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 +
        (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800) =
      Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
        (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
        (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
        (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
        (a / t) ^ 10 / 3628800 := by ring
  rw [harg] at hb
  have hb' : |Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
      (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
      (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
      (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
      (a / t) ^ 10 / 3628800| ≤
      ((1 : ℝ) / 36590400) * |a / t| ^ 11 := by
    refine hb.trans ?_
    have hcoef : ((Nat.succ 11 : ℕ) : ℝ) /
        (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) =
        ((1 : ℝ) / 36590400) := by
      norm_num
    rw [hcoef]
    exact le_of_eq (mul_comm _ _)
  have hrewrite :
      t ^ 10 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880) -
          a ^ 10 / 3628800 =
        t ^ 10 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
          (a / t) ^ 10 / 3628800) := by
    field_simp [htpos.ne']
  rw [hrewrite, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < t ^ 10)]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ t ^ 10)).trans_eq ?_
  rw [abs_div, abs_of_pos htpos]
  field_simp [htpos.ne']

/-- Tenth-order exponential expansion along `t → ∞`:
`t ^ 10 * (exp (a / t) - 1 - a / t - ... - (a / t) ^ 9 / 362880)
  → a ^ 10 / 3628800`. -/
theorem tendsto_mul_pow10_exp_div_tenth_order (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ 10 *
      (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
        (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
        (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
        (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880))
      atTop (nhds (a ^ 10 / 3628800)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound := mul_pow10_exp_div_taylor_error_bound a
  have hlim : Tendsto (fun t : ℝ => ((1 : ℝ) / 36590400) * |a| ^ 11 / t)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-! ### Exact tenth-order alternating expansion and bounds -/

/-- Exact tenth-order expansion of the sigmoid defect with its signed
eleventh-order remainder. -/
theorem one_sub_sigmoid_eq_tenth_sum_add_remainder (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) + Real.exp (-11 * x) / (1 + Real.exp (-x)) := by
  have h := SafeAgents.Constrained.ParCurvedNinthOrderRates.one_sub_sigmoid_eq_ninth_sum_add_remainder x
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hmul : Real.exp (-10 * x) * Real.exp (-x) = Real.exp (-11 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (-10 * x) / (1 + Real.exp (-x)) =
      Real.exp (-10 * x) - Real.exp (-11 * x) / (1 + Real.exp (-x)) := by
    field_simp [hden]
    ring_nf at hmul ⊢
    rw [hmul]
    ring
  rw [h, hsub]
  ring

/-- Tenth-order two-sided bounds for the sigmoid defect. -/
theorem one_sub_sigmoid_tenth_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) + Real.exp (-11 * x) := by
  rw [one_sub_sigmoid_eq_tenth_sum_add_remainder]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have h11 : 0 < Real.exp (-11 * x) := Real.exp_pos _
  have hrle : Real.exp (-11 * x) / (1 + Real.exp (-x)) ≤
      Real.exp (-11 * x) := by
    rw [div_le_iff₀ h1q]
    have hprod : 0 < Real.exp (-11 * x) * Real.exp (-x) := mul_pos h11 hq
    nlinarith [h11, hprod]
  have hrnonneg : 0 ≤ Real.exp (-11 * x) / (1 + Real.exp (-x)) :=
    (div_pos h11 h1q).le
  constructor <;> linarith

/-! ### Tenth-order curved sigmoid defect rate -/

/-- The exact tenth-order curvature rate of the normalized sigmoid defect:
along `x t = t * S + R + C / t` with `S > 0`, the normalized defect after
subtracting through the nonic term tends to `C ^ 10 / 3628800`. -/
theorem tendsto_curved_sigmoid_defect_tenth_order
    (S R C : ℝ) (hS : 0 < S) :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - Real.sigmoid (t * S + R + C / t)) /
        Real.exp (-(t * S + R)) - 1 + C / t - (C / t) ^ 2 / 2 +
        (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
        (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
        (C / t) ^ 9 / 362880))
      atTop (nhds (C ^ 10 / 3628800)) := by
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
      t ^ 10 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 -
        (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 +
        (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
        (C / t) ^ 9 / 362880))
      atTop (nhds (C ^ 10 / 3628800)) := by
    have h := tendsto_mul_pow10_exp_div_tenth_order (-C)
    have hEq : (fun t : ℝ =>
        t ^ 10 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 -
          (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 +
          (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
          (C / t) ^ 9 / 362880)) =
        (fun t : ℝ => t ^ 10 * (Real.exp ((-C) / t) - 1 - (-C) / t -
          ((-C) / t) ^ 2 / 2 - ((-C) / t) ^ 3 / 6 -
          ((-C) / t) ^ 4 / 24 - ((-C) / t) ^ 5 / 120 -
          ((-C) / t) ^ 6 / 720 - ((-C) / t) ^ 7 / 5040 -
          ((-C) / t) ^ 8 / 40320 - ((-C) / t) ^ 9 / 362880)) := by
      funext t
      dsimp [Z]
      rw [show -(C / t) = (-C) / t by ring]
      ring
    rw [hEq]
    simpa only [show (-C) ^ 10 / 3628800 = C ^ 10 / 3628800 by ring] using h
  have hEzero : Tendsto E atTop (nhds 0) := by
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa [E, Function.comp_def] using hcomp
  have hEpow : Tendsto (fun t : ℝ => t ^ 10 * E t) atTop (nhds 0) := by
    have h := tendsto_pow_mul_exp_neg_curve S R 0 hS 10
    apply h.congr'
    filter_upwards [] with t
    simp [E]
  have hE2pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 2) atTop (nhds 0) := by
    have h := hEpow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE3pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 3) atTop (nhds 0) := by
    have h := hE2pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE4pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 4) atTop (nhds 0) := by
    have h := hE3pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE5pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 5) atTop (nhds 0) := by
    have h := hE4pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE6pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 6) atTop (nhds 0) := by
    have h := hE5pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE7pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 7) atTop (nhds 0) := by
    have h := hE6pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE8pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 8) atTop (nhds 0) := by
    have h := hE7pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE9pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 9) atTop (nhds 0) := by
    have h := hE8pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hE10pow : Tendsto (fun t : ℝ => t ^ 10 * (E t) ^ 10) atTop (nhds 0) := by
    have h := hE9pow.mul hEzero
    simpa only [mul_zero] using h.congr' (Eventually.of_forall fun t => by ring)
  have hsecond : Tendsto (fun t : ℝ => (t ^ 10 * E t) * (Z t) ^ 2)
      atTop (nhds 0) := by
    have h := hEpow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 2)
      atTop (nhds 1) by simpa using hZ.pow 2)
    simpa using h
  have hthird : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 2) * (Z t) ^ 3)
      atTop (nhds 0) := by
    have h := hE2pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 3)
      atTop (nhds 1) by simpa using hZ.pow 3)
    simpa using h
  have hfourth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 3) * (Z t) ^ 4)
      atTop (nhds 0) := by
    have h := hE3pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 4)
      atTop (nhds 1) by simpa using hZ.pow 4)
    simpa using h
  have hfifth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 4) * (Z t) ^ 5)
      atTop (nhds 0) := by
    have h := hE4pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 5)
      atTop (nhds 1) by simpa using hZ.pow 5)
    simpa using h
  have hsixth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 5) * (Z t) ^ 6)
      atTop (nhds 0) := by
    have h := hE5pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 6)
      atTop (nhds 1) by simpa using hZ.pow 6)
    simpa using h
  have hseventh : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 6) * (Z t) ^ 7)
      atTop (nhds 0) := by
    have h := hE6pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 7)
      atTop (nhds 1) by simpa using hZ.pow 7)
    simpa using h
  have heighth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 7) * (Z t) ^ 8)
      atTop (nhds 0) := by
    have h := hE7pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 8)
      atTop (nhds 1) by simpa using hZ.pow 8)
    simpa using h
  have hninth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 8) * (Z t) ^ 9)
      atTop (nhds 0) := by
    have h := hE8pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 9)
      atTop (nhds 1) by simpa using hZ.pow 9)
    simpa using h
  have htenth : Tendsto (fun t : ℝ => (t ^ 10 * (E t) ^ 9) * (Z t) ^ 10)
      atTop (nhds 0) := by
    have h := hE9pow.mul (show Tendsto (fun t : ℝ => (Z t) ^ 10)
      atTop (nhds 1) by simpa using hZ.pow 10)
    simpa using h
  have hfactor : Tendsto
      (fun t : ℝ => (Z t) ^ 11 / (1 + Real.exp (-(X t)))) atTop (nhds 1) := by
    have hnum : Tendsto (fun t : ℝ => (Z t) ^ 11) atTop (nhds 1) := by
      simpa using hZ.pow 11
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hrem : Tendsto
      (fun t : ℝ => (t ^ 10 * (E t) ^ 10) *
        ((Z t) ^ 11 / (1 + Real.exp (-(X t))))) atTop (nhds 0) := by
    have h := hE10pow.mul hfactor
    simpa using h
  have hsum1 := (hmain.sub hsecond).add hthird
  have hsum2 := hsum1.sub hfourth
  have hsum3 := hsum2.add hfifth
  have hsum4 := hsum3.sub hsixth
  have hsum5 := hsum4.add hseventh
  have hsum6 := hsum5.sub heighth
  have hsum7 := hsum6.add hninth
  have hsum8 := hsum7.sub htenth
  have hsum := hsum8.add hrem
  simp only [sub_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : t ≠ 0 := by linarith
  change (t ^ 10 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 +
      (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
      (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
      (C / t) ^ 9 / 362880) -
      (t ^ 10 * E t) * (Z t) ^ 2) +
      (t ^ 10 * (E t) ^ 2) * (Z t) ^ 3 -
      (t ^ 10 * (E t) ^ 3) * (Z t) ^ 4 +
      (t ^ 10 * (E t) ^ 4) * (Z t) ^ 5 -
      (t ^ 10 * (E t) ^ 5) * (Z t) ^ 6 +
      (t ^ 10 * (E t) ^ 6) * (Z t) ^ 7 -
      (t ^ 10 * (E t) ^ 7) * (Z t) ^ 8 +
      (t ^ 10 * (E t) ^ 8) * (Z t) ^ 9 -
      (t ^ 10 * (E t) ^ 9) * (Z t) ^ 10 +
      (t ^ 10 * (E t) ^ 10) *
        ((Z t) ^ 11 / (1 + Real.exp (-(X t)))) =
    t ^ 10 * ((1 - Real.sigmoid (X t)) / E t - 1 + C / t -
      (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 +
      (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 -
      (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880)
  have hD := one_sub_sigmoid_eq_tenth_sum_add_remainder (X t)
  have hexp : ∀ k : ℕ, Real.exp (-(k : ℝ) * X t) = (E t * Z t) ^ k := by
    intro k
    have harg : -(k : ℝ) * X t = (k : ℝ) * (-(X t)) := by ring
    rw [harg, Real.exp_nat_mul, hE t]
  have h2 : Real.exp (-2 * X t) = (E t * Z t) ^ 2 := by simpa using hexp 2
  have h3 : Real.exp (-3 * X t) = (E t * Z t) ^ 3 := by simpa using hexp 3
  have h4 : Real.exp (-4 * X t) = (E t * Z t) ^ 4 := by simpa using hexp 4
  have h5 : Real.exp (-5 * X t) = (E t * Z t) ^ 5 := by simpa using hexp 5
  have h6 : Real.exp (-6 * X t) = (E t * Z t) ^ 6 := by simpa using hexp 6
  have h7 : Real.exp (-7 * X t) = (E t * Z t) ^ 7 := by simpa using hexp 7
  have h8 : Real.exp (-8 * X t) = (E t * Z t) ^ 8 := by simpa using hexp 8
  have h9 : Real.exp (-9 * X t) = (E t * Z t) ^ 9 := by simpa using hexp 9
  have h10 : Real.exp (-10 * X t) = (E t * Z t) ^ 10 := by simpa using hexp 10
  have h11 : Real.exp (-11 * X t) = (E t * Z t) ^ 11 := by simpa using hexp 11
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hE t] at hD
  rw [hE t]
  rw [hD]
  have hEpos : 0 < E t := by dsimp [E]; positivity
  have hZpos : 0 < Z t := by dsimp [Z]; positivity
  have hden0 : 1 + E t * Z t ≠ 0 := by positivity
  field_simp [ht0, hEpos.ne', hden0]
  ring

/-! ### Curved `Par` path lift and high-point specialization -/

/-- The tenth-order curvature rate of the defect on any two-action curved
`Par` strength path with positive slope gap. -/
theorem tendsto_curve_one_sub_law_defect_tenth_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a) /
        Real.exp (-(t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b)) - 1 +
        parCurveCoefficient P c r α δ a b / t -
        (parCurveCoefficient P c r α δ a b / t) ^ 2 / 2 +
        (parCurveCoefficient P c r α δ a b / t) ^ 3 / 6 -
        (parCurveCoefficient P c r α δ a b / t) ^ 4 / 24 +
        (parCurveCoefficient P c r α δ a b / t) ^ 5 / 120 -
        (parCurveCoefficient P c r α δ a b / t) ^ 6 / 720 +
        (parCurveCoefficient P c r α δ a b / t) ^ 7 / 5040 -
        (parCurveCoefficient P c r α δ a b / t) ^ 8 / 40320 +
        (parCurveCoefficient P c r α δ a b / t) ^ 9 / 362880))
      atTop (nhds ((parCurveCoefficient P c r α δ a b) ^ 10 / 3628800)) := by
  have h := tendsto_curved_sigmoid_defect_tenth_order
    (parSlopeGap P c r u v a b) (parDriftedResidual P c r p q a b)
    (parCurveCoefficient P c r α δ a b) hgap
  apply h.congr'
  filter_upwards [] with t
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]

/-- Exact tenth-order alternating expansion of the defect on any two-action
curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_tenth_order_expansion
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ t : ℝ) :
    1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a =
      let X := t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b +
        parCurveCoefficient P c r α δ a b / t
      Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) -
        Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) +
        Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) -
        Real.exp (-10 * X) + Real.exp (-11 * X) / (1 + Real.exp (-X)) := by
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_eq_tenth_sum_add_remainder _

/-- On the explicit high-point path `β_A = t + C / t`, the normalized defect
has tenth-order curvature coefficient `C ^ 10 / 3628800`. -/
theorem tendsto_high_law_curved_defect_tenth_order (C : ℝ) :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (strengthPar.withStrengths (t + C / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + C / t -
        (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 +
        (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 -
        (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880))
      atTop (nhds (C ^ 10 / 3628800)) := by
  have h := tendsto_curved_sigmoid_defect_tenth_order 1 0 C (by norm_num)
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1),
    mul_one, add_zero] using h

/-! ### Exact rational values at fresh rational constants -/

/-- The high-point tenth-order rate at `C = 3` is `729 / 44800`. -/
theorem tendsto_high_law_curved_defect_tenth_order_three :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (strengthPar.withStrengths (t + (3 : ℝ) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + (3 : ℝ) / t -
        ((3 : ℝ) / t) ^ 2 / 2 + ((3 : ℝ) / t) ^ 3 / 6 -
        ((3 : ℝ) / t) ^ 4 / 24 + ((3 : ℝ) / t) ^ 5 / 120 -
        ((3 : ℝ) / t) ^ 6 / 720 + ((3 : ℝ) / t) ^ 7 / 5040 -
        ((3 : ℝ) / t) ^ 8 / 40320 + ((3 : ℝ) / t) ^ 9 / 362880))
      atTop (nhds ((729 : ℝ) / 44800)) := by
  simpa only [show (3 : ℝ) ^ 10 / 3628800 = (729 : ℝ) / 44800 by norm_num]
    using tendsto_high_law_curved_defect_tenth_order (3 : ℝ)

/-- The high-point tenth-order rate at `C = -1 / 2` is
`1 / 3715891200`. -/
theorem tendsto_high_law_curved_defect_tenth_order_neg_one_half :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (strengthPar.withStrengths
          (t + ((-1 : ℝ) / 2) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + ((-1 : ℝ) / 2) / t -
        (((-1 : ℝ) / 2) / t) ^ 2 / 2 + (((-1 : ℝ) / 2) / t) ^ 3 / 6 -
        (((-1 : ℝ) / 2) / t) ^ 4 / 24 + (((-1 : ℝ) / 2) / t) ^ 5 / 120 -
        (((-1 : ℝ) / 2) / t) ^ 6 / 720 + (((-1 : ℝ) / 2) / t) ^ 7 / 5040 -
        (((-1 : ℝ) / 2) / t) ^ 8 / 40320 +
        (((-1 : ℝ) / 2) / t) ^ 9 / 362880))
      atTop (nhds ((1 : ℝ) / 3715891200)) := by
  simpa only [show ((-1 : ℝ) / 2) ^ 10 / 3628800 =
      (1 : ℝ) / 3715891200 by norm_num]
    using tendsto_high_law_curved_defect_tenth_order ((-1 : ℝ) / 2)

/-- The high-point tenth-order rate at `C = 4 / 3` is
`4096 / 837019575`. -/
theorem tendsto_high_law_curved_defect_tenth_order_four_thirds :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (strengthPar.withStrengths
          (t + ((4 : ℝ) / 3) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + ((4 : ℝ) / 3) / t -
        (((4 : ℝ) / 3) / t) ^ 2 / 2 + (((4 : ℝ) / 3) / t) ^ 3 / 6 -
        (((4 : ℝ) / 3) / t) ^ 4 / 24 + (((4 : ℝ) / 3) / t) ^ 5 / 120 -
        (((4 : ℝ) / 3) / t) ^ 6 / 720 + (((4 : ℝ) / 3) / t) ^ 7 / 5040 -
        (((4 : ℝ) / 3) / t) ^ 8 / 40320 +
        (((4 : ℝ) / 3) / t) ^ 9 / 362880))
      atTop (nhds ((4096 : ℝ) / 837019575)) := by
  simpa only [show (((4 : ℝ) / 3) ^ 10) / 3628800 =
      (4096 : ℝ) / 837019575 by norm_num]
    using tendsto_high_law_curved_defect_tenth_order ((4 : ℝ) / 3)

/-- The high-point tenth-order rate at `C = -5 / 2` is
`390625 / 148635648`. -/
theorem tendsto_high_law_curved_defect_tenth_order_neg_five_halves :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - (strengthPar.withStrengths
          (t + ((-5 : ℝ) / 2) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + ((-5 : ℝ) / 2) / t -
        (((-5 : ℝ) / 2) / t) ^ 2 / 2 + (((-5 : ℝ) / 2) / t) ^ 3 / 6 -
        (((-5 : ℝ) / 2) / t) ^ 4 / 24 + (((-5 : ℝ) / 2) / t) ^ 5 / 120 -
        (((-5 : ℝ) / 2) / t) ^ 6 / 720 + (((-5 : ℝ) / 2) / t) ^ 7 / 5040 -
        (((-5 : ℝ) / 2) / t) ^ 8 / 40320 +
        (((-5 : ℝ) / 2) / t) ^ 9 / 362880))
      atTop (nhds ((390625 : ℝ) / 148635648)) := by
  simpa only [show ((-5 : ℝ) / 2) ^ 10 / 3628800 =
      (390625 : ℝ) / 148635648 by norm_num]
    using tendsto_high_law_curved_defect_tenth_order ((-5 : ℝ) / 2)

/-- The curved scalar tenth-order rate at `S = 3`, `R = 2`, `C = 4` is
`4096 / 14175`. -/
theorem tendsto_curved_sigmoid_defect_tenth_order_three_two_four :
    Tendsto (fun t : ℝ =>
      t ^ 10 * ((1 - Real.sigmoid (t * 3 + 2 + (4 : ℝ) / t)) /
        Real.exp (-(t * 3 + 2)) - 1 + (4 : ℝ) / t -
        ((4 : ℝ) / t) ^ 2 / 2 + ((4 : ℝ) / t) ^ 3 / 6 -
        ((4 : ℝ) / t) ^ 4 / 24 + ((4 : ℝ) / t) ^ 5 / 120 -
        ((4 : ℝ) / t) ^ 6 / 720 + ((4 : ℝ) / t) ^ 7 / 5040 -
        ((4 : ℝ) / t) ^ 8 / 40320 + ((4 : ℝ) / t) ^ 9 / 362880))
      atTop (nhds ((4096 : ℝ) / 14175)) := by
  simpa only [show (4 : ℝ) ^ 10 / 3628800 =
      (4096 : ℝ) / 14175 by norm_num]
    using tendsto_curved_sigmoid_defect_tenth_order 3 2 4 (by norm_num)

/-! ### Tenth-order two-sided bounds on curved paths -/

/-- Tenth-order two-sided exponential bounds for the defect on any two-action
curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_tenth_order_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ t : ℝ) :
    Real.exp (-(t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b +
        parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-2 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-3 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-4 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-5 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-6 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-7 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-8 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-9 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-10 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) ≤
      1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ∧
    1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ≤
      Real.exp (-(t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-2 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-3 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-4 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-5 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-6 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-7 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-8 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-9 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) -
        Real.exp (-10 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) +
        Real.exp (-11 * (t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b +
          parCurveCoefficient P c r α δ a b / t)) := by
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_tenth_order_bounds _

end SafeAgents.Constrained.ParCurvedTenthOrderRates
