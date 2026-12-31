import Trial.Power.OwnReference.ParCurvedEleventhOrderRates

/-!
# Twelfth-order defect rates along curved two-action `Par` paths

For a curved gap `x t = t * S + R + C / t` with `S > 0`, the normalized
defect `1 - sigmoid (x t)` divided by `exp (-(t * S + R))` has curvature
coefficients `-C`, `C ^ 2 / 2`, ..., `-C ^ 10 / 3628800`, `C ^ 11 / 39916800`
and `C ^ 12 / 479001600` in orders one through twelve.  This file proves the
duodecic exponential Taylor remainder bound, the twelfth-order limit for the
scalar sigmoid, its lift to an arbitrary two-action constrained-family
path with positive slope gap and its specialization to the explicit
high-point path.  It also records the exact twelfth-order alternating
expansion, the corresponding two-sided bounds, and exact rational values
along fresh rational constants.
-/

namespace SafeAgents.Constrained.ParCurvedTwelfthOrderRates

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

/-! ### Scalar duodecic exponential expansion -/

/-- Explicit quantitative duodecic exponential Taylor bound:
for `t ≥ max 1 (2 * |a|)`, the twelfth-order tail of `exp (a / t)`
after degree eleven is at most `(1 / 5782233600) * |a| ^ 13 / t`. -/
theorem mul_pow12_exp_div_taylor_error_bound (a : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      ‖t ^ 12 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
          (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800) -
          a ^ 12 / 479001600‖ ≤
        ((1 : ℝ) / 5782233600) * |a| ^ 13 / t := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hx : |a / t| ≤ 1 := by
    rw [abs_div, abs_of_pos htpos, div_le_one htpos]
    linarith [abs_nonneg a]
  have hb := Real.exp_bound (x := a / t) hx (n := 13) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 13, (a / t) ^ m / (m.factorial : ℝ)) =
      1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 +
        (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 +
        (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 +
        (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800 +
        (a / t) ^ 11 / 39916800 + (a / t) ^ 12 / 479001600 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at hb
  have harg : Real.exp (a / t) -
      (1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 +
        (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 +
        (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 +
        (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800 +
        (a / t) ^ 11 / 39916800 + (a / t) ^ 12 / 479001600) =
      Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
        (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
        (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
        (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
        (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 -
        (a / t) ^ 12 / 479001600 := by ring
  rw [harg] at hb
  have hb' : |Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
      (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
      (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
      (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
      (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 -
      (a / t) ^ 12 / 479001600| ≤
      ((1 : ℝ) / 5782233600) * |a / t| ^ 13 := by
    refine hb.trans ?_
    have hcoef : ((Nat.succ 13 : ℕ) : ℝ) /
        (((Nat.factorial 13 : ℕ) : ℝ) * ((13 : ℕ) : ℝ)) =
        ((1 : ℝ) / 5782233600) := by
      norm_num
    rw [hcoef]
    exact le_of_eq (mul_comm _ _)
  have hrewrite :
      t ^ 12 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
          (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800) -
          a ^ 12 / 479001600 =
        t ^ 12 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
          (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
          (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
          (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
          (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 -
          (a / t) ^ 12 / 479001600) := by
    field_simp [htpos.ne']
  rw [hrewrite, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < t ^ 12)]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ t ^ 12)).trans_eq ?_
  rw [abs_div, abs_of_pos htpos]
  field_simp [htpos.ne']

/-- Twelfth-order exponential expansion along `t → ∞`:
`t ^ 12 * (exp (a / t) - 1 - a / t - ... - (a / t) ^ 11 / 39916800)
  → a ^ 12 / 479001600`. -/
theorem tendsto_mul_pow12_exp_div_twelfth_order (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ 12 *
      (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 -
        (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 -
        (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 -
        (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 -
        (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800))
      atTop (nhds (a ^ 12 / 479001600)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound := mul_pow12_exp_div_taylor_error_bound a
  have hlim : Tendsto (fun t : ℝ => ((1 : ℝ) / 5782233600) * |a| ^ 13 / t)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-! ### Exact twelfth-order alternating expansion and bounds -/

/-- Exact twelfth-order expansion of the sigmoid defect with its signed
thirteenth-order remainder. -/
theorem one_sub_sigmoid_eq_twelfth_sum_add_remainder (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) +
        Real.exp (-13 * x) / (1 + Real.exp (-x)) := by
  have h := SafeAgents.Constrained.ParCurvedEleventhOrderRates.one_sub_sigmoid_eq_eleventh_sum_add_remainder x
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hmul : Real.exp (-12 * x) * Real.exp (-x) = Real.exp (-13 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (-12 * x) / (1 + Real.exp (-x)) =
      Real.exp (-12 * x) - Real.exp (-13 * x) / (1 + Real.exp (-x)) := by
    field_simp [hden]
    ring_nf at hmul ⊢
    rw [hmul]
    ring
  rw [h, hsub]
  ring

/-- Twelfth-order two-sided bounds for the sigmoid defect. -/
theorem one_sub_sigmoid_twelfth_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) +
        Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) -
        Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) +
        Real.exp (-13 * x) := by
  rw [one_sub_sigmoid_eq_twelfth_sum_add_remainder]
  have h13 : 0 < Real.exp (-13 * x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-x) := by positivity
  have hrle : Real.exp (-13 * x) / (1 + Real.exp (-x)) ≤ Real.exp (-13 * x) := by
    rw [div_le_iff₀ hden]
    nlinarith [h13, Real.exp_pos (-x)]
  have hrnonneg : 0 ≤ Real.exp (-13 * x) / (1 + Real.exp (-x)) :=
    (div_pos h13 hden).le
  constructor <;> linarith

/-! ### Twelfth-order curved sigmoid defect rate -/

private lemma tendsto_pow_twelfth_Epow_Zpow
    (S R C : ℝ) (hS : 0 < S) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ =>
      t ^ 12 * (Real.exp (-(t * S + R))) ^ k *
        (Real.exp (-(C / t))) ^ (k + 1)) atTop (nhds 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := tendsto_pow_mul_exp_neg_curve
    ((k : ℝ) * S) ((k : ℝ) * R) (((k + 1 : ℕ) : ℝ) * C)
    (mul_pos hkpos hS) 12
  apply h.congr'
  filter_upwards [] with t
  have hE : (Real.exp (-(t * S + R))) ^ k =
      Real.exp (-((k : ℝ) * (t * S + R))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hZ : (Real.exp (-(C / t))) ^ (k + 1) =
      Real.exp (-(((k + 1 : ℕ) : ℝ) * (C / t))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp : -((k : ℝ) * (t * S + R)) +
      -(((k + 1 : ℕ) : ℝ) * (C / t)) =
      -(t * ((k : ℝ) * S) + (k : ℝ) * R +
        (((k + 1 : ℕ) : ℝ) * C) / t) := by
    push_cast
    ring
  rw [mul_assoc, hE, hZ, ← Real.exp_add, hexp]

/-- The exact twelfth-order curvature rate of the normalized sigmoid defect:
along `x t = t * S + R + C / t` with `S > 0`, the normalized defect after
subtracting through the undecic term tends to `C ^ 12 / 479001600`. -/
theorem tendsto_curved_sigmoid_defect_twelfth_order
    (S R C : ℝ) (hS : 0 < S) :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - Real.sigmoid (t * S + R + C / t)) /
        Real.exp (-(t * S + R)) - 1 + C / t - (C / t) ^ 2 / 2 +
        (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
        (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
        (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 +
        (C / t) ^ 11 / 39916800))
      atTop (nhds (C ^ 12 / 479001600)) := by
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
      t ^ 12 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 -
        (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 +
        (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
        (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 +
        (C / t) ^ 11 / 39916800))
      atTop (nhds (C ^ 12 / 479001600)) := by
    have h := tendsto_mul_pow12_exp_div_twelfth_order (-C)
    have hEq : (fun t : ℝ =>
        t ^ 12 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 +
          (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
          (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 -
          (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 -
          (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800)) =
        (fun t : ℝ => t ^ 12 * (Real.exp ((-C) / t) - 1 - (-C) / t -
          ((-C) / t) ^ 2 / 2 - ((-C) / t) ^ 3 / 6 -
          ((-C) / t) ^ 4 / 24 - ((-C) / t) ^ 5 / 120 -
          ((-C) / t) ^ 6 / 720 - ((-C) / t) ^ 7 / 5040 -
          ((-C) / t) ^ 8 / 40320 - ((-C) / t) ^ 9 / 362880 -
          ((-C) / t) ^ 10 / 3628800 - ((-C) / t) ^ 11 / 39916800)) := by
      funext t
      dsimp [Z]
      rw [show -(C / t) = (-C) / t by ring]
      ring
    rw [hEq]
    simpa only [show (-C) ^ 12 / 479001600 = C ^ 12 / 479001600 by ring] using h
  have hT : ∀ k : ℕ, 1 ≤ k → Tendsto (fun t : ℝ =>
      t ^ 12 * (E t) ^ k * (Z t) ^ (k + 1)) atTop (nhds 0) :=
    fun k hk => tendsto_pow_twelfth_Epow_Zpow S R C hS k hk
  have htail : Tendsto (fun t : ℝ =>
      ∑ k ∈ Finset.Icc (1 : ℕ) 11,
        (-1 : ℝ) ^ k * (t ^ 12 * (E t) ^ k * (Z t) ^ (k + 1)))
      atTop (nhds 0) := by
    have h : Tendsto (fun t : ℝ =>
        ∑ k ∈ Finset.Icc (1 : ℕ) 11,
          (-1 : ℝ) ^ k * (t ^ 12 * (E t) ^ k * (Z t) ^ (k + 1)))
        atTop (nhds (∑ k ∈ Finset.Icc (1 : ℕ) 11, (0 : ℝ))) := by
      apply tendsto_finsetSum
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hterm := hT k hk1
      simpa using hterm.const_mul ((-1 : ℝ) ^ k)
    simpa using h
  have hEZden : ∀ t : ℝ, 1 + E t * Z t ≠ 0 := by
    intro t
    have hEpos : 0 < E t := by dsimp [E]; positivity
    have hZpos : 0 < Z t := by dsimp [Z]; positivity
    positivity
  have hden2 : Tendsto (fun t : ℝ => 1 + E t * Z t) atTop (nhds 1) := by
    have h := hden.congr' (Eventually.of_forall fun t => by rw [hE t])
    exact h
  have hfactor : Tendsto (fun t : ℝ => 1 / (1 + E t * Z t))
      atTop (nhds 1) := by
    have h := hden2.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [one_div] using h
  have hremTerm : Tendsto (fun t : ℝ =>
      t ^ 12 * (E t) ^ 12 * (Z t) ^ 13) atTop (nhds 0) :=
    hT 12 (by norm_num)
  have hrem : Tendsto (fun t : ℝ =>
      t ^ 12 * ((E t) ^ 12 * (Z t) ^ 13 / (1 + E t * Z t)))
      atTop (nhds 0) := by
    have h := hremTerm.mul hfactor
    have h' : Tendsto (fun t : ℝ =>
        (t ^ 12 * (E t) ^ 12 * (Z t) ^ 13) * (1 / (1 + E t * Z t)))
        atTop (nhds 0) := by simpa using h
    convert h' using 1
    ext t
    simp only [one_div]
    field_simp [hEZden t]
  have htotal : Tendsto (fun t : ℝ =>
      t ^ 12 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 +
        (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
        (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
        (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 +
        (C / t) ^ 11 / 39916800) +
      (∑ k ∈ Finset.Icc (1 : ℕ) 11,
        (-1 : ℝ) ^ k * (t ^ 12 * (E t) ^ k * (Z t) ^ (k + 1))) +
      t ^ 12 * ((E t) ^ 12 * (Z t) ^ 13 / (1 + E t * Z t)))
      atTop (nhds (C ^ 12 / 479001600)) := by
    have h := (hmain.add htail).add hrem
    simpa using h
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  change (t ^ 12 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 +
      (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 -
      (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 +
      (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 +
      (C / t) ^ 11 / 39916800) +
      (∑ k ∈ Finset.Icc (1 : ℕ) 11,
        (-1 : ℝ) ^ k * (t ^ 12 * (E t) ^ k * (Z t) ^ (k + 1))) +
      t ^ 12 * ((E t) ^ 12 * (Z t) ^ 13 / (1 + E t * Z t))) =
    t ^ 12 * ((1 - Real.sigmoid (X t)) / E t - 1 + C / t -
      (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 +
      (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 -
      (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 -
      (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800)
  have ht0 : t ≠ 0 := by linarith
  have hEpos : 0 < E t := by dsimp [E]; positivity
  have hZpos : 0 < Z t := by dsimp [Z]; positivity
  have hden0 : 1 + E t * Z t ≠ 0 := by positivity
  have hD := one_sub_sigmoid_eq_twelfth_sum_add_remainder (X t)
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
  have h12 : Real.exp (-12 * X t) = (E t * Z t) ^ 12 := by simpa using hexp 12
  have h13 : Real.exp (-13 * X t) = (E t * Z t) ^ 13 := by simpa using hexp 13
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hE t] at hD
  rw [hD]
  norm_num [Finset.sum_Icc_succ_top]
  field_simp [ht0, hEpos.ne', hden0]
  ring

/-! ### Curved `Par` path lift and high-point specialization -/

/-- The twelfth-order curvature rate of the defect on any two-action curved
`Par` strength path with positive slope gap. -/
theorem tendsto_curve_one_sub_law_defect_twelfth_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (P.withStrengths (u * t + p + α / t)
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
        (parCurveCoefficient P c r α δ a b / t) ^ 9 / 362880 -
        (parCurveCoefficient P c r α δ a b / t) ^ 10 / 3628800 +
        (parCurveCoefficient P c r α δ a b / t) ^ 11 / 39916800))
      atTop (nhds ((parCurveCoefficient P c r α δ a b) ^ 12 / 479001600)) := by
  have h := tendsto_curved_sigmoid_defect_twelfth_order
    (parSlopeGap P c r u v a b) (parDriftedResidual P c r p q a b)
    (parCurveCoefficient P c r α δ a b) hgap
  apply h.congr'
  filter_upwards [] with t
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]

/-- Exact twelfth-order alternating expansion of the defect on any two-action
curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_twelfth_order_expansion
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
        Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) +
        Real.exp (-13 * X) / (1 + Real.exp (-X)) := by
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_eq_twelfth_sum_add_remainder _

/-- On the explicit high-point path `β_A = t + C / t`, the normalized defect
has twelfth-order curvature coefficient `C ^ 12 / 479001600`. -/
theorem tendsto_high_law_curved_defect_twelfth_order (C : ℝ) :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (strengthPar.withStrengths (t + C / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + C / t -
        (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 +
        (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 -
        (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 -
        (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800))
      atTop (nhds (C ^ 12 / 479001600)) := by
  have h := tendsto_curved_sigmoid_defect_twelfth_order 1 0 C (by norm_num)
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1),
    mul_one, add_zero] using h

/-! ### Exact rational values at fresh rational constants -/

/-- The high-point twelfth-order rate at `C = 3` is `2187 / 1971200`. -/
theorem tendsto_high_law_curved_defect_twelfth_order_three :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (strengthPar.withStrengths (t + (3 : ℝ) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + (3 : ℝ) / t -
        ((3 : ℝ) / t) ^ 2 / 2 + ((3 : ℝ) / t) ^ 3 / 6 -
        ((3 : ℝ) / t) ^ 4 / 24 + ((3 : ℝ) / t) ^ 5 / 120 -
        ((3 : ℝ) / t) ^ 6 / 720 + ((3 : ℝ) / t) ^ 7 / 5040 -
        ((3 : ℝ) / t) ^ 8 / 40320 + ((3 : ℝ) / t) ^ 9 / 362880 -
        ((3 : ℝ) / t) ^ 10 / 3628800 + ((3 : ℝ) / t) ^ 11 / 39916800))
      atTop (nhds ((2187 : ℝ) / 1971200)) := by
  simpa only [show (3 : ℝ) ^ 12 / 479001600 =
      (2187 : ℝ) / 1971200 by norm_num]
    using tendsto_high_law_curved_defect_twelfth_order (3 : ℝ)

/-- The high-point twelfth-order rate at `C = 1 / 3` is
`1 / 254561089305600`. -/
theorem tendsto_high_law_curved_defect_twelfth_order_one_third :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (strengthPar.withStrengths
          (t + ((1 : ℝ) / 3) / t) 0).law highPoint 1 true) /
        Real.exp (-t) - 1 + ((1 : ℝ) / 3) / t -
        (((1 : ℝ) / 3) / t) ^ 2 / 2 +
        (((1 : ℝ) / 3) / t) ^ 3 / 6 -
        (((1 : ℝ) / 3) / t) ^ 4 / 24 +
        (((1 : ℝ) / 3) / t) ^ 5 / 120 -
        (((1 : ℝ) / 3) / t) ^ 6 / 720 +
        (((1 : ℝ) / 3) / t) ^ 7 / 5040 -
        (((1 : ℝ) / 3) / t) ^ 8 / 40320 +
        (((1 : ℝ) / 3) / t) ^ 9 / 362880 -
        (((1 : ℝ) / 3) / t) ^ 10 / 3628800 +
        (((1 : ℝ) / 3) / t) ^ 11 / 39916800))
      atTop (nhds ((1 : ℝ) / 254561089305600)) := by
  simpa only [show (((1 : ℝ) / 3) ^ 12) / 479001600 =
      (1 : ℝ) / 254561089305600 by norm_num]
    using tendsto_high_law_curved_defect_twelfth_order ((1 : ℝ) / 3)

/-- The high-point twelfth-order rate at `C = -2` is `4 / 467775`. -/
theorem tendsto_high_law_curved_defect_twelfth_order_neg_two :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (strengthPar.withStrengths (t + ((-2 : ℝ)) / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + ((-2 : ℝ)) / t -
        (((-2 : ℝ)) / t) ^ 2 / 2 + (((-2 : ℝ)) / t) ^ 3 / 6 -
        (((-2 : ℝ)) / t) ^ 4 / 24 + (((-2 : ℝ)) / t) ^ 5 / 120 -
        (((-2 : ℝ)) / t) ^ 6 / 720 + (((-2 : ℝ)) / t) ^ 7 / 5040 -
        (((-2 : ℝ)) / t) ^ 8 / 40320 + (((-2 : ℝ)) / t) ^ 9 / 362880 -
        (((-2 : ℝ)) / t) ^ 10 / 3628800 +
        (((-2 : ℝ)) / t) ^ 11 / 39916800))
      atTop (nhds ((4 : ℝ) / 467775)) := by
  simpa only [show ((-2 : ℝ) ^ 12) / 479001600 =
      (4 : ℝ) / 467775 by norm_num]
    using tendsto_high_law_curved_defect_twelfth_order (-2 : ℝ)

/-- The high-point twelfth-order rate at `C = 6 / 5` is
`8748 / 469970703125`. -/
theorem tendsto_high_law_curved_defect_twelfth_order_six_fifths :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - (strengthPar.withStrengths
          (t + ((6 : ℝ) / 5) / t) 0).law highPoint 1 true) /
        Real.exp (-t) - 1 + ((6 : ℝ) / 5) / t -
        (((6 : ℝ) / 5) / t) ^ 2 / 2 +
        (((6 : ℝ) / 5) / t) ^ 3 / 6 -
        (((6 : ℝ) / 5) / t) ^ 4 / 24 +
        (((6 : ℝ) / 5) / t) ^ 5 / 120 -
        (((6 : ℝ) / 5) / t) ^ 6 / 720 +
        (((6 : ℝ) / 5) / t) ^ 7 / 5040 -
        (((6 : ℝ) / 5) / t) ^ 8 / 40320 +
        (((6 : ℝ) / 5) / t) ^ 9 / 362880 -
        (((6 : ℝ) / 5) / t) ^ 10 / 3628800 +
        (((6 : ℝ) / 5) / t) ^ 11 / 39916800))
      atTop (nhds ((8748 : ℝ) / 469970703125)) := by
  simpa only [show (((6 : ℝ) / 5) ^ 12) / 479001600 =
      (8748 : ℝ) / 469970703125 by norm_num]
    using tendsto_high_law_curved_defect_twelfth_order ((6 : ℝ) / 5)

/-- The curved scalar twelfth-order rate at `S = 7`, `R = 3`, `C = 2` is
`4 / 467775`. -/
theorem tendsto_curved_sigmoid_defect_twelfth_order_seven_three_two :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - Real.sigmoid (t * 7 + 3 + (2 : ℝ) / t)) /
        Real.exp (-(t * 7 + 3)) - 1 + (2 : ℝ) / t -
        ((2 : ℝ) / t) ^ 2 / 2 + ((2 : ℝ) / t) ^ 3 / 6 -
        ((2 : ℝ) / t) ^ 4 / 24 + ((2 : ℝ) / t) ^ 5 / 120 -
        ((2 : ℝ) / t) ^ 6 / 720 + ((2 : ℝ) / t) ^ 7 / 5040 -
        ((2 : ℝ) / t) ^ 8 / 40320 + ((2 : ℝ) / t) ^ 9 / 362880 -
        ((2 : ℝ) / t) ^ 10 / 3628800 + ((2 : ℝ) / t) ^ 11 / 39916800))
      atTop (nhds ((4 : ℝ) / 467775)) := by
  simpa only [show (2 : ℝ) ^ 12 / 479001600 =
      (4 : ℝ) / 467775 by norm_num]
    using tendsto_curved_sigmoid_defect_twelfth_order 7 3 2 (by norm_num)

/-- The curved scalar twelfth-order rate at `S = 2`, `R = 5`, `C = 3 / 2`
is `2187 / 8074035200`. -/
theorem tendsto_curved_sigmoid_defect_twelfth_order_two_five_three_halves :
    Tendsto (fun t : ℝ =>
      t ^ 12 * ((1 - Real.sigmoid (t * 2 + 5 + ((3 : ℝ) / 2) / t)) /
        Real.exp (-(t * 2 + 5)) - 1 + ((3 : ℝ) / 2) / t -
        (((3 : ℝ) / 2) / t) ^ 2 / 2 +
        (((3 : ℝ) / 2) / t) ^ 3 / 6 -
        (((3 : ℝ) / 2) / t) ^ 4 / 24 +
        (((3 : ℝ) / 2) / t) ^ 5 / 120 -
        (((3 : ℝ) / 2) / t) ^ 6 / 720 +
        (((3 : ℝ) / 2) / t) ^ 7 / 5040 -
        (((3 : ℝ) / 2) / t) ^ 8 / 40320 +
        (((3 : ℝ) / 2) / t) ^ 9 / 362880 -
        (((3 : ℝ) / 2) / t) ^ 10 / 3628800 +
        (((3 : ℝ) / 2) / t) ^ 11 / 39916800))
      atTop (nhds ((2187 : ℝ) / 8074035200)) := by
  simpa only [show (((3 : ℝ) / 2) ^ 12) / 479001600 =
      (2187 : ℝ) / 8074035200 by norm_num]
    using tendsto_curved_sigmoid_defect_twelfth_order 2 5 ((3 : ℝ) / 2)
      (by norm_num)

/-! ### Twelfth-order two-sided bounds on curved paths -/

/-- Twelfth-order two-sided exponential bounds for the defect on any
two-action curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_twelfth_order_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ t : ℝ) :
    let X := t * parSlopeGap P c r u v a b +
      parDriftedResidual P c r p q a b +
      parCurveCoefficient P c r α δ a b / t
    Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) -
        Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) +
        Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) -
        Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) ≤
      1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ∧
    1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ≤
      Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) -
        Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) +
        Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) -
        Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) +
        Real.exp (-13 * X) := by
  dsimp only
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_twelfth_order_bounds _

end SafeAgents.Constrained.ParCurvedTwelfthOrderRates
