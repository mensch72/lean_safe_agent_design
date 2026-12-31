import Trial.Power.OwnReference.ParCurvedSixteenthOrderRates

/-!
# Seventeenth-order defect rates along curved two-action `Par` paths

For a curved gap `x t = t * S + R + C / t` with `S > 0`, the normalized
defect `1 - sigmoid (x t)` divided by `exp (-(t * S + R))` has curvature
coefficients `-C`, `C ^ 2 / 2`, ..., `-C ^ 17 / 355687428096000` in orders
one through seventeen.  This file proves the septendecic exponential Taylor
remainder bound, the seventeenth-order limit for the scalar sigmoid, its lift
to an arbitrary two-action constrained-family path with positive slope gap and
its specialization to the explicit high-point path.  It also records the exact
seventeenth-order alternating expansion, the corresponding two-sided bounds,
fresh exact rational values along mixed scalar constants, and two-sided path
bounds.
-/

namespace SafeAgents.Constrained.ParCurvedSeventeenthOrderRates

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

/-! ### Scalar septendecic exponential expansion -/

/-- Explicit quantitative septendecic exponential Taylor bound:
for `t ≥ max 1 (2 * |a|)`, the seventeenth-order tail of `exp (a / t)`
after degree sixteen is at most
`(19 / 115242726703104000) * |a| ^ 18 / t`. -/
theorem mul_pow17_exp_div_taylor_error_bound (a : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      ‖t ^ 17 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000) -
          a ^ 17 / 355687428096000‖ ≤
        ((19 : ℝ) / 115242726703104000) * |a| ^ 18 / t := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a|))] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * |a| ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hx : |a / t| ≤ 1 := by
    rw [abs_div, abs_of_pos htpos, div_le_one htpos]
    linarith [abs_nonneg a]
  have hb := Real.exp_bound (x := a / t) hx (n := 18) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 18, (a / t) ^ m / (m.factorial : ℝ)) =
      1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 + (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 + (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 + (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800 + (a / t) ^ 11 / 39916800 + (a / t) ^ 12 / 479001600 + (a / t) ^ 13 / 6227020800 + (a / t) ^ 14 / 87178291200 + (a / t) ^ 15 / 1307674368000 + (a / t) ^ 16 / 20922789888000 + (a / t) ^ 17 / 355687428096000 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at hb
  have harg : Real.exp (a / t) -
      (1 + a / t + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 + (a / t) ^ 4 / 24 + (a / t) ^ 5 / 120 + (a / t) ^ 6 / 720 + (a / t) ^ 7 / 5040 + (a / t) ^ 8 / 40320 + (a / t) ^ 9 / 362880 + (a / t) ^ 10 / 3628800 + (a / t) ^ 11 / 39916800 + (a / t) ^ 12 / 479001600 + (a / t) ^ 13 / 6227020800 + (a / t) ^ 14 / 87178291200 + (a / t) ^ 15 / 1307674368000 + (a / t) ^ 16 / 20922789888000 + (a / t) ^ 17 / 355687428096000) =
      Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000 - (a / t) ^ 17 / 355687428096000 := by ring
  rw [harg] at hb
  have hb' : |Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000 - (a / t) ^ 17 / 355687428096000| ≤
      ((19 : ℝ) / 115242726703104000) * |a / t| ^ 18 := by
    refine hb.trans ?_
    have hcoef : ((Nat.succ 18 : ℕ) : ℝ) /
        (((Nat.factorial 18 : ℕ) : ℝ) * ((18 : ℕ) : ℝ)) =
        ((19 : ℝ) / 115242726703104000) := by
      norm_num
    rw [hcoef]
    exact le_of_eq (mul_comm _ _)
  have hrewrite :
      t ^ 17 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000) -
          a ^ 17 / 355687428096000 =
        t ^ 17 * (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000 - (a / t) ^ 17 / 355687428096000) := by
    field_simp [htpos.ne']
  rw [hrewrite, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < t ^ 17)]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ t ^ 17)).trans_eq ?_
  rw [abs_div, abs_of_pos htpos]
  field_simp [htpos.ne']

/-- Seventeenth-order exponential expansion along `t → ∞`:
`t ^ 17 * (exp (a / t) - 1 - a / t - ... - (a / t) ^ 16 / 20922789888000)
  → a ^ 17 / 355687428096000`. -/
theorem tendsto_mul_pow17_exp_div_seventeenth_order (a : ℝ) :
    Tendsto (fun t : ℝ => t ^ 17 *
      (Real.exp (a / t) - 1 - a / t - (a / t) ^ 2 / 2 - (a / t) ^ 3 / 6 - (a / t) ^ 4 / 24 - (a / t) ^ 5 / 120 - (a / t) ^ 6 / 720 - (a / t) ^ 7 / 5040 - (a / t) ^ 8 / 40320 - (a / t) ^ 9 / 362880 - (a / t) ^ 10 / 3628800 - (a / t) ^ 11 / 39916800 - (a / t) ^ 12 / 479001600 - (a / t) ^ 13 / 6227020800 - (a / t) ^ 14 / 87178291200 - (a / t) ^ 15 / 1307674368000 - (a / t) ^ 16 / 20922789888000))
      atTop (nhds (a ^ 17 / 355687428096000)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound := mul_pow17_exp_div_taylor_error_bound a
  have hlim : Tendsto (fun t : ℝ => ((19 : ℝ) / 115242726703104000) * |a| ^ 18 / t)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hlim

/-! ### Exact seventeenth-order alternating expansion and bounds -/

/-- Exact seventeenth-order expansion of the sigmoid defect with its signed
eighteenth-order remainder. -/
theorem one_sub_sigmoid_eq_seventeenth_sum_add_remainder (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) + Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) - Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) + Real.exp (-13 * x) - Real.exp (-14 * x) + Real.exp (-15 * x) - Real.exp (-16 * x) + Real.exp (-17 * x) - Real.exp (-18 * x) / (1 + Real.exp (-x)) := by
  have h := SafeAgents.Constrained.ParCurvedSixteenthOrderRates.one_sub_sigmoid_eq_sixteenth_sum_add_remainder x
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hmul : Real.exp (-17 * x) * Real.exp (-x) = Real.exp (-18 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (-17 * x) / (1 + Real.exp (-x)) =
      Real.exp (-17 * x) - Real.exp (-18 * x) / (1 + Real.exp (-x)) := by
    field_simp [hden]
    ring_nf at hmul ⊢
    rw [hmul]
    ring
  rw [h, hsub]
  ring

/-- Seventeenth-order two-sided bounds for the sigmoid defect. -/
theorem one_sub_sigmoid_seventeenth_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) + Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) - Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) + Real.exp (-13 * x) - Real.exp (-14 * x) + Real.exp (-15 * x) - Real.exp (-16 * x) + Real.exp (-17 * x) - Real.exp (-18 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) + Real.exp (-5 * x) - Real.exp (-6 * x) + Real.exp (-7 * x) - Real.exp (-8 * x) + Real.exp (-9 * x) - Real.exp (-10 * x) + Real.exp (-11 * x) - Real.exp (-12 * x) + Real.exp (-13 * x) - Real.exp (-14 * x) + Real.exp (-15 * x) - Real.exp (-16 * x) + Real.exp (-17 * x) := by
  rw [one_sub_sigmoid_eq_seventeenth_sum_add_remainder]
  have h18 : 0 < Real.exp (-18 * x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-x) := by positivity
  have hrle : Real.exp (-18 * x) / (1 + Real.exp (-x)) ≤ Real.exp (-18 * x) := by
    rw [div_le_iff₀ hden]
    nlinarith [h18, Real.exp_pos (-x)]
  have hrnonneg : 0 ≤ Real.exp (-18 * x) / (1 + Real.exp (-x)) :=
    (div_pos h18 hden).le
  constructor <;> linarith

/-! ### Seventeenth-order curved sigmoid defect rate -/

private lemma tendsto_pow_seventeenth_Epow_Zpow
    (S R C : ℝ) (hS : 0 < S) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ =>
      t ^ 17 * (Real.exp (-(t * S + R))) ^ k *
        (Real.exp (-(C / t))) ^ (k + 1)) atTop (nhds 0) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := tendsto_pow_mul_exp_neg_curve
    ((k : ℝ) * S) ((k : ℝ) * R) (((k + 1 : ℕ) : ℝ) * C)
    (mul_pos hkpos hS) 17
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

/-- The exact seventeenth-order curvature rate of the normalized sigmoid defect:
along `x t = t * S + R + C / t` with `S > 0`, the normalized defect after
subtracting through the sexdecic term tends to `-C ^ 17 / 355687428096000`. -/
theorem tendsto_curved_sigmoid_defect_seventeenth_order
    (S R C : ℝ) (hS : 0 < S) :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - Real.sigmoid (t * S + R + C / t)) /
        Real.exp (-(t * S + R)) - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000))
      atTop (nhds (-(C ^ 17) / 355687428096000)) := by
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
      t ^ 17 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000))
      atTop (nhds (-(C ^ 17) / 355687428096000)) := by
    have h := tendsto_mul_pow17_exp_div_seventeenth_order (-C)
    have hEq : (fun t : ℝ =>
        t ^ 17 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000)) =
        (fun t : ℝ => t ^ 17 * (Real.exp ((-C) / t) - 1 - (-C) / t - ((-C) / t) ^ 2 / 2 - ((-C) / t) ^ 3 / 6 - ((-C) / t) ^ 4 / 24 - ((-C) / t) ^ 5 / 120 - ((-C) / t) ^ 6 / 720 - ((-C) / t) ^ 7 / 5040 - ((-C) / t) ^ 8 / 40320 - ((-C) / t) ^ 9 / 362880 - ((-C) / t) ^ 10 / 3628800 - ((-C) / t) ^ 11 / 39916800 - ((-C) / t) ^ 12 / 479001600 - ((-C) / t) ^ 13 / 6227020800 - ((-C) / t) ^ 14 / 87178291200 - ((-C) / t) ^ 15 / 1307674368000 - ((-C) / t) ^ 16 / 20922789888000)) := by
      funext t
      dsimp [Z]
      rw [show -(C / t) = (-C) / t by ring]
      ring
    rw [hEq]
    simpa only [show (-C) ^ 17 / 355687428096000 = -(C ^ 17) / 355687428096000 by ring] using h
  have hT : ∀ k : ℕ, 1 ≤ k → Tendsto (fun t : ℝ =>
      t ^ 17 * (E t) ^ k * (Z t) ^ (k + 1)) atTop (nhds 0) :=
    fun k hk => tendsto_pow_seventeenth_Epow_Zpow S R C hS k hk
  have htail : Tendsto (fun t : ℝ =>
      ∑ k ∈ Finset.Icc (1 : ℕ) 16,
        (-1 : ℝ) ^ k * (t ^ 17 * (E t) ^ k * (Z t) ^ (k + 1)))
      atTop (nhds 0) := by
    have h : Tendsto (fun t : ℝ =>
        ∑ k ∈ Finset.Icc (1 : ℕ) 16,
          (-1 : ℝ) ^ k * (t ^ 17 * (E t) ^ k * (Z t) ^ (k + 1)))
        atTop (nhds (∑ k ∈ Finset.Icc (1 : ℕ) 16, (0 : ℝ))) := by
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
      t ^ 17 * (E t) ^ 17 * (Z t) ^ 18) atTop (nhds 0) :=
    hT 17 (by norm_num)
  have hrem : Tendsto (fun t : ℝ =>
      t ^ 17 * (-((E t) ^ 17 * (Z t) ^ 18 / (1 + E t * Z t))))
      atTop (nhds 0) := by
    have h := hremTerm.mul hfactor
    have h' : Tendsto (fun t : ℝ =>
        (t ^ 17 * (E t) ^ 17 * (Z t) ^ 18) * (1 / (1 + E t * Z t)))
        atTop (nhds 0) := by simpa using h
    have h'' : Tendsto (fun t : ℝ =>
        -((t ^ 17 * (E t) ^ 17 * (Z t) ^ 18) * (1 / (1 + E t * Z t))))
        atTop (nhds 0) := by simpa using h'.neg
    convert h'' using 1
    ext t
    simp only [one_div]
    field_simp [hEZden t]
  have htotal : Tendsto (fun t : ℝ =>
      t ^ 17 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000) +
      (∑ k ∈ Finset.Icc (1 : ℕ) 16,
        (-1 : ℝ) ^ k * (t ^ 17 * (E t) ^ k * (Z t) ^ (k + 1))) +
      t ^ 17 * (-((E t) ^ 17 * (Z t) ^ 18 / (1 + E t * Z t))))
      atTop (nhds (-(C ^ 17) / 355687428096000)) := by
    have h := (hmain.add htail).add hrem
    simpa using h
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  change (t ^ 17 * (Z t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000) +
      (∑ k ∈ Finset.Icc (1 : ℕ) 16,
        (-1 : ℝ) ^ k * (t ^ 17 * (E t) ^ k * (Z t) ^ (k + 1))) +
      t ^ 17 * (-((E t) ^ 17 * (Z t) ^ 18 / (1 + E t * Z t)))) =
    t ^ 17 * ((1 - Real.sigmoid (X t)) / E t - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000)
  have ht0 : t ≠ 0 := by linarith
  have hEpos : 0 < E t := by dsimp [E]; positivity
  have hZpos : 0 < Z t := by dsimp [Z]; positivity
  have hden0 : 1 + E t * Z t ≠ 0 := by positivity
  have hD := one_sub_sigmoid_eq_seventeenth_sum_add_remainder (X t)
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
  have h14 : Real.exp (-14 * X t) = (E t * Z t) ^ 14 := by simpa using hexp 14
  have h15 : Real.exp (-15 * X t) = (E t * Z t) ^ 15 := by simpa using hexp 15
  have h16 : Real.exp (-16 * X t) = (E t * Z t) ^ 16 := by simpa using hexp 16
  have h17 : Real.exp (-17 * X t) = (E t * Z t) ^ 17 := by simpa using hexp 17
  have h18 : Real.exp (-18 * X t) = (E t * Z t) ^ 18 := by simpa using hexp 18
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hE t] at hD
  rw [hD]
  norm_num [Finset.sum_Icc_succ_top]
  field_simp [ht0, hEpos.ne', hden0]
  ring

/-! ### Curved `Par` path lift and high-point specialization -/

/-- The seventeenth-order curvature rate of the defect on any two-action curved
`Par` strength path with positive slope gap. -/
theorem tendsto_curve_one_sub_law_defect_seventeenth_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ : ℝ)
    (hgap : 0 < parSlopeGap P c r u v a b) :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a) /
        Real.exp (-(t * parSlopeGap P c r u v a b +
          parDriftedResidual P c r p q a b)) - 1 + parCurveCoefficient P c r α δ a b / t - (parCurveCoefficient P c r α δ a b / t) ^ 2 / 2 + (parCurveCoefficient P c r α δ a b / t) ^ 3 / 6 - (parCurveCoefficient P c r α δ a b / t) ^ 4 / 24 + (parCurveCoefficient P c r α δ a b / t) ^ 5 / 120 - (parCurveCoefficient P c r α δ a b / t) ^ 6 / 720 + (parCurveCoefficient P c r α δ a b / t) ^ 7 / 5040 - (parCurveCoefficient P c r α δ a b / t) ^ 8 / 40320 + (parCurveCoefficient P c r α δ a b / t) ^ 9 / 362880 - (parCurveCoefficient P c r α δ a b / t) ^ 10 / 3628800 + (parCurveCoefficient P c r α δ a b / t) ^ 11 / 39916800 - (parCurveCoefficient P c r α δ a b / t) ^ 12 / 479001600 + (parCurveCoefficient P c r α δ a b / t) ^ 13 / 6227020800 - (parCurveCoefficient P c r α δ a b / t) ^ 14 / 87178291200 + (parCurveCoefficient P c r α δ a b / t) ^ 15 / 1307674368000 - (parCurveCoefficient P c r α δ a b / t) ^ 16 / 20922789888000))
      atTop (nhds (-(parCurveCoefficient P c r α δ a b) ^ 17 / 355687428096000)) := by
  have h := tendsto_curved_sigmoid_defect_seventeenth_order
    (parSlopeGap P c r u v a b) (parDriftedResidual P c r p q a b)
    (parCurveCoefficient P c r α δ a b) hgap
  apply h.congr'
  filter_upwards [] with t
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]

/-- Exact seventeenth-order alternating expansion of the defect on any two-action
curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_seventeenth_order_expansion
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ t : ℝ) :
    1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a =
      let X := t * parSlopeGap P c r u v a b +
        parDriftedResidual P c r p q a b +
        parCurveCoefficient P c r α δ a b / t
      Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) - Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) + Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) - Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) + Real.exp (-13 * X) - Real.exp (-14 * X) + Real.exp (-15 * X) - Real.exp (-16 * X) + Real.exp (-17 * X) - Real.exp (-18 * X) / (1 + Real.exp (-X)) := by
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_eq_seventeenth_sum_add_remainder _

/-- On the explicit high-point path `β_A = t + C / t`, the normalized defect
has seventeenth-order curvature coefficient `-C ^ 17 / 355687428096000`. -/
theorem tendsto_high_law_curved_defect_seventeenth_order (C : ℝ) :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - (strengthPar.withStrengths (t + C / t) 0).law
        highPoint 1 true) / Real.exp (-t) - 1 + C / t - (C / t) ^ 2 / 2 + (C / t) ^ 3 / 6 - (C / t) ^ 4 / 24 + (C / t) ^ 5 / 120 - (C / t) ^ 6 / 720 + (C / t) ^ 7 / 5040 - (C / t) ^ 8 / 40320 + (C / t) ^ 9 / 362880 - (C / t) ^ 10 / 3628800 + (C / t) ^ 11 / 39916800 - (C / t) ^ 12 / 479001600 + (C / t) ^ 13 / 6227020800 - (C / t) ^ 14 / 87178291200 + (C / t) ^ 15 / 1307674368000 - (C / t) ^ 16 / 20922789888000))
      atTop (nhds (-(C ^ 17) / 355687428096000)) := by
  have h := tendsto_curved_sigmoid_defect_seventeenth_order 1 0 C (by norm_num)
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1),
    mul_one, add_zero] using h

/-! ### Fresh exact rational values -/

/-- The high-point seventeenth-order rate at `C = three fifths` is
`-177147/372246875000000000000000`. -/
theorem tendsto_high_law_curved_defect_seventeenth_order_three_fifths :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - (strengthPar.withStrengths
          (t + ((3 : ℝ) / 5) / t) 0).law highPoint 1 true) /
        Real.exp (-t) - 1 + ((3 : ℝ) / 5) / t - (((3 : ℝ) / 5) / t) ^ 2 / 2 + (((3 : ℝ) / 5) / t) ^ 3 / 6 - (((3 : ℝ) / 5) / t) ^ 4 / 24 + (((3 : ℝ) / 5) / t) ^ 5 / 120 - (((3 : ℝ) / 5) / t) ^ 6 / 720 + (((3 : ℝ) / 5) / t) ^ 7 / 5040 - (((3 : ℝ) / 5) / t) ^ 8 / 40320 + (((3 : ℝ) / 5) / t) ^ 9 / 362880 - (((3 : ℝ) / 5) / t) ^ 10 / 3628800 + (((3 : ℝ) / 5) / t) ^ 11 / 39916800 - (((3 : ℝ) / 5) / t) ^ 12 / 479001600 + (((3 : ℝ) / 5) / t) ^ 13 / 6227020800 - (((3 : ℝ) / 5) / t) ^ 14 / 87178291200 + (((3 : ℝ) / 5) / t) ^ 15 / 1307674368000 - (((3 : ℝ) / 5) / t) ^ 16 / 20922789888000))
      atTop (nhds (-(177147 : ℝ) / 372246875000000000000000)) := by
  simpa only [show -(((3 : ℝ) / 5) ^ 17) / 355687428096000 =
      -(177147 : ℝ) / 372246875000000000000000 by norm_num]
    using tendsto_high_law_curved_defect_seventeenth_order (((3 : ℝ) / 5))

/-- The high-point seventeenth-order rate at `C = neg seven thirds` is
`4747561509943/937419029415677952000`. -/
theorem tendsto_high_law_curved_defect_seventeenth_order_neg_seven_thirds :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - (strengthPar.withStrengths
          (t + ((-7 : ℝ) / 3) / t) 0).law highPoint 1 true) /
        Real.exp (-t) - 1 + ((-7 : ℝ) / 3) / t - (((-7 : ℝ) / 3) / t) ^ 2 / 2 + (((-7 : ℝ) / 3) / t) ^ 3 / 6 - (((-7 : ℝ) / 3) / t) ^ 4 / 24 + (((-7 : ℝ) / 3) / t) ^ 5 / 120 - (((-7 : ℝ) / 3) / t) ^ 6 / 720 + (((-7 : ℝ) / 3) / t) ^ 7 / 5040 - (((-7 : ℝ) / 3) / t) ^ 8 / 40320 + (((-7 : ℝ) / 3) / t) ^ 9 / 362880 - (((-7 : ℝ) / 3) / t) ^ 10 / 3628800 + (((-7 : ℝ) / 3) / t) ^ 11 / 39916800 - (((-7 : ℝ) / 3) / t) ^ 12 / 479001600 + (((-7 : ℝ) / 3) / t) ^ 13 / 6227020800 - (((-7 : ℝ) / 3) / t) ^ 14 / 87178291200 + (((-7 : ℝ) / 3) / t) ^ 15 / 1307674368000 - (((-7 : ℝ) / 3) / t) ^ 16 / 20922789888000))
      atTop (nhds ((4747561509943 : ℝ) / 937419029415677952000)) := by
  simpa only [show -(((-7 : ℝ) / 3) ^ 17) / 355687428096000 =
      (4747561509943 : ℝ) / 937419029415677952000 by norm_num]
    using tendsto_high_law_curved_defect_seventeenth_order (((-7 : ℝ) / 3))

/-- The high-point seventeenth-order rate at `C = nine eighths` is
`-22876792454961/1098678853658104039473152000`. -/
theorem tendsto_high_law_curved_defect_seventeenth_order_nine_eighths :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - (strengthPar.withStrengths
          (t + ((9 : ℝ) / 8) / t) 0).law highPoint 1 true) /
        Real.exp (-t) - 1 + ((9 : ℝ) / 8) / t - (((9 : ℝ) / 8) / t) ^ 2 / 2 + (((9 : ℝ) / 8) / t) ^ 3 / 6 - (((9 : ℝ) / 8) / t) ^ 4 / 24 + (((9 : ℝ) / 8) / t) ^ 5 / 120 - (((9 : ℝ) / 8) / t) ^ 6 / 720 + (((9 : ℝ) / 8) / t) ^ 7 / 5040 - (((9 : ℝ) / 8) / t) ^ 8 / 40320 + (((9 : ℝ) / 8) / t) ^ 9 / 362880 - (((9 : ℝ) / 8) / t) ^ 10 / 3628800 + (((9 : ℝ) / 8) / t) ^ 11 / 39916800 - (((9 : ℝ) / 8) / t) ^ 12 / 479001600 + (((9 : ℝ) / 8) / t) ^ 13 / 6227020800 - (((9 : ℝ) / 8) / t) ^ 14 / 87178291200 + (((9 : ℝ) / 8) / t) ^ 15 / 1307674368000 - (((9 : ℝ) / 8) / t) ^ 16 / 20922789888000))
      atTop (nhds (-(22876792454961 : ℝ) / 1098678853658104039473152000)) := by
  simpa only [show -(((9 : ℝ) / 8) ^ 17) / 355687428096000 =
      -(22876792454961 : ℝ) / 1098678853658104039473152000 by norm_num]
    using tendsto_high_law_curved_defect_seventeenth_order (((9 : ℝ) / 8))

/-- The curved scalar seventeenth-order rate at `S = 7`, `R = 5`, `C = 3/5`
is `-177147/372246875000000000000000`. -/
theorem tendsto_curved_sigmoid_defect_seventeenth_order_seven_five_three_fifths :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - Real.sigmoid (t * 7 + 5 + ((3 : ℝ) / 5) / t)) /
        Real.exp (-(t * 7 + 5)) - 1 + ((3 : ℝ) / 5) / t - (((3 : ℝ) / 5) / t) ^ 2 / 2 + (((3 : ℝ) / 5) / t) ^ 3 / 6 - (((3 : ℝ) / 5) / t) ^ 4 / 24 + (((3 : ℝ) / 5) / t) ^ 5 / 120 - (((3 : ℝ) / 5) / t) ^ 6 / 720 + (((3 : ℝ) / 5) / t) ^ 7 / 5040 - (((3 : ℝ) / 5) / t) ^ 8 / 40320 + (((3 : ℝ) / 5) / t) ^ 9 / 362880 - (((3 : ℝ) / 5) / t) ^ 10 / 3628800 + (((3 : ℝ) / 5) / t) ^ 11 / 39916800 - (((3 : ℝ) / 5) / t) ^ 12 / 479001600 + (((3 : ℝ) / 5) / t) ^ 13 / 6227020800 - (((3 : ℝ) / 5) / t) ^ 14 / 87178291200 + (((3 : ℝ) / 5) / t) ^ 15 / 1307674368000 - (((3 : ℝ) / 5) / t) ^ 16 / 20922789888000))
      atTop (nhds (-(177147 : ℝ) / 372246875000000000000000)) := by
  simpa only [show -(((3 : ℝ) / 5) ^ 17) / 355687428096000 =
      -(177147 : ℝ) / 372246875000000000000000 by norm_num]
    using tendsto_curved_sigmoid_defect_seventeenth_order 7 5 (((3 : ℝ) / 5))
      (by norm_num)

/-- The curved scalar seventeenth-order rate at `S = 12`, `R = (-9)`, `C = -7/3`
is `4747561509943/937419029415677952000`. -/
theorem tendsto_curved_sigmoid_defect_seventeenth_order_twelve_neg_nine_neg_seven_thirds :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - Real.sigmoid (t * 12 + (-9) + ((-7 : ℝ) / 3) / t)) /
        Real.exp (-(t * 12 + (-9))) - 1 + ((-7 : ℝ) / 3) / t - (((-7 : ℝ) / 3) / t) ^ 2 / 2 + (((-7 : ℝ) / 3) / t) ^ 3 / 6 - (((-7 : ℝ) / 3) / t) ^ 4 / 24 + (((-7 : ℝ) / 3) / t) ^ 5 / 120 - (((-7 : ℝ) / 3) / t) ^ 6 / 720 + (((-7 : ℝ) / 3) / t) ^ 7 / 5040 - (((-7 : ℝ) / 3) / t) ^ 8 / 40320 + (((-7 : ℝ) / 3) / t) ^ 9 / 362880 - (((-7 : ℝ) / 3) / t) ^ 10 / 3628800 + (((-7 : ℝ) / 3) / t) ^ 11 / 39916800 - (((-7 : ℝ) / 3) / t) ^ 12 / 479001600 + (((-7 : ℝ) / 3) / t) ^ 13 / 6227020800 - (((-7 : ℝ) / 3) / t) ^ 14 / 87178291200 + (((-7 : ℝ) / 3) / t) ^ 15 / 1307674368000 - (((-7 : ℝ) / 3) / t) ^ 16 / 20922789888000))
      atTop (nhds ((4747561509943 : ℝ) / 937419029415677952000)) := by
  simpa only [show -(((-7 : ℝ) / 3) ^ 17) / 355687428096000 =
      (4747561509943 : ℝ) / 937419029415677952000 by norm_num]
    using tendsto_curved_sigmoid_defect_seventeenth_order 12 (-9) (((-7 : ℝ) / 3))
      (by norm_num)

/-- The curved scalar seventeenth-order rate at `S = 15`, `R = 3`, `C = 9/8`
is `-22876792454961/1098678853658104039473152000`. -/
theorem tendsto_curved_sigmoid_defect_seventeenth_order_fifteen_three_nine_eighths :
    Tendsto (fun t : ℝ =>
      t ^ 17 * ((1 - Real.sigmoid (t * 15 + 3 + ((9 : ℝ) / 8) / t)) /
        Real.exp (-(t * 15 + 3)) - 1 + ((9 : ℝ) / 8) / t - (((9 : ℝ) / 8) / t) ^ 2 / 2 + (((9 : ℝ) / 8) / t) ^ 3 / 6 - (((9 : ℝ) / 8) / t) ^ 4 / 24 + (((9 : ℝ) / 8) / t) ^ 5 / 120 - (((9 : ℝ) / 8) / t) ^ 6 / 720 + (((9 : ℝ) / 8) / t) ^ 7 / 5040 - (((9 : ℝ) / 8) / t) ^ 8 / 40320 + (((9 : ℝ) / 8) / t) ^ 9 / 362880 - (((9 : ℝ) / 8) / t) ^ 10 / 3628800 + (((9 : ℝ) / 8) / t) ^ 11 / 39916800 - (((9 : ℝ) / 8) / t) ^ 12 / 479001600 + (((9 : ℝ) / 8) / t) ^ 13 / 6227020800 - (((9 : ℝ) / 8) / t) ^ 14 / 87178291200 + (((9 : ℝ) / 8) / t) ^ 15 / 1307674368000 - (((9 : ℝ) / 8) / t) ^ 16 / 20922789888000))
      atTop (nhds (-(22876792454961 : ℝ) / 1098678853658104039473152000)) := by
  simpa only [show -(((9 : ℝ) / 8) ^ 17) / 355687428096000 =
      -(22876792454961 : ℝ) / 1098678853658104039473152000 by norm_num]
    using tendsto_curved_sigmoid_defect_seventeenth_order 15 3 (((9 : ℝ) / 8))
      (by norm_num)

/-! ### Seventeenth-order two-sided bounds on curved paths -/

/-- Seventeenth-order two-sided exponential bounds for the defect on any
two-action curved `Par` strength path. -/
theorem one_sub_law_withStrengths_curve_seventeenth_order_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v p q α δ t : ℝ) :
    let X := t * parSlopeGap P c r u v a b +
      parDriftedResidual P c r p q a b +
      parCurveCoefficient P c r α δ a b / t
    Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) - Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) + Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) - Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) + Real.exp (-13 * X) - Real.exp (-14 * X) + Real.exp (-15 * X) - Real.exp (-16 * X) + Real.exp (-17 * X) - Real.exp (-18 * X) ≤
      1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ∧
    1 - (P.withStrengths (u * t + p + α / t)
          (v * t + q + δ / t)).law c r a ≤
      Real.exp (-X) - Real.exp (-2 * X) + Real.exp (-3 * X) - Real.exp (-4 * X) + Real.exp (-5 * X) - Real.exp (-6 * X) + Real.exp (-7 * X) - Real.exp (-8 * X) + Real.exp (-9 * X) - Real.exp (-10 * X) + Real.exp (-11 * X) - Real.exp (-12 * X) + Real.exp (-13 * X) - Real.exp (-14 * X) + Real.exp (-15 * X) - Real.exp (-16 * X) + Real.exp (-17 * X) := by
  dsimp only
  rw [law_withStrengths_curve_eq_sigmoid_affine
    P hbeta hab hm r u v p q α δ t]
  exact one_sub_sigmoid_seventeenth_order_bounds _

end SafeAgents.Constrained.ParCurvedSeventeenthOrderRates
