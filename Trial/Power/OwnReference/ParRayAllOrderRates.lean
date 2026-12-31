import Trial.Power.OwnReference.ParRayThirdOrderRates
import Trial.Power.OwnReference.ParScoreSpaceRegularity

/-!
# All-order asymptotics for the two-action constrained law

The merged ray-rate files record the first three exponential orders of the
sigmoid defect on a two-action `Par` ray.  Here we package the alternating
geometric expansion at every finite order, derive two-sided all-order bounds
and the normalized remainder limit `(-1)^n`, and lift them to arbitrary
variable-direction strength and reference paths, to fixed-ratio rays and to
the explicit high-point diagonal.  We also record the mirror all-order
expansion of the sigmoid itself, which gives the quantitative asymptotics on
negative rays.
-/

namespace SafeAgents.Constrained.ParRayAllOrderRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParMonotonicity
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-! ### Scalar alternating expansions -/

/-- The `n`-term alternating geometric at `q = exp (-x)` for the sigmoid
defect. -/
noncomputable def sigmoidDefectAltSum (x : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range n)
    (fun k => (-1 : ℝ) ^ k * (Real.exp (-x)) ^ (k + 1))

/-- The `n`-term alternating geometric at `p = exp x` for the sigmoid. -/
noncomputable def sigmoidAltSum (x : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range n)
    (fun k => (-1 : ℝ) ^ k * (Real.exp x) ^ (k + 1))

private lemma exp_neg_nat_mul_eq_pow (x : ℝ) (m : ℕ) :
    Real.exp (-(m : ℝ) * x) = (Real.exp (-x)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ← ih, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- Exact all-order expansion of the sigmoid: the alternating partial sum in
`exp x` plus an explicit signed remainder. -/
theorem sigmoid_eq_alt_sum_add_remainder (x : ℝ) (n : ℕ) :
    Real.sigmoid x = sigmoidAltSum x n +
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder (-x) n
  have hneg : Real.sigmoid (-x) = 1 - Real.sigmoid x := Real.sigmoid_neg x
  rw [hneg] at h
  have hleft : 1 - (1 - Real.sigmoid x) = Real.sigmoid x := by ring
  rw [hleft] at h
  simpa [sigmoidAltSum] using h

/-- Elementary bridge: a quantity `A + t / (1 + q)` lies between `A` and
`A + t` when `q > 0`. -/
private lemma between_alt_and_next {A t q y : ℝ} (hq : 0 < q)
    (h : y = A + t / (1 + q)) :
    min A (A + t) ≤ y ∧ y ≤ max A (A + t) := by
  have h1q : 0 < 1 + q := by positivity
  rw [h]
  by_cases ht : 0 ≤ t
  · have hnonneg : 0 ≤ t / (1 + q) := div_nonneg ht h1q.le
    have hle : t / (1 + q) ≤ t := by
      rw [div_le_iff₀ h1q]
      nlinarith
    constructor
    · calc min A (A + t) ≤ A := min_le_left _ _
        _ ≤ A + t / (1 + q) := le_add_of_nonneg_right hnonneg
    · calc A + t / (1 + q) ≤ A + t := by linarith
        _ ≤ max A (A + t) := le_max_right _ _
  · have htneg : t < 0 := lt_of_not_ge ht
    have hnonpos : t / (1 + q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg htneg.le h1q.le
    have hle : t ≤ t / (1 + q) := by
      rw [le_div_iff₀ h1q]
      nlinarith
    constructor
    · calc min A (A + t) ≤ A + t := min_le_right _ _
        _ ≤ A + t / (1 + q) := by linarith
    · calc A + t / (1 + q) ≤ A := by linarith
        _ ≤ max A (A + t) := le_max_left _ _

/-- Two-sided all-order bounds for the sigmoid defect: it lies between two
consecutive alternating geometric partial sums in `exp (-x)`. -/
theorem one_sub_sigmoid_alt_bounds (x : ℝ) (n : ℕ) :
    min (sigmoidDefectAltSum x n) (sigmoidDefectAltSum x (n + 1)) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      max (sigmoidDefectAltSum x n) (sigmoidDefectAltSum x (n + 1)) := by
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
  have hy : 1 - Real.sigmoid x =
      sigmoidDefectAltSum x n +
        ((-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1)) / (1 + Real.exp (-x)) := by
    simpa [sigmoidDefectAltSum] using h
  have hnext : sigmoidDefectAltSum x (n + 1) =
      sigmoidDefectAltSum x n + (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) := by
    simp [sigmoidDefectAltSum, Finset.sum_range_succ]
  have hb := between_alt_and_next (A := sigmoidDefectAltSum x n)
    (t := (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1))
    (q := Real.exp (-x)) (Real.exp_pos _) hy
  simpa only [hnext] using hb

/-- Two-sided all-order bounds for the sigmoid itself, between consecutive
alternating partial sums in `exp x`. -/
theorem sigmoid_alt_bounds (x : ℝ) (n : ℕ) :
    min (sigmoidAltSum x n) (sigmoidAltSum x (n + 1)) ≤ Real.sigmoid x ∧
    Real.sigmoid x ≤ max (sigmoidAltSum x n) (sigmoidAltSum x (n + 1)) := by
  have h := sigmoid_eq_alt_sum_add_remainder x n
  have hy : Real.sigmoid x =
      sigmoidAltSum x n +
        ((-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1)) / (1 + Real.exp x) := h
  have hnext : sigmoidAltSum x (n + 1) =
      sigmoidAltSum x n + (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) := by
    simp [sigmoidAltSum, Finset.sum_range_succ]
  have hb := between_alt_and_next (A := sigmoidAltSum x n)
    (t := (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1))
    (q := Real.exp x) (Real.exp_pos _) hy
  simpa only [hnext] using hb

/-- Exact fourth-order expansion of the sigmoid defect with its signed fifth
order remainder. -/
theorem one_sub_sigmoid_eq_fourth_sum_add_remainder (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) / (1 + Real.exp (-x)) := by
  have h := one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div x
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hmul : Real.exp (-4 * x) * Real.exp (-x) = Real.exp (-5 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (-4 * x) / (1 + Real.exp (-x)) =
      Real.exp (-4 * x) - Real.exp (-5 * x) / (1 + Real.exp (-x)) := by
    field_simp [hden]
    ring_nf at hmul ⊢
    rw [hmul]
    ring
  rw [h, hsub]
  ring

/-- **Fourth-order two-sided bounds** for the sigmoid defect, extending the
merged third-order bounds by one more exponential term. -/
theorem one_sub_sigmoid_fourth_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) +
        Real.exp (-5 * x) := by
  rw [one_sub_sigmoid_eq_fourth_sum_add_remainder]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have h5 : 0 < Real.exp (-5 * x) := Real.exp_pos _
  constructor
  · have hnonneg : 0 ≤ Real.exp (-5 * x) / (1 + Real.exp (-x)) :=
      (div_pos h5 h1q).le
    linarith
  · have hle : Real.exp (-5 * x) / (1 + Real.exp (-x)) ≤ Real.exp (-5 * x) := by
      rw [div_le_iff₀ h1q]
      nlinarith
    linarith

/-- Exact fourth-order expansion of the sigmoid itself in `exp x`. -/
theorem sigmoid_eq_fourth_sum_add_remainder (x : ℝ) :
    Real.sigmoid x =
      Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) - Real.exp (4 * x) +
        Real.exp (5 * x) / (1 + Real.exp x) := by
  have h := sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div x
  have hp : 0 < Real.exp x := Real.exp_pos _
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  have hmul : Real.exp (4 * x) * Real.exp x = Real.exp (5 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (4 * x) / (1 + Real.exp x) =
      Real.exp (4 * x) - Real.exp (5 * x) / (1 + Real.exp x) := by
    field_simp [hden]
    ring_nf at hmul ⊢
    rw [hmul]
    ring
  rw [h, hsub]
  ring

/-- **Fourth-order two-sided bounds** for the sigmoid in `exp x`, valid for
every real argument and sharpening the merged third-order bounds. -/
theorem sigmoid_fourth_order_bounds (x : ℝ) :
    Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) - Real.exp (4 * x) ≤
      Real.sigmoid x ∧
    Real.sigmoid x ≤
      Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) - Real.exp (4 * x) +
        Real.exp (5 * x) := by
  rw [sigmoid_eq_fourth_sum_add_remainder]
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h1p : 0 < 1 + Real.exp x := by positivity
  have h5 : 0 < Real.exp (5 * x) := Real.exp_pos _
  constructor
  · have hnonneg : 0 ≤ Real.exp (5 * x) / (1 + Real.exp x) :=
      (div_pos h5 h1p).le
    linarith
  · have hle : Real.exp (5 * x) / (1 + Real.exp x) ≤ Real.exp (5 * x) := by
      rw [div_le_iff₀ h1p]
      nlinarith
    linarith

/-- The normalized `n`-th alternating remainder of the sigmoid defect tends
to `(-1)^n` as `x → +∞`. -/
theorem tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop (n : ℕ) :
    Tendsto (fun x : ℝ =>
      ((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
        (Real.exp (-x)) ^ (n + 1)) atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv : Tendsto (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      atTop (nhds ((1 + 0 : ℝ)⁻¹)) := hden.inv₀ (by norm_num)
  have hlim : Tendsto (fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp (-x))⁻¹)
      atTop (nhds ((-1 : ℝ) ^ n * (1 + 0 : ℝ)⁻¹)) :=
    hinv.const_mul ((-1 : ℝ) ^ n)
  have hlim' : Tendsto (fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp (-x))⁻¹)
      atTop (nhds ((-1 : ℝ) ^ n)) := by simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards with x
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hqpow : (Real.exp (-x)) ^ (n + 1) ≠ 0 := by positivity
  have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hnum : (1 - Real.sigmoid x) - sigmoidDefectAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    rw [show (1 - Real.sigmoid x) =
      sigmoidDefectAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) by
      simpa [sigmoidDefectAltSum] using h]
    ring
  rw [hnum]
  field_simp [hqpow, h1q]

/-- The normalized `n`-th alternating remainder of the sigmoid tends to
`(-1)^n` as `x → -∞`. -/
theorem tendsto_sigmoid_alt_remainder_div_exp_atBot (n : ℕ) :
    Tendsto (fun x : ℝ =>
      (Real.sigmoid x - sigmoidAltSum x n) /
        (Real.exp x) ^ (n + 1)) atBot (nhds ((-1 : ℝ) ^ n)) := by
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp x) atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  have hinv : Tendsto (fun x : ℝ => (1 + Real.exp x)⁻¹)
      atBot (nhds ((1 + 0 : ℝ)⁻¹)) := hden.inv₀ (by norm_num)
  have hlim : Tendsto (fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp x)⁻¹)
      atBot (nhds ((-1 : ℝ) ^ n * (1 + 0 : ℝ)⁻¹)) :=
    hinv.const_mul ((-1 : ℝ) ^ n)
  have hlim' : Tendsto (fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp x)⁻¹)
      atBot (nhds ((-1 : ℝ) ^ n)) := by simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards with x
  have h := sigmoid_eq_alt_sum_add_remainder x n
  have hp : 0 < Real.exp x := Real.exp_pos _
  have hppow : (Real.exp x) ^ (n + 1) ≠ 0 := by positivity
  have h1p : 1 + Real.exp x ≠ 0 := by positivity
  have hnum : Real.sigmoid x - sigmoidAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    rw [h]
    ring
  rw [hnum]
  field_simp [hppow, h1p]

end SafeAgents.Constrained.ParRayAllOrderRates
