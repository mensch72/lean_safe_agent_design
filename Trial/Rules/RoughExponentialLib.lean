import Mathlib

/-!
# Equality-aware exponential and rational inequalities

General-purpose lemmas used as building blocks for sharp scalar estimates.
The strict forms record exactly when the usual tangent, Jensen, and AM--GM
inequalities are equalities.
-/

namespace SafeAgents.Rough.ExponentialLib

open Set
open scoped Real

/-- The tangent line to `Real.exp` at `a` lies below the exponential. -/
lemma exp_tangent_le (a x : ℝ) :
    Real.exp a * (1 + (x - a)) ≤ Real.exp x := by
  calc
    Real.exp a * (1 + (x - a)) ≤ Real.exp a * Real.exp (x - a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
      linarith [Real.add_one_le_exp (x - a)]
    _ = Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The tangent-line inequality for `Real.exp` is strict away from its base point. -/
lemma exp_tangent_lt {a x : ℝ} (hxa : x ≠ a) :
    Real.exp a * (1 + (x - a)) < Real.exp x := by
  calc
    Real.exp a * (1 + (x - a)) < Real.exp a * Real.exp (x - a) := by
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos a)
      have h := Real.add_one_lt_exp (sub_ne_zero.mpr hxa)
      linarith
    _ = Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Equality in the exponential tangent-line bound characterizes the base point. -/
lemma exp_tangent_eq_iff (a x : ℝ) :
    Real.exp a * (1 + (x - a)) = Real.exp x ↔ x = a := by
  constructor
  · intro h
    by_contra hxa
    have hlt := exp_tangent_lt hxa
    linarith
  · rintro rfl
    ring

/-- Two-point Jensen inequality for the exponential. -/
lemma exp_combo_le {x y p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (p * x + (1 - p) * y) ≤
      p * Real.exp x + (1 - p) * Real.exp y := by
  have h := convexOn_exp.2 (mem_univ x) (mem_univ y) hp
    (sub_nonneg.mpr hp1) (by ring : p + (1 - p) = 1)
  simpa only [smul_eq_mul] using h

/-- Strict two-point Jensen inequality for the exponential. -/
lemma exp_combo_lt {x y p : ℝ} (hxy : x ≠ y) (hp : 0 < p) (hp1 : p < 1) :
    Real.exp (p * x + (1 - p) * y) <
      p * Real.exp x + (1 - p) * Real.exp y := by
  have h := strictConvexOn_exp.2 (mem_univ x) (mem_univ y) hxy hp
    (sub_pos.mpr hp1) (by ring : p + (1 - p) = 1)
  simpa only [smul_eq_mul] using h

/-- The maximum of `x * exp (-x)` is strict away from `x = 1`. -/
lemma mul_exp_neg_lt_exp_neg_one {x : ℝ} (hx : x ≠ 1) :
    x * Real.exp (-x) < Real.exp (-1) := by
  have h : x < Real.exp (x - 1) := by
    have ht := Real.add_one_lt_exp (sub_ne_zero.mpr hx)
    have heq : x - 1 + 1 = x := by ring
    rw [heq] at ht
    exact ht
  calc
    x * Real.exp (-x) < Real.exp (x - 1) * Real.exp (-x) :=
      mul_lt_mul_of_pos_right h (Real.exp_pos (-x))
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Equality in `x * exp (-x) ≤ exp (-1)` occurs exactly at `x = 1`. -/
lemma mul_exp_neg_eq_exp_neg_one_iff {x : ℝ} :
    x * Real.exp (-x) = Real.exp (-1) ↔ x = 1 := by
  constructor
  · intro h
    by_contra hx
    have hlt := mul_exp_neg_lt_exp_neg_one hx
    linarith
  · rintro rfl
    norm_num

/-- The logistic function is strictly increasing. -/
lemma exp_div_one_add_exp_strictMono :
    StrictMono (fun x : ℝ => Real.exp x / (1 + Real.exp x)) := by
  intro x y hxy
  have h := Real.exp_lt_exp.mpr hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_pos x, Real.exp_pos y]

/-- The positive rational map `A ↦ A / (1 + A)` is strictly increasing. -/
lemma div_one_add_lt_div_one_add {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A < B) : A / (1 + A) < B / (1 + B) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Strict monotonicity of `A ↦ y * A / (1 + A)` for positive `y`. -/
lemma mul_div_one_add_lt_mul_div_one_add {y A B : ℝ} (hy : 0 < y)
    (hA : 0 < A) (hB : 0 < B) (hAB : A < B) :
    y * A / (1 + A) < y * B / (1 + B) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_lt_mul_of_pos_left hAB hy
  nlinarith

/-- Two-point weighted AM--GM, in exponential coordinates. -/
lemma rpow_mul_rpow_le_weighted {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p * y ^ (1 - p) ≤ p * x + (1 - p) * y := by
  calc
    x ^ p * y ^ (1 - p) = Real.exp (p * Real.log x + (1 - p) * Real.log y) := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
      congr 1
      ring
    _ ≤ p * Real.exp (Real.log x) + (1 - p) * Real.exp (Real.log y) :=
      exp_combo_le hp hp1
    _ = p * x + (1 - p) * y := by rw [Real.exp_log hx, Real.exp_log hy]

/-- Strict two-point weighted AM--GM for distinct positive numbers and interior weights. -/
lemma rpow_mul_rpow_lt_weighted {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hp : 0 < p) (hp1 : p < 1) :
    x ^ p * y ^ (1 - p) < p * x + (1 - p) * y := by
  have hlog : Real.log x ≠ Real.log y := by
    intro h
    apply hxy
    have he := congrArg Real.exp h
    simpa only [Real.exp_log hx, Real.exp_log hy] using he
  calc
    x ^ p * y ^ (1 - p) = Real.exp (p * Real.log x + (1 - p) * Real.log y) := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
      congr 1
      ring
    _ < p * Real.exp (Real.log x) + (1 - p) * Real.exp (Real.log y) :=
      exp_combo_lt hlog hp hp1
    _ = p * x + (1 - p) * y := by rw [Real.exp_log hx, Real.exp_log hy]

/-- A strict real-power bound obtained from the strict logarithm tangent inequality. -/
lemma rpow_lt_exp_neg_mul_sub_one {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (hw1 : w < 1) : w ^ s < Real.exp (-(s * (1 - w))) := by
  rw [Real.rpow_def_of_pos hw]
  apply Real.exp_lt_exp.mpr
  have h := Real.log_lt_sub_one_of_pos hw (ne_of_lt hw1)
  have hmul := mul_lt_mul_of_pos_left h hs
  convert hmul using 1 <;> ring

/-- The strict logarithmic-mean/arithmetic-mean inequality on `(0, 1)`. -/
lemma two_mul_one_sub_lt_one_add_mul_neg_log {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    2 * (1 - w) < (1 + w) * (-Real.log w) := by
  let u := (1 - w) / (1 + w)
  have hden : 0 < 1 + w := by linarith
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]
    exact (div_lt_one hden).2 (by linarith)
  have hs := Real.sum_range_le_log_div hu0.le hu1 2
  norm_num [Finset.sum_range_succ] at hs
  have hratio : (1 + u) / (1 - u) = 1 / w := by
    dsimp [u]
    have hune : 1 - (1 - w) / (1 + w) ≠ 0 := by
      have : 0 < 1 - (1 - w) / (1 + w) := by
        rw [sub_pos, div_lt_one hden]
        linarith
      exact this.ne'
    field_simp [hw.ne', hden.ne', hune] ; ring
  rw [hratio] at hs
  simp only [one_div, Real.log_inv] at hs
  have hcubic : 0 < u ^ 3 / 3 := by positivity
  have hs2 : 2 * u < -Real.log w := by linarith
  have hs3 : 2 * (1 - w) / (1 + w) < -Real.log w := by
    have heq : 2 * (1 - w) / (1 + w) = 2 * u := by
      dsimp [u]
      ring
    rw [heq]
    exact hs2
  simpa [mul_comm] using (div_lt_iff₀ hden).1 hs3

end SafeAgents.Rough.ExponentialLib
