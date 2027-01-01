import Trial.Rules.RoughSharpJensenUniversal

/-!
# Level-I transfer for every real scaling parameter

The additive level gap is the natural-log Jensen gap multiplied by
`levelScale ζ = 1 / ζ / log 2`.  Positive `ζ` preserves inequalities,
negative `ζ` reverses them, and Lean's totalized value at `ζ = 0` makes the
level gap zero.  The order lemmas are parameterized by arbitrary log-gap
bounds, so they apply independently of how those bounds are proved.
-/

namespace SafeAgents.SharpStability

open SafeAgents

/-- The factor converting a natural-log gap to an additive level-I gap. -/
noncomputable def levelScale (ζ : ℝ) : ℝ := 1 / ζ / Real.log 2

theorem levelScale_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < levelScale ζ :=
  div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)

theorem levelScale_neg {ζ : ℝ} (hζ : ζ < 0) : levelScale ζ < 0 :=
  div_neg_of_neg_of_pos (one_div_neg.mpr hζ) (Real.log_pos one_lt_two)

@[simp] theorem levelScale_zero : levelScale 0 = 0 := by
  simp [levelScale]

/-- `levelI` is natural logarithm multiplied by `levelScale`, for every real
`ζ` and every real argument (including Lean's totalized values at zero). -/
theorem levelI_eq_levelScale_mul_log (ζ x : ℝ) :
    levelI ζ x = levelScale ζ * Real.log x := by
  simp only [Meas.levelI_eq_log_mul, levelScale]

/-- The scalar level difference has the same scaling identity as the averaged gap. -/
theorem levelI_sub_levelI_eq_levelScale_mul_log_sub (ζ x y : ℝ) :
    levelI ζ x - levelI ζ y = levelScale ζ * (Real.log x - Real.log y) := by
  rw [levelI_eq_levelScale_mul_log, levelI_eq_levelScale_mul_log]
  ring

/-- Expectation commutes with the constant level-I scaling factor. -/
theorem expect_levelI_eq_levelScale_mul_expect_log {Ω : Type}
    (law : Meas ℝ Ω) (X : Ω → ℝ) (ζ : ℝ) :
    Meas.expect law (fun ω => levelI ζ (X ω)) =
      levelScale ζ * Meas.expect law (fun ω => Real.log (X ω)) := by
  simp only [Meas.levelI_eq_log_mul, levelScale]
  exact Meas.expect_smul_fun law (1 / ζ / Real.log 2)
    (fun ω => Real.log (X ω))

/-- Exact level-I/natural-log gap identity, with no nonzero assumption on `ζ`. -/
theorem expect_levelI_gap_eq_levelScale_mul {Ω : Type}
    (law : Meas ℝ Ω) (X : Ω → ℝ) (ζ : ℝ) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) =
      levelScale ζ *
        (Real.log (Meas.expect law X) -
          Meas.expect law (fun ω => Real.log (X ω))) := by
  rw [levelI_eq_levelScale_mul_log, expect_levelI_eq_levelScale_mul_expect_log]
  ring

/-- A lower natural-log gap bound transfers to level I when `ζ > 0`. -/
theorem levelI_gap_ge_of_log_gap_ge_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a : ℝ} (hζ : 0 < ζ)
    (ha : a ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω))) :
    levelScale ζ * a ≤
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_le_mul_of_nonneg_left ha (levelScale_pos hζ).le

/-- An upper natural-log gap bound transfers to level I when `ζ > 0`. -/
theorem levelI_gap_le_of_log_gap_le_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ b : ℝ} (hζ : 0 < ζ)
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ b) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
      levelScale ζ * b := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_le_mul_of_nonneg_left hb (levelScale_pos hζ).le

/-- Two-sided transfer for positive `ζ`. -/
theorem levelI_gap_bounds_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a b : ℝ} (hζ : 0 < ζ)
    (ha : a ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)))
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ b) :
    levelScale ζ * a ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        levelScale ζ * b :=
  ⟨levelI_gap_ge_of_log_gap_ge_of_pos hζ ha,
    levelI_gap_le_of_log_gap_le_of_pos hζ hb⟩

/-- For negative `ζ`, the scale is negative and a lower log-gap bound becomes
an upper level-gap bound. -/
theorem levelI_gap_le_of_log_gap_ge_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a : ℝ} (hζ : ζ < 0)
    (ha : a ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω))) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
      levelScale ζ * a := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_le_mul_of_nonpos_left ha (levelScale_neg hζ).le

/-- For negative `ζ`, an upper log-gap bound becomes a lower level-gap bound. -/
theorem levelI_gap_ge_of_log_gap_le_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ b : ℝ} (hζ : ζ < 0)
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ b) :
    levelScale ζ * b ≤
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_le_mul_of_nonpos_left hb (levelScale_neg hζ).le

/-- Two-sided transfer for negative `ζ`; note the interchange of `a` and `b`. -/
theorem levelI_gap_bounds_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a b : ℝ} (hζ : ζ < 0)
    (ha : a ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)))
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ b) :
    levelScale ζ * b ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        levelScale ζ * a :=
  ⟨levelI_gap_ge_of_log_gap_le_of_neg hζ hb,
    levelI_gap_le_of_log_gap_ge_of_neg hζ ha⟩

/-- Strict lower bounds are preserved for positive `ζ`. -/
theorem levelI_gap_gt_of_log_gap_gt_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a : ℝ} (hζ : 0 < ζ)
    (ha : a < Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω))) :
    levelScale ζ * a <
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_lt_mul_of_pos_left ha (levelScale_pos hζ)

/-- Strict upper bounds are preserved for positive `ζ`. -/
theorem levelI_gap_lt_of_log_gap_lt_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ b : ℝ} (hζ : 0 < ζ)
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) < b) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) <
      levelScale ζ * b := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_lt_mul_of_pos_left hb (levelScale_pos hζ)

/-- For negative `ζ`, a strict upper log-gap bound becomes a strict lower
level-gap bound. -/
theorem levelI_gap_gt_of_log_gap_lt_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ b : ℝ} (hζ : ζ < 0)
    (hb : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) < b) :
    levelScale ζ * b <
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_lt_mul_of_neg_left hb (levelScale_neg hζ)

/-- For negative `ζ`, a strict lower log-gap bound becomes a strict upper
level-gap bound. -/
theorem levelI_gap_lt_of_log_gap_gt_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {ζ a : ℝ} (hζ : ζ < 0)
    (ha : a < Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω))) :
    levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) <
      levelScale ζ * a := by
  rw [expect_levelI_gap_eq_levelScale_mul]
  exact mul_lt_mul_of_neg_left ha (levelScale_neg hζ)

/-- At `ζ = 0`, totalized division makes every `levelI 0` value zero, so the
additive level gap vanishes identically. -/
@[simp] theorem expect_levelI_gap_zero {Ω : Type}
    (law : Meas ℝ Ω) (X : Ω → ℝ) :
    levelI 0 (Meas.expect law X) - Meas.expect law (fun ω => levelI 0 (X ω)) = 0 := by
  rw [expect_levelI_gap_eq_levelScale_mul, levelScale_zero, zero_mul]

/-- Variance-shaped lower and upper log-gap bounds transfer with the explicit
positive-`ζ` denominators requested in the stability problem.  The two log-gap
bounds are hypotheses here; this theorem isolates the level-I derivation. -/
theorem levelI_variance_bounds_of_pos {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M v ζ : ℝ} (hζ : 0 < ζ)
    (hlower : v / (2 * M ^ 2) ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)))
    (hupper : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ v / (2 * m ^ 2)) :
    v / (2 * M ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        v / (2 * m ^ 2 * ζ * Real.log 2) := by
  have h := levelI_gap_bounds_of_pos (a := v / (2 * M ^ 2))
    (b := v / (2 * m ^ 2)) hζ hlower hupper
  constructor
  · calc
      v / (2 * M ^ 2 * ζ * Real.log 2) = levelScale ζ * (v / (2 * M ^ 2)) := by
        simp only [levelScale]
        ring
      _ ≤ _ := h.1
  · calc
      _ ≤ levelScale ζ * (v / (2 * m ^ 2)) := h.2
      _ = v / (2 * m ^ 2 * ζ * Real.log 2) := by
        simp only [levelScale]
        ring

/-- The same variance-shaped bounds reverse for negative `ζ`. -/
theorem levelI_variance_bounds_of_neg {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M v ζ : ℝ} (hζ : ζ < 0)
    (hlower : v / (2 * M ^ 2) ≤ Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)))
    (hupper : Real.log (Meas.expect law X) -
      Meas.expect law (fun ω => Real.log (X ω)) ≤ v / (2 * m ^ 2)) :
    v / (2 * m ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ∧
      levelI ζ (Meas.expect law X) - Meas.expect law (fun ω => levelI ζ (X ω)) ≤
        v / (2 * M ^ 2 * ζ * Real.log 2) := by
  have h := levelI_gap_bounds_of_neg (a := v / (2 * M ^ 2))
    (b := v / (2 * m ^ 2)) hζ hlower hupper
  constructor
  · calc
      v / (2 * m ^ 2 * ζ * Real.log 2) = levelScale ζ * (v / (2 * m ^ 2)) := by
        simp only [levelScale]
        ring
      _ ≤ _ := h.1
  · calc
      _ ≤ levelScale ζ * (v / (2 * M ^ 2)) := h.2
      _ = v / (2 * M ^ 2 * ζ * Real.log 2) := by
        simp only [levelScale]
        ring

end SafeAgents.SharpStability
