import Trial.Rules.EndlessSelfReferentialMoveLaws
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact inversion of the one-room self-referential fixed-point equation

The scalar fixed-point equation
`w = 1 + e₀ * (v - 1) / (2 - levelDiscount φ e₁ e₂ w)`
can be solved algebraically for the reading weight `φ (levelL 1 w)` whenever
`w ≠ 1` and `e₁ ≠ e₂`.  This file records that exact inversion, the boundary
case `w = 1`, the degenerate case `e₁ = e₂`, and the resulting exact difference
formula between the weights at any two fixed points.
-/

namespace SafeAgents.OpenHier.FixedPointInversion

open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.WholeLow

/-! ### Required discount and required weight at a candidate value -/

/-- The level discount a fixed point `w ≠ 1` forces. -/
noncomputable def requiredLevelDiscount (e₀ _e₁ _e₂ v w : ℝ) : ℝ :=
  2 - e₀ * (v - 1) / (w - 1)

/-- The reading weight a fixed point `w ≠ 1` forces when `e₁ ≠ e₂`. -/
noncomputable def requiredWeight (e₀ e₁ e₂ v w : ℝ) : ℝ :=
  (2 - e₂ - e₀ * (v - 1) / (w - 1)) / (e₁ - e₂)

/-- The denominator in the scalar room map is positive under the standing
probability bounds. -/
theorem two_sub_levelDiscount_ne_zero {φ : ℝ → ℝ} {e₁ e₂ w : ℝ}
    (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) :
    2 - levelDiscount φ e₁ e₂ w ≠ 0 :=
  (two_sub_pos (levelDiscount_le_one (w := w) hφ he₁ he₂)).ne'

/-! ### Exact fixed-point equation -/

/-- For a non-unit candidate value `w`, being a fixed point is equivalent to
the level discount taking the single value forced by the room formula. -/
theorem selfRoomMap_fixed_iff_levelDiscount {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ} (hw : w ≠ 1)
    (hden : 2 - levelDiscount φ e₁ e₂ w ≠ 0) :
    selfRoomMap φ e₀ e₁ e₂ v w = w ↔
      levelDiscount φ e₁ e₂ w = requiredLevelDiscount e₀ e₁ e₂ v w := by
  unfold selfRoomMap roomValueMap requiredLevelDiscount
  set m := levelDiscount φ e₁ e₂ w
  constructor
  · intro h
    have hsub : e₀ * (v - 1) / (2 - m) = w - 1 := by linarith
    have hmul : (2 - m) * (w - 1) = e₀ * (v - 1) := by
      have := congrArg (fun z => z * (w - 1)) hsub
      field_simp [hden] at this
      linarith
    have h2 : 2 - m = e₀ * (v - 1) / (w - 1) := by
      field_simp [hw]
      linarith
    linarith
  · intro hm
    have hA : 2 - m = e₀ * (v - 1) / (w - 1) := by linarith
    have hnum : e₀ * (v - 1) ≠ 0 := by
      intro hzero
      have hA0 : e₀ * (v - 1) / (w - 1) = 0 := by simp [hzero]
      exact hden (by linarith)
    rw [hA]
    rw [div_div_cancel₀ hnum]
    ring

/-- The level-discount equation is equivalent to the explicit weight formula
when the two staying discounts differ. -/
theorem levelDiscount_eq_iff_requiredWeight {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ} (he₁₂ : e₁ ≠ e₂) :
    levelDiscount φ e₁ e₂ w = requiredLevelDiscount e₀ e₁ e₂ v w ↔
      φ (levelL 1 w) = requiredWeight e₀ e₁ e₂ v w := by
  unfold levelDiscount mixedDiscount requiredLevelDiscount requiredWeight
  constructor
  · intro h
    field_simp [he₁₂]
    linarith
  · intro h
    field_simp [he₁₂] at h
    linarith

/-- Exact inversion of the fixed-point equation for the reading weight. -/
theorem selfRoomMap_fixed_iff_requiredWeight {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ} (hw : w ≠ 1) (he₁₂ : e₁ ≠ e₂)
    (hden : 2 - levelDiscount φ e₁ e₂ w ≠ 0) :
    selfRoomMap φ e₀ e₁ e₂ v w = w ↔
      φ (levelL 1 w) = requiredWeight e₀ e₁ e₂ v w := by
  rw [selfRoomMap_fixed_iff_levelDiscount hw hden,
    levelDiscount_eq_iff_requiredWeight he₁₂]

/-- Bounded version of the exact weight inversion. -/
theorem selfRoomMap_fixed_iff_requiredWeight_of_bounds {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ}
    (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (hw : w ≠ 1) (he₁₂ : e₁ ≠ e₂) :
    selfRoomMap φ e₀ e₁ e₂ v w = w ↔
      φ (levelL 1 w) = requiredWeight e₀ e₁ e₂ v w :=
  selfRoomMap_fixed_iff_requiredWeight hw he₁₂
    (two_sub_levelDiscount_ne_zero hφ he₁ he₂)

/-! ### Boundary and degenerate cases -/

/-- At the unit value `w = 1`, the denominator is nonzero and the fixed-point
equation reduces to `e₀ * (v - 1) = 0`. -/
theorem selfRoomMap_fixed_one_iff {φ : ℝ → ℝ} {e₀ e₁ e₂ v : ℝ}
    (hden : 2 - levelDiscount φ e₁ e₂ 1 ≠ 0) :
    selfRoomMap φ e₀ e₁ e₂ v 1 = 1 ↔ e₀ * (v - 1) = 0 := by
  unfold selfRoomMap roomValueMap
  constructor
  · intro h
    have hz : e₀ * (v - 1) / (2 - levelDiscount φ e₁ e₂ 1) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right hden
  · intro h
    rw [h]
    simp

/-- When the edge value is one, the scalar map is identically one. -/
theorem selfRoomMap_v_eq_one (φ : ℝ → ℝ) (e₀ e₁ e₂ w : ℝ) :
    selfRoomMap φ e₀ e₁ e₂ 1 w = 1 := by
  unfold selfRoomMap roomValueMap
  norm_num

/-- With edge value one, the only fixed point is the unit value. -/
theorem selfRoomMap_fixed_iff_eq_one_of_v_eq_one (φ : ℝ → ℝ)
    (e₀ e₁ e₂ w : ℝ) :
    selfRoomMap φ e₀ e₁ e₂ 1 w = w ↔ w = 1 := by
  rw [selfRoomMap_v_eq_one, eq_comm]

/-- When the leaving discount vanishes, the scalar map is identically one. -/
theorem selfRoomMap_e0_eq_zero (φ : ℝ → ℝ) (e₁ e₂ v w : ℝ) :
    selfRoomMap φ 0 e₁ e₂ v w = 1 := by
  unfold selfRoomMap roomValueMap
  norm_num

/-- With zero leaving discount, the only fixed point is the unit value. -/
theorem selfRoomMap_fixed_iff_eq_one_of_e0_eq_zero (φ : ℝ → ℝ)
    (e₁ e₂ v w : ℝ) :
    selfRoomMap φ 0 e₁ e₂ v w = w ↔ w = 1 := by
  rw [selfRoomMap_e0_eq_zero, eq_comm]

/-- If the two staying discounts coincide, the mixture discount is that common
discount regardless of the reading weight. -/
theorem levelDiscount_eq_of_e1_eq_e2 {φ : ℝ → ℝ} {e₁ e₂ w : ℝ}
    (he : e₁ = e₂) :
    levelDiscount φ e₁ e₂ w = e₁ := by
  subst e₂
  unfold levelDiscount mixedDiscount
  ring

/-- Equal staying discounts make the scalar map independent of its argument. -/
theorem selfRoomMap_eq_of_e1_eq_e2 {φ : ℝ → ℝ} {e₀ e₁ e₂ v w : ℝ}
    (he : e₁ = e₂) :
    selfRoomMap φ e₀ e₁ e₂ v w = roomValueMap e₀ v e₁ := by
  unfold selfRoomMap
  rw [levelDiscount_eq_of_e1_eq_e2 he]

/-- With equal staying discounts, every fixed point equals the unique constant
value of the scalar map. -/
theorem selfRoomMap_fixed_iff_of_e1_eq_e2 {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ} (he : e₁ = e₂) :
    selfRoomMap φ e₀ e₁ e₂ v w = w ↔ w = roomValueMap e₀ v e₁ := by
  rw [selfRoomMap_eq_of_e1_eq_e2 he, eq_comm]

/-- Equal staying discounts imply uniqueness of every fixed point, with no
positivity or continuity assumptions. -/
theorem selfRoomMap_fixed_unique_of_e1_eq_e2 {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v x y : ℝ} (he : e₁ = e₂)
    (hx : selfRoomMap φ e₀ e₁ e₂ v x = x)
    (hy : selfRoomMap φ e₀ e₁ e₂ v y = y) : x = y := by
  rw [selfRoomMap_fixed_iff_of_e1_eq_e2 he] at hx hy
  exact hx.trans hy.symm

/-- The constant value `roomValueMap` is itself the unique fixed point when the
staying discounts coincide. -/
theorem selfRoomMap_fixed_roomValueMap_of_e1_eq_e2 {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v : ℝ} (he : e₁ = e₂) :
    selfRoomMap φ e₀ e₁ e₂ v (roomValueMap e₀ v e₁) = roomValueMap e₀ v e₁ := by
  rw [selfRoomMap_eq_of_e1_eq_e2 he]

/-! ### Exact difference formula between two fixed points -/

/-- At any non-unit fixed point, the level discount is the required one. -/
theorem levelDiscount_eq_requiredLevelDiscount_of_fixed {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w : ℝ} (hw : w ≠ 1)
    (hden : 2 - levelDiscount φ e₁ e₂ w ≠ 0)
    (hfix : selfRoomMap φ e₀ e₁ e₂ v w = w) :
    levelDiscount φ e₁ e₂ w = requiredLevelDiscount e₀ e₁ e₂ v w :=
  (selfRoomMap_fixed_iff_levelDiscount hw hden).1 hfix

/-- Exact difference formula for the reading weights at two non-unit fixed
points.  This holds even when `e₁ = e₂`: the left side is then zero, and the
right side vanishes because equal discounts force equal fixed points. -/
theorem fixedPoint_weight_difference {φ : ℝ → ℝ} {e₀ e₁ e₂ v w₁ w₂ : ℝ}
    (hw₁ : w₁ ≠ 1) (hw₂ : w₂ ≠ 1)
    (hden₁ : 2 - levelDiscount φ e₁ e₂ w₁ ≠ 0)
    (hden₂ : 2 - levelDiscount φ e₁ e₂ w₂ ≠ 0)
    (hfix₁ : selfRoomMap φ e₀ e₁ e₂ v w₁ = w₁)
    (hfix₂ : selfRoomMap φ e₀ e₁ e₂ v w₂ = w₂) :
    (φ (levelL 1 w₁) - φ (levelL 1 w₂)) * (e₁ - e₂) =
      e₀ * (v - 1) * (1 / (w₂ - 1) - 1 / (w₁ - 1)) := by
  have hm₁ := levelDiscount_eq_requiredLevelDiscount_of_fixed hw₁ hden₁ hfix₁
  have hm₂ := levelDiscount_eq_requiredLevelDiscount_of_fixed hw₂ hden₂ hfix₂
  have hdiff : (φ (levelL 1 w₁) - φ (levelL 1 w₂)) * (e₁ - e₂) =
      levelDiscount φ e₁ e₂ w₁ - levelDiscount φ e₁ e₂ w₂ := by
    unfold levelDiscount mixedDiscount
    ring
  rw [hdiff, hm₁, hm₂]
  unfold requiredLevelDiscount
  field_simp [hw₁, hw₂]
  ring

/-- Explicit quotient form of the difference formula. -/
theorem fixedPoint_weight_difference_div {φ : ℝ → ℝ}
    {e₀ e₁ e₂ v w₁ w₂ : ℝ}
    (hw₁ : w₁ ≠ 1) (hw₂ : w₂ ≠ 1)
    (hden₁ : 2 - levelDiscount φ e₁ e₂ w₁ ≠ 0)
    (hden₂ : 2 - levelDiscount φ e₁ e₂ w₂ ≠ 0)
    (hfix₁ : selfRoomMap φ e₀ e₁ e₂ v w₁ = w₁)
    (hfix₂ : selfRoomMap φ e₀ e₁ e₂ v w₂ = w₂)
    (he₁₂ : e₁ ≠ e₂) :
    φ (levelL 1 w₁) - φ (levelL 1 w₂) =
      e₀ * (v - 1) / (e₁ - e₂) *
        (1 / (w₂ - 1) - 1 / (w₁ - 1)) := by
  have h := fixedPoint_weight_difference hw₁ hw₂ hden₁ hden₂ hfix₁ hfix₂
  calc
    φ (levelL 1 w₁) - φ (levelL 1 w₂)
        = (e₀ * (v - 1) * (1 / (w₂ - 1) - 1 / (w₁ - 1))) / (e₁ - e₂) := by
          rw [eq_div_iff (sub_ne_zero.mpr he₁₂)]
          exact h
    _ = e₀ * (v - 1) / (e₁ - e₂) *
          (1 / (w₂ - 1) - 1 / (w₁ - 1)) := by
          ring

end SafeAgents.OpenHier.FixedPointInversion
