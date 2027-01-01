import Trial.Rules.EndlessSelfReferentialMoveLaws

/-!
# Boundary and sharpness results for the scalar self-referential room map

The interval argument needs only a nonnegative leaving discount and upper bounds on
the two staying discounts.  In particular, zero durations and a zero leaving
discount are allowed.  Several degenerate cases have an explicit unique fixed point
without any continuity assumption on the level-reading function.
-/

namespace SafeAgents.OpenHier.LevelReadingBoundary

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.WholeLow

/-- The room value map stays between `1` and `v` for a nonnegative leaving
discount; positivity of the staying discount is unnecessary. -/
theorem roomValueMap_mem_Icc_of_nonneg {e₀ v e : ℝ} (_hv : 0 < v)
    (he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he1 : e ≤ 1) :
    roomValueMap e₀ v e ∈ Icc (min 1 v) (max 1 v) := by
  have hd : 0 < 2 - e := two_sub_pos he1
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, max_eq_right hv1]
    constructor
    · unfold roomValueMap
      have : 0 ≤ e₀ * (v - 1) / (2 - e) :=
        div_nonneg (mul_nonneg he₀0 (sub_nonneg.2 hv1)) hd.le
      linarith
    · unfold roomValueMap
      have h := discount_div_mul_le (e₀ := e₀) (e := e) (c := v - 1)
        he₀0 he₀1 he1 (sub_nonneg.2 hv1)
      linarith
  · rw [min_eq_right hv1, max_eq_left hv1]
    constructor
    · unfold roomValueMap
      have h := discount_div_mul_le (e₀ := e₀) (e := e) (c := 1 - v)
        he₀0 he₀1 he1 (sub_nonneg.2 hv1)
      have heq : e₀ * (v - 1) / (2 - e) = -(e₀ * (1 - v) / (2 - e)) := by
        ring
      rw [heq]
      linarith
    · unfold roomValueMap
      have : 0 ≤ e₀ * (1 - v) / (2 - e) :=
        div_nonneg (mul_nonneg he₀0 (sub_nonneg.2 hv1)) hd.le
      have heq : e₀ * (v - 1) / (2 - e) = -(e₀ * (1 - v) / (2 - e)) := by
        ring
      rw [heq]
      linarith

/-- **Sharp scalar existence.**  Only `0 ≤ e₀` and the upper bounds `eᵢ ≤ 1`
are needed; the staying discounts need not be positive. -/
theorem selfRoomMap_exists_fixedPoint_of_nonneg {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1) :
    ∃ w ∈ Icc (min 1 v) (max 1 v), IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) w := by
  let a := min 1 v
  let b := max 1 v
  have ha : 0 < a := lt_min zero_lt_one hv
  have hab : a ≤ b := min_le_max
  have hmaps : MapsTo (selfRoomMap φ e₀ e₁ e₂ v) (Icc a b) (Icc a b) := by
    intro w hw
    exact roomValueMap_mem_Icc_of_nonneg hv he₀0 he₀1
      (levelDiscount_le_one (w := w) hφ he₁1 he₂1)
  exact exists_mem_Icc_isFixedPt_of_mapsTo
    (continuousOn_selfRoomMap hφc ha he₁1 he₂1 hφ) hab hmaps

/-- Scalar existence for exponential discounts includes zero durations. -/
theorem selfRoomMap_exists_fixedPoint_expFactor_of_nonneg {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {d₀ d₁ d₂ v : ℝ} (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    ∃ w ∈ Icc (min 1 v) (max 1 v),
      IsFixedPt (selfRoomMap φ (SafeAgents.expFactor 1 d₀)
        (SafeAgents.expFactor 1 d₁) (SafeAgents.expFactor 1 d₂) v) w := by
  apply selfRoomMap_exists_fixedPoint_of_nonneg hφc hφ hv
  · exact (SafeAgents.expFactor_pos _ _).le
  · exact SafeAgents.expFactor_le_one zero_le_one hd₀
  · exact SafeAgents.expFactor_le_one zero_le_one hd₁
  · exact SafeAgents.expFactor_le_one zero_le_one hd₂

/-- At edge value `v = 1`, the scalar map is constantly `1`, with no hypotheses
on `φ` or the discounts. -/
theorem selfRoomMap_v_one (φ : ℝ → ℝ) (e₀ e₁ e₂ w : ℝ) :
    selfRoomMap φ e₀ e₁ e₂ 1 w = 1 := by
  simp [selfRoomMap, roomValueMap]

/-- At edge value `v = 1`, the unique fixed point is `1`. -/
theorem isFixedPt_selfRoomMap_v_one_iff {φ : ℝ → ℝ} {e₀ e₁ e₂ w : ℝ} :
    IsFixedPt (selfRoomMap φ e₀ e₁ e₂ 1) w ↔ w = 1 := by
  change selfRoomMap φ e₀ e₁ e₂ 1 w = w ↔ w = 1
  rw [selfRoomMap_v_one]
  constructor <;> intro h <;> exact h.symm

/-- At edge value `v = 1`, there is a unique fixed point even for a
discontinuous level-reading function. -/
theorem existsUnique_isFixedPt_selfRoomMap_v_one (φ : ℝ → ℝ) (e₀ e₁ e₂ : ℝ) :
    ∃! w, IsFixedPt (selfRoomMap φ e₀ e₁ e₂ 1) w := by
  refine ⟨1, (isFixedPt_selfRoomMap_v_one_iff).2 rfl, ?_⟩
  intro w hw
  exact (isFixedPt_selfRoomMap_v_one_iff).1 hw

/-- A zero leaving discount also makes the scalar map constantly `1`. -/
theorem selfRoomMap_e₀_zero (φ : ℝ → ℝ) (e₁ e₂ v w : ℝ) :
    selfRoomMap φ 0 e₁ e₂ v w = 1 := by
  simp [selfRoomMap, roomValueMap]

/-- With zero leaving discount, the unique fixed point is `1`, independently of
`φ`, the staying discounts, and `v`. -/
theorem isFixedPt_selfRoomMap_e₀_zero_iff {φ : ℝ → ℝ} {e₁ e₂ v w : ℝ} :
    IsFixedPt (selfRoomMap φ 0 e₁ e₂ v) w ↔ w = 1 := by
  change selfRoomMap φ 0 e₁ e₂ v w = w ↔ w = 1
  rw [selfRoomMap_e₀_zero]
  constructor <;> intro h <;> exact h.symm

/-- With zero leaving discount, existence and uniqueness need no continuity or
positivity assumptions. -/
theorem existsUnique_isFixedPt_selfRoomMap_e₀_zero
    (φ : ℝ → ℝ) (e₁ e₂ v : ℝ) :
    ∃! w, IsFixedPt (selfRoomMap φ 0 e₁ e₂ v) w := by
  refine ⟨1, (isFixedPt_selfRoomMap_e₀_zero_iff).2 rfl, ?_⟩
  intro w hw
  exact (isFixedPt_selfRoomMap_e₀_zero_iff).1 hw

/-- If all three discounts equal one, the level reading cancels and the map is
constantly `v`. -/
theorem selfRoomMap_unit_discounts (φ : ℝ → ℝ) (v w : ℝ) :
    selfRoomMap φ 1 1 1 v w = v := by
  unfold selfRoomMap roomValueMap levelDiscount mixedDiscount
  ring

/-- With all discounts equal to one, `v` is the unique fixed point, without any
assumption on `φ`. -/
theorem isFixedPt_selfRoomMap_unit_discounts_iff {φ : ℝ → ℝ} {v w : ℝ} :
    IsFixedPt (selfRoomMap φ 1 1 1 v) w ↔ w = v := by
  change selfRoomMap φ 1 1 1 v w = w ↔ w = v
  rw [selfRoomMap_unit_discounts]
  constructor <;> intro h <;> exact h.symm

/-- With all discounts equal to one, there is an explicit unique fixed point for
every `v`, including nonpositive `v`. -/
theorem existsUnique_isFixedPt_selfRoomMap_unit_discounts (φ : ℝ → ℝ) (v : ℝ) :
    ∃! w, IsFixedPt (selfRoomMap φ 1 1 1 v) w := by
  refine ⟨v, (isFixedPt_selfRoomMap_unit_discounts_iff).2 rfl, ?_⟩
  intro w hw
  exact (isFixedPt_selfRoomMap_unit_discounts_iff).1 hw

/-- Positivity of `v` is necessary for a positive fixed point in the unit-discount
case: if `v ≤ 0`, no positive fixed point exists, regardless of `φ`. -/
theorem not_exists_positive_fixedPoint_unit_discounts_of_nonpos
    {φ : ℝ → ℝ} {v : ℝ} (hv : v ≤ 0) :
    ¬ ∃ w : ℝ, 0 < w ∧ IsFixedPt (selfRoomMap φ 1 1 1 v) w := by
  rintro ⟨w, hw, hfixed⟩
  have hwv : w = v := (isFixedPt_selfRoomMap_unit_discounts_iff).1 hfixed
  linarith

end SafeAgents.OpenHier.LevelReadingBoundary
