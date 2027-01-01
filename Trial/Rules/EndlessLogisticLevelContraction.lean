import Trial.Rules.EndlessSelfReferentialMoveLaws
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A nonconstant level-reading law with an explicit contracting scalar room

The level law `levelLogistic x = sigmoid (log 2 * x)` satisfies
`levelLogistic (levelL 1 w) = 1 / (1 + w)` for positive `w`.  At the concrete
parameters `e₀ = 1/4`, `e₁ = 1/2`, `e₂ = 1`, and `v = 2`, the scalar room map is
therefore the rational map `1 + (w + 1) / (4 * w + 6)`.  Its derivative is at most
`1 / 50` on `[1, 2]`, and its unique positive fixed point is `(√113 - 1) / 8`.
-/

namespace SafeAgents.OpenHier.LogisticLevelExample

open Set Function
open SafeAgents SafeAgents.OpenHier.SelfReferentialMoveLaws

/-- A continuous, nonconstant level law with values strictly between zero and one. -/
noncomputable def levelLogistic (x : ℝ) : ℝ := Real.sigmoid (Real.log 2 * x)

/-- The rational normal form of the concrete scalar room map. -/
noncomputable def rationalRoomMap (w : ℝ) : ℝ := 1 + (w + 1) / (4 * w + 6)

/-- The unique positive fixed point in the concrete example. -/
noncomputable def logisticRoot : ℝ := (Real.sqrt 113 - 1) / 8

/-- The level law is continuous. -/
theorem continuous_levelLogistic : Continuous levelLogistic := by
  unfold levelLogistic
  fun_prop

/-- The level law takes values in the closed unit interval. -/
theorem levelLogistic_mem_Icc (x : ℝ) : levelLogistic x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩

/-- The level law is strictly increasing, hence genuinely nonconstant. -/
theorem strictMono_levelLogistic : StrictMono levelLogistic := by
  intro x y hxy
  exact Real.sigmoid_strictMono
    (mul_lt_mul_of_pos_left hxy (Real.log_pos (by norm_num)))

/-- The level law is not constant. -/
theorem levelLogistic_nonconstant : levelLogistic 0 ≠ levelLogistic 1 :=
  ne_of_lt (strictMono_levelLogistic (by norm_num))

/-- Reading the level belonging to `w` turns the logistic law into `1 / (1 + w)`. -/
theorem levelLogistic_levelL_one {w : ℝ} (hw : 0 < w) :
    levelLogistic (levelL 1 w) = 1 / (1 + w) := by
  rw [levelLogistic, Real.sigmoid_def]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp : Real.exp (-(Real.log 2 * levelL 1 w)) = w := by
    rw [show -(Real.log 2 * levelL 1 w) = Real.log w by
      simp only [levelL, one_div, inv_one]
      rw [Real.logb]
      field_simp]
    exact Real.exp_log hw
  rw [hexp, one_div]

/-- At the concrete discounts and edge value, the self-referential room map is rational. -/
theorem selfRoomMap_levelLogistic_apply {w : ℝ} (hw : 0 < w) :
    selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2 w = rationalRoomMap w := by
  unfold selfRoomMap roomValueMap levelDiscount mixedDiscount
  rw [levelLogistic_levelL_one hw]
  have hw1 : 0 < 1 + w := by positivity
  have hdisc : (1 / (1 + w)) * (1 / 2) + (1 - 1 / (1 + w)) * 1 =
      (1 / 2 + w) / (1 + w) := by
    field_simp [hw1.ne'] <;> ring
  rw [hdisc]
  unfold rationalRoomMap
  have hden : 2 - (1 / 2 + w) / (1 + w) ≠ 0 := by
    have hlt : (1 / 2 + w) / (1 + w) < 1 := (div_lt_one hw1).2 (by linarith)
    exact ne_of_gt (by linarith)
  have hw3 : 3 + w * 2 ≠ 0 := by positivity
  field_simp [hw1.ne', hden] <;> ring_nf <;> field_simp [hw3] <;> ring

/-- The derivative of the rational normal form. -/
theorem hasDerivAt_rationalRoomMap (w : ℝ) (hw : 4 * w + 6 ≠ 0) :
    HasDerivAt rationalRoomMap (2 / (4 * w + 6) ^ 2) w := by
  have hw' : 6 + 4 * id w ≠ 0 := by
    simpa [id, add_comm, mul_comm] using hw
  have heq : rationalRoomMap = (fun x : ℝ => 1 + (1 + x) / (6 + 4 * x)) := by
    funext x
    unfold rationalRoomMap
    ring
  rw [heq]
  convert (((hasDerivAt_id w).const_add 1).div
    (((hasDerivAt_id w).const_mul 4).const_add 6) hw').const_add 1 using 1 <;>
    dsimp [id] <;> ring

/-- On `[1,2]`, the norm of the derivative is at most `1/50`. -/
theorem norm_deriv_rationalRoomMap_le {w : ℝ} (hw : w ∈ Icc (1 : ℝ) 2) :
    ‖deriv rationalRoomMap w‖ ≤ (1 / 50 : ℝ) := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw.1
  have hden : 4 * w + 6 ≠ 0 := by positivity
  rw [(hasDerivAt_rationalRoomMap w hden).deriv, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 / (4 * w + 6) ^ 2)]
  rw [div_le_iff₀ (by positivity : 0 < (4 * w + 6) ^ 2)]
  have hfactor : 0 ≤ (w - 1) * (w + 4) :=
    mul_nonneg (sub_nonneg.2 hw.1) (by linarith [hw.1])
  nlinarith

/-- The rational normal form is a `1/50`-contraction on `[1,2]`. -/
theorem dist_rationalRoomMap_le {x y : ℝ} (hx : x ∈ Icc (1 : ℝ) 2)
    (hy : y ∈ Icc (1 : ℝ) 2) :
    dist (rationalRoomMap x) (rationalRoomMap y) ≤ (1 / 50 : ℝ) * dist x y := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := rationalRoomMap) (s := Icc (1 : ℝ) 2) (C := (1 / 50 : ℝ))
    (fun w hw => (hasDerivAt_rationalRoomMap w (by
      have hw0 : 0 < w := zero_lt_one.trans_le hw.1
      positivity)).differentiableAt)
    (fun w hw => norm_deriv_rationalRoomMap_le hw) (convex_Icc _ _) hy hx
  simpa only [Real.norm_eq_abs, Real.dist_eq] using h

/-- The original self-referential room map inherits the `1/50`-contraction estimate. -/
theorem dist_selfRoomMap_levelLogistic_le {x y : ℝ} (hx : x ∈ Icc (1 : ℝ) 2)
    (hy : y ∈ Icc (1 : ℝ) 2) :
    dist (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2 x)
      (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2 y) ≤
        (1 / 50 : ℝ) * dist x y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx.1
  have hy0 : 0 < y := zero_lt_one.trans_le hy.1
  rw [selfRoomMap_levelLogistic_apply hx0, selfRoomMap_levelLogistic_apply hy0]
  exact dist_rationalRoomMap_le hx hy

/-- Fixed points in `[1,2]` are unique by the proved contraction estimate. -/
theorem selfRoomMap_levelLogistic_fixedPoint_unique_on_Icc {x y : ℝ}
    (hx : x ∈ Icc (1 : ℝ) 2) (hy : y ∈ Icc (1 : ℝ) 2)
    (hfx : IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) x)
    (hfy : IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) y) : x = y := by
  exact fixedPoint_unique_of_contractionOn (K := (1 / 50 : ℝ)) (by norm_num) (by norm_num)
    (fun x hx y hy => dist_selfRoomMap_levelLogistic_le hx hy) hx hy hfx hfy

/-- The general scalar existence theorem specializes to this nonconstant level law. -/
theorem exists_selfRoomMap_levelLogistic_fixedPoint :
    ∃ w ∈ Icc (1 : ℝ) 2,
      IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) w := by
  have h := selfRoomMap_exists_fixedPoint (φ := levelLogistic)
    continuous_levelLogistic levelLogistic_mem_Icc
    (e₀ := (1 / 4 : ℝ)) (e₁ := (1 / 2 : ℝ)) (e₂ := (1 : ℝ)) (v := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- On positive `w`, the fixed-point equation is exactly `4*w² + w - 7 = 0`. -/
theorem selfRoomMap_levelLogistic_fixedPoint_iff {w : ℝ} (hw : 0 < w) :
    IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) w ↔
      4 * w ^ 2 + w - 7 = 0 := by
  rw [IsFixedPt, selfRoomMap_levelLogistic_apply hw]
  change 1 + (w + 1) / (4 * w + 6) = w ↔ _
  have hden : 4 * w + 6 ≠ 0 := by positivity
  constructor
  · intro h
    have h' : w + 1 = (w - 1) * (4 * w + 6) := by
      apply (div_eq_iff hden).1
      linarith
    nlinarith
  · intro h
    have h' : (w + 1) / (4 * w + 6) = w - 1 := by
      apply (div_eq_iff hden).2
      nlinarith
    linarith

/-- Elementary bounds on the square root occurring in the explicit root. -/
theorem sqrt_113_bounds : 9 ≤ Real.sqrt 113 ∧ Real.sqrt 113 ≤ (17 : ℝ) := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

/-- The explicit root lies in the interval supplied by the general existence theorem. -/
theorem logisticRoot_mem_Icc : logisticRoot ∈ Icc (1 : ℝ) 2 := by
  have h := sqrt_113_bounds
  constructor <;> unfold logisticRoot <;> linarith [h.1, h.2]

/-- The explicit root is positive. -/
theorem logisticRoot_pos : 0 < logisticRoot :=
  zero_lt_one.trans_le logisticRoot_mem_Icc.1

/-- The explicit root is a fixed point of the original self-referential room map. -/
theorem logisticRoot_isFixedPt :
    IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) logisticRoot := by
  rw [selfRoomMap_levelLogistic_fixedPoint_iff logisticRoot_pos]
  have hsq : (Real.sqrt 113) ^ 2 = (113 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold logisticRoot
  nlinarith

/-- Two positive fixed points coincide; the other quadratic root is negative. -/
theorem selfRoomMap_levelLogistic_positive_fixedPoint_unique {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hfx : IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) x)
    (hfy : IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) y) : x = y := by
  have hxpoly := (selfRoomMap_levelLogistic_fixedPoint_iff hx).1 hfx
  have hypoly := (selfRoomMap_levelLogistic_fixedPoint_iff hy).1 hfy
  have hfactor : (x - y) * (4 * (x + y) + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.1 hfactor with h | h
  · linarith
  · nlinarith

/-- **Explicit existence and uniqueness for a nonconstant level-reading law.** -/
theorem existsUnique_positive_selfRoomMap_levelLogistic_fixedPoint :
    ∃! w : ℝ, 0 < w ∧
      IsFixedPt (selfRoomMap levelLogistic (1 / 4) (1 / 2) 1 2) w := by
  refine ⟨logisticRoot, ⟨logisticRoot_pos, logisticRoot_isFixedPt⟩, ?_⟩
  intro y hy
  exact selfRoomMap_levelLogistic_positive_fixedPoint_unique hy.1 logisticRoot_pos
    hy.2 logisticRoot_isFixedPt

end SafeAgents.OpenHier.LogisticLevelExample
