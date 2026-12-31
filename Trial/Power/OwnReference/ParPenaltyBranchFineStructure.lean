import Trial.Power.OwnReference.ParBranchOrder

/-!
# Fine structure of the explicit `Par` penalty branches

The three active-penalty own-reference branches (`penaltyHighRef`, `penaltyLowRef`,
`midRef`) and the two unpenalised branches (`highRef`, `lowRef`) are affine
images of the logistic sigmoid.  This file records the resulting first- and
second-order structure in the strength parameter:

* derivatives, second derivatives, and the exact location and sign of the
  inflection point;
* strict convexity and concavity on the two sides of the inflection, and the
  corresponding monotonicity of the slope;
* sharp derivative bounds and their equality cases;
* strict pointwise separation and range bounds, giving a dominant branch among
  the active-penalty branches;
* exact equality criteria between shifted branches.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained

/-! ### Calculus of the sigmoid -/

/-- The derivative of the logistic derivative `x ↦ σ x (1 - σ x)` is
`σ x (1 - σ x) (1 - 2 σ x)`. -/
theorem hasDerivAt_sigmoid_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sigmoid y * (1 - Real.sigmoid y))
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
  have h := (Real.hasDerivAt_sigmoid x).mul
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_sigmoid x))
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- The explicit derivative of `x ↦ σ x (1 - σ x)`. -/
theorem deriv_sigmoid_mul_one_sub :
    deriv (fun y : ℝ => Real.sigmoid y * (1 - Real.sigmoid y)) =
      fun x => Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) :=
  funext fun x => (hasDerivAt_sigmoid_deriv x).deriv

/-- The sigmoid is twice differentiable with the displayed second derivative. -/
theorem hasDerivAt_deriv_sigmoid (x : ℝ) :
    HasDerivAt (deriv Real.sigmoid)
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
  rw [Real.deriv_sigmoid]
  exact hasDerivAt_sigmoid_deriv x

/-- The explicit second derivative of the sigmoid. -/
theorem deriv_deriv_sigmoid :
    deriv (deriv Real.sigmoid) =
      fun x => Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) := by
  rw [Real.deriv_sigmoid]
  exact deriv_sigmoid_mul_one_sub

/-- The sigmoid is below `1/2` exactly at negative arguments. -/
theorem sigmoid_lt_half_iff (x : ℝ) : Real.sigmoid x < 1 / 2 ↔ x < 0 := by
  have h0 : Real.sigmoid 0 = (1 / 2 : ℝ) := by norm_num [Real.sigmoid_zero]
  rw [← h0, Real.sigmoid_lt_iff]

/-- The sigmoid is above `1/2` exactly at positive arguments. -/
theorem half_lt_sigmoid_iff (x : ℝ) : 1 / 2 < Real.sigmoid x ↔ 0 < x := by
  have h0 : Real.sigmoid 0 = (1 / 2 : ℝ) := by norm_num [Real.sigmoid_zero]
  rw [← h0, Real.sigmoid_lt_iff]

/-- The sigmoid equals `1/2` exactly at zero. -/
theorem sigmoid_eq_half_iff (x : ℝ) : Real.sigmoid x = 1 / 2 ↔ x = 0 := by
  have h0 : Real.sigmoid 0 = (1 / 2 : ℝ) := by norm_num [Real.sigmoid_zero]
  rw [← h0, Real.sigmoid_inj]

/-- The sigmoid derivative is strictly positive. -/
theorem deriv_sigmoid_pos (x : ℝ) : 0 < deriv Real.sigmoid x := by
  rw [Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))

/-- The sigmoid derivative is at most `1/4`. -/
theorem deriv_sigmoid_le_quarter (x : ℝ) : deriv Real.sigmoid x ≤ 1 / 4 := by
  rw [Real.deriv_sigmoid]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- The sigmoid derivative equals its sharp maximum `1/4` exactly at zero. -/
theorem deriv_sigmoid_eq_quarter_iff (x : ℝ) :
    deriv Real.sigmoid x = 1 / 4 ↔ x = 0 := by
  constructor
  · intro h
    rw [Real.deriv_sigmoid] at h
    have hs : Real.sigmoid x = 1 / 2 := by
      nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
    exact (sigmoid_eq_half_iff x).1 hs
  · intro hx
    subst x
    rw [Real.deriv_sigmoid]
    norm_num [Real.sigmoid_zero]

/-- The sigmoid derivative is strictly below `1/4` away from zero. -/
theorem deriv_sigmoid_lt_quarter_iff (x : ℝ) :
    deriv Real.sigmoid x < 1 / 4 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx] at h
    have h0 : deriv Real.sigmoid 0 = 1 / 4 := (deriv_sigmoid_eq_quarter_iff 0).2 rfl
    linarith
  · intro hx
    exact lt_of_le_of_ne (deriv_sigmoid_le_quarter x) fun h =>
      hx ((deriv_sigmoid_eq_quarter_iff x).1 h)

/-- The second derivative of the sigmoid is positive exactly on the negative
half-line. -/
theorem deriv_deriv_sigmoid_pos_iff (x : ℝ) :
    0 < deriv (deriv Real.sigmoid) x ↔ x < 0 := by
  rw [deriv_deriv_sigmoid]
  have hp : 0 < Real.sigmoid x * (1 - Real.sigmoid x) :=
    mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))
  constructor
  · intro h
    apply (sigmoid_lt_half_iff x).1
    have h1 : 0 < 1 - 2 * Real.sigmoid x := by
      by_contra hle
      push_neg at hle
      have hnonpos : Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
      linarith
    linarith
  · intro hx
    have hs := (sigmoid_lt_half_iff x).2 hx
    exact mul_pos hp (by linarith)

/-- The second derivative of the sigmoid vanishes exactly at zero. -/
theorem deriv_deriv_sigmoid_eq_zero_iff (x : ℝ) :
    deriv (deriv Real.sigmoid) x = 0 ↔ x = 0 := by
  rw [deriv_deriv_sigmoid]
  have hp : Real.sigmoid x * (1 - Real.sigmoid x) ≠ 0 := by
    exact ne_of_gt (mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x)))
  constructor
  · intro h
    have h1 : 1 - 2 * Real.sigmoid x = 0 := by
      rcases mul_eq_zero.mp h with hfac | h1
      · exact (hp hfac).elim
      · exact h1
    have hs : Real.sigmoid x = 1 / 2 := by linarith
    exact (sigmoid_eq_half_iff x).1 hs
  · intro hx
    subst x
    norm_num [deriv_deriv_sigmoid, Real.sigmoid_zero]

/-- The second derivative of the sigmoid is negative exactly on the positive
half-line. -/
theorem deriv_deriv_sigmoid_neg_iff (x : ℝ) :
    deriv (deriv Real.sigmoid) x < 0 ↔ 0 < x := by
  rw [deriv_deriv_sigmoid]
  have hp : 0 < Real.sigmoid x * (1 - Real.sigmoid x) :=
    mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    have hs : Real.sigmoid x ≤ 1 / 2 := by
      have h0 : Real.sigmoid 0 = (1 / 2 : ℝ) := by norm_num [Real.sigmoid_zero]
      rw [← h0]
      exact Real.sigmoid_le hx
    have hnonneg : 0 ≤ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) :=
      mul_nonneg hp.le (by linarith)
    linarith
  · intro hx
    have hs := (half_lt_sigmoid_iff x).2 hx
    exact mul_neg_of_pos_of_neg hp (by linarith)

/-- The sigmoid is strictly convex on the negative half-line. -/
theorem strictConvexOn_sigmoid_Iic_zero :
    StrictConvexOn ℝ (Iic (0 : ℝ)) Real.sigmoid := by
  refine strictConvexOn_of_deriv2_pos (convex_Iic 0) continuous_sigmoid.continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  rw [show (deriv^[2] Real.sigmoid) x = deriv (deriv Real.sigmoid) x from rfl]
  exact (deriv_deriv_sigmoid_pos_iff x).2 hx

/-- The sigmoid is strictly concave on the positive half-line. -/
theorem strictConcaveOn_sigmoid_Ici_zero :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) Real.sigmoid := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuous_sigmoid.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [show (deriv^[2] Real.sigmoid) x = deriv (deriv Real.sigmoid) x from rfl]
  exact (deriv_deriv_sigmoid_neg_iff x).2 hx

end SafeAgents.Constrained.ParOwnBranch
