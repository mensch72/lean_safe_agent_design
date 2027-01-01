import Trial.Rules.RoughSharpVariance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Variance-sensitive exponential concentration for independent finite draws

For a centred coordinate bounded after scaling by `lam`, the second-order estimate
for the exponential gives `exp x ≤ 1 + x + x²`.  Averaging therefore bounds the
coordinate MGF by `exp (lam² * variance)`.  Independence multiplies these bounds.
Chernoff's method with the constrained optimiser then gives a Bernstein-type
two-regime tail estimate.  All expectations are the repository's finite
`drawMean`; no additional measurability hypotheses are needed because every
coordinate space and every support is finite.
-/

namespace SafeAgents.Events.Bernstein

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.BoundedDifferencesSharpness

variable {Ξ : Type}

/-- Monotonicity of a finite real product when all left factors are nonnegative. -/
theorem prod_le_prod_of_nonneg {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert a s ha ih =>
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
      have hfs : ∀ i ∈ s, 0 ≤ f i := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hfgs : ∀ i ∈ s, f i ≤ g i := by
        intro i hi
        exact hfg i (Finset.mem_insert_of_mem hi)
      have hprod : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs) hprod hga

/-- The mean of a real function under one finite coordinate law. -/
def axisMean (u : Finset Ξ) (w : Ξ → ℝ) (g : Ξ → ℝ) : ℝ :=
  ∑ x ∈ u, w x * g x

/-- A coordinate function centred at its finite-law mean. -/
def axisCenter (u : Finset Ξ) (w : Ξ → ℝ) (g : Ξ → ℝ) (x : Ξ) : ℝ :=
  g x - axisMean u w g

/-- The second moment of a centred coordinate function. -/
def axisVariance (u : Finset Ξ) (w : Ξ → ℝ) (g : Ξ → ℝ) : ℝ :=
  ∑ x ∈ u, w x * (axisCenter u w g x) ^ 2

/-- The second-order exponential estimate on the unit interval. -/
theorem exp_le_one_add_self_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

/-- Centring makes the weighted first moment zero. -/
theorem weighted_axisCenter (u : Finset Ξ) {w : Ξ → ℝ}
    (hw : w ∈ lawsOn u.toList) (g : Ξ → ℝ) :
    ∑ x ∈ u, w x * axisCenter u w g x = 0 := by
  simp only [axisCenter, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    laws_sum hw, one_mul, axisMean, sub_self]

/-- A finite weighted sum of exponentials is nonnegative. -/
theorem weighted_exp_nonneg (u : Finset Ξ) {w : Ξ → ℝ}
    (hw : w ∈ lawsOn u.toList) (g : Ξ → ℝ) (lam : ℝ) :
    0 ≤ ∑ x ∈ u, w x * Real.exp (lam * g x) := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (Real.exp_pos _).le

/-- **One-coordinate variance-sensitive MGF estimate.**  If every supported
scaled centred value has absolute value at most one, the weighted MGF is at most
`exp (lam² * variance)`. -/
theorem weighted_exp_le_exp_sq_axisVariance (u : Finset Ξ) {w : Ξ → ℝ}
    (hw : w ∈ lawsOn u.toList) (g : Ξ → ℝ) {lam : ℝ}
    (hlam : ∀ x ∈ u, |lam * axisCenter u w g x| ≤ 1) :
    (∑ x ∈ u, w x * Real.exp (lam * axisCenter u w g x)) ≤
      Real.exp (lam ^ 2 * axisVariance u w g) := by
  let X := axisCenter u w g
  have hcenter : ∑ x ∈ u, w x * X x = 0 := weighted_axisCenter u hw g
  have hmass : ∑ x ∈ u, w x = 1 := laws_sum hw
  have hpoint : ∀ x ∈ u, Real.exp (lam * X x) ≤ 1 + lam * X x + (lam * X x) ^ 2 := by
    intro x hx
    exact exp_le_one_add_self_add_sq (hlam x hx)
  calc
    (∑ x ∈ u, w x * Real.exp (lam * axisCenter u w g x)) =
        ∑ x ∈ u, w x * Real.exp (lam * X x) := rfl
    _ ≤ ∑ x ∈ u, w x * (1 + lam * X x + (lam * X x) ^ 2) := by
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hpoint x hx) (hw.1 x)
    _ = ∑ x ∈ u, (w x + lam * (w x * X x) + lam ^ 2 * (w x * (X x) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ x ∈ u, w x) + lam * (∑ x ∈ u, w x * X x) +
        lam ^ 2 * (∑ x ∈ u, w x * (X x) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 1 + lam ^ 2 * axisVariance u w g := by
      rw [hmass, hcenter]
      simp [axisVariance, X]
    _ ≤ Real.exp (lam ^ 2 * axisVariance u w g) := by
      have h := Real.add_one_le_exp (lam ^ 2 * axisVariance u w g)
      linarith

variable {J : Type} [Fintype J] [DecidableEq J]
variable {t : J → Finset Ξ} {w : J → Ξ → ℝ} {g : J → Ξ → ℝ}

/-- The sum of independently drawn, separately centred coordinate functions. -/
def independentSum (t : J → Finset Ξ) (w : J → Ξ → ℝ) (g : J → Ξ → ℝ)
    (θ : J → Ξ) : ℝ :=
  ∑ j, axisCenter (t j) (w j) (g j) (θ j)

/-- The sum of the coordinate variances. -/
def totalVariance (t : J → Finset Ξ) (w : J → Ξ → ℝ) (g : J → Ξ → ℝ) : ℝ :=
  ∑ j, axisVariance (t j) (w j) (g j)

/-- The independent centred sum has mean zero. -/
theorem drawMean_independentSum (hw : w ∈ lawsOf t) :
    drawMean t w (independentSum t w g) = 0 := by
  classical
  unfold independentSum
  rw [drawMean_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [drawMean_coord hw (fun k x => axisCenter (t k) (w k) (g k) x) j]
  exact weighted_axisCenter (t j) (hw j) (g j)

/-- The MGF of an independent sum factorises into coordinate MGFs. -/
theorem drawMean_exp_independentSum (lam : ℝ) :
    drawMean t w (fun θ => Real.exp (lam * independentSum t w g θ)) =
      ∏ j, ∑ x ∈ t j, w j x * Real.exp (lam * axisCenter (t j) (w j) (g j) x) := by
  classical
  calc
    drawMean t w (fun θ => Real.exp (lam * independentSum t w g θ)) =
        drawMean t w (fun θ => ∏ j,
          Real.exp (lam * axisCenter (t j) (w j) (g j) (θ j))) := by
      apply drawMean_congr
      intro θ _
      unfold independentSum
      rw [Finset.mul_sum, Real.exp_sum]
    _ = _ := drawMean_prod t w
      (fun j x => Real.exp (lam * axisCenter (t j) (w j) (g j) x))

/-- **Variance-sensitive MGF bound for independent finite draws.**  The
hypothesis is precisely that every supported scaled centred coordinate lies in
`[-1, 1]`; there are no measurability or integrability side conditions in this
finite model. -/
theorem drawMean_exp_independentSum_le (hw : w ∈ lawsOf t) {lam : ℝ}
    (hlam : ∀ j x, x ∈ t j → |lam * axisCenter (t j) (w j) (g j) x| ≤ 1) :
    drawMean t w (fun θ => Real.exp (lam * independentSum t w g θ)) ≤
      Real.exp (lam ^ 2 * totalVariance t w g) := by
  classical
  rw [drawMean_exp_independentSum]
  calc
    (∏ j, ∑ x ∈ t j, w j x * Real.exp (lam * axisCenter (t j) (w j) (g j) x)) ≤
        ∏ j, Real.exp (lam ^ 2 * axisVariance (t j) (w j) (g j)) := by
      apply prod_le_prod_of_nonneg
      · intro j _
        exact weighted_exp_nonneg (t j) (hw j)
          (axisCenter (t j) (w j) (g j)) lam
      · intro j _
        exact weighted_exp_le_exp_sq_axisVariance (t j) (hw j) (g j) (hlam j)
    _ = Real.exp (lam ^ 2 * totalVariance t w g) := by
      rw [totalVariance, Finset.mul_sum, Real.exp_sum]

/-- A uniform supported bound `M` gives the simple scaling condition
`|lam| * M ≤ 1`. -/
theorem drawMean_exp_independentSum_le_of_bound (hw : w ∈ lawsOf t) {lam M : ℝ}
    (hbound : ∀ j x, x ∈ t j → |axisCenter (t j) (w j) (g j) x| ≤ M)
    (hlam : |lam| * M ≤ 1) :
    drawMean t w (fun θ => Real.exp (lam * independentSum t w g θ)) ≤
      Real.exp (lam ^ 2 * totalVariance t w g) := by
  apply drawMean_exp_independentSum_le hw
  intro j x hx
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hbound j x hx) (abs_nonneg lam)).trans hlam

/-- The total variance is nonnegative for every finite product law. -/
theorem totalVariance_nonneg (hw : w ∈ lawsOf t) : 0 ≤ totalVariance t w g := by
  classical
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg ((hw j).1 x) (sq_nonneg _)

end SafeAgents.Events.Bernstein
