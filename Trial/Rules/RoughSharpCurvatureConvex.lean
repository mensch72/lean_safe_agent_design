import Mathlib

/-!
# Quadratic perturbations with nonnegative second derivative

These lemmas isolate the convex-analysis step in the strong-concavity Jensen
argument.  Regularity is needed only on the interior of the convex domain;
continuity of the original function is needed on the whole domain.
-/

namespace SafeAgents.SharpCurvature

open Set Filter

/-- Adding `A / 2 * x²` makes a function convex when its second derivative
is at least `-A` on the interior of a convex domain. -/
theorem convexOn_add_quadratic_of_deriv2_ge_neg {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ} {A : ℝ} (hf : ContinuousOn f D)
    (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hA : ∀ x ∈ interior D, -A ≤ deriv (deriv f) x) :
    ConvexOn ℝ D (fun x => f x + (A / 2) * x ^ 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg hD
    (f' := fun x => deriv f x + A * x)
    (f'' := fun x => deriv (deriv f) x + A)
  · exact hf.add (by fun_prop)
  · intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      ((hf' x hx).differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
    have hq : HasDerivAt (fun y : ℝ => (A / 2) * y ^ 2) (A * x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul (A / 2) using 1 <;>
        simp only [id_eq, Pi.pow_apply] <;> ring
    exact (hfx.add hq).hasDerivWithinAt
  · intro x hx
    have hfx : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      ((hf'' x hx).differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => A * y) A x := by
      simpa using (hasDerivAt_id x).const_mul A
    exact (hfx.add hlin).hasDerivWithinAt
  · intro x hx
    linarith [hA x hx]

/-- Subtracting `B / 2 * x²` from `-f` gives a convex function when the
second derivative of `f` is at most `-B` on the interior of the domain. -/
theorem convexOn_neg_sub_quadratic_of_deriv2_le_neg {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f D)
    (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hB : ∀ x ∈ interior D, deriv (deriv f) x ≤ -B) :
    ConvexOn ℝ D (fun x => -f x - (B / 2) * x ^ 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg hD
    (f' := fun x => -deriv f x - B * x)
    (f'' := fun x => -deriv (deriv f) x - B)
  · exact hf.neg.sub (by fun_prop)
  · intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      ((hf' x hx).differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
    have hq : HasDerivAt (fun y : ℝ => (B / 2) * y ^ 2) (B * x) x := by
      convert ((hasDerivAt_id x).pow 2).const_mul (B / 2) using 1 <;>
        simp only [id_eq, Pi.pow_apply] <;> ring
    exact (hfx.neg.sub hq).hasDerivWithinAt
  · intro x hx
    have hfx : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      ((hf'' x hx).differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => B * y) B x := by
      simpa using (hasDerivAt_id x).const_mul B
    exact (hfx.neg.sub hlin).hasDerivWithinAt
  · intro x hx
    linarith [hB x hx]

end SafeAgents.SharpCurvature
