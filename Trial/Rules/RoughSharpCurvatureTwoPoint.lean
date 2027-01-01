import Mathlib
import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# Converse curvature bounds from Jensen--variance inequalities

The proof uses quadratic perturbations and convexity, rather than a Taylor
limit.  All measure hypotheses below are required only for two-point Dirac
mixtures.
-/

noncomputable section

namespace SafeAgents.SharpCurvatureConverse

open MeasureTheory Set Filter
open scoped Topology
open SafeAgents

/-- A convex function on an interval has nonnegative second derivative at
interior points, expressed using explicitly supplied first and second
derivatives. -/
theorem second_deriv_nonneg_of_convexOn_Ioo {a b x : ℝ} {g g' : ℝ → ℝ} {g'' : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g)
    (hg' : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y)
    (hg'' : HasDerivAt g' g'' x) (hx : x ∈ Ioo a b) :
    0 ≤ g'' := by
  have hsub : ConvexOn ℝ (Ioo a b) g :=
    hg.subset Ioo_subset_Icc_self (convex_Ioo a b)
  have hmono0 : MonotoneOn (deriv g) (Ioo a b) :=
    hsub.monotoneOn_deriv (fun y hy => (hg' y hy).differentiableAt)
  have hmono : MonotoneOn g' (Ioo a b) := by
    intro u hu v hv huv
    have h := hmono0 hu hv huv
    rwa [(hg' u hu).deriv, (hg' v hv).deriv] at h
  have h := hmono.derivWithin_nonneg (x := x) (s := Ioo a b)
  rw [derivWithin_of_isOpen isOpen_Ioo hx, hg''.deriv] at h
  exact h

/-- The upper Jensen--variance inequality, required only for two-point Dirac
mixtures whose atoms lie in `[a,b]`.  Here `q` is the mass at `y`. -/
noncomputable def UpperTwoPoint (f : ℝ → ℝ) (a b A : ℝ) : Prop :=
  ∀ x y q : ℝ, x ∈ Icc a b → y ∈ Icc a b → 0 ≤ q → q ≤ 1 →
    f (SharpMeasureVariance.mean (SharpMeasure.diracMixture x y q)) -
        (∫ z, f z ∂SharpMeasure.diracMixture x y q) ≤
      A / 2 * SharpMeasureVariance.variance (SharpMeasure.diracMixture x y q)

/-- The lower Jensen--variance inequality for two-point Dirac mixtures. -/
noncomputable def LowerTwoPoint (f : ℝ → ℝ) (a b B : ℝ) : Prop :=
  ∀ x y q : ℝ, x ∈ Icc a b → y ∈ Icc a b → 0 ≤ q → q ≤ 1 →
    B / 2 * SharpMeasureVariance.variance (SharpMeasure.diracMixture x y q) ≤
      f (SharpMeasureVariance.mean (SharpMeasure.diracMixture x y q)) -
        ∫ z, f z ∂SharpMeasure.diracMixture x y q

/-- The upper two-point Jensen--variance inequality says precisely that adding
`A / 2 * x²` makes `f` convex. -/
theorem convexOn_add_quadratic_of_upperTwoPoint {f : ℝ → ℝ} {a b A : ℝ}
    (h : UpperTwoPoint f a b A) :
    ConvexOn ℝ (Icc a b) (fun x => f x + (A / 2) * x ^ 2) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hu_eq : u = 1 - v := by linarith
  subst u
  have hupper := h x y v hx hy hv (by linarith)
  rw [SharpMeasureVariance.mean_diracMixture hv (by linarith),
    SharpMeasure.integral_diracMixture hv (by linarith),
    SharpMeasureVariance.variance_diracMixture hv (by linarith)] at hupper
  dsimp only [smul_eq_mul]
  nlinarith [hupper]

/-- The lower two-point Jensen--variance inequality says precisely that
`-f - B / 2 * x²` is convex. -/
theorem convexOn_neg_sub_quadratic_of_lowerTwoPoint {f : ℝ → ℝ} {a b B : ℝ}
    (h : LowerTwoPoint f a b B) :
    ConvexOn ℝ (Icc a b) (fun x => -f x - (B / 2) * x ^ 2) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hu_eq : u = 1 - v := by linarith
  subst u
  have hlower := h x y v hx hy hv (by linarith)
  rw [SharpMeasureVariance.mean_diracMixture hv (by linarith),
    SharpMeasure.integral_diracMixture hv (by linarith),
    SharpMeasureVariance.variance_diracMixture hv (by linarith)] at hlower
  dsimp only [smul_eq_mul]
  nlinarith [hlower]

private theorem hasDerivAt_quadratic (A x : ℝ) :
    HasDerivAt (fun y : ℝ => (A / 2) * y ^ 2) (A * x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (A / 2) using 1 <;>
    simp only [id_eq, Pi.pow_apply] <;> ring

private theorem hasDerivAt_linear (A x : ℝ) :
    HasDerivAt (fun y : ℝ => A * y) A x := by
  simpa using (hasDerivAt_id x).const_mul A

/-- **Necessity of the upper curvature bound.**  If the upper Jensen--variance
inequality holds for every two-point Dirac mixture in `[a,b]`, then
`-A ≤ f''` at every interior point where `f` and `f'` are differentiable. -/
theorem deriv_deriv_ge_neg_of_upperTwoPoint {f : ℝ → ℝ} {a b A x : ℝ}
    (hf : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y)
    (hf2 : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv f) y)
    (h : UpperTwoPoint f a b A) (hx : x ∈ Ioo a b) :
    -A ≤ deriv (deriv f) x := by
  let g : ℝ → ℝ := fun y => f y + (A / 2) * y ^ 2
  let g' : ℝ → ℝ := fun y => deriv f y + A * y
  have hg : ConvexOn ℝ (Icc a b) g := by
    exact convexOn_add_quadratic_of_upperTwoPoint h
  have hg' : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y := by
    intro y hy
    convert (hf y hy).hasDerivAt.add (hasDerivAt_quadratic A y) using 1 <;>
      simp [g, g']
  have hg'' : HasDerivAt g' (deriv (deriv f) x + A) x := by
    convert (hf2 x hx).hasDerivAt.add (hasDerivAt_linear A x) using 1 <;>
      simp [g']
  have hn := second_deriv_nonneg_of_convexOn_Ioo hg hg' hg'' hx
  linarith

/-- **Necessity of the lower curvature bound.**  If the lower Jensen--variance
inequality holds for every two-point Dirac mixture in `[a,b]`, then
`f'' ≤ -B` at every interior point where `f` and `f'` are differentiable. -/
theorem deriv_deriv_le_neg_of_lowerTwoPoint {f : ℝ → ℝ} {a b B x : ℝ}
    (hf : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y)
    (hf2 : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv f) y)
    (h : LowerTwoPoint f a b B) (hx : x ∈ Ioo a b) :
    deriv (deriv f) x ≤ -B := by
  let g : ℝ → ℝ := fun y => -f y - (B / 2) * y ^ 2
  let g' : ℝ → ℝ := fun y => -deriv f y - B * y
  have hg : ConvexOn ℝ (Icc a b) g := by
    exact convexOn_neg_sub_quadratic_of_lowerTwoPoint h
  have hg' : ∀ y ∈ Ioo a b, HasDerivAt g (g' y) y := by
    intro y hy
    convert (hf y hy).hasDerivAt.neg.sub (hasDerivAt_quadratic B y) using 1 <;>
      simp [g, g']
  have hg'' : HasDerivAt g' (-deriv (deriv f) x - B) x := by
    convert (hf2 x hx).hasDerivAt.neg.sub (hasDerivAt_linear B x) using 1 <;>
      simp [g']
  have hn := second_deriv_nonneg_of_convexOn_Ioo hg hg' hg'' hx
  linarith

/-- Both pointwise curvature bounds are necessary, under the two-point
Jensen--variance hypotheses. -/
theorem curvature_bounds_of_twoPoint {f : ℝ → ℝ} {a b A B x : ℝ}
    (hf : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y)
    (hf2 : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv f) y)
    (hupper : UpperTwoPoint f a b A) (hlower : LowerTwoPoint f a b B)
    (hx : x ∈ Ioo a b) :
    -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B :=
  ⟨deriv_deriv_ge_neg_of_upperTwoPoint hf hf2 hupper hx,
    deriv_deriv_le_neg_of_lowerTwoPoint hf hf2 hlower hx⟩

/-- Interior `ContDiffOn ℝ 2` regularity supplies both differentiability
hypotheses used above. -/
theorem differentiableAt_and_deriv_of_contDiffOn_two {f : ℝ → ℝ} {a b y : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hy : y ∈ Ioo a b) :
    DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y := by
  have hmem : Icc a b ∈ 𝓝 y := by
    rw [← mem_interior_iff_mem_nhds, interior_Icc]
    exact hy
  have hct : ContDiffAt ℝ 2 f y := hf.contDiffAt hmem
  constructor
  · exact hct.differentiableAt (by norm_num)
  · exact (hct.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- `ContDiffOn` version of the necessity of both curvature bounds. -/
theorem curvature_bounds_of_contDiffOn_twoPoint {f : ℝ → ℝ} {a b A B x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hupper : UpperTwoPoint f a b A) (hlower : LowerTwoPoint f a b B)
    (hx : x ∈ Ioo a b) :
    -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B := by
  apply curvature_bounds_of_twoPoint
    (fun y hy => (differentiableAt_and_deriv_of_contDiffOn_two hf hy).1)
    (fun y hy => (differentiableAt_and_deriv_of_contDiffOn_two hf hy).2)
    hupper hlower hx

end SafeAgents.SharpCurvatureConverse
