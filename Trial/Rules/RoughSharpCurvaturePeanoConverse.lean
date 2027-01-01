import Trial.Rules.RoughSharpCurvatureTwoPoint
import Trial.Rules.RoughSharpCurvatureConverse

/-!
# Recovery and quadratic rigidity for curvature Jensen gaps

The recovery theorem writes the symmetric second-difference limit entirely in
terms of the probability measure.  The rigidity theorem is stronger than a
pointwise second-derivative conclusion: equal upper and lower two-point
constants make the quadratic correction both convex and concave, hence affine
on the whole closed interval.  No differentiability is needed for rigidity.
-/

noncomputable section

namespace SafeAgents.SharpCurvaturePeanoConverse

open Filter MeasureTheory Set Function
open scoped Topology
open SafeAgents

/-- A function which is both convex and concave on a nondegenerate closed
interval is the restriction of an affine function. -/
theorem exists_affine_eqOn_of_convexOn_concaveOn {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hconv : ConvexOn ℝ (Icc a b) g)
    (hconc : ConcaveOn ℝ (Icc a b) g) :
    ∃ A B : ℝ, EqOn g (fun x => A * x + B) (Icc a b) := by
  let A : ℝ := (g b - g a) / (b - a)
  let B : ℝ := g a - A * a
  refine ⟨A, B, ?_⟩
  intro x hx
  let t : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
  have ht10 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have htsum : (1 - t) + t = 1 := by ring
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hconv' : g ((1 - t) • a + t • b) ≤ (1 - t) • g a + t • g b :=
    hconv.2 ha hb ht10 ht0 htsum
  have hconc' : (1 - t) • g a + t • g b ≤ g ((1 - t) • a + t • b) :=
    hconc.2 ha hb ht10 ht0 htsum
  simp only [smul_eq_mul] at hconv' hconc'
  have hcombo : (1 - t) * a + t * b = x := by
    dsimp only [t]
    field_simp [ne_of_gt hba]
    ring
  have heq : g x = (1 - t) * g a + t * g b := by
    rw [← hcombo]
    exact le_antisymm hconv' hconc'
  rw [heq]
  dsimp only [A, B, t]
  field_simp [ne_of_gt hba]
  ring

/-- Equal upper and lower two-point Jensen--variance constants force `f` to be
quadratic with leading coefficient `-c / 2` on the entire closed interval. -/
theorem exists_quadratic_eqOn_of_equal_twoPoint {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hupper : SharpCurvatureConverse.UpperTwoPoint f a b c)
    (hlower : SharpCurvatureConverse.LowerTwoPoint f a b c) :
    ∃ A B : ℝ, EqOn f (fun x => A * x + B - (c / 2) * x ^ 2) (Icc a b) := by
  let g : ℝ → ℝ := fun x => f x + (c / 2) * x ^ 2
  have hconv : ConvexOn ℝ (Icc a b) g :=
    SharpCurvatureConverse.convexOn_add_quadratic_of_upperTwoPoint hupper
  have hneg : ConvexOn ℝ (Icc a b) (fun x => -g x) := by
    simpa only [g, neg_add, sub_eq_add_neg] using
      (SharpCurvatureConverse.convexOn_neg_sub_quadratic_of_lowerTwoPoint hlower)
  have hconc : ConcaveOn ℝ (Icc a b) g := by
    refine ⟨hconv.1, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := hneg.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h ⊢
    linarith
  obtain ⟨A, B, hAB⟩ := exists_affine_eqOn_of_convexOn_concaveOn hab hconv hconc
  refine ⟨A, B, ?_⟩
  intro x hx
  have h := hAB hx
  dsimp only [g] at h
  change f x = A * x + B - (c / 2) * x ^ 2
  linarith

/-- Both endpoint atoms of a two-Dirac law lie in an interval almost everywhere,
without any ordering or nondegeneracy assumption on the atoms. -/
theorem ae_diracMixture_mem_Icc_of_endpoints {a b x y q : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∀ᵐ z ∂SharpMeasure.diracMixture x y q, z ∈ Icc a b := by
  rw [SharpMeasure.diracMixture, MeasureTheory.ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 hx) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 hy) _⟩

/-- Equal universal Jensen--variance constants give quadratic rigidity on the
whole interval, using only the two-point laws contained in the hypothesis. -/
theorem exists_quadratic_eqOn_of_forall_probability_equal_constants
    {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        c / 2 * SharpMeasureVariance.variance μ ≤
          f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ))
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ) ≤
          c / 2 * SharpMeasureVariance.variance μ) :
    ∃ A B : ℝ, EqOn f (fun x => A * x + B - (c / 2) * x ^ 2) (Icc a b) := by
  apply exists_quadratic_eqOn_of_equal_twoPoint hab
  · intro x y q hx hy hq0 hq1
    let : IsProbabilityMeasure (SharpMeasure.diracMixture x y q) :=
      SharpMeasure.isProbabilityMeasure_diracMixture hq0 hq1
    exact hupper _ (ae_diracMixture_mem_Icc_of_endpoints hx hy)
  · intro x y q hx hy hq0 hq1
    let : IsProbabilityMeasure (SharpMeasure.diracMixture x y q) :=
      SharpMeasure.isProbabilityMeasure_diracMixture hq0 hq1
    exact hlower _ (ae_diracMixture_mem_Icc_of_endpoints hx hy)

/-- A function agreeing on the support interval with
`A * x + B - (c / 2) * x²` has exact Jensen gap `(c / 2) * variance`.
All integrability follows from compact almost-everywhere support. -/
theorem jensenGap_eq_of_eqOn_quadratic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {a b A B c : ℝ}
    (hQ : EqOn f (fun x => A * x + B - (c / 2) * x ^ 2) (Icc a b))
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
      c / 2 * SharpMeasureVariance.variance μ := by
  let Q : ℝ → ℝ := fun x => A * x + B - (c / 2) * x ^ 2
  change EqOn f Q (Icc a b) at hQ
  have hid : Integrable (fun x : ℝ => x) μ :=
    SharpMeasure.integrable_id_of_ae_mem_Icc hμ
  have hmean : SharpMeasureVariance.mean μ ∈ Icc a b :=
    ⟨SharpMeasure.lower_endpoint_le_integral_id hμ hid,
      SharpMeasure.integral_id_le_upper_endpoint hμ hid⟩
  have hsq : Integrable
      (fun x : ℝ => (x - SharpMeasureVariance.mean μ) ^ 2) μ :=
    SharpMeasureVariance.integrable_sq_sub_mean_of_ae_mem_Icc hμ
  have hlin : Integrable
      (fun x : ℝ => (A - c * SharpMeasureVariance.mean μ) *
        (x - SharpMeasureVariance.mean μ)) μ :=
    (hid.sub (integrable_const (μ := μ) (SharpMeasureVariance.mean μ))).const_mul _
  have hconstplus : Integrable (fun x : ℝ =>
      Q (SharpMeasureVariance.mean μ) +
        (A - c * SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ)) μ :=
    (integrable_const (μ := μ) _).add hlin
  have hquad : Integrable (fun x : ℝ =>
      (c / 2) * (x - SharpMeasureVariance.mean μ) ^ 2) μ := hsq.const_mul _
  have hAe : f =ᵐ[μ] (fun x : ℝ =>
      Q (SharpMeasureVariance.mean μ) +
        (A - c * SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        (c / 2) * (x - SharpMeasureVariance.mean μ) ^ 2) := by
    filter_upwards [hμ] with x hx
    rw [hQ hx]
    dsimp only [Q]
    ring
  have hIntExpanded : (∫ x : ℝ,
      Q (SharpMeasureVariance.mean μ) +
        (A - c * SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        (c / 2) * (x - SharpMeasureVariance.mean μ) ^ 2 ∂μ) =
      Q (SharpMeasureVariance.mean μ) - c / 2 * SharpMeasureVariance.variance μ := by
    rw [integral_sub hconstplus hquad]
    rw [integral_add (integrable_const (μ := μ) _) hlin]
    rw [integral_const_mul, integral_const_mul]
    rw [SharpMeasureVariance.integral_sub_mean hid]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero,
      SharpMeasureVariance.variance]
  calc
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
        Q (SharpMeasureVariance.mean μ) - (∫ x : ℝ,
          Q (SharpMeasureVariance.mean μ) +
            (A - c * SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
            (c / 2) * (x - SharpMeasureVariance.mean μ) ^ 2 ∂μ) := by
      rw [hQ hmean, integral_congr_ae hAe]
    _ = Q (SharpMeasureVariance.mean μ) -
        (Q (SharpMeasureVariance.mean μ) - c / 2 * SharpMeasureVariance.variance μ) := by
      rw [hIntExpanded]
    _ = c / 2 * SharpMeasureVariance.variance μ := by ring

/-- Equal two-point constants imply the exact gap formula for every probability
measure supported on the interval, not merely for two-point measures. -/
theorem jensenGap_eq_of_equal_twoPoint {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hupper : SharpCurvatureConverse.UpperTwoPoint f a b c)
    (hlower : SharpCurvatureConverse.LowerTwoPoint f a b c)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
      c / 2 * SharpMeasureVariance.variance μ := by
  obtain ⟨A, B, hAB⟩ := exists_quadratic_eqOn_of_equal_twoPoint hab hupper hlower
  exact jensenGap_eq_of_eqOn_quadratic hAB hμ

/-- Equal universal constants give both quadratic rigidity and the exact gap
formula for every supported probability measure. -/
theorem jensenGap_eq_of_forall_probability_equal_constants
    {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        c / 2 * SharpMeasureVariance.variance μ ≤
          f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ))
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ) ≤
          c / 2 * SharpMeasureVariance.variance μ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
      c / 2 * SharpMeasureVariance.variance μ := by
  obtain ⟨A, B, hAB⟩ :=
    exists_quadratic_eqOn_of_forall_probability_equal_constants hab hlower hupper
  exact jensenGap_eq_of_eqOn_quadratic hAB hμ

/-- **Measure-theoretic recovery formula.**  The normalized Jensen gap of the
symmetric two-point law converges to minus the second derivative. -/
theorem tendsto_normalized_symmetricMeasureGap {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    Tendsto
      (fun h : ℝ =>
        2 * (f (SharpMeasureVariance.mean (SharpCurvatureConverse.symmetricMeasure x h)) -
          (∫ y, f y ∂SharpCurvatureConverse.symmetricMeasure x h)) /
        SharpMeasureVariance.variance (SharpCurvatureConverse.symmetricMeasure x h))
      (𝓝[>] 0) (𝓝 (-deriv (deriv f) x)) := by
  simpa only [SharpCurvatureConverse.jensenGap_symmetricMeasure,
    SharpCurvatureConverse.variance_symmetricMeasure] using
    (SharpCurvatureConverse.tendsto_normalized_symmetricGap hf hx)

/-- The sign-corrected recovery formula converges to `f'' x` itself. -/
theorem tendsto_neg_normalized_symmetricMeasureGap {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    Tendsto
      (fun h : ℝ =>
        -(2 * (f (SharpMeasureVariance.mean (SharpCurvatureConverse.symmetricMeasure x h)) -
          (∫ y, f y ∂SharpCurvatureConverse.symmetricMeasure x h)) /
        SharpMeasureVariance.variance (SharpCurvatureConverse.symmetricMeasure x h)))
      (𝓝[>] 0) (𝓝 (deriv (deriv f) x)) := by
  simpa only [neg_neg] using (tendsto_normalized_symmetricMeasureGap hf hx).neg

/-- For the logarithm, the normalized symmetric-measure recovery limit is
`1 / x²`, equivalently `-log'' x`. -/
theorem tendsto_normalized_symmetricMeasureGap_log {m M x : ℝ}
    (hm : 0 < m) (hx : x ∈ Ioo m M) :
    Tendsto
      (fun h : ℝ =>
        2 * (Real.log (SharpMeasureVariance.mean
            (SharpCurvatureConverse.symmetricMeasure x h)) -
          (∫ y, Real.log y ∂SharpCurvatureConverse.symmetricMeasure x h)) /
        SharpMeasureVariance.variance (SharpCurvatureConverse.symmetricMeasure x h))
      (𝓝[>] 0) (𝓝 (1 / x ^ 2)) := by
  have hf : ContDiffOn ℝ 2 Real.log (Icc m M) := by
    apply Real.contDiffOn_log.mono
    intro y hy
    exact (hm.trans_le hy.1).ne'
  have h := tendsto_normalized_symmetricMeasureGap hf hx
  rw [SharpCurvature.deriv_deriv_log] at h
  simpa only [neg_neg, one_div] using h

end SafeAgents.SharpCurvaturePeanoConverse
