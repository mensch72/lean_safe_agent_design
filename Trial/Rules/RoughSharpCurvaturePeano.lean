import Trial.Rules.RoughSharpCurvatureGeneral

/-!
# Integral Taylor remainders for Jensen gaps

The oriented interval integral is convenient here: no change of variables is
needed before averaging over the probability measure.
-/

namespace SafeAgents.SharpCurvaturePeano

open MeasureTheory Set Function
open SafeAgents

/-- The second-order Taylor remainder, as an oriented interval integral. -/
noncomputable def secondOrderRemainder (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ t in c..x, (x - t) * deriv (deriv f) t

/-- Away from the endpoints of a segment, its second derivative within the
segment is the ordinary second derivative. -/
theorem iteratedDerivWithin_two_eq_deriv_deriv_of_mem_uIoo
    {f : ℝ → ℝ} {a b c x t : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b)
    (hcx : c ≠ x) (ht : t ∈ uIoo c x) :
    iteratedDerivWithin 2 f (uIcc c x) t = deriv (deriv f) t := by
  have htIoo : t ∈ Ioo a b := by
    rcases le_total c x with h | h
    · rw [uIoo_of_le h] at ht
      constructor <;> linarith [hc.1, hc.2, hx.1, hx.2, ht.1, ht.2]
    · rw [uIoo_of_ge h] at ht
      constructor <;> linarith [hc.1, hc.2, hx.1, hx.2, ht.1, ht.2]
  have hcont : ContDiffAt ℝ 2 f t :=
    hf.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hcx) hcont
    (uIoo_subset_uIcc_self ht)]
  change iteratedDeriv (1 + 1) f t = deriv (deriv f) t
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Taylor's formula of order one with the exact integral remainder.  The
additional ambient differentiability at `c` identifies the first coefficient
with `deriv f c`, including when `c` is an endpoint of `[a,b]`. -/
theorem taylor_secondOrderRemainder_of_contDiffOn
    {f : ℝ → ℝ} {a b c x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hfd : DifferentiableAt ℝ f c)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    f x = f c + deriv f c * (x - c) + secondOrderRemainder f c x := by
  by_cases hcx : c = x
  · subst x
    simp [secondOrderRemainder]
  have hsub : uIcc c x ⊆ Icc a b := uIcc_subset_Icc hc hx
  have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) f (uIcc c x) := by
    convert hf.mono hsub using 1 <;> norm_num
  have htaylor : taylorWithinEval f 1 (uIcc c x) c x =
      f c + derivWithin f (uIcc c x) c * (x - c) := by
    rw [show 1 = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [iteratedDerivWithin_one]
    ring
  have hu : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_uIcc hcx
  have hderiv : derivWithin f (uIcc c x) c = deriv f c :=
    hfd.derivWithin (hu c left_mem_uIcc)
  have h := taylor_integral_remainder (n := 1) (x := x) (x₀ := c) hf'
  rw [htaylor, hderiv] at h
  have hcongr : (uIoo c x).EqOn
      (fun t => ((x - t) ^ (1 : ℕ) / Nat.factorial 1) •
        iteratedDerivWithin ((1 : ℕ) + 1) f (uIcc c x) t)
      (fun t => (x - t) * deriv (deriv f) t) := by
    intro t ht
    dsimp only
    rw [show (1 : ℕ) + 1 = 2 by rfl]
    rw [iteratedDerivWithin_two_eq_deriv_deriv_of_mem_uIoo hf hc hx hcx ht]
    norm_num [smul_eq_mul]
  rw [intervalIntegral.integral_congr_uIoo hcongr] at h
  dsimp only [secondOrderRemainder]
  linarith

/-- The integral of the linear Taylor weight is half the squared distance. -/
theorem intervalIntegral_taylor_weight (c x : ℝ) :
    (∫ t in c..x, (x - t)) = (x - c) ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t => x * t - t ^ 2 / 2
  have hderiv : ∀ t ∈ uIcc c x, HasDerivAt F (x - t) t := by
    intro t _
    dsimp only [F]
    convert ((hasDerivAt_id t).const_mul x).sub
      (((hasDerivAt_id t).pow 2).div_const 2) using 1
    · ext u
      dsimp
    · norm_num [id_eq] <;> ring
  have hint : IntervalIntegrable (fun t : ℝ => x - t) volume c x :=
    (continuousOn_const.sub continuousOn_id).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

set_option maxHeartbeats 1000000 in
/-- The weighted ordinary second derivative is interval integrable on every
segment contained in the domain. -/
theorem intervalIntegrable_taylor_integrand
    {f : ℝ → ℝ} {a b c x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun t => (x - t) * deriv (deriv f) t) volume c x := by
  by_cases hcx : c = x
  · subst x
    simp
  have hsub : uIcc c x ⊆ Icc a b := uIcc_subset_Icc hc hx
  have hf' : ContDiffOn ℝ 2 f (uIcc c x) := hf.mono hsub
  have hu : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_uIcc hcx
  have hcont : ContinuousOn
      (fun t => (x - t) * iteratedDerivWithin 2 f (uIcc c x) t) (uIcc c x) :=
    (continuousOn_const.sub continuousOn_id).mul
      (hf'.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hu)
  have hint : IntervalIntegrable
      (fun t => (x - t) * iteratedDerivWithin 2 f (uIcc c x) t) volume c x :=
    hcont.intervalIntegrable
  refine hint.congr_uIoo ?_
  intro t ht
  dsimp only
  rw [iteratedDerivWithin_two_eq_deriv_deriv_of_mem_uIoo hf hc hx hcx ht]

/-- The oriented Taylor integral is monotone in the second derivative.  In the
reversed case both the weight and the interval orientation change sign. -/
theorem intervalIntegral_taylor_mono {u v : ℝ → ℝ} {c x : ℝ}
    (huv : ∀ t ∈ uIcc c x, u t ≤ v t)
    (hu : IntervalIntegrable (fun t => (x - t) * u t) volume c x)
    (hv : IntervalIntegrable (fun t => (x - t) * v t) volume c x) :
    (∫ t in c..x, (x - t) * u t) ≤ ∫ t in c..x, (x - t) * v t := by
  rcases le_total c x with hcx | hcx
  · rw [uIcc_of_le hcx] at huv
    apply intervalIntegral.integral_mono_on hcx hu hv
    intro t ht
    exact mul_le_mul_of_nonneg_left (huv t ht) (sub_nonneg.mpr ht.2)
  · rw [intervalIntegral.integral_symm x c, intervalIntegral.integral_symm x c]
    rw [uIcc_of_ge hcx] at huv
    have hcomp : (∫ t in x..c, (x - t) * v t) ≤
        ∫ t in x..c, (x - t) * u t := by
      apply intervalIntegral.integral_mono_on hcx hv.symm hu.symm
      intro t ht
      exact mul_le_mul_of_nonpos_left (huv t ht) (sub_nonpos.mpr ht.1)
    linarith

/-- The Taylor remainder is integrable: on the support it is the difference of
`f` and an integrable affine function. -/
theorem integrable_secondOrderRemainder
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hfd : DifferentiableAt ℝ f c)
    (hc : c ∈ Icc a b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hid : Integrable (fun x : ℝ => x) μ) (hfint : Integrable f μ) :
    Integrable (secondOrderRemainder f c) μ := by
  have hlin : Integrable (fun x : ℝ => deriv f c * (x - c)) μ :=
    (hid.sub (integrable_const (μ := μ) c)).const_mul _
  have haff : Integrable (fun x : ℝ => f c + deriv f c * (x - c)) μ :=
    (integrable_const (μ := μ) (f c)).add hlin
  apply (hfint.sub haff).congr
  filter_upwards [hμ] with x hx
  have h := taylor_secondOrderRemainder_of_contDiffOn hf hfd hc hx
  change f x - (f c + deriv f c * (x - c)) = secondOrderRemainder f c x
  linarith

/-- **Averaged integral Taylor representation**, with integrability explicit.
The linear term integrates to zero because `c` is the mean in the corollary
below; this version isolates the general algebraic averaging step at any `c`
for which the centered first moment vanishes. -/
theorem integral_taylor_add_secondOrderRemainder
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hfd : DifferentiableAt ℝ f c)
    (hc : c ∈ Icc a b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hid : Integrable (fun x : ℝ => x) μ) (hfint : Integrable f μ)
    (hcenter : (∫ x, (x - c) ∂μ) = 0) :
    (∫ x, f x ∂μ) = f c + ∫ x, secondOrderRemainder f c x ∂μ := by
  have hlin : Integrable (fun x : ℝ => deriv f c * (x - c)) μ :=
    (hid.sub (integrable_const (μ := μ) c)).const_mul _
  have haff : Integrable (fun x : ℝ => f c + deriv f c * (x - c)) μ :=
    (integrable_const (μ := μ) (f c)).add hlin
  have hrem : Integrable (secondOrderRemainder f c) μ :=
    integrable_secondOrderRemainder hf hfd hc hμ hid hfint
  have hpoint : f =ᵐ[μ] (fun x =>
      f c + deriv f c * (x - c) + secondOrderRemainder f c x) := by
    filter_upwards [hμ] with x hx
    exact taylor_secondOrderRemainder_of_contDiffOn hf hfd hc hx
  have haffint : (∫ x, f c + deriv f c * (x - c) ∂μ) = f c := by
    rw [integral_add (integrable_const (μ := μ) (f c)) hlin,
      integral_const_mul, hcenter]
    simp
  calc
    (∫ x, f x ∂μ) = ∫ x, (f c + deriv f c * (x - c) +
        secondOrderRemainder f c x) ∂μ := integral_congr_ae hpoint
    _ = (∫ x, f c + deriv f c * (x - c) ∂μ) +
        ∫ x, secondOrderRemainder f c x ∂μ :=
      integral_add ((integrable_const (μ := μ) (f c)).add hlin) hrem
    _ = f c + ∫ x, secondOrderRemainder f c x ∂μ := by rw [haffint]

/-- **Exact Jensen-gap remainder representation.**  Averaging Taylor's formula
kills the first-order term and moves the integral remainder to the right with
a minus sign. -/
theorem jensen_gap_eq_neg_integral_secondOrderRemainder_of_integrable
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : DifferentiableAt ℝ f (SharpMeasureVariance.mean μ))
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hid : Integrable (fun x : ℝ => x) μ) (hfint : Integrable f μ) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
      -∫ x, secondOrderRemainder f (SharpMeasureVariance.mean μ) x ∂μ := by
  have hmeanlo : a ≤ SharpMeasureVariance.mean μ :=
    SharpMeasure.lower_endpoint_le_integral_id hμ hid
  have hmeanhi : SharpMeasureVariance.mean μ ≤ b :=
    SharpMeasure.integral_id_le_upper_endpoint hμ hid
  have hmean : SharpMeasureVariance.mean μ ∈ Icc a b := ⟨hmeanlo, hmeanhi⟩
  have h := integral_taylor_add_secondOrderRemainder hf hfd hmean hμ hid hfint
    (SharpMeasureVariance.integral_sub_mean hid)
  linarith

/-- The exact remainder representation with all integrability derived from
compact almost-everywhere support. -/
theorem jensen_gap_eq_neg_integral_secondOrderRemainder_of_ae
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) =
      -∫ x, secondOrderRemainder f (SharpMeasureVariance.mean μ) x ∂μ := by
  have hid : Integrable (fun x : ℝ => x) μ :=
    SharpMeasure.integrable_id_of_ae_mem_Icc hμ
  have hmeanlo : a ≤ SharpMeasureVariance.mean μ :=
    SharpMeasure.lower_endpoint_le_integral_id hμ hid
  have hmeanhi : SharpMeasureVariance.mean μ ≤ b :=
    SharpMeasure.integral_id_le_upper_endpoint hμ hid
  exact jensen_gap_eq_neg_integral_secondOrderRemainder_of_integrable hf
    (hfd _ ⟨hmeanlo, hmeanhi⟩) hμ hid
    (SharpCurvature.integrable_of_continuousOn_of_ae_mem_Icc hf.continuousOn hμ)

end SafeAgents.SharpCurvaturePeano
