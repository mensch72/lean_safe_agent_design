import Trial.Rules.RoughSharpCurvatureGeneral

/-!
# Converse bounds for the curvature Jensen--variance inequalities

Equal-weight two-point laws centered at an interior point isolate the second
derivative.  The measure-theoretic statements are at the end of this file; the
analytic core is a symmetric second-difference limit.
-/

namespace SafeAgents.SharpCurvatureConverse

open Filter MeasureTheory Set Function
open scoped Topology
open SafeAgents

/-- The second-order Taylor polynomial on a closed interval, evaluated at an
interior center, has the usual ordinary-derivative coefficients. -/
theorem taylorWithinEval_two_of_contDiffOn {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    taylorWithinEval f 2 (Icc a b) x y =
      f x + deriv f x * (y - x) + deriv (deriv f) x / 2 * (y - x) ^ 2 := by
  have hab : a < b := hx.1.trans hx.2
  have hcont : ContDiffAt ℝ 2 f x := hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hwithin (n : ℕ) (hn : n ≤ 2) :
      iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hcont.of_le (by exact_mod_cast hn)) (Ioo_subset_Icc_self hx)
  have hsecond : iteratedDeriv 2 f x = deriv (deriv f) x := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [taylorWithinEval_succ f 1 (Icc a b) x y]
  rw [taylorWithinEval_succ f 0 (Icc a b) x y]
  rw [taylor_within_zero_eval, hwithin 2 (by norm_num), hwithin 1 (by norm_num),
    hsecond, iteratedDeriv_one]
  norm_num [Nat.factorial, smul_eq_mul]
  ring

/-- The Jensen gap of the equal-weight law at `x - h` and `x + h`. -/
noncomputable def symmetricGap (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f x - (f (x - h) + f (x + h)) / 2

/-- The normalized symmetric Jensen gap converges to minus the second derivative.
Only `C²` regularity on the ambient closed interval is used. -/
theorem tendsto_normalized_symmetricGap {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Ioo a b) :
    Tendsto (fun h : ℝ => 2 * symmetricGap f x h / h ^ 2) (𝓝[>] 0)
      (𝓝 (-deriv (deriv f) x)) := by
  let T : ℝ → ℝ := taylorWithinEval f 2 (Icc a b) x
  let l : Filter ℝ := 𝓝[>] 0
  have hplus : Tendsto (fun h : ℝ => x + h) l (𝓝 x) := by
    have h : Tendsto (fun h : ℝ => x + h) l (𝓝 (x + 0)) :=
      (continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hminus : Tendsto (fun h : ℝ => x - h) l (𝓝 x) := by
    have h : Tendsto (fun h : ℝ => x - h) l (𝓝 (x - 0)) :=
      (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hplus_mem : ∀ᶠ h : ℝ in l, x + h ∈ Icc a b :=
    hplus.eventually (Icc_mem_nhds hx.1 hx.2)
  have hminus_mem : ∀ᶠ h : ℝ in l, x - h ∈ Icc a b :=
    hminus.eventually (Icc_mem_nhds hx.1 hx.2)
  have hplusWithin : Tendsto (fun h : ℝ => x + h) l (𝓝[Icc a b] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hplus hplus_mem
  have hminusWithin : Tendsto (fun h : ℝ => x - h) l (𝓝[Icc a b] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hminus hminus_mem
  have htaylor := Real.taylor_tendsto (f := f) (x₀ := x) (n := 2)
    (s := Icc a b) (convex_Icc a b) (Ioo_subset_Icc_self hx) hf
  have hplus_rem : Tendsto
      (fun h : ℝ => (f (x + h) - T (x + h)) / (x + h - x) ^ 2) l (𝓝 0) := by
    simpa only [T, Function.comp_def] using htaylor.comp hplusWithin
  have hminus_rem : Tendsto
      (fun h : ℝ => (f (x - h) - T (x - h)) / (x - h - x) ^ 2) l (𝓝 0) := by
    simpa only [T, Function.comp_def] using htaylor.comp hminusWithin
  have hmain : Tendsto
      (fun h : ℝ => -deriv (deriv f) x -
        (f (x - h) - T (x - h)) / (x - h - x) ^ 2 -
        (f (x + h) - T (x + h)) / (x + h - x) ^ 2) l
      (𝓝 (-deriv (deriv f) x)) := by
    simpa using (tendsto_const_nhds.sub hminus_rem).sub hplus_rem
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
  change 0 < h at hh
  have hh0 : h ≠ 0 := hh.ne'
  have hplusden : x + h - x = h := by ring
  have hminusden : x - h - x = -h := by ring
  dsimp only [T] at hplus_rem hminus_rem ⊢
  rw [hplusden, hminusden, neg_sq]
  rw [taylorWithinEval_two_of_contDiffOn hf hx,
    taylorWithinEval_two_of_contDiffOn hf hx]
  dsimp only [symmetricGap]
  field_simp [hh0]
  ring

/-- The equal-weight two-point law symmetric about `x`. -/
noncomputable def symmetricMeasure (x h : ℝ) : Measure ℝ :=
  SharpMeasure.diracMixture (x - h) (x + h) (1 / 2)

theorem isProbabilityMeasure_symmetricMeasure (x h : ℝ) :
    IsProbabilityMeasure (symmetricMeasure x h) := by
  exact SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)

theorem mean_symmetricMeasure (x h : ℝ) :
    SharpMeasureVariance.mean (symmetricMeasure x h) = x := by
  rw [symmetricMeasure, SharpMeasureVariance.mean_diracMixture (by norm_num) (by norm_num)]
  ring

theorem variance_symmetricMeasure (x h : ℝ) :
    SharpMeasureVariance.variance (symmetricMeasure x h) = h ^ 2 := by
  rw [symmetricMeasure,
    SharpMeasureVariance.variance_diracMixture (by norm_num) (by norm_num)]
  ring

theorem integral_symmetricMeasure (f : ℝ → ℝ) (x h : ℝ) :
    (∫ y, f y ∂symmetricMeasure x h) = (f (x - h) + f (x + h)) / 2 := by
  rw [symmetricMeasure, SharpMeasure.integral_diracMixture (by norm_num) (by norm_num)]
  ring

theorem jensenGap_symmetricMeasure (f : ℝ → ℝ) (x h : ℝ) :
    f (SharpMeasureVariance.mean (symmetricMeasure x h)) -
        (∫ y, f y ∂symmetricMeasure x h) = symmetricGap f x h := by
  rw [mean_symmetricMeasure, integral_symmetricMeasure]
  rfl

theorem ae_symmetricMeasure_mem_Icc {a b x h : ℝ} (hh : 0 < h)
    (hlo : a ≤ x - h) (hhi : x + h ≤ b) :
    ∀ᵐ y ∂symmetricMeasure x h, y ∈ Icc a b := by
  have hends : x - h < x + h := by linarith
  have hae := SharpMeasure.ae_diracMixture_mem_Icc
    (m := x - h) (M := x + h) (q := (1 / 2 : ℝ)) hends
  change ∀ᵐ y ∂SharpMeasure.diracMixture (x - h) (x + h) (1 / 2), y ∈ Icc a b
  filter_upwards [hae] with y hy
  exact ⟨hlo.trans hy.1, hy.2.trans hhi⟩

theorem eventually_symmetric_endpoints_mem_Icc {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x - h ∈ Icc a b ∧ x + h ∈ Icc a b := by
  have hplus : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝 (x + 0)) :=
      (continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hminus : Tendsto (fun h : ℝ => x - h) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun h : ℝ => x - h) (𝓝[>] 0) (𝓝 (x - 0)) :=
      (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  filter_upwards [hminus.eventually (Icc_mem_nhds hx.1 hx.2),
    hplus.eventually (Icc_mem_nhds hx.1 hx.2)] with h hm hp
  exact ⟨hm, hp⟩

/-- The upper Jensen--variance inequality for every supported probability
measure forces the lower pointwise curvature bound at every interior point. -/
theorem deriv_deriv_ge_neg_of_forall_probability_upper {f : ℝ → ℝ} {a b A x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ) ≤
          A / 2 * SharpMeasureVariance.variance μ)
    (hx : x ∈ Ioo a b) : -A ≤ deriv (deriv f) x := by
  have hbound : -deriv (deriv f) x ≤ A := by
    apply le_of_tendsto (tendsto_normalized_symmetricGap hf hx)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_symmetric_endpoints_mem_Icc hx] with h hh hmem
    change 0 < h at hh
    letI : IsProbabilityMeasure (symmetricMeasure x h) :=
      isProbabilityMeasure_symmetricMeasure x h
    have hineq := hupper (symmetricMeasure x h)
      (ae_symmetricMeasure_mem_Icc hh hmem.1.1 hmem.2.2)
    rw [jensenGap_symmetricMeasure, variance_symmetricMeasure] at hineq
    apply (div_le_iff₀ (pow_pos hh 2)).2
    nlinarith
  linarith

/-- The lower Jensen--variance inequality for every supported probability
measure forces the upper pointwise curvature bound at every interior point. -/
theorem second_deriv_le_neg_of_forall_probability_lower {f : ℝ → ℝ} {a b B x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        B / 2 * SharpMeasureVariance.variance μ ≤
          f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ))
    (hx : x ∈ Ioo a b) : deriv (deriv f) x ≤ -B := by
  have hbound : B ≤ -deriv (deriv f) x := by
    apply ge_of_tendsto (tendsto_normalized_symmetricGap hf hx)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_symmetric_endpoints_mem_Icc hx] with h hh hmem
    change 0 < h at hh
    letI : IsProbabilityMeasure (symmetricMeasure x h) :=
      isProbabilityMeasure_symmetricMeasure x h
    have hineq := hlower (symmetricMeasure x h)
      (ae_symmetricMeasure_mem_Icc hh hmem.1.1 hmem.2.2)
    rw [jensenGap_symmetricMeasure, variance_symmetricMeasure] at hineq
    apply (le_div_iff₀ (pow_pos hh 2)).2
    nlinarith
  linarith

/-- Both pointwise curvature bounds are necessary, using only the symmetric
two-point laws among all the probability measures in the hypotheses. -/
theorem curvature_bounds_of_forall_probability {f : ℝ → ℝ} {a b A B x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        B / 2 * SharpMeasureVariance.variance μ ≤
          f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ))
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ) ≤
          A / 2 * SharpMeasureVariance.variance μ)
    (hx : x ∈ Ioo a b) :
    -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B := by
  constructor
  · exact deriv_deriv_ge_neg_of_forall_probability_upper hf hupper hx
  · exact second_deriv_le_neg_of_forall_probability_lower hf hlower hx

/-- **Logarithmic upper constant is necessary.**  If the logarithmic Jensen
upper bound with multiplier `A / 2` holds for every probability measure
supported on `[m,M]`, then `A` cannot be smaller than `1 / m²`. -/
theorem one_div_sq_le_of_forall_probability_log_upper {m M A : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc m M) →
        SharpMeasureVariance.logGap μ ≤ A / 2 * SharpMeasureVariance.variance μ) :
    1 / m ^ 2 ≤ A := by
  have hf : ContDiffOn ℝ 2 Real.log (Icc m M) := by
    apply Real.contDiffOn_log.mono
    intro x hx
    exact (hm.trans_le hx.1).ne'
  have hupper' : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc m M) →
        Real.log (SharpMeasureVariance.mean μ) - (∫ y, Real.log y ∂μ) ≤
          A / 2 * SharpMeasureVariance.variance μ := by
    intro μ inst hμ
    simpa only [SharpMeasureVariance.logGap] using hupper μ hμ
  have hden : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] m) (𝓝 (m ^ 2)) :=
    (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[>] m) (𝓝 (1 / m ^ 2)) :=
    tendsto_const_nhds.div hden (by positivity)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := m) (s := Ioi m),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hM)] with x hxm hxM
  change m < x at hxm
  change x < M at hxM
  have hcurv := deriv_deriv_ge_neg_of_forall_probability_upper hf hupper'
    (show x ∈ Ioo m M from ⟨hxm, hxM⟩)
  rw [SafeAgents.SharpCurvature.deriv_deriv_log] at hcurv
  rw [one_div]
  linarith

/-- **Logarithmic lower constant is necessary.**  If the logarithmic Jensen
lower bound with multiplier `B / 2` holds for every probability measure
supported on `[m,M]`, then `B` cannot exceed `1 / M²`. -/
theorem le_one_div_sq_of_forall_probability_log_lower {m M B : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc m M) →
        B / 2 * SharpMeasureVariance.variance μ ≤ SharpMeasureVariance.logGap μ) :
    B ≤ 1 / M ^ 2 := by
  have hf : ContDiffOn ℝ 2 Real.log (Icc m M) := by
    apply Real.contDiffOn_log.mono
    intro x hx
    exact (hm.trans_le hx.1).ne'
  have hlower' : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc m M) →
        B / 2 * SharpMeasureVariance.variance μ ≤
          Real.log (SharpMeasureVariance.mean μ) - (∫ y, Real.log y ∂μ) := by
    intro μ inst hμ
    simpa only [SharpMeasureVariance.logGap] using hlower μ hμ
  have hMpos : 0 < M := hm.trans hM
  have hden : Tendsto (fun x : ℝ => x ^ 2) (𝓝[<] M) (𝓝 (M ^ 2)) :=
    (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[<] M) (𝓝 (1 / M ^ 2)) :=
    tendsto_const_nhds.div hden (by positivity)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := M) (s := Iio M),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hM)] with x hxM hxm
  change x < M at hxM
  change m < x at hxm
  have hcurv := second_deriv_le_neg_of_forall_probability_lower hf hlower'
    (show x ∈ Ioo m M from ⟨hxm, hxM⟩)
  rw [SafeAgents.SharpCurvature.deriv_deriv_log] at hcurv
  rw [one_div]
  linarith

/-- If both Jensen--variance inequalities hold with the same constant `c`,
the second derivative is exactly `-c` throughout the interior. -/
theorem deriv_deriv_eq_neg_of_forall_probability_equal_constants
    {f : ℝ → ℝ} {a b c x : ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        c / 2 * SharpMeasureVariance.variance μ ≤
          f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ))
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ Icc a b) →
        f (SharpMeasureVariance.mean μ) - (∫ y, f y ∂μ) ≤
          c / 2 * SharpMeasureVariance.variance μ)
    (hx : x ∈ Ioo a b) : deriv (deriv f) x = -c := by
  apply le_antisymm
  · exact second_deriv_le_neg_of_forall_probability_lower hf hlower hx
  · exact deriv_deriv_ge_neg_of_forall_probability_upper hf hupper hx

end SafeAgents.SharpCurvatureConverse
