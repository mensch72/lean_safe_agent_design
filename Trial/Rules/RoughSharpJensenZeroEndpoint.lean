import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# Zero-endpoint counterexamples for one-sided logarithmic variance bounds

The equal-weight measure `zeroDirac M` puts mass `1/2` at `0` and mass `1/2`
at `M`.  All functions are integrable against it.  The two main theorems show
that the positive lower endpoint in the upper variance bound, and strict
positivity in the lower variance bound, cannot simply be dropped.  In
particular, the first example also uses Lean's totalized division at `m = 0`.
-/

namespace SafeAgents.SharpMeasureVarianceOneSided

open MeasureTheory Set Function
open SafeAgents
open SafeAgents.SharpMeasureVariance

/-- Every real-valued function is integrable against a finite two-Dirac mixture. -/
theorem integrable_any_diracMixture (m M q : ℝ) (f : ℝ → ℝ) :
    Integrable f (SharpMeasure.diracMixture m M q) := by
  rw [SharpMeasure.diracMixture]
  exact Integrable.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Equal mass at zero and at `M`. -/
noncomputable def zeroDirac (M : ℝ) : Measure ℝ :=
  SharpMeasure.diracMixture 0 M (1 / 2)

theorem isProbabilityMeasure_zeroDirac (M : ℝ) : IsProbabilityMeasure (zeroDirac M) := by
  unfold zeroDirac
  exact SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)

theorem integrable_zeroDirac (M : ℝ) (f : ℝ → ℝ) : Integrable f (zeroDirac M) := by
  unfold zeroDirac
  exact integrable_any_diracMixture 0 M (1 / 2) f

/-- A measurable property holds a.e. for `zeroDirac M` exactly when it holds at
both atoms.  The two weights are nonzero, so neither Dirac component disappears. -/
theorem ae_zeroDirac_iff {M : ℝ} {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂zeroDirac M, p x) ↔ p 0 ∧ p M := by
  unfold zeroDirac SharpMeasure.diracMixture
  rw [ae_add_measure_iff]
  have hzero : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have hM : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [Measure.ae_ennreal_smul_measure_iff hzero,
    Measure.ae_ennreal_smul_measure_iff hM, ae_dirac_iff hp, ae_dirac_iff hp]

theorem ae_zeroDirac_mem_Icc {M : ℝ} (hM : 0 < M) :
    ∀ᵐ x ∂zeroDirac M, x ∈ Set.Icc 0 M := by
  change ∀ᵐ x ∂zeroDirac M, 0 ≤ x ∧ x ≤ M
  rw [ae_zeroDirac_iff measurableSet_Icc]
  exact ⟨⟨le_rfl, hM.le⟩, ⟨hM.le, le_rfl⟩⟩

/-- No positive lower endpoint supports `zeroDirac M` almost everywhere. -/
theorem not_ae_lower_bound_zeroDirac {M m : ℝ} (hm : 0 < m) :
    ¬ (∀ᵐ x ∂zeroDirac M, m ≤ x) := by
  intro h
  have h0 : m ≤ 0 := ((ae_zeroDirac_iff (M := M) (p := fun x => m ≤ x)
    measurableSet_Ici).mp h).1
  linarith

/-- Strict positivity fails on the atom at zero. -/
theorem not_ae_pos_zeroDirac (M : ℝ) : ¬ (∀ᵐ x ∂zeroDirac M, 0 < x) := by
  intro h
  have h0 : 0 < (0 : ℝ) := ((ae_zeroDirac_iff (M := M) (p := fun x => 0 < x)
    measurableSet_Ioi).mp h).1
  exact (lt_irrefl 0 h0)

theorem mean_zeroDirac (M : ℝ) : mean (zeroDirac M) = M / 2 := by
  unfold zeroDirac
  rw [mean_diracMixture (by norm_num) (by norm_num)]
  ring

theorem variance_zeroDirac (M : ℝ) : variance (zeroDirac M) = M ^ 2 / 4 := by
  unfold zeroDirac
  rw [variance_diracMixture (by norm_num) (by norm_num)]
  ring

theorem logGap_zeroDirac (M : ℝ) :
    logGap (zeroDirac M) = Real.log (M / 2) - Real.log M / 2 := by
  unfold zeroDirac
  rw [logGap_diracMixture (by norm_num) (by norm_num)]
  rw [show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2) * M = M / 2 by ring]
  norm_num [Real.log_zero]
  ring

/-- At `m = 0`, the upper one-sided variance bound fails even though the measure
is a probability measure, has nonnegative support, and has all required
integrability.  No positive lower support bound holds.  Here the mean is `4`,
the variance is `16`, and the logarithmic gap is `log 2 / 2 > 0`, whereas the
totalized right-hand side `variance / (2 * 0^2)` is zero. -/
theorem upper_variance_bound_fails_at_zero_lower_endpoint :
    IsProbabilityMeasure (zeroDirac 8) ∧
      (∀ᵐ x ∂zeroDirac 8, 0 ≤ x) ∧
      (∀ m : ℝ, 0 < m → ¬ (∀ᵐ x ∂zeroDirac 8, m ≤ x)) ∧
      Integrable (fun x : ℝ => x) (zeroDirac 8) ∧
      Integrable (fun x : ℝ => x ^ 2) (zeroDirac 8) ∧
      Integrable Real.log (zeroDirac 8) ∧
      ¬ (logGap (zeroDirac 8) ≤ variance (zeroDirac 8) / (2 * (0 : ℝ) ^ 2)) := by
  have hM : (0 : ℝ) < 8 := by norm_num
  have hgap : logGap (zeroDirac 8) = Real.log 2 / 2 := by
    rw [logGap_zeroDirac]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    norm_num [h4, h8]
    ring
  have hvar : variance (zeroDirac 8) = 16 := by
    rw [variance_zeroDirac]
    norm_num
  refine ⟨isProbabilityMeasure_zeroDirac 8, ?_, ?_, integrable_zeroDirac 8 _,
    integrable_zeroDirac 8 _, integrable_zeroDirac 8 _, ?_⟩
  · filter_upwards [ae_zeroDirac_mem_Icc hM] with x hx
    exact hx.1
  · intro m hm
    exact not_ae_lower_bound_zeroDirac hm
  · rw [hgap, hvar]
    have hpos : 0 < Real.log 2 / 2 :=
      div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have hright : (16 : ℝ) / (2 * (0 : ℝ) ^ 2) = 0 := by norm_num
    rw [hright]
    exact not_le_of_gt hpos

/-- The lower one-sided variance bound fails if the atom at zero is allowed.
The measure has support in `[0,1]`, positive mean `1/2`, and every required
integrability, but it is not a.e. strictly positive.  Its variance is `1/4`
and its logarithmic gap is `log (1/2) ≤ 0`, so the proposed lower bound would
say `1/8 ≤ log (1/2)`. -/
theorem lower_variance_bound_fails_at_zero_point :
    IsProbabilityMeasure (zeroDirac 1) ∧
      (∀ᵐ x ∂zeroDirac 1, x ∈ Set.Icc 0 1) ∧
      ¬ (∀ᵐ x ∂zeroDirac 1, 0 < x) ∧
      0 < mean (zeroDirac 1) ∧
      Integrable (fun x : ℝ => x) (zeroDirac 1) ∧
      Integrable (fun x : ℝ => x ^ 2) (zeroDirac 1) ∧
      Integrable Real.log (zeroDirac 1) ∧
      ¬ (variance (zeroDirac 1) / (2 * (1 : ℝ) ^ 2) ≤ logGap (zeroDirac 1)) := by
  have hmean : mean (zeroDirac 1) = 1 / 2 := by
    rw [mean_zeroDirac]
  have hvar : variance (zeroDirac 1) = 1 / 4 := by
    rw [variance_zeroDirac]
    norm_num
  have hgap : logGap (zeroDirac 1) = Real.log (1 / 2) := by
    rw [logGap_zeroDirac]
    norm_num
  refine ⟨isProbabilityMeasure_zeroDirac 1, ae_zeroDirac_mem_Icc (by norm_num),
    not_ae_pos_zeroDirac 1, ?_, integrable_zeroDirac 1 _, integrable_zeroDirac 1 _,
    integrable_zeroDirac 1 _, ?_⟩
  · rw [hmean]
    norm_num
  · rw [hvar, hgap]
    have hlog : Real.log (1 / 2 : ℝ) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    have hleft : (1 / 4 : ℝ) / (2 * (1 : ℝ) ^ 2) = 1 / 8 := by norm_num
    rw [hleft]
    linarith

end SafeAgents.SharpMeasureVarianceOneSided
