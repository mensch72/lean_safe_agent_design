import Trial.Rules.RoughSharpJensenArbitraryMeasure

/-!
# Equality and strictness in logarithmic Jensen's inequality

These results use the equality case of strict concavity directly.  In
particular, positivity of the gap is equivalent to nonconstancy almost
everywhere; mass in an interior band alone does not imply nonconstancy.
-/

namespace SafeAgents.SharpMeasureEquality

open MeasureTheory Set Function

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Strict logarithmic Jensen dichotomy for an arbitrary probability measure on `ℝ`:
the identity is almost-everywhere constant at its mean, or the Jensen gap is
strictly positive. -/
theorem ae_eq_const_or_integral_log_gap_pos {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ x, x ∂μ) ∨
      0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  have hsub : Set.Icc m M ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx => hm.trans_le hx.1
  have hstrict : StrictConcaveOn ℝ (Set.Icc m M) Real.log :=
    strictConcaveOn_log_Ioi.subset hsub (convex_Icc m M)
  have hcont : ContinuousOn Real.log (Set.Icc m M) := by
    apply Real.continuousOn_log.mono
    intro x hx
    exact (hm.trans_le hx.1).ne'
  have hlogcomp : Integrable (Real.log ∘ (fun x : ℝ => x)) μ := by
    simpa only [Function.comp_def, id_eq] using hlog
  have h := hstrict.ae_eq_const_or_lt_map_average hcont isClosed_Icc hμ hid hlogcomp
  simp only [average_eq_integral] at h
  exact h.imp_right sub_pos.mpr

/-- The logarithmic Jensen gap vanishes exactly when the identity is
a.e. equal to its integral mean. -/
theorem integral_log_gap_eq_zero_iff {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ x, x ∂μ) := by
  constructor
  · intro heq
    rcases ae_eq_const_or_integral_log_gap_pos (μ := μ) hm hμ hid hlog with hconst | hpos
    · exact hconst
    · linarith
  · intro hconst
    have hlog_eq : (fun x => Real.log x) =ᵐ[μ]
        (fun _ => Real.log (∫ x, x ∂μ)) := by
      filter_upwards [hconst] with x hx
      exact congrArg Real.log hx
    have hint : (∫ x, Real.log x ∂μ) = Real.log (∫ x, x ∂μ) := by
      rw [integral_congr_ae hlog_eq]
      simp
    linarith

/-- A non-a.e.-constant law has a strictly positive logarithmic Jensen gap. -/
theorem integral_log_gap_pos_of_not_ae_eq_const {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hne : ¬(fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ x, x ∂μ)) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  rcases ae_eq_const_or_integral_log_gap_pos (μ := μ) hm hμ hid hlog with hconst | hpos
  · exact (hne hconst).elim
  · exact hpos

/-- Strictness with integrability derived from bounded positive support. -/
theorem ae_eq_const_or_integral_log_gap_pos_of_ae {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ x, x ∂μ) ∨
      0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ :=
  ae_eq_const_or_integral_log_gap_pos hm hμ
    (SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hμ)
    (SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ)

/-- Equality characterization with integrability derived from bounded support. -/
theorem integral_log_gap_eq_zero_iff_of_ae {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ x, x ∂μ) :=
  integral_log_gap_eq_zero_iff hm hμ
    (SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hμ)
    (SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ)

/-- Positive integral squared deviation from the mean forces a strictly positive
logarithmic Jensen gap. -/
theorem integral_log_gap_pos_of_integral_sq_sub_mean_pos {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hvar : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  apply integral_log_gap_pos_of_not_ae_eq_const hm hμ hid hlog
  intro hconst
  have hzero : (fun x : ℝ => (x - (∫ y, y ∂μ)) ^ 2) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hconst] with x hx
    change x = (∫ y, y ∂μ) at hx
    rw [hx]
    simp
  have hInt : (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 := by
    rw [integral_congr_ae hzero]
    simp
  linarith

/-- Positive squared deviation also gives a strictly positive additive-level gap
when `ζ > 0`. -/
theorem integral_levelI_gap_pos_of_integral_sq_sub_mean_pos {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hvar : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < SafeAgents.levelI ζ (∫ x, x ∂μ) - ∫ x, SafeAgents.levelI ζ x ∂μ := by
  rw [SafeAgents.SharpMeasure.integral_levelI_gap_eq]
  have hgap := integral_log_gap_pos_of_integral_sq_sub_mean_pos hm hμ hid hlog hvar
  have hc : 0 < 1 / ζ / Real.log 2 :=
    div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)
  exact mul_pos hc hgap

end SafeAgents.SharpMeasureEquality
