import Trial.Power.RefineRandom
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.HasLawExists

/-!
# The factor of a random refinement

For `splitFactor ζ ν = E X^ζ / (E X)^ζ` of `Trial/Power/RefineRandom.lean`, by which the unit of
volume of a coarse model has to be changed.

* **Size**: for `ζ ≥ 1` it is at least 1 (`one_le_splitFactor`), and for `ζ > 1` it is 1 only if
  nature splits evenly (`splitFactor_eq_one_iff`). So with the unit of volume of the fine model the
  coarse count is at most the limit of the refined ones, and less if there is a term at all.
* **The symmetric Dirichlet law** with the parameter `α` for every share (shares of gamma numbers):
  `Γ(α+ζ) / (Γ(α) α^ζ)` (`splitFactor_gamma`), for `ζ = 2` this is `1 + 1/α`
  (`splitFactor_gamma_two`).
* **Such draws exist** for every law and any number of landings (`exists_splits`), so the limit
  theorem is about something.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-! ### The factor is at least 1 for `ζ ≥ 1`, and 1 only for an even split -/

/-- **For `ζ ≥ 1` the factor is at least 1**: with the same unit of volume the coarse count is then
at most the limit of the refined counts.

* `ν`, `[IsProbabilityMeasure ν]`, `hν`: the law of the numbers, which are positive (`ν` implicit)
* `ζ`, `hζ1`: the exponent, at least 1 (`ζ` implicit)
* `h1`, `hζ`: the numbers and their `ζ`-th powers have a mean

The result is `1 ≤ splitFactor ζ ν`. -/
theorem one_le_splitFactor {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 < x) {ζ : ℝ}
    (hζ1 : 1 ≤ ζ) (h1 : Integrable (fun x => x) ν) (hζ : Integrable (fun x => x ^ ζ) ν) :
    1 ≤ splitFactor ζ ν := by
  have hm := integral_pos_of_pos hν h1
  rw [splitFactor, one_le_div (Real.rpow_pos_of_pos hm ζ)]
  exact (convexOn_rpow hζ1).map_integral_le
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (hν.mono fun x hx => hx.le) h1 hζ

/-- **For `ζ > 1` the factor is 1 only if the split is even**: if all the numbers are the same.

* `ν`, `[IsProbabilityMeasure ν]`, `hν`: the law of the numbers, which are positive (`ν` implicit)
* `ζ`, `hζ1`: the exponent, above 1 (`ζ` implicit)
* `h1`, `hζ`: the numbers and their `ζ`-th powers have a mean

The result is an equivalence. -/
theorem splitFactor_eq_one_iff {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 < x)
    {ζ : ℝ} (hζ1 : 1 < ζ) (h1 : Integrable (fun x => x) ν) (hζ : Integrable (fun x => x ^ ζ) ν) :
    splitFactor ζ ν = 1 ↔ ∃ c : ℝ, ∀ᵐ x ∂ν, x = c := by
  have hm := integral_pos_of_pos hν h1
  have hp := Real.rpow_pos_of_pos hm ζ
  constructor
  · intro h
    rw [splitFactor, div_eq_one_iff_eq hp.ne'] at h
    rcases (strictConvexOn_rpow hζ1).ae_eq_const_or_map_average_lt
      (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (hν.mono fun x hx => hx.le) h1 hζ with h2 | h2
    · exact ⟨_, h2⟩
    · rw [average_eq_integral, average_eq_integral] at h2
      exact absurd h.symm h2.ne
  · rintro ⟨c, hc⟩
    have e1 : ∫ x, x ∂ν = c := by
      rw [integral_congr_ae hc]
      simp
    have e2 : ∫ x, x ^ ζ ∂ν = c ^ ζ := by
      rw [integral_congr_ae (hc.mono fun x hx => congrArg (· ^ ζ) hx)]
      simp
    rw [splitFactor, e1, e2]
    rw [e1] at hp
    exact div_self hp.ne'

/-! ### Gamma numbers, that is shares by the symmetric Dirichlet law -/

/-- The density of the Gamma law is measurable.

* `α`: the parameter

The result is a proposition. -/
theorem measurable_gammaPDF_one (α : ℝ) : Measurable (gammaPDF α 1) :=
  (measurable_gammaPDFReal α 1).ennreal_ofReal

/-- Gamma numbers are positive.

* `α`: the parameter

The result holds almost surely. -/
theorem gamma_pos (α : ℝ) : ∀ᵐ x ∂gammaMeasure α 1, 0 < x := by
  rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF_one α)]
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx h
  rcases lt_trichotomy x 0 with h0 | h0 | h0
  · exact absurd (gammaPDF_of_neg h0) h
  · exact absurd h0 hx
  · exact h0

/-- The mean of a power of a Gamma number: `Γ(α + ζ)/Γ(α)`.

* `α`, `hα`: the parameter, positive (`α` implicit)
* `ζ`, `hζ`: the exponent, with `α + ζ > 0` (`ζ` implicit)

The result has two parts: the power has a mean, and its value. -/
theorem gamma_moment {α : ℝ} (hα : 0 < α) {ζ : ℝ} (hζ : 0 < α + ζ) :
    Integrable (fun x => x ^ ζ) (gammaMeasure α 1) ∧
      ∫ x, x ^ ζ ∂gammaMeasure α 1 = Real.Gamma (α + ζ) / Real.Gamma α := by
  have hG := Real.Gamma_pos_of_pos hα
  have hG' := Real.Gamma_pos_of_pos hζ
  have hc : 0 ≤ Real.Gamma (α + ζ) / Real.Gamma α := (div_pos hG' hG).le
  have h0 : 0 ≤ᵐ[gammaMeasure α 1] fun x : ℝ => x ^ ζ :=
    (gamma_pos α).mono fun x hx => Real.rpow_nonneg hx.le ζ
  have hmeas : Measurable fun x : ℝ => x ^ ζ := measurable_id.pow_const ζ
  have key : ∫⁻ x, ENNReal.ofReal (x ^ ζ) ∂gammaMeasure α 1 =
      ENNReal.ofReal (Real.Gamma (α + ζ) / Real.Gamma α) := by
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_gammaPDF_one α) hmeas.ennreal_ofReal]
    calc ∫⁻ x, (gammaPDF α 1 * fun x => ENNReal.ofReal (x ^ ζ)) x
        = ∫⁻ x, ENNReal.ofReal (Real.Gamma (α + ζ) / Real.Gamma α) * gammaPDF (α + ζ) 1 x := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
          rcases lt_or_gt_of_ne hx with h | h
          · simp [gammaPDF_of_neg h]
          · show gammaPDF α 1 x * ENNReal.ofReal (x ^ ζ) = _
            rw [gammaPDF_of_nonneg h.le, gammaPDF_of_nonneg h.le, ← ENNReal.ofReal_mul
              (by positivity), ← ENNReal.ofReal_mul hc]
            congr 1
            rw [show α + ζ - 1 = (α - 1) + ζ by ring, Real.rpow_add h, Real.one_rpow, Real.one_rpow]
            field_simp
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_gammaPDF_one (α + ζ)),
            lintegral_gammaPDF_eq_one hζ one_pos, mul_one]
  constructor
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, key]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas.aestronglyMeasurable, key,
      ENNReal.toReal_ofReal hc]

/-- **The factor for shares by the symmetric Dirichlet law** with the parameter `α` for each
micro-landing (shares in proportion to independent Gamma numbers): `Γ(α + ζ) / (Γ(α) α^ζ)`.

* `α`, `hα`: the parameter, positive (`α` implicit)
* `ζ`, `hζ`: the exponent, with `α + ζ > 0` (`ζ` implicit)

The result is the value of the factor. -/
theorem splitFactor_gamma {α : ℝ} (hα : 0 < α) {ζ : ℝ} (hζ : 0 < α + ζ) :
    splitFactor ζ (gammaMeasure α 1) = Real.Gamma (α + ζ) / (Real.Gamma α * α ^ ζ) := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have h1 := (gamma_moment hα (ζ := 1) (by linarith)).2
  simp only [Real.rpow_one] at h1
  rw [splitFactor, (gamma_moment hα hζ).2, h1, Real.Gamma_add_one hα.ne', mul_div_assoc,
    div_self hG, mul_one, div_div]

/-- For the exponent 2 the factor is `1 + 1/α`.

* `α`, `hα`: the parameter, positive (`α` implicit)

The result is an equality. -/
theorem splitFactor_gamma_two {α : ℝ} (hα : 0 < α) :
    splitFactor 2 (gammaMeasure α 1) = 1 + 1 / α := by
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  rw [splitFactor_gamma hα (by linarith), show α + 2 = (α + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one hα.ne', Real.rpow_two]
  field_simp

/-- **Such draws exist**, for any law and any set of landings.

* `ν`, `[IsProbabilityMeasure ν]`: the law of the numbers
* `J`: the landings

The result is a probability space with a random split for each landing. -/
theorem exists_splits (ν : Measure ℝ) [IsProbabilityMeasure ν] (J : Type) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (G : J → ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ ∀ j, IsSplit μ ν (G j) := by
  obtain ⟨Ω, mΩ, μ, X, -, hX, hI, hP⟩ := exists_iid (J × ℕ) ν
  refine ⟨Ω, mΩ, μ, fun j k => X (j, k), hP, fun j => ⟨fun k => (hX (j, k)).aemeasurable,
    fun k => (hX (j, k)).map_eq, fun k l hkl => ?_⟩⟩
  exact hI.indepFun fun h => hkl (congrArg Prod.snd h)

end SafeAgents
