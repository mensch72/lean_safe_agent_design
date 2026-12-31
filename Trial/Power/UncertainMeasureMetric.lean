import Trial.Power.UncertainLearning
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral models-last levels and weighted distances

This file develops the measure-theoretic part of the uncertain-model metric without
assuming that the model space is finite or countable. All integrals are Bochner
integrals; integrability hypotheses are stated explicitly where they are needed.
-/

namespace SafeAgents

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal
open Finset WholeLow WholeAgg

namespace Uncertain.MeasureMetric

variable {M : Type*} [MeasurableSpace M]

/-- The order-`η` models-last level for a measure `μ` on the model space. -/
noncomputable def levelPMeasure (η : ℝ) (μ : Measure M) (f : M → ℝ) : ℝ :=
  levelL η (∫ m, lowOf η (f m) ∂μ)

/-- The lack of power of an integral models-last level is its integral, whenever
that integral is positive. -/
theorem lowOf_levelPMeasure {η : ℝ} (hη : η ≠ 0) {μ : Measure M} {f : M → ℝ}
    (hpos : 0 < ∫ m, lowOf η (f m) ∂μ) :
    lowOf η (levelPMeasure η μ f) = ∫ m, lowOf η (f m) ∂μ := by
  rw [levelPMeasure, lowOf_levelL hη hpos]

/-- The integral models-last level depends only on the a.e. equivalence class of
the model-dependent powers. -/
theorem levelPMeasure_congr_ae {η : ℝ} {μ : Measure M} {f g : M → ℝ}
    (h : f =ᵐ[μ] g) : levelPMeasure η μ f = levelPMeasure η μ g := by
  unfold levelPMeasure
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with m hm
  rw [hm]

/-- On a probability space, a constant family of powers has that constant as its
integral models-last level (for nonzero exponent). -/
theorem levelPMeasure_const {η : ℝ} (hη : η ≠ 0) (μ : Measure M) [IsProbabilityMeasure μ]
    (c : ℝ) : levelPMeasure η μ (fun _ => c) = c := by
  rw [levelPMeasure]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact levelL_lowOf hη c

/-- At exponent zero the integral models-last level is degenerate, just as in the
finite and countable cases. -/
theorem levelPMeasure_zero_exponent (μ : Measure M) (f : M → ℝ) :
    levelPMeasure 0 μ f = 0 := by
  unfold levelPMeasure levelL
  norm_num

/-- For positive exponent, the integral models-last level is monotone in the
model-dependent powers. The two positivity hypotheses say that the logarithms
are taken at positive powerlessness integrals. -/
theorem levelPMeasure_mono {η : ℝ} (hη : 0 < η) {μ : Measure M} {f g : M → ℝ}
    (hfg : f ≤ᵐ[μ] g)
    (hf : Integrable (fun m => lowOf η (f m)) μ)
    (hg : Integrable (fun m => lowOf η (g m)) μ)
    (hfpos : 0 < ∫ m, lowOf η (f m) ∂μ)
    (hgpos : 0 < ∫ m, lowOf η (g m) ∂μ) :
    levelPMeasure η μ f ≤ levelPMeasure η μ g := by
  have hlow : (fun m => lowOf η (g m)) ≤ᵐ[μ] (fun m => lowOf η (f m)) := by
    filter_upwards [hfg] with m hm
    by_contra! h
    have h' : g m < f m := (lowOf_lt_iff hη).1 h
    exact (not_lt_of_ge hm) h'
  have hi : (∫ m, lowOf η (g m) ∂μ) ≤ ∫ m, lowOf η (f m) ∂μ :=
    integral_mono_ae hg hf hlow
  exact (levelL_le_iff hη hfpos hgpos).2 hi

/-- A weighted integral distance between two real-valued model-dependent quantities. -/
noncomputable def weightedDist (μ : Measure M) (w : M → ℝ) (f g : M → ℝ) : ℝ :=
  ∫ m, w m * |f m - g m| ∂μ

/-- The weighted distance of a family from itself is zero. -/
theorem weightedDist_self (μ : Measure M) (w f : M → ℝ) :
    weightedDist μ w f f = 0 := by
  simp [weightedDist]

/-- Weighted distance is symmetric. -/
theorem weightedDist_comm (μ : Measure M) (w f g : M → ℝ) :
    weightedDist μ w f g = weightedDist μ w g f := by
  unfold weightedDist
  apply integral_congr_ae
  exact Eventually.of_forall fun m => by
    change w m * |f m - g m| = w m * |g m - f m|
    rw [abs_sub_comm]

/-- Weighted distance is nonnegative for an a.e. nonnegative weight. -/
theorem weightedDist_nonneg {μ : Measure M} {w f g : M → ℝ}
    (hw : 0 ≤ᵐ[μ] w) : 0 ≤ weightedDist μ w f g := by
  apply integral_nonneg_of_ae
  filter_upwards [hw] with m hm
  exact mul_nonneg hm (abs_nonneg _)

/-- The triangle inequality for weighted distance, with the three integrability
 hypotheses needed to apply Bochner integral linearity and monotonicity. -/
theorem weightedDist_triangle {μ : Measure M} {w : M → ℝ} {f g h : M → ℝ}
    (hw : 0 ≤ᵐ[μ] w)
    (hfh : Integrable (fun m => w m * |f m - h m|) μ)
    (hfg : Integrable (fun m => w m * |f m - g m|) μ)
    (hgh : Integrable (fun m => w m * |g m - h m|) μ) :
    weightedDist μ w f h ≤ weightedDist μ w f g + weightedDist μ w g h := by
  rw [weightedDist, weightedDist, weightedDist, ← integral_add hfg hgh]
  apply integral_mono_ae hfh (hfg.add hgh)
  filter_upwards [hw] with m hm
  calc
    w m * |f m - h m| ≤ w m * (|f m - g m| + |g m - h m|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le (f m) (g m) (h m)) hm
    _ = w m * |f m - g m| + w m * |g m - h m| := by ring

/-- Weighted distance is unchanged when both families are changed on a null set. -/
theorem weightedDist_congr_ae {μ : Measure M} {w : M → ℝ} {f f' g g' : M → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    weightedDist μ w f g = weightedDist μ w f' g' := by
  unfold weightedDist
  apply integral_congr_ae
  filter_upwards [hf, hg] with m hfM hgM
  rw [hfM, hgM]

/-- Enlarging a nonnegative weight enlarges the weighted distance, assuming the
two integrands are integrable. -/
theorem weightedDist_mono {μ : Measure M} {w v : M → ℝ} {f g : M → ℝ}
    (hwv : w ≤ᵐ[μ] v) (hw : 0 ≤ᵐ[μ] w)
    (hwint : Integrable (fun m => w m * |f m - g m|) μ)
    (hvint : Integrable (fun m => v m * |f m - g m|) μ) :
    weightedDist μ w f g ≤ weightedDist μ v f g := by
  apply integral_mono_ae hwint hvint
  filter_upwards [hwv, hw] with m hle hnonneg
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- On a finite measurable model space, the integral is the mass-weighted finite
sum. -/
theorem integral_fintype_eq_sum [Fintype M] [MeasurableSingletonClass M]
    {μ : Measure M} {f : M → ℝ} (hf : Integrable f μ) :
    (∫ m, f m ∂μ) = ∑ m, μ.real {m} * f m := by
  simpa [smul_eq_mul] using (integral_fintype (μ := μ) hf)

/-- The finite-model formula for the integral models-last level. -/
theorem levelPMeasure_fintype [Fintype M] [MeasurableSingletonClass M]
    {η : ℝ} {μ : Measure M} {f : M → ℝ}
    (hf : Integrable (fun m => lowOf η (f m)) μ) :
    levelPMeasure η μ f = levelL η (∑ m, μ.real {m} * lowOf η (f m)) := by
  unfold levelPMeasure
  rw [integral_fintype_eq_sum hf]

/-- On a countable measurable model space, the integral is the mass-weighted
`tsum`, under the stated integrability hypothesis. -/
theorem integral_countable_eq_tsum [Countable M] [MeasurableSingletonClass M]
    {μ : Measure M} {f : M → ℝ} (hf : Integrable f μ) :
    (∫ m, f m ∂μ) = ∑' m, μ.real {m} * f m := by
  simpa [smul_eq_mul] using (integral_countable (μ := μ) hf)

/-- The countable-model formula for the integral models-last level. -/
theorem levelPMeasure_countable [Countable M] [MeasurableSingletonClass M]
    {η : ℝ} {μ : Measure M} {f : M → ℝ}
    (hf : Integrable (fun m => lowOf η (f m)) μ) :
    levelPMeasure η μ f = levelL η (∑' m, μ.real {m} * lowOf η (f m)) := by
  unfold levelPMeasure
  rw [integral_countable_eq_tsum hf]

end Uncertain.MeasureMetric

end SafeAgents
