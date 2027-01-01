import Trial.Rules.RoughSharpJensenMeasureVariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Standalone Peano-kernel calculus

The one-point kernel is written with positive parts rather than with an
indicator of `uIcc`.  Its value at the center is immaterial for integration
with respect to Lebesgue measure.
-/

namespace SafeAgents.SharpCurvaturePeano

open MeasureTheory Set Function
open SafeAgents

/-- The one-point Peano-kernel integrand.  For `t ≥ c` only points `x ≥ t`
contribute, while for `t < c` only points `x ≤ t` contribute. -/
noncomputable def peanoIntegrand (c x t : ℝ) : ℝ :=
  if c ≤ t then max (x - t) 0 else max (t - x) 0

/-- The Peano kernel obtained by averaging the one-point integrand over `μ`. -/
noncomputable def peanoKernel (μ : Measure ℝ) (c t : ℝ) : ℝ :=
  ∫ x, peanoIntegrand c x t ∂μ

theorem measurable_peanoIntegrand (c x : ℝ) :
    Measurable (peanoIntegrand c x) := by
  unfold peanoIntegrand
  exact Measurable.ite measurableSet_Ici
    ((measurable_id.const_sub x).max measurable_const)
    ((measurable_id.sub_const x).max measurable_const)

theorem measurable_uncurry_peanoIntegrand (c : ℝ) :
    Measurable (uncurry fun t x => peanoIntegrand c x t) := by
  unfold peanoIntegrand uncurry
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((measurable_snd.sub measurable_fst).max measurable_const)
    ((measurable_fst.sub measurable_snd).max measurable_const)

theorem peanoIntegrand_nonneg (c x t : ℝ) : 0 ≤ peanoIntegrand c x t := by
  unfold peanoIntegrand
  split_ifs <;> positivity

theorem peanoKernel_nonneg (μ : Measure ℝ) (c t : ℝ) :
    0 ≤ peanoKernel μ c t := by
  exact integral_nonneg fun x => peanoIntegrand_nonneg c x t

theorem peanoIntegrand_le_abs (c x t : ℝ) :
    peanoIntegrand c x t ≤ |x - c| := by
  unfold peanoIntegrand
  split_ifs with h
  · apply max_le _ (abs_nonneg _)
    have hxt : x - t ≤ x - c := sub_le_sub_left h x
    exact hxt.trans (le_abs_self _)
  · apply max_le _ (abs_nonneg _)
    have htc : t ≤ c := le_of_not_ge h
    have htx : t - x ≤ c - x := sub_le_sub_right htc x
    have hcx : c - x ≤ |x - c| := by
      rw [show c - x = -(x - c) by ring]
      exact neg_le_abs _
    exact htx.trans hcx

theorem integrableOn_peanoIntegrand (c x u v : ℝ) :
    IntegrableOn (peanoIntegrand c x) (Icc u v) volume := by
  apply IntegrableOn.of_bound measure_Icc_lt_top
    (measurable_peanoIntegrand c x).aestronglyMeasurable |x - c|
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (peanoIntegrand_nonneg c x t)]
  exact peanoIntegrand_le_abs c x t

theorem intervalIntegrable_peanoIntegrand (c x u v : ℝ) :
    IntervalIntegrable (peanoIntegrand c x) volume u v := by
  rw [intervalIntegrable_iff, uIoc]
  exact (integrableOn_peanoIntegrand c x _ _).mono_set Ioc_subset_Icc_self

theorem integral_x_sub (c x : ℝ) :
    (∫ t in c..x, (x - t)) = (x - c) ^ 2 / 2 := by
  have hconst : IntervalIntegrable (fun _ : ℝ => x) volume c x :=
    intervalIntegrable_const
  have hid : IntervalIntegrable (fun t : ℝ => t) volume c x :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hconst hid]
  simp
  ring

theorem integral_sub_left (c x : ℝ) :
    (∫ t in c..x, (t - c)) = (x - c) ^ 2 / 2 := by
  have hid : IntervalIntegrable (fun t : ℝ => t) volume c x :=
    continuous_id.intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume c x :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hid hconst]
  simp
  ring

/-- The inner kernel integral when the center lies to the left of `x`. -/
theorem integral_peanoIntegrand_of_le {a b c x : ℝ}
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (hcx : c ≤ x) :
    (∫ t in a..b, peanoIntegrand c x t) = (x - c) ^ 2 / 2 := by
  have hac : a ≤ c := hc.1
  have hxb : x ≤ b := hx.2
  have hleft : (∫ t in a..c, peanoIntegrand c x t) = 0 := by
    calc
      (∫ t in a..c, peanoIntegrand c x t) = ∫ _t in a..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hac
        intro t ht
        change peanoIntegrand c x t = 0
        rw [peanoIntegrand, if_neg (not_le.mpr ht.2),
          max_eq_right (by linarith [ht.2, hcx] : t - x ≤ 0)]
      _ = 0 := by simp
  have hmiddle : (∫ t in c..x, peanoIntegrand c x t) = ∫ t in c..x, (x - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcx] at ht
    rw [peanoIntegrand, if_pos ht.1, max_eq_left (sub_nonneg.mpr ht.2)]
  have hright : (∫ t in x..b, peanoIntegrand c x t) = 0 := by
    calc
      (∫ t in x..b, peanoIntegrand c x t) = ∫ _t in x..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hxb] at ht
        change peanoIntegrand c x t = 0
        rw [peanoIntegrand, if_pos (hcx.trans ht.1),
          max_eq_right (sub_nonpos.mpr ht.1)]
      _ = 0 := by simp
  calc
    (∫ t in a..b, peanoIntegrand c x t) =
        (∫ t in a..x, peanoIntegrand c x t) + ∫ t in x..b, peanoIntegrand c x t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_peanoIntegrand c x a x)
        (intervalIntegrable_peanoIntegrand c x x b)).symm
    _ = ((∫ t in a..c, peanoIntegrand c x t) +
        ∫ t in c..x, peanoIntegrand c x t) + ∫ t in x..b, peanoIntegrand c x t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_peanoIntegrand c x a c)
        (intervalIntegrable_peanoIntegrand c x c x)]
    _ = ∫ t in c..x, (x - t) := by rw [hleft, hmiddle, hright]; ring
    _ = (x - c) ^ 2 / 2 := integral_x_sub c x

/-- The inner kernel integral when `x` lies to the left of the center. -/
theorem integral_peanoIntegrand_of_ge {a b c x : ℝ}
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (hxc : x ≤ c) :
    (∫ t in a..b, peanoIntegrand c x t) = (x - c) ^ 2 / 2 := by
  have hax : a ≤ x := hx.1
  have hcb : c ≤ b := hc.2
  have hleft : (∫ t in a..x, peanoIntegrand c x t) = 0 := by
    calc
      (∫ t in a..x, peanoIntegrand c x t) = ∫ _t in a..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hax
        intro t ht
        change peanoIntegrand c x t = 0
        rw [peanoIntegrand, if_neg (not_le.mpr (ht.2.trans_le hxc)),
          max_eq_right (sub_nonpos.mpr ht.2.le)]
      _ = 0 := by simp
  have hmiddle : (∫ t in x..c, peanoIntegrand c x t) = ∫ t in x..c, (t - x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hxc
    intro t ht
    rw [peanoIntegrand, if_neg (not_le.mpr ht.2),
      max_eq_left (sub_nonneg.mpr ht.1.le)]
  have hright : (∫ t in c..b, peanoIntegrand c x t) = 0 := by
    calc
      (∫ t in c..b, peanoIntegrand c x t) = ∫ _t in c..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hcb] at ht
        change peanoIntegrand c x t = 0
        rw [peanoIntegrand, if_pos ht.1,
          max_eq_right (sub_nonpos.mpr (hxc.trans ht.1))]
      _ = 0 := by simp
  calc
    (∫ t in a..b, peanoIntegrand c x t) =
        (∫ t in a..c, peanoIntegrand c x t) + ∫ t in c..b, peanoIntegrand c x t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_peanoIntegrand c x a c)
        (intervalIntegrable_peanoIntegrand c x c b)).symm
    _ = ((∫ t in a..x, peanoIntegrand c x t) +
        ∫ t in x..c, peanoIntegrand c x t) + ∫ t in c..b, peanoIntegrand c x t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_peanoIntegrand c x a x)
        (intervalIntegrable_peanoIntegrand c x x c)]
    _ = ∫ t in x..c, (t - x) := by rw [hleft, hmiddle, hright]; ring
    _ = (c - x) ^ 2 / 2 := integral_sub_left x c
    _ = (x - c) ^ 2 / 2 := by ring

/-- The exact one-point Peano-kernel integral on a compact interval. -/
theorem integral_peanoIntegrand {a b c x : ℝ}
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    (∫ t in a..b, peanoIntegrand c x t) = (x - c) ^ 2 / 2 := by
  rcases le_total c x with hcx | hxc
  · exact integral_peanoIntegrand_of_le hc hx hcx
  · exact integral_peanoIntegrand_of_ge hc hx hxc

/-- Total mass of the averaged kernel, with the product-integrability needed for
Fubini made explicit.  For a general center `c`, the mass is the second moment
about `c` divided by two. -/
theorem integral_peanoKernel_of_integrable {μ : Measure ℝ} [SFinite μ] {a b c : ℝ}
    (hc : c ∈ Icc a b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hint : Integrable (uncurry fun t x => peanoIntegrand c x t)
      ((volume.restrict (uIoc a b)).prod μ)) :
    (∫ t in a..b, peanoKernel μ c t) = (∫ x, (x - c) ^ 2 ∂μ) / 2 := by
  change (∫ t in a..b, ∫ x, peanoIntegrand c x t ∂μ) = _
  rw [intervalIntegral_integral_swap hint]
  calc
    (∫ x, (∫ t in a..b, peanoIntegrand c x t) ∂μ) =
        ∫ x, (x - c) ^ 2 / 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with x hx
      exact integral_peanoIntegrand hc hx
    _ = (∫ x, (x - c) ^ 2 ∂μ) / 2 := by rw [integral_div]

/-- At the barycenter, the total kernel mass is exactly half the variance. -/
theorem integral_peanoKernel_mean_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hc : SharpMeasureVariance.mean μ ∈ Icc a b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hint : Integrable (uncurry fun t x => peanoIntegrand (SharpMeasureVariance.mean μ) x t)
      ((volume.restrict (uIoc a b)).prod μ)) :
    (∫ t in a..b, peanoKernel μ (SharpMeasureVariance.mean μ) t) =
      SharpMeasureVariance.variance μ / 2 := by
  rw [integral_peanoKernel_of_integrable hc hμ hint]
  rfl

theorem abs_sub_le_of_mem_Icc {a b x c : ℝ}
    (hx : x ∈ Icc a b) (hc : c ∈ Icc a b) : |x - c| ≤ b - a := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hc.1, hc.2]

/-- Compact a.e. support supplies all integrability needed for the kernel Fubini
step. -/
theorem integrable_uncurry_peanoIntegrand {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c : ℝ} (hc : c ∈ Icc a b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (uncurry fun t x => peanoIntegrand c x t)
      ((volume.restrict (uIoc a b)).prod μ) := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono uIoc_subset_uIcc).trans_lt measure_Icc_lt_top).ne
  apply Integrable.of_bound (measurable_uncurry_peanoIntegrand c).aestronglyMeasurable (b - a)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hμ] with z hz
  change ‖peanoIntegrand c z.2 z.1‖ ≤ b - a
  rw [Real.norm_eq_abs, abs_of_nonneg (peanoIntegrand_nonneg c z.2 z.1)]
  exact (peanoIntegrand_le_abs c z.2 z.1).trans (abs_sub_le_of_mem_Icc hz hc)

/-- Total kernel mass under compact a.e. support, with no separate Fubini
hypothesis. -/
theorem integral_peanoKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c : ℝ} (hc : c ∈ Icc a b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    (∫ t in a..b, peanoKernel μ c t) = (∫ x, (x - c) ^ 2 ∂μ) / 2 :=
  integral_peanoKernel_of_integrable hc hμ (integrable_uncurry_peanoIntegrand hc hμ)

/-- At the barycenter, compact a.e. support gives total kernel mass `variance / 2`. -/
theorem integral_peanoKernel_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hc : SharpMeasureVariance.mean μ ∈ Icc a b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    (∫ t in a..b, peanoKernel μ (SharpMeasureVariance.mean μ) t) =
      SharpMeasureVariance.variance μ / 2 := by
  rw [integral_peanoKernel hc hμ]
  rfl

/-- At the barycenter, compact a.e. support alone gives total kernel mass
`variance / 2`; membership of the mean in the interval is derived from the
existing endpoint integral bounds. -/
theorem integral_peanoKernel_mean_of_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    (∫ t in a..b, peanoKernel μ (SharpMeasureVariance.mean μ) t) =
      SharpMeasureVariance.variance μ / 2 := by
  have hid : Integrable (fun x : ℝ => x) μ :=
    SharpMeasure.integrable_id_of_ae_mem_Icc hμ
  have hlo : a ≤ SharpMeasureVariance.mean μ := by
    simpa only [SharpMeasureVariance.mean] using
      (SharpMeasure.lower_endpoint_le_integral_id hμ hid)
  have hhi : SharpMeasureVariance.mean μ ≤ b := by
    simpa only [SharpMeasureVariance.mean] using
      (SharpMeasure.integral_id_le_upper_endpoint hμ hid)
  exact integral_peanoKernel_mean ⟨hlo, hhi⟩ hμ

end SafeAgents.SharpCurvaturePeano
