import Trial.Power.UncertainMeasure
import Trial.Power.UncertainMeasureMetric

/-!
# Aggregate time rules after Bayesian observations on a general model space

The model space is an arbitrary measurable space.  All aggregates are models-last
`levelPMeasure` aggregates, and all integrals are real Bochner integrals.  The
integrability hypotheses are stated explicitly; positivity of the powerlessness
integrals follows from integrability on a probability space.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal
open Finset
open SafeAgents.WholeLow SafeAgents.WholeAgg
open SafeAgents.Uncertain.General
open SafeAgents.Uncertain.MeasureMetric

namespace SafeAgents.Uncertain.PosteriorTime

variable {M O S : Type} [MeasurableSpace M] [Fintype S]

/-- On a probability space, an integrable powerlessness family has a strictly
positive integral.  This is the positivity side condition needed to apply
`lowOf_levelL` to a models-last aggregate. -/
theorem integral_lowOf_pos {η : ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    {f : M → ℝ} (hf : Integrable (fun m => lowOf η (f m)) μ) :
    0 < ∫ m, lowOf η (f m) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun m => (lowOf_pos η (f m)).le) hf]
  have hsupp : Function.support (fun m => lowOf η (f m)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro m
    exact (lowOf_pos η (f m)).ne'
  rw [hsupp]
  simp

/-- The powerlessness of an integral models-last level is its integral.  Unlike
`lowOf_levelPMeasure`, this version derives positivity from integrability and the
probability-measure instance. -/
theorem lowOf_levelPMeasure_of_integrable {η : ℝ} (hη : η ≠ 0)
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → ℝ}
    (hf : Integrable (fun m => lowOf η (f m)) μ) :
    lowOf η (levelPMeasure η μ f) = ∫ m, lowOf η (f m) ∂μ :=
  lowOf_levelPMeasure hη (integral_lowOf_pos hf)

/-- Integral form of the common-discount time rule.  No probability or positivity
assumption is needed here: this is just Bochner-integral linearity over the finite
situation sum, with integrability of every present and long-term powerlessness
family. -/
theorem integral_timeRule {η κ : ℝ} {a : S → ℝ} {T : S → S → ℝ}
    {μ : Measure M} {P L : M → S → ℝ}
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) μ)
    (h : ∀ᵐ (m : M) ∂μ, SafeAgents.Uncertain.TimeRule η κ a T (P m) (L m)) (s : S) :
    (∫ m, lowOf η (L m s) ∂μ) =
      κ * (1 - a s) * (∫ m, lowOf η (P m s) ∂μ) +
        a s * ∑ s', T s s' * (∫ m, lowOf η (L m s') ∂μ) := by
  have hpresent : Integrable (fun m => κ * (1 - a s) * lowOf η (P m s)) μ :=
    (hP s).const_mul _
  have hsum : Integrable (fun m => ∑ s', T s s' * lowOf η (L m s')) μ := by
    apply integrable_finsetSum Finset.univ
    intro s' _
    exact (hL s').const_mul (T s s')
  have hwait : Integrable (fun m => a s * ∑ s', T s s' * lowOf η (L m s')) μ :=
    hsum.const_mul (a s)
  calc
    (∫ m, lowOf η (L m s) ∂μ) =
        ∫ m, (κ * (1 - a s) * lowOf η (P m s) +
          a s * ∑ s', T s s' * lowOf η (L m s')) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with m hm
      exact hm s
    _ = (∫ m, κ * (1 - a s) * lowOf η (P m s) ∂μ) +
        ∫ m, a s * ∑ s', T s s' * lowOf η (L m s') ∂μ :=
      integral_add hpresent hwait
    _ = κ * (1 - a s) * (∫ m, lowOf η (P m s) ∂μ) +
        a s * (∫ m, ∑ s', T s s' * lowOf η (L m s') ∂μ) := by
      simp only [integral_const_mul]
    _ = κ * (1 - a s) * (∫ m, lowOf η (P m s) ∂μ) +
        a s * ∑ s', T s s' * (∫ m, lowOf η (L m s') ∂μ) := by
      rw [integral_finsetSum Finset.univ (fun s' _ => (hL s').const_mul (T s s'))]
      simp only [integral_const_mul]

/-- **The aggregate belief time rule after one Bayesian observation.**  The
present and long-term levels are the models-last `levelPMeasure` aggregates under
`posteriorIntegral μ l o`.  The per-model rule is needed only almost everywhere
for that posterior, and all powerlessness families are assumed integrable under
it. -/
theorem timeRule_posteriorIntegral {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) (T : S → S → ℝ) {μ : Measure M} [IsProbabilityMeasure μ]
    {l : M → O → ℝ≥0} {o : O}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (ho : seenChanceIntegral μ l o ≠ 0) {P L : M → S → ℝ}
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) (posteriorIntegral μ l o))
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) (posteriorIntegral μ l o))
    (h : ∀ᵐ (m : M) ∂posteriorIntegral μ l o,
      SafeAgents.Uncertain.TimeRule η κ a T (P m) (L m)) :
    SafeAgents.Uncertain.TimeRule η κ a T
      (fun s => levelPMeasure η (posteriorIntegral μ l o) (fun m => P m s))
      (fun s => levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s)) := by
  letI : IsProbabilityMeasure (posteriorIntegral μ l o) :=
    isProbabilityMeasure_posteriorIntegral hli ho
  intro s
  have hPlow (s : S) :
      lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => P m s)) =
        ∫ m, lowOf η (P m s) ∂posteriorIntegral μ l o :=
    lowOf_levelPMeasure_of_integrable hη (hP s)
  have hLlow (s : S) :
      lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s)) =
        ∫ m, lowOf η (L m s) ∂posteriorIntegral μ l o :=
    lowOf_levelPMeasure_of_integrable hη (hL s)
  simp only [hPlow, hLlow]
  exact integral_timeRule hP hL h s

/-- **Bayes-weighted form of a posterior models-last aggregate.**  Multiplication
by the seen chance removes the posterior normalization and leaves the
likelihood-weighted prior integral. -/
theorem seenChance_mul_lowOf_levelPMeasure_posterior {η : ℝ} (hη : η ≠ 0)
    {μ : Measure M} [IsProbabilityMeasure μ] {l : M → O → ℝ≥0} {o : O}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (ho : seenChanceIntegral μ l o ≠ 0) {f : M → ℝ}
    (hf : Integrable (fun m => lowOf η (f m)) (posteriorIntegral μ l o)) :
    (seenChanceIntegral μ l o : ℝ) *
        lowOf η (levelPMeasure η (posteriorIntegral μ l o) f) =
      ∫ m, (l m o : ℝ) * lowOf η (f m) ∂μ := by
  letI : IsProbabilityMeasure (posteriorIntegral μ l o) :=
    isProbabilityMeasure_posteriorIntegral hli ho
  rw [lowOf_levelPMeasure_of_integrable hη hf]
  exact seenChance_mul_integral_posteriorIntegral hl hli _

/-- **The Bayes-weighted aggregate time rule.**  Every aggregate powerlessness
in the posterior rule is multiplied by the seen chance and rewritten as the
corresponding likelihood-weighted integral under the prior. -/
theorem seenChance_mul_timeRule_posterior {η κ : ℝ} (hη : η ≠ 0)
    (a : S → ℝ) (T : S → S → ℝ) {μ : Measure M} [IsProbabilityMeasure μ]
    {l : M → O → ℝ≥0} {o : O}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (ho : seenChanceIntegral μ l o ≠ 0) {P L : M → S → ℝ}
    (hP : ∀ s, Integrable (fun m => lowOf η (P m s)) (posteriorIntegral μ l o))
    (hL : ∀ s, Integrable (fun m => lowOf η (L m s)) (posteriorIntegral μ l o))
    (h : ∀ᵐ (m : M) ∂posteriorIntegral μ l o,
      SafeAgents.Uncertain.TimeRule η κ a T (P m) (L m)) (s : S) :
    (seenChanceIntegral μ l o : ℝ) *
        lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s)) =
      κ * (1 - a s) * (∫ m, (l m o : ℝ) * lowOf η (P m s) ∂μ) +
        a s * ∑ s', T s s' *
          (∫ m, (l m o : ℝ) * lowOf η (L m s') ∂μ) := by
  have hrule := timeRule_posteriorIntegral hη a T hl hli ho hP hL h s
  have hPbayes := seenChance_mul_lowOf_levelPMeasure_posterior hη hl hli ho (hP s)
  have hLbayes (s' : S) :=
    seenChance_mul_lowOf_levelPMeasure_posterior hη hl hli ho (hL s')
  calc
    (seenChanceIntegral μ l o : ℝ) *
        lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s)) =
      (seenChanceIntegral μ l o : ℝ) *
        (κ * (1 - a s) *
            lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => P m s)) +
          a s * ∑ s', T s s' *
            lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s'))) :=
      congrArg (fun x : ℝ => (seenChanceIntegral μ l o : ℝ) * x) hrule
    _ = κ * (1 - a s) * ((seenChanceIntegral μ l o : ℝ) *
            lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => P m s))) +
        a s * ∑ s', T s s' * ((seenChanceIntegral μ l o : ℝ) *
            lowOf η (levelPMeasure η (posteriorIntegral μ l o) (fun m => L m s'))) := by
      simp only [mul_add, Finset.mul_sum]
      ring
    _ = _ := by
      simp only [hPbayes, hLbayes]

end SafeAgents.Uncertain.PosteriorTime
