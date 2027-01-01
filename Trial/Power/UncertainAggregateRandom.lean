import Trial.Power.UncertainIndependentHierarchy
import Trial.Power.UncertainAggregateMeasure
import Trial.Power.UncertainMeasureModelDiscount

/-!
# Aggregate count-derived hierarchy powers with independent random waits

This file composes the finite-observation hierarchy count theorem with aggregation
over an arbitrary probability space of models.  All observed situations are off
the edge and every wait/landing law is independent in each model.  With kernels
common to all models, the conclusion is a genuine `TimeRule` for the integral
models-last present and long-term powers.  With model-dependent kernels, the
conclusion is instead the Bayesian survival/discount-weighted-posterior formula;
it is not a single `TimeRule` with an averaged discount.  Measurability and
integrability hypotheses are explicit.

No claim is made for an arbitrary coupling of wait and landing.  In particular,
the marginal wait and landing laws alone are not hypotheses from which these
theorems derive the mean-discount step: the product-law hypothesis `hprod` is
essential.  The correlated finite counterexample is in
`Trial.Power.UncertainCorrelatedWait`.  Extending these aggregate results to
edges requires the continuation equation used by
`timeRule_randomL_of_independent`; that extension is not proved here.
-/

noncomputable section

namespace SafeAgents.Uncertain.AggregateRandomHierarchy

open MeasureTheory Finset WholeLow WholeAgg WholeMetric
open SafeAgents.Uncertain.IndependentHierarchy
open SafeAgents.Uncertain.AggregateMeasure
open SafeAgents.Uncertain.MeasureMetric
open SafeAgents.Uncertain.MeasureDiscount

variable {M S H A Ar ι : Type} {St : ι → Type}

/-- The mean discount of a finite random wait is nonnegative. -/
theorem meanWaitDiscount_nonneg {S : Type} {ω : ℝ} (hω : 0 ≤ ω)
    (W : S → Meas ℝ RandTime) (hW : ∀ s, Meas.IsProb (W s)) (s : S) :
    0 ≤ meanWaitDiscount ω W s := by
  unfold meanWaitDiscount
  exact Meas.expect_nonneg (hW s).1 fun d _ => (RandTime.disc_mem hω d).1.le

/-- The mean discount of a finite random wait is at most one. -/
theorem meanWaitDiscount_le_one {S : Type} {ω : ℝ} (hω : 0 ≤ ω)
    (W : S → Meas ℝ RandTime) (hW : ∀ s, Meas.IsProb (W s)) (s : S) :
    meanWaitDiscount ω W s ≤ 1 := by
  unfold meanWaitDiscount
  calc
    Meas.expect (W s) (RandTime.disc ω) ≤ Meas.expect (W s) (fun _ => (1 : ℝ)) :=
      Meas.expect_mono (hW s).1 fun d _ => (RandTime.disc_mem hω d).2
    _ = Meas.mass (W s) := (Meas.mass_eq_expect (W s)).symm
    _ = 1 := (hW s).2

/-- **Independent count-derived hierarchy powers aggregate to `TimeRule`.**
Every observed situation is off the edge, and in every model its next law is the
product of the common wait law `W` and common landing law `N`.  Thus each model's
count-derived `randomL` obeys the mean-discount rule, and integral linearity lifts
that rule to the models-last aggregate over an arbitrary probability measure `μ`.
-/
theorem timeRule_aggregateRandomL_of_independent
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (W : S → Meas ℝ RandTime) (N : S → Meas ℝ S)
    (hW : ∀ s, Meas.IsProb (W s)) (hN : ∀ s, Meas.IsProb (N s))
    (hEdge : ∀ m s, ¬ (Hy m).IsEdge (σ m s))
    (hprod : ∀ m s, (Hy m).nextLaw (σ m s) =
      independentNext (W s) (N s) (σ m))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hP : ∀ s, Integrable (fun m => lowOf n.η
      (randomP n p₀ (Hy m) (Vbar m) (σ m s))) μ)
    (hL : ∀ s, Integrable (fun m => lowOf n.η
      (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s))) μ) :
    TimeRule n.η n.κ (meanWaitDiscount n.ωr W) (transitionOf N)
      (aggregateLevel n.η μ (fun m s => randomP n p₀ (Hy m) (Vbar m) (σ m s)))
      (aggregateLevel n.η μ
        (fun m s => randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s))) := by
  refine timeRule_aggregateLevel_of_forall hn.η_pos.ne'
    (meanWaitDiscount n.ωr W) (transitionOf N) _ _ hP hL ?_
  intro m
  exact timeRule_randomL_of_independent_noEdge (σ m) (hTimed m) n hn p₀
    (Vbar m) (Lbar m) W N hW hN (hEdge m) (hprod m)

/-- Present powers of a family of random-duration hierarchies, indexed by model
and finite observation. -/
noncomputable def randomModelP [Fintype H]
    (n : Numbers) (p₀ : ℝ) (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (Vbar : M → H → Sit ι St → ℝ) : M → S → ℝ :=
  fun m s => randomP n p₀ (Hy m) (Vbar m) (σ m s)

/-- Count-derived long-term powers of a family of random-duration hierarchies. -/
noncomputable def randomModelL [Fintype H]
    (n : Numbers) (p₀ : ℝ) (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ) : M → S → ℝ :=
  fun m s => randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s)

/-- Model- and observation-dependent mean wait discounts. -/
noncomputable def randomModelDiscount (ω : ℝ)
    (W : M → S → Meas ℝ RandTime) : M → S → ℝ :=
  fun m => meanWaitDiscount ω (W m)

/-- Model-dependent transition rows represented by finite landing laws. -/
def randomModelTransition (N : M → S → Meas ℝ S) : M → S → S → ℝ :=
  fun m => transitionOf (N m)

/-- **Model-dependent independent waits give the integral Bayesian time rule.**
The count-derived long-term powers are not assumed to obey `TimeRule`: that rule
is derived in each model from the product-law hypothesis.  The aggregate formula
then uses the survival posterior and the discount-weighted landing posteriors.
Measurability of the model-dependent kernels and integrability of present and
long-term powerlessness are explicit.
-/
theorem beliefs_timeRule_aggregateRandomL_of_independent
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (W : M → S → Meas ℝ RandTime) (N : M → S → Meas ℝ S)
    (hW : ∀ m s, Meas.IsProb (W m s)) (hN : ∀ m s, Meas.IsProb (N m s))
    (hEdge : ∀ m s, ¬ (Hy m).IsEdge (σ m s))
    (hprod : ∀ m s, (Hy m).nextLaw (σ m s) =
      independentNext (W m s) (N m s) (σ m))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hDiscMeas : ∀ s, Measurable fun m => randomModelDiscount n.ωr W m s)
    (hTransMeas : ∀ s s', Measurable fun m => randomModelTransition N m s s')
    (hP : ∀ s, Integrable (fun m => lowOf n.η
      (randomModelP n p₀ σ Hy Vbar m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf n.η
      (randomModelL n p₀ σ Hy Vbar Lbar m s)) μ) (s : S) :
    lowOf n.η (levelPMeasure n.η μ
        (fun m => randomModelL n p₀ σ Hy Vbar Lbar m s)) =
      n.κ * survivalMassIntegral μ (randomModelDiscount n.ωr W) s *
          lowOf n.η (levelPMeasure n.η
            (survivalPosteriorIntegral μ (randomModelDiscount n.ωr W) s)
            (fun m => randomModelP n p₀ σ Hy Vbar m s)) +
        ∑ s', waitChanceIntegral μ (randomModelDiscount n.ωr W)
            (randomModelTransition N) s s' *
          lowOf n.η (levelPMeasure n.η
            (waitPosteriorIntegral μ (randomModelDiscount n.ωr W)
              (randomModelTransition N) s s')
            (fun m => randomModelL n p₀ σ Hy Vbar Lbar m s')) := by
  have hDisc0 : ∀ m s, 0 ≤ randomModelDiscount n.ωr W m s := by
    intro m s
    simpa only [randomModelDiscount] using
      (meanWaitDiscount_nonneg hn.ωr_pos.le (W m) (hW m) s)
  have hDisc1 : ∀ m s, randomModelDiscount n.ωr W m s ≤ 1 := by
    intro m s
    simpa only [randomModelDiscount] using
      (meanWaitDiscount_le_one hn.ωr_pos.le (W m) (hW m) s)
  have hTLaw : ∀ m s, IsLaw (randomModelTransition N m s) := by
    intro m s
    simpa only [randomModelTransition] using isLaw_transitionOf (N m) (hN m) s
  have htime : ∀ m, TimeRule n.η n.κ (randomModelDiscount n.ωr W m)
      (randomModelTransition N m) (randomModelP n p₀ σ Hy Vbar m)
      (randomModelL n p₀ σ Hy Vbar Lbar m) := by
    intro m
    unfold randomModelDiscount randomModelTransition randomModelP randomModelL
    exact timeRule_randomL_of_independent_noEdge (σ m) (hTimed m) n hn p₀
      (Vbar m) (Lbar m) (W m) (N m) (hW m) (hN m) (hEdge m) (hprod m)
  exact beliefs_timeRule_modelDiscount_integral hn.η_pos.ne' n.κ
    (randomModelDiscount n.ωr W) hDisc0 hDisc1 hTLaw
    (randomModelP n p₀ σ Hy Vbar) (randomModelL n p₀ σ Hy Vbar Lbar) htime
    hDiscMeas hTransMeas hL hP s

end SafeAgents.Uncertain.AggregateRandomHierarchy
