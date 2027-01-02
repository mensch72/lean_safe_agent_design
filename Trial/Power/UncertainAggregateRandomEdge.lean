import Trial.Power.UncertainAggregateRandom

/-!
# Edge extensions of the aggregate independent-wait time rules

`Trial/Power/UncertainAggregateRandom.lean` proves the models-last aggregate
`TimeRule` for independent random waits only when every observed situation is
off the edge.  The per-model theorem `timeRule_randomL_of_independent` already
handles edges with an explicit continuation equation.  This file integrates
that equation over the model space, for common kernels and for model-dependent
kernels.

* **`timeRule_aggregateRandomL_of_independent_edge`**: with common wait and
  landing laws, and a continuation equation at every edge observation in every
  model, the models-last aggregate powers obey `TimeRule`.
* **`beliefs_timeRule_aggregateRandomL_of_independent_edge`**: with
  model-dependent kernels and explicit measurability and integrability, the
  same edge hypothesis gives the Bayesian integral time rule with survival and
  discount-weighted posteriors.
-/

noncomputable section

namespace SafeAgents.Uncertain.AggregateRandomHierarchy

open MeasureTheory Finset WholeLow WholeAgg WholeMetric
open SafeAgents.Uncertain.IndependentHierarchy
open SafeAgents.Uncertain.AggregateMeasure
open SafeAgents.Uncertain.MeasureMetric
open SafeAgents.Uncertain.MeasureDiscount

variable {M S H A Ar ι : Type} {St : ι → Type}

/-- **Independent count-derived hierarchy powers aggregate to `TimeRule`, with
edges allowed.**  Off the edge, in every model the next law is the product of
the common wait law `W` and common landing law `N`.  At an edge, the supplied
continuation `Lbar` satisfies the continuation equation pointwise in the model.
Then the models-last aggregate over an arbitrary probability measure `μ`
satisfies `TimeRule` with the common mean wait discount and transition row.

* `σ`, `Hy`, `hTimed`: the observation map, the model family and timedness of
  every model
* `n`, `hn`, `p₀`: the metric numbers, their admissibility and the volume unit
* `Vbar`, `Lbar`: the supplied present continuation and long-term continuation
* `W`, `N`, `hW`, `hN`: the common wait and landing laws and their
  probability laws
* `hprod`: off-edge product law of each model's next step
* `hedge`: edge continuation equation of each model
* `μ`, `hP`, `hL`: the probability measure and integrability of present and
  long-term powerlessness in every observation
* the result: `TimeRule` for the aggregate levels -/
theorem timeRule_aggregateRandomL_of_independent_edge
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (W : S → Meas ℝ RandTime) (N : S → Meas ℝ S)
    (hW : ∀ s, Meas.IsProb (W s)) (hN : ∀ s, Meas.IsProb (N s))
    (hprod : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      (Hy m).nextLaw (σ m s) = independentNext (W s) (N s) (σ m))
    (hedge : ∀ m s, (Hy m).IsEdge (σ m s) →
      lowOf n.η (Lbar m (σ m s)) =
        n.κ * (1 - meanWaitDiscount n.ωr W s) *
            lowOf n.η (randomP n p₀ (Hy m) (Vbar m) (σ m s)) +
          meanWaitDiscount n.ωr W s *
            ∑ s', transitionOf N s s' *
              lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')))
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
  exact timeRule_randomL_of_independent (σ m) (hTimed m) n hn p₀
    (Vbar m) (Lbar m) W N hW hN (hprod m) (hedge m)

/-- **Model-dependent independent waits give the integral Bayesian time rule,
with edges allowed.**  Each model's kernels are its own wait law `W m` and
landing law `N m`, with the product law off the edge and a supplied continuation
equation at the edge.  The conclusion is the Bayesian survival/discount-weighted
posterior formula for the models-last aggregate.

* `σ`, `Hy`, `hTimed`: the observation map, the model family and timedness of
  every model
* `n`, `hn`, `p₀`: the metric numbers, their admissibility and the volume unit
* `Vbar`, `Lbar`: the supplied present continuation and long-term continuation
* `W`, `N`, `hW`, `hN`: the model-dependent wait and landing laws and their
  probability laws
* `hprod`: off-edge product law of each model's next step
* `hedge`: edge continuation equation of each model
* `μ`, `hDiscMeas`, `hTransMeas`: the probability measure and measurability of
  the model-dependent mean discounts and transition rows
* `hP`, `hL`: integrability of present and long-term powerlessness in every
  observation
* `s`: the observation at which the integral identity is read
* the result: the Bayesian integral time-rule identity at `s` -/
theorem beliefs_timeRule_aggregateRandomL_of_independent_edge
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (W : M → S → Meas ℝ RandTime) (N : M → S → Meas ℝ S)
    (hW : ∀ m s, Meas.IsProb (W m s)) (hN : ∀ m s, Meas.IsProb (N m s))
    (hprod : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      (Hy m).nextLaw (σ m s) = independentNext (W m s) (N m s) (σ m))
    (hedge : ∀ m s, (Hy m).IsEdge (σ m s) →
      lowOf n.η (Lbar m (σ m s)) =
        n.κ * (1 - meanWaitDiscount n.ωr (W m) s) *
            lowOf n.η (randomP n p₀ (Hy m) (Vbar m) (σ m s)) +
          meanWaitDiscount n.ωr (W m) s *
            ∑ s', transitionOf (N m) s s' *
              lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')))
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
    exact timeRule_randomL_of_independent (σ m) (hTimed m) n hn p₀
      (Vbar m) (Lbar m) (W m) (N m) (hW m) (hN m) (hprod m) (hedge m)
  exact beliefs_timeRule_modelDiscount_integral hn.η_pos.ne' n.κ
    (randomModelDiscount n.ωr W) hDisc0 hDisc1 hTLaw
    (randomModelP n p₀ σ Hy Vbar) (randomModelL n p₀ σ Hy Vbar Lbar) htime
    hDiscMeas hTransMeas hL hP s

end SafeAgents.Uncertain.AggregateRandomHierarchy
