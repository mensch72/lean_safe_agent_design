import Trial.Power.UncertainAggregateRandom
import Trial.Power.UncertainRandomWaitObserved

/-!
# Aggregate time rules for coupled random waits

`Trial/Power/UncertainAggregateRandom.lean` aggregates independent wait and
landing laws.  `Trial/Power/UncertainRandomWaitObserved.lean` proves for one
hierarchy that an observed joint wait/landing law gives `TimeRule` exactly when
the wait discount and the continuation powerlessness are uncorrelated, with an
explicit continuation equation at edges.  This file integrates that exact
condition over a space of models.

* **`timeRule_aggregateRandomL_of_observedUncorrelated`**: with one common
  observed joint law for all models, per-model uncorrelatedness off the edge
  and per-model edge equations yield `TimeRule` for the models-last aggregate
  with the marginal mean discount and landing row.
* **`beliefs_timeRule_aggregateRandomL_of_observedUncorrelated`**: with
  model-dependent observed joint laws, the same per-model conditions give the
  Bayesian integral time rule with survival and discount-weighted posteriors.

The product-law hypothesis is not needed: zero covariance between the wait
discount and the continuation powerlessness is the exact per-model condition,
as `timeRuleAt_randomL_observed_iff` shows.
-/

noncomputable section

namespace SafeAgents.Uncertain.CoupledAggregate

open MeasureTheory Finset WholeLow WholeAgg WholeMetric
open SafeAgents.Uncertain.IndependentHierarchy
open SafeAgents.Uncertain.AggregateMeasure
open SafeAgents.Uncertain.MeasureMetric
open SafeAgents.Uncertain.MeasureDiscount
open SafeAgents.Uncertain.RandomWaitObserved
open SafeAgents.Uncertain.AggregateRandomHierarchy

variable {M S H A Ar ι : Type} {St : ι → Type}

/-- The observed mean wait discount is nonnegative. -/
theorem observedMeanDiscount_nonneg {ω : ℝ} (hω : 0 ≤ ω)
    {J : S → Meas ℝ (RandTime × S)} (hJprob : ∀ s, Meas.IsProb (J s)) (s : S) :
    0 ≤ observedMeanDiscount ω J s := by
  unfold observedMeanDiscount
  exact Meas.expect_nonneg (hJprob s).1 fun m _ => (RandTime.disc_mem hω m.1).1.le

/-- The observed mean wait discount is at most one. -/
theorem observedMeanDiscount_le_one {ω : ℝ} (hω : 0 ≤ ω)
    {J : S → Meas ℝ (RandTime × S)} (hJprob : ∀ s, Meas.IsProb (J s)) (s : S) :
    observedMeanDiscount ω J s ≤ 1 := by
  unfold observedMeanDiscount
  calc
    Meas.expect (J s) (fun m : RandTime × S => RandTime.disc ω m.1) ≤
        Meas.expect (J s) (fun _ => (1 : ℝ)) :=
      Meas.expect_mono (hJprob s).1 fun m _ => (RandTime.disc_mem hω m.1).2
    _ = Meas.mass (J s) := (Meas.mass_eq_expect (J s)).symm
    _ = 1 := (hJprob s).2

/-- The landing marginal of an observed joint law is a law over the
observation type. -/
theorem isLaw_observedTransition [Fintype S] {J : S → Meas ℝ (RandTime × S)}
    (hJprob : ∀ s, Meas.IsProb (J s)) (s : S) :
    IsLaw (observedTransition J s) := by
  constructor
  · intro s'
    exact (Meas.nonNeg_iff _).mp (Meas.IsProb.map (hJprob s) Prod.snd).1 s'
  · have hprob : Meas.IsProb (landingMarginal (J s)) :=
      Meas.IsProb.map (hJprob s) Prod.snd
    calc
      (∑ s', observedTransition J s s') = Meas.mass (landingMarginal (J s)) := by
        simp [observedTransition, landingMarginal, mass_eq_finset_sum]
      _ = 1 := hprob.2

/-- **Coupled observed waits aggregate to `TimeRule` with a common joint law.**
The wait and landing variables of each model are coupled by one joint law `J`
(for example a wait that depends on the landing).  Off the edge, every model's
next law is `observedNext (σ m) (J s)`, and the wait discount and continuation
powerlessness are uncorrelated in every model.  At an edge, each model supplies
the continuation equation in terms of the observed marginal discount and
transition row.  Then the models-last aggregate powers satisfy `TimeRule` with
those common marginals.

* `σ`, `Hy`, `hTimed`: the observation map, the model family and timedness of
  every model
* `n`, `hn`, `p₀`: the metric numbers, their admissibility and the volume unit
* `Vbar`, `Lbar`: the supplied present continuation and long-term continuation
* `J`, `hJprob`: the common joint wait/landing law and its probability laws
* `hJ`: off-edge identification of each model's next law with `J`
* `hedge`: edge continuation equation of each model
* `hU`: per-model uncorrelatedness of wait discount and continuation
  powerlessness off the edge
* `μ`, `hP`, `hL`: the probability measure and integrability of present and
  long-term powerlessness in every observation
* the result: `TimeRule` for the aggregate levels -/
theorem timeRule_aggregateRandomL_of_observedUncorrelated
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (J : S → Meas ℝ (RandTime × S)) (hJprob : ∀ s, Meas.IsProb (J s))
    (hJ : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      (Hy m).nextLaw (σ m s) = observedNext (σ m) (J s))
    (hedge : ∀ m s, (Hy m).IsEdge (σ m s) →
      lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s)) =
        n.κ * (1 - observedMeanDiscount n.ωr J s) *
            lowOf n.η (randomP n p₀ (Hy m) (Vbar m) (σ m s)) +
          observedMeanDiscount n.ωr J s *
            ∑ s', observedTransition J s s' *
              lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')))
    (hU : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      DiscountContinuationUncorrelated n.η n.ωr J
        (fun s' => randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')) s)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hP : ∀ s, Integrable (fun m => lowOf n.η
      (randomP n p₀ (Hy m) (Vbar m) (σ m s))) μ)
    (hL : ∀ s, Integrable (fun m => lowOf n.η
      (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s))) μ) :
    TimeRule n.η n.κ (observedMeanDiscount n.ωr J) (observedTransition J)
      (aggregateLevel n.η μ (fun m s => randomP n p₀ (Hy m) (Vbar m) (σ m s)))
      (aggregateLevel n.η μ
        (fun m s => randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s))) := by
  refine timeRule_aggregateLevel_of_forall hn.η_pos.ne'
    (observedMeanDiscount n.ωr J) (observedTransition J) _ _ hP hL ?_
  intro m
  exact timeRule_randomL_of_observedUncorrelated (σ m) (hTimed m) n hn p₀
    (Vbar m) (Lbar m) J hJprob (hJ m) (hedge m) (hU m)

/-- **Coupled observed waits with model-dependent laws give the Bayesian
integral time rule.**  Each model has its own observed joint wait/landing law
`J m`, uncorrelated off the edge, and its own continuation equation at the
edge.  The conclusion is the survival/discount-weighted posterior formula for
the models-last aggregate.

* `σ`, `Hy`, `hTimed`: the observation map, the model family and timedness of
  every model
* `n`, `hn`, `p₀`: the metric numbers, their admissibility and the volume unit
* `Vbar`, `Lbar`: the supplied present continuation and long-term continuation
* `J`, `hJprob`: the model-dependent joint wait/landing laws and their
  probability laws
* `hJ`: off-edge identification of each model's next law with `J m`
* `hedge`: edge continuation equation of each model
* `hU`: per-model uncorrelatedness of wait discount and continuation
  powerlessness off the edge
* `μ`, `hDiscMeas`, `hTransMeas`: the probability measure and measurability of
  the observed marginal mean discounts and transition rows
* `hP`, `hL`: integrability of present and long-term powerlessness in every
  observation
* `s`: the observation at which the integral identity is read
* the result: the Bayesian integral time-rule identity at `s` -/
theorem beliefs_timeRule_aggregateRandomL_of_observedUncorrelated
    [MeasurableSpace M] [Fintype S] [Fintype H]
    (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ RandTime H A Ar ι St)
    (hTimed : ∀ m, (Hy m).Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : M → H → Sit ι St → ℝ) (Lbar : M → Sit ι St → ℝ)
    (J : M → S → Meas ℝ (RandTime × S)) (hJprob : ∀ m s, Meas.IsProb (J m s))
    (hJ : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      (Hy m).nextLaw (σ m s) = observedNext (σ m) (J m s))
    (hedge : ∀ m s, (Hy m).IsEdge (σ m s) →
      lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s)) =
        n.κ * (1 - observedMeanDiscount n.ωr (J m) s) *
            lowOf n.η (randomP n p₀ (Hy m) (Vbar m) (σ m s)) +
          observedMeanDiscount n.ωr (J m) s *
            ∑ s', observedTransition (J m) s s' *
              lowOf n.η (randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')))
    (hU : ∀ m s, ¬ (Hy m).IsEdge (σ m s) →
      DiscountContinuationUncorrelated n.η n.ωr (J m)
        (fun s' => randomL n p₀ (Hy m) (Vbar m) (Lbar m) (σ m s')) s)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hDiscMeas : ∀ s, Measurable fun m => observedMeanDiscount n.ωr (J m) s)
    (hTransMeas : ∀ s s', Measurable fun m => observedTransition (J m) s s')
    (hP : ∀ s, Integrable (fun m => lowOf n.η
      (randomModelP n p₀ σ Hy Vbar m s)) μ)
    (hL : ∀ s, Integrable (fun m => lowOf n.η
      (randomModelL n p₀ σ Hy Vbar Lbar m s)) μ) (s : S) :
    lowOf n.η (levelPMeasure n.η μ
        (fun m => randomModelL n p₀ σ Hy Vbar Lbar m s)) =
      n.κ * survivalMassIntegral μ
          (fun m s => observedMeanDiscount n.ωr (J m) s) s *
          lowOf n.η (levelPMeasure n.η
            (survivalPosteriorIntegral μ
              (fun m s => observedMeanDiscount n.ωr (J m) s) s)
            (fun m => randomModelP n p₀ σ Hy Vbar m s)) +
        ∑ s', waitChanceIntegral μ
            (fun m s => observedMeanDiscount n.ωr (J m) s)
            (fun m s s' => observedTransition (J m) s s') s s' *
          lowOf n.η (levelPMeasure n.η
            (waitPosteriorIntegral μ
              (fun m s => observedMeanDiscount n.ωr (J m) s)
              (fun m s s' => observedTransition (J m) s s') s s')
            (fun m => randomModelL n p₀ σ Hy Vbar Lbar m s')) := by
  have ha₀ : ∀ m s, 0 ≤ observedMeanDiscount n.ωr (J m) s :=
    fun m s => observedMeanDiscount_nonneg hn.ωr_pos.le (hJprob m) s
  have ha₁ : ∀ m s, observedMeanDiscount n.ωr (J m) s ≤ 1 :=
    fun m s => observedMeanDiscount_le_one hn.ωr_pos.le (hJprob m) s
  have hTlaw : ∀ m s, IsLaw (observedTransition (J m) s) :=
    fun m s => isLaw_observedTransition (hJprob m) s
  have htime : ∀ m, TimeRule n.η n.κ
      (fun s => observedMeanDiscount n.ωr (J m) s)
      (fun s => observedTransition (J m) s)
      (randomModelP n p₀ σ Hy Vbar m)
      (randomModelL n p₀ σ Hy Vbar Lbar m) := by
    intro m
    exact timeRule_randomL_of_observedUncorrelated (σ m) (hTimed m) n hn p₀
      (Vbar m) (Lbar m) (J m) (hJprob m) (hJ m) (hedge m) (hU m)
  exact beliefs_timeRule_modelDiscount_integral hn.η_pos.ne' n.κ
    (fun m s => observedMeanDiscount n.ωr (J m) s) ha₀ ha₁ hTlaw
    (randomModelP n p₀ σ Hy Vbar) (randomModelL n p₀ σ Hy Vbar Lbar) htime
    hDiscMeas hTransMeas hL hP s

end SafeAgents.Uncertain.CoupledAggregate
