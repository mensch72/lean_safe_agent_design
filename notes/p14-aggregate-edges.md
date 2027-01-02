# P14: edge and coupled-wait extensions of the aggregate time rule

**Sources:** `Trial/Power/UncertainAggregateRandomEdge.lean` and
`Trial/Power/UncertainAggregateRandomCoupled.lean`.

## What was open

The P14 row in `notes/open-points.md` and the module docstring of
`Trial/Power/UncertainAggregateRandom.lean` record two gaps:

1. the aggregate independent-wait `TimeRule` theorems assume that every observed
   situation is off the edge (`hEdge : ∀ m s, ¬ (Hy m).IsEdge (σ m s)`), and
   their edge extension is not proved;
2. aggregation is only proved under the product-law hypothesis `hprod`, while
   for one hierarchy `Trial/Power/UncertainRandomWaitObserved.lean` shows the
   exact coupling condition: the wait discount and continuation powerlessness
   must be uncorrelated under the observed joint law.

## Results

New Lean modules (intended repository paths):

- `Trial/Power/UncertainAggregateRandomEdge.lean`
- `Trial/Power/UncertainAggregateRandomCoupled.lean`

### Edge extension of independent waits

`SafeAgents.Uncertain.AggregateRandomHierarchy.timeRule_aggregateRandomL_of_independent_edge`
extends the common-kernel aggregate theorem from off-edge observations to
observations at edges.  In every model, off the edge the next law is the
product `independentNext (W s) (N s) (σ m)`; at an edge the supplied
continuation `Lbar` satisfies the explicit continuation equation in terms of
`observedMeanDiscount`/`meanWaitDiscount`, `randomP`, `transitionOf N` and
`randomL`.  The conclusion is `TimeRule` for the models-last aggregate power
and long-term power on an arbitrary probability space, with the common
`meanWaitDiscount N W` and `transitionOf N`.

`SafeAgents.Uncertain.AggregateRandomHierarchy.beliefs_timeRule_aggregateRandomL_of_independent_edge`
does the same for model-dependent kernels `W m`, `N m`; the conclusion is the
Bayesian survival/discount-weighted posterior formula (not a single common
`TimeRule`), with the same measurability and integrability hypotheses as the
off-edge theorem and the edge continuation equation added.

Both keep the edge continuation equation explicit; it is not claimed to be
automatic for an arbitrary `Lbar`.

### Exact coupling condition at the aggregate level

`SafeAgents.Uncertain.CoupledAggregate.timeRule_aggregateRandomL_of_observedUncorrelated`
uses one common observed joint wait/landing law `J : S → Meas ℝ (RandTime × S)`.
Off the edge, `(Hy m).nextLaw (σ m s) = observedNext (σ m) (J s)` (no product
assumption), and in every model the wait discount and continuation
powerlessness are uncorrelated,
`DiscountContinuationUncorrelated n.η n.ωr J (fun s' => randomL ...) s`.
At an edge the continuation equation is explicit.  The conclusion is
`TimeRule n.η n.κ (observedMeanDiscount n.ωr J) (observedTransition J)` for the
aggregate levels.

`SafeAgents.Uncertain.CoupledAggregate.beliefs_timeRule_aggregateRandomL_of_observedUncorrelated`
does the same for model-dependent joint laws `J m`, again with explicit
measurability of observed marginal mean discounts and transition rows, and
integrability of present and long-term powerlessness.  The conclusion is the
Bayesian integral formula with `observedMeanDiscount`/`observedTransition`
posteriors in place of the product-law marginals.

Helper lemmas in the same file:
`observedMeanDiscount_nonneg`, `observedMeanDiscount_le_one`,
`isLaw_observedTransition`.

## What this settles and what remains

- It extends both aggregate random-wait theorems to edge observations under
  the same explicit continuation-equation hypothesis used by the per-model
  theorem `timeRule_randomL_of_independent`.
- It replaces the product-law hypothesis in the aggregate theorems by the
  exact per-model zero-covariance condition
  `DiscountContinuationUncorrelated`, using
  `timeRule_randomL_of_observedUncorrelated`.
- It does **not** claim an aggregate converse.  Per-model necessity is already
  proved by `observedUncorrelated_of_timeRule_randomL`; whether aggregate
  `TimeRule` can hold through cancellation between models even when some model
  is correlated remains unproved here.
- It does not identify the factorized `TimeRule` with the non-factorized rule
  of `UncertainGeneralizedFixedPoint`, nor does it claim a single common
  `TimeRule` in the model-dependent-kernel case (the conclusion there is the
  Bayesian integral formula).

## Verification

- `bash scripts/check.sh .ultramath/smyeqyrv8/m5/UncertainAggregateRandomEdge.lean .ultramath/smyeqyrv8/m5/UncertainAggregateRandomCoupled.lean`
  exited 0.
- `lake env lean -DautoImplicit=false` on both files exited 0.
- `#print axioms` for all seven named declarations reports only `propext`,
  `Classical.choice` and `Quot.sound`.
- Token scan of both files found no `sorry`, `admit` or `axiom`.
