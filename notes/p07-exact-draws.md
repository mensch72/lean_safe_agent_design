# P07: exact beliefs at own draws

**Source:** `Trial/Mind/InferenceExactDraws.lean` (namespace `SafeAgents.Mind`, counterexample `SafeAgents.Mind.UnindexedCounter`).

## Answer first

`Mind.ExactAtDraws` is exactly a conditional-law condition.  At draw `k`, for every label `l` and
event type `e`, the belief `bel l e` must be a posterior of the pre-event-state image of the part of
`ownDrawLaw k` with label `l` and event type `e`.  This is proved in both directions, without
well-formedness, nonnegativity or positive-mass hypotheses.

Normalising those fibres gives exact beliefs **if the label records the own-draw index**.  The index
is necessary in general: the checked two-draw example below has one constant label and no belief
function exact at both draws.

The file does **not** identify the recursive memory of `UpdateRule.bayes` or
`UpdateRule.ownInput r dec bayes` with these normalised own-draw fibres.  That separate bridge,
`MacroSound`, and set-valued elimination remain open.

## Posterior characterisation

Write `j_k = (ownDrawLaw G σ r n x₀ k).toFinsupp` and
`λ(p) = (lab p, p.1)`.  The new predicate `DrawPosterior` at `k` says

$$
\forall l\ e,\quad \operatorname{IsPosteriorOf}(bel\ l\ e)\;
  \left(\pi_{2*}(\{p \in j_k : \lambda(p)=(l,e)\})\right),
$$

where $\pi_2(p)=p.2$ is the pre-event state.  The main theorem is

```lean
ExactAtDraws G σ r n x₀ T lab bel ↔
  ∀ k < T, DrawPosterior G σ r n x₀ k lab bel
```

with `[CommSemiring K]`, `[DecidableEq L]` and `[DecidableEq X]`.  The forward proof is the tower
law `expect_tower`; the reverse proof applies exactness to scalar indicators of one label, event
type and state.  Zero-mass fibres need no special case.

Declarations:

- `DrawPosterior` — the conditional-law predicate.
- `exactAtDraws_of_drawPosterior` — posterior implies exactness for every value module.
- `drawPosterior_of_exactAtDraws` — exactness implies the posterior equations.
- `exactAtDraws_iff_drawPosterior` — the equivalence.

## Normalised fibre beliefs and the draw index

`drawFibre` is the list form of the labelled, projected fibre, and `drawFibre_toFinsupp` identifies
it with the measure fibre above.  `normalisedDrawBelief` normalises that list.
`drawPosterior_normalisedDrawBelief` proves the posterior equation from nonnegativity of the
own-draw law alone.

Since `ExactAtDraws` uses one `bel` function at every `k`, while the conditional law usually changes
with `k`, `LabelsDrawIndex` asks that `(lab p).1 = k` at every point charged by own-draw law `k`.
`indexedDrawBelief` uses the first label component to select the fibre to normalise.
`exactAtDraws_indexedDrawBelief` proves exactness under this hypothesis: labels with a different
index have zero fibre at the current draw, and labels with the same index use the normalised
posterior theorem.

`ownDrawLaw_isSubProb` proves nonnegativity and mass at most one from `G.WF` and
`σ.IsPolicyAtDraws G`.  Therefore `exactAtDraws_indexedDrawBelief_of_wf` needs no separate
nonnegativity hypothesis.

## Sharp unindexed counterexample

Namespace `SafeAgents.Mind.UnindexedCounter` has states `A → B → C`, one player, one event type and
one action.  The first own draw is certain at pre-event state `A`; the second is certain at `B`.
The label is constantly `(0, ())`.  The checked facts are `draw_zero`, `draw_one`, `fibre_zero`,
`fibre_one` and `not_labelsDrawIndex`.

For **every** belief function `bel`, `no_exactBelief` disproves

```lean
ExactAtDraws form policy () 3 .A 2 lab bel
```

Exactness would make the same belief at `(0, ())`, event `()`, a posterior both of the point mass at
`A` and of the point mass at `B`.  Evaluating both posterior equations at `A` forces its weight to
be both `1` and `0`.  Thus an unindexed Bayes-exactness claim is false, not merely unproved.

## Exact remaining gaps

1. Prove that the memory produced by recursive `bayes` (or `ownInput … bayes`) determines the draw
   index and equals `indexedDrawBelief` on every charged label, or prove the equivalent posterior
   equation directly.  `ownInput_bayes_isBeliefAt` is an occupation-measure theorem and is not by
   itself this own-draw fibre identity.
2. Derive `SetSpec.MacroSound` from an explicit micro/macro model relation.
3. State and prove the intended set-valued elimination theorem; do not relabel existing feasibility
   or convex-hull results as elimination.
4. No `PaperSetting` consequence is claimed.

## Verification

`bash scripts/check.sh Trial/Mind/InferenceExactDraws.lean` and
`lake env lean -DautoImplicit=false Trial/Mind/InferenceExactDraws.lean` exited 0; the forbidden-token
scan was empty. Representative axiom reports contained only `propext`, `Classical.choice` and
`Quot.sound`.
