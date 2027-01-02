# P09: optimal finite-horizon rules on hidden-state beliefs

**Source:** `Trial/CIRL/HiddenWorldOptimal.lean` (namespace `SafeAgents.CIRL.HiddenWorldOptimal`).

## Question

Can the existing sophisticated hidden-belief recursion `Mind.sophV` be optimised over finite
action menus, and which class of belief-based rules does the argmax rule dominate?

## Answer and recursion

For a scalar ordered field, finite action menus, non-negative draw, action and landing laws, and
a belief update that preserves non-negativity, backward induction on `Mind.sophV` gives an optimal
finite-horizon belief rule. A pure argmax rule attains the greatest value among all menu-legal
rules that read the current belief, the event type, the information state and the action-value
function. Writing `optV` for the value and `optQ` for the action value,

```
Q*(b,e,β,a) = c(b,e,β,a) + E_{ω ~ predObs(b,e,β,a)} [V*(U(b,ω))]
```

and `V*` is the `normalise(b) bind pre` expectation of `max_{a ∈ menu(p)} Q*` at r's moves and
of the policy expectation of `V*` at the other movers, with `V* = 0` at horizon zero and value
`0` on an empty menu. The equations are `optV_zero` and `optV_succ`; `optRule` is the pure argmax
rule and `optV` its value.

## Main result

`isGreatest_optV` proves that `optV` is the greatest value in the set of values of belief-based
rules satisfying `MenuPolicy` at every belief, label and action-value function, and that
`optRule` attains it. `sophV_le_optV` gives the upper bound for every such rule, and
`sophFixed_le_optV` gives it for every fixed procedure `pol` with `∀ b, Profile.IsPolicy (pol b)`.
The auxiliary lemmas `maxAction_spec`, `maxAction_menuPolicy`, `menuMax_spec` and
`menuMax_zero_eq_expect_maxAction` prove finite-menu attainment, legality and the empty-menu
case; `normalise_nonNeg`, `pre_bind_nonNeg`, `pendingBelief_nonNeg_of_pre` and
`predObs_nonNeg_of_laws` supply the non-negativity steps.

The hypotheses are exactly those in the Lean signatures: `Field K`, `LinearOrder K`,
`IsStrictOrderedRing K`; arbitrary state, observation and waiting-law types; non-negativity of
all draw, landing and background-action laws; a non-negativity-preserving update; and a
non-negative initial belief. No rank law or `EventGameForm.WF` is needed for this algebraic
dynamic-programming theorem.

## Scope and what remains open

1. **Path-law optimality.** `optV` optimises the recursive `Mind.sophV` score; this module does
   not identify it with a supremum of expected discounted sums under the library path law. The
   fixed-policy bridge `sophFixed_eq_linear_bayes` has its own hypotheses; an optimal-rule/path-law
   bridge is still needed.
2. **History-dependent policies.** The comparison class consists of rules of type
   `FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A`. Arbitrary history-dependent policies
   are outside the theorem; a separate sufficiency/Markov argument is needed to show that beliefs
   lose no value relative to that larger class in a particular Bayesian model.
3. **Horizon and analytic scope.** Only finite horizons and finite listed menus are treated. No
   infinite-horizon limit, measurable state or observation space, compact continuum menu or
   convergence claim is made.
4. **The rest of P09.** General bidirectional exchange between different models and behaviours,
   several principals or AI players, messages, human reasoning and beliefs, changing labels, and
   world uncertainty beside the label are untouched. Strategic communication remains motivation
   under C20, not a theorem proved here.

## Verification

`bash scripts/check.sh Trial/CIRL/HiddenWorldOptimal.lean` and
`lake env lean -DautoImplicit=false Trial/CIRL/HiddenWorldOptimal.lean` exited 0; representative
axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`.


## Path-law value of the optimal belief rule

`Trial/CIRL/HiddenWorldPath.lean` proves that for the own-action Bayes update, a sensor satisfying
`Mind.SeesOwnPlay`, a well-formed form, a policy at the draws and a point-mass start, the
finite-horizon `optV` is exactly the expected own-move cost of its induced procedure under the
library's complete path law on `Mind.withMind`, whenever the horizon is at least the start rank.
The path integrand is `CIRL.histSum` for `fixedUtilMeaning` (unit discount and continuation, zero
terminal value, reward `Mind.efeMoveCost G r cost` at `r`'s moves and zero elsewhere). Under
non-negative draw, action and landing laws, `isGreatest_optV_fixedPathValue` makes this value the
attained greatest path-law value among all fixed menu-legal belief procedures
(`fixedValue_eq_pathLaw`, `optProcedure_isPolicy`, `optV_eq_fixedPathValue`, `fixedPathValue_le_optV`).
The supporting lemmas are `fixedUtilMeaning`, `fixedPathValue`, `fixedValue_eq_utilValue`,
`maxAction_congr`, `optRule_readsMenu`, `optRule_isPolicy`, `optProcedure`, `optV_eq_fixedValue`,
`moveLaw_nonNeg_of_laws`, `update_pure_nonNeg` and `ownInput_bayes_nonNeg`.

Arbitrary history-dependent policies, infinite horizons (or horizons below the start rank), update
rules or sensors other than `ownInput r dec bayes` with `SeesOwnPlay`, and general different-model
exchange, messages, several principals and changing labels remain outside the theorem.
