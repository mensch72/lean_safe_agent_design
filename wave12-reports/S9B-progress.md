# S9B progress (round 1)

Task: the two open statements of `Trial/Mind/InferenceOpen.lean` (plan task 2.7). Both settled.

## Done (every file: 0 errors, 0 warnings, built, no `sorryAx`, pushed)
- `Trial/Mind/InferenceCounter.lean`: `sophFixed_eq_linear` is false as stated: the closed claim
  `SophFixedEqLinear` (verbatim) with `not_sophFixedEqLinear`; counter-model `Phantom`.
- `Trial/Mind/InferenceFixed.lean`: the repairs `sophFixed_eq_linear_of_rank_le` (horizon at least
  the rank of every state listed by the start memory; the bound `≤ n` is enough and sharp),
  `sophFixed_eq_linear_of_support`, `sophFixed_eq_linear_of_nonNeg`; all from
  `sophFixed_eq_linear_general`.
- `Trial/Mind/InferenceBayes.lean`: `sophFixed_eq_linear_bayes` proved, unchanged, without
  `Filter.exact` and `fwd_factor` (not even as hypotheses); `ownInput_bayes_isBeliefAt`,
  `isBeliefAt_of_step`.
- `Trial/Mind/InferenceTower.lean`, `Trial/Mind/InferenceOcc.lean`: the general facts.
- `Trial/Mind/InferenceOpen.lean`: a pointer without declarations.

## In progress (an extension, not needed for the task)
- `Trial/Mind/InferenceRule.lean`: the value that a decision rule computes is the linear value of
  its own procedure (ruling 94 (a) in the path law, for rules that read their action values).

## Next
- The report `wave12-reports/S9B-round1.md`.
