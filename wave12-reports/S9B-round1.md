# S9B, round 1: active inference, the two open statements (task 2.7), branch `wave12-b`

Both statements of `Trial/Mind/InferenceOpen.lean` are settled: one is false as stated (with
proved repairs), one is proved unchanged. No `sorry` and no `sorryAx` in any file below.

## Items
- **Disproved** `sophFixed_eq_linear`: claim `SophFixedEqLinear` (verbatim) and
  `not_sophFixedEqLinear`, `Trial/Mind/InferenceCounter.lean`. Counter-model `Phantom`: chain
  3 → 2 → 1 → 0, start 2, horizon 2 = its rank: linear value 2, sophisticated value 7/4.
  Cause: `hU` reads the list of a memory, `hbel` its measure; entries that cancel let a memory
  recur at two times.
- **Proved**, three repairs side by side, `Trial/Mind/InferenceFixed.lean` (below). `≤ n` is
  enough and sharp (`Phantom.rank_le_succ`: in the counter-model the ranks are ≤ n + 1).
- **Proved** `sophFixed_eq_linear_bayes`, statement unchanged, `Trial/Mind/InferenceBayes.lean`,
  without `Filter.exact` and `fwd_factor`, not even as hypotheses. The point mass at the start
  lists the start only, so the repair asks nothing more than `hn`.
- **Proved** (new): `isBeliefAt_of_step`, `ownInput_bayes_isBeliefAt` (under `ownInput r dec bayes`
  every memory is the belief given the memory, for every procedure), same file.
- **Proved** (new, ruling 94 (a) in the path law): `sophV_eq_linear_bayes`,
  `sophV_eq_linear_general`, `Trial/Mind/InferenceRule.lean`: the value that a decision rule reads is
  the mean total cost of its own play. Two doors, soft rule: 676/289 on both sides.
- General facts: `Trial/Mind/InferenceTower.lean` (tower law), `Trial/Mind/InferenceFuel.lean` (horizon),
  `Trial/Mind/InferenceOcc.lean`.
- Open in the task: nothing.

## Statements that carry meaning
```lean
def ReadsMenu {V : Type} (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) : Prop :=
  ∀ b e β q q', (∀ a ∈ S.menu e β, q a = q' a) → rule b e β q = rule b e β q'
```
