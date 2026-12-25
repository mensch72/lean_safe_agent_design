import Trial.Mind.InferenceBayes
import Trial.Mind.InferenceCounter

/-!
# Trial: the statements of active inference that were open (plan task 2.7)

Both statements marked S in `notes/active-inference.md`, Section 1.2, are settled.  This file has
no declaration; it says where they are and imports them.

* `sophFixed_eq_linear` (every rule whose memories are beliefs given the memory and that believes
  only successors) is false as stated: the claim `SophFixedEqLinear` and
  `not_sophFixedEqLinear` in `Trial/Mind/InferenceCounter.lean`.  Its repairs are proved in
  `Trial/Mind/InferenceFixed.lean`: `sophFixed_eq_linear_of_rank_le`,
  `sophFixed_eq_linear_of_support`, `sophFixed_eq_linear_of_nonNeg`.
* `sophFixed_eq_linear_bayes` (`bayes` with the own action as an input, from the point mass at the
  start) is proved, unchanged, in `Trial/Mind/InferenceBayes.lean`, without `Filter.exact` and
  `fwd_factor`.
-/
