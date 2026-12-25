# Checkpoint 9: active inference, aspirations and satisficing

25 December 2026. *Status: draft. The results of the tasks 9.1 to 9.3 are proved in the trial, but
for the one part that Section 1 names, and the core is unchanged. The review of the definitions is
open.*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 9*", task by task. "Met (trial)" means:
proved in Lean, without `sorry`, with the standard axioms only, in `Trial/`.

| Criterion | State | Files in `Trial/` |
|---|---|---|
| active inference (9.1) | met (trial) | `Mind/Inference*.lean` |
| aspiration-based rules (9.2) | met (trial), except set-valued elimination, which is not stated | `Aspiration/*.lean`, `Mind/SatisficeMacro.lean` |
| satisficing active inference (9.3) | met (trial), for models whose state counts the agent's moves | `Mind/Satisfice*.lean` |
| through the extension points | met: sets as values (`SetSpec`, point B), a belief as a part of the state (`withMind`), new metrics and decision rules; model codes (point A) are not used | the same |
| no change to the core | met: since the freeze (ruling 96) only docstrings changed in `SafeAgents/Core/` | |
| a claims audit; this note | met | Section 8 |

## 2. Active inference (task 9.1)

* *The cost of an action* is the risk plus the ambiguity (`efeCostAt`): the divergence of the
  predicted reading from the agent's preference weights, plus the mean entropy of the reading given
  the state. It equals minus the expected logarithm of the weight, minus the expected information of
  the reading about the state (`efeCostAt_eq_info`). This information is never negative
  (`infoWith_nonneg`), and 0 exactly if reading and state are independent
  (`infoWith_eq_zero_iff_indep`). The risk is not negative if the weights are positive with a sum of
  at most 1 (`riskWith_nonneg`).
* *The sophisticated value* is a backward induction on beliefs with a horizon (`sophV_succ`). For an
  updating rule that believes only successors, a horizon above every rank that the belief charges
  does not change it (`sophV_fuel`); Bayes' rule is one (`bayes_believesSuccessors`).
* *The value of a fixed procedure* is a linear value of the model whose state contains the belief:
  for Bayes' rule from a known start, if the sensor shows the agent its own moves and the rule reads
  them (`sophFixed_eq_linear_bayes`). For any rule that believes only successors and whose memories
  are beliefs, this holds if the first belief has no negative weight
  (`sophFixed_eq_linear_of_nonNeg`); without this condition it can fail (`not_sophFixedEqLinear`).
* *Convexity.* Where the state counts the agent's moves (`CountsMoves`), the classical value is a
  function of expected totals of linear metrics (`classicalEFE_eq_efeOf`), and this function is
  convex (`efeOf_convexOn`).
* *Classical against sophisticated.* For one fixed behaviour and beliefs that are exact at the
  agent's own moves (`ExactAtDraws`), the mean of the costs is the classical value plus the expected
  information of the readings about what the agent knows and does
  (`sum_cost_eq_classicalEFE_add_info`). So the classical value is at most this mean, over a number
  of moves that the agent surely makes (`classicalEFE_le_sum_cost`).
* *A human with a goal.* For every goal the soft rule is a policy (`efeGoalPolicy_isPolicy`) and
  gives every action on the menu a positive probability (`efeGoalPolicy_pos`). Which of two actions
  has the lower cost of one step depends on the chance of the goal and on the information
  (`efeCostAt_lt_iff`). In an example an action that only looks has a lower cost than one that
  reaches the goal exactly if the goal has less than twice the weight (`LookGo.go_lt_look_iff`).

## 3. Aspirations (task 9.2)

* *What is feasible.* The recursion with sets (`SetSpec.feas`) contains the value of every state
  policy (`linear_mem_feas`). With one value at each end it is exactly the set of the values of the
  policies that read the history and the state (`feas_eq_values_hist`).
* *The guarantee.* An aspiration, a set of values, that meets the feasible set at the start contains
  the value of such a policy (`guarantee`). It need not be convex.
* *Lemma 1 of Dima et al. (2025).* The feasible set is the convex hull of the values of the pure
  state policies, if the state before a move determines where the move comes from and no factor is
  negative (`SetSpec.feas_eq_convexHull_pure`). Without either condition it can fail
  (`HiddenCoin.feas_ne_convexHull_pure`, `SignedFactor.feas_ne_convexHull_pure`).
* *Inner approximations.* A family of sets that supports itself lies in the feasible sets
  (`SelfSupporting.subset_feas`). The reference hulls of any finite list of policies are one, if the
  sets at the ends are convex (`refFamily_selfSupporting`).
* *Propagation.* In a self-supporting family of convex sets a non-empty aspiration can be passed on
  across a draw, an action and a landing (`exists_drawSplit`, `exists_actSplit`,
  `exists_landSplit`). A rule that remembers only its present aspiration cannot always do so
  (`not_existsPropagatingRule`). It can if the state before a move determines where the move comes
  from (`exists_rule_of_sourceDetermined`), or if it also remembers this
  (`exists_rule_sourceLabel`).
* *Macro aspirations.* Let every macro set lie in one step of the micro recursion applied to the
  macro sets (`SetSpec.MacroSound`). Then an aspiration that meets the macro set of the start is met
  by a policy of the micro model (`SetSpec.MacroSound.guarantee`).

## 4. Satisficing active inference (task 9.3)

* Let the state count the agent's moves (`CountsMoves`). Some behaviour with memory has a classical
  expected free energy of at most `G₀` exactly if the set of the totals with at most this value
  meets the feasible set at the start (`exists_histEFE_le_iff`). This set is convex
  (`efeSublevel_convex`). Nothing is assumed on the dimension or on the length of the play.
* Every value between two attained ones is attained (`exists_histEFE_eq`). In an example with two
  actions every behaviour with a value below `ln 2` must choose at random
  (`TwoActs.only_randomised`).
* If the agent makes all its `T` moves in every play, the totals at each step are probabilities
  (`histTotals_isProb`). Otherwise the risk of a step can be negative (`riskWith_half_neg`).

## 5. What freezes with this stage, and the default used

`plan.md` marks no definition for this stage. Defaults used, each for objection:

* *What a policy reads* (question D11): the state (`StatePolicy`).
* *A move that may not come* (question C38): its reading counts with its smaller mass
  (`riskWith_half_neg`).
* *What the preference weights read* (question C40): the whole reading, with the own action. In an
  example this changes the classical value from 2 to 1 (`TwoDoors.classicalEFE_out`,
  `TwoDoors.classicalEFE_values`).

## 6. Definitions to review, in plain words

`CountsMoves`: the state shows how many moves the agent has made. `ExactAtDraws`: what the agent
believes before its move is the true law given what it knows. `histEFE`: the classical value of a
behaviour that remembers all moves. `SetSpec.MacroSound`: a macro set is reachable in one micro step
from those that follow. `PropagatesFrom` and `PropagatesAt`: two readings of "the aspiration is
passed on". The other readings are in `notes/definitions-settled.md`, Sections 13 and 23.

## 7. What is left

That the beliefs of Bayes' rule satisfy `ExactAtDraws`; the human model inside a power metric;
`SetSpec.MacroSound` from a relation between two models; set-valued elimination; the review of the
definitions, and the move to the library.

## 8. Claims audit (rule 34)

The two notes, the states of the three tasks and the headers were compared with the statements. The
corrections are applied with this note. The gravest: the linear form of a fixed procedure stood
without the condition on the first belief and is false without it. No error was found in a Lean
statement. Not audited: proofs, docstrings.
