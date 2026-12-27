# Phase B: power under a policy model of the AI players (decision 13)

Task 3.6 of the plan.  State of 25 December 2026 (wave 12, round 2).  Everything listed under
"proved" compiles; what is by hand is marked `[by hand]`, what is not done `[open]`.  All
definitions are in `Power/PolicyModel*.lean` in `SafeAgents/` and `Trial/` and wait for review; no
basis and no decision rule is chosen (rulings 46 and 109).

## 1. The question

What power the humans have depends on what the AI players will do later, and what an AI player
that cares about power does depends on the power of later states.  Decision 13 therefore evaluates
power under a *policy model* of the AI players that may read the metrics, and keeps it apart from
the policy that generates the path law.  Ruling 63 names the two places: the robot-policy basis of
capability, and the basis of the aggregation over time.

## 2. Definitions (for review)

* `DecisionRule K A := List A → (A → K) → FinDist K A` with the laws `DecisionRule.IsRule`: a
  total, single-valued map from the values of the available actions to a weighted list of them.
  It charges only available actions, reads only their values, and is a probability on a non-empty
  list (amendment EM-6).
* `TieRule K A := List A → FinDist K A` with the laws `TieRule.IsTie`; `uniformTie` is the uniform
  distribution on the listed actions, the default for `β_r = ∞`.
* `leastRule t`: all weight on the actions of least value, divided by the tie rule `t`.  The
  values are costs: the aggregate below is `2^(−L)` in the paper, so least cost is largest `Q_r`.
* `volumeTie vol` (`Trial/Power/PolicyModelVolume.lean`): the tie rule by action volume of ruling
  64; proved: its laws for positive volumes (`volumeTie_isTie`), and that it is `uniformTie` if
  every volume is 1 (`volumeTie_one`).  Proved over `ℝ`: for positive volumes and costs `q`, the
  weights
  `vol a · q(a)^(−β) / ∑_b vol b · q(b)^(−β)` of the paper's power law tend for `β → ∞` to those
  of `leastRule (volumeTie vol)` (`tendsto_softWeight`).
* `PolicyModel S X K V := S.E → X → (S.A → V) → FinDist K S.A` with the laws `PolicyModel.IsModel`:
  the law of the action at a draw, from the state and the values of the actions there.  The value
  of an action is the pair of its capability components (one for each aim) and its aggregate.
  - `PolicyModel.ofPolicy σ` reads no metric: a reference policy, or a policy to which later
    choices are bound.
  - `PolicyModel.ofRule G r score` applies a decision rule to a number read from the values: the
    planned policy is `ofRule G (leastRule t) Prod.snd`.
  - `PolicyModel.IgnoresMetrics`, `PolicyModel.ReadsFst`: the model reads no metric; it reads the
    capability components but not the aggregate, hence not the planned policy.
* `JointData`: who the AI players are, the linear recursion of each capability component, the
  behaviour of the other players in both places, the per-state term `F x C` of the aggregate (any
  function of the state and its capability components) and the weight of its continuation.
* `jointStaged G J eval path`: one backward induction with **two parameters**.  At a move of an AI
  player the capability component of the aim `g` is averaged under `eval g`, the aggregate under
  `path`.  The aggregate is the per-state term plus the weighted mean of the aggregate after the
  move (the case `ρ = 1`).  `jointValue` is its value.

| basis of capability (ruling 63) | `eval g` |
|---|---|
| planned (the paper's) | `path` |
| passive (ruling 69 (a)) | `ofPolicy σ`, `σ` a reference policy |
| adversarial (ruling 69 (b)) | `adversary G t g`: least capability component `g`, ties by `t` |
| switching (rulings 69 (d), 74 (c)) | `switching flag planned alt` (Section 5) |

## 3. One backward induction, one solution (question D10)

Proved in `Trial/Power/PolicyModelJoint.lean`: `jointStaged_local` (each stage reads its argument
only where the form has weight), `jointValue_eq` (the value solves the equations) and
`jointStaged_existsUnique` (they have exactly one solution).  Hypotheses: the rank law of the form,
the laws of the policy models, the behaviour of the other players on the menu.

The reason is that a policy model is a function: a decision rule with its tie rule leaves no choice
open.  With a set-valued rule (any distribution on the best actions) uniqueness fails as soon as
two best actions differ in a capability component that an earlier state reads `[by hand]`.

## 4. Binding the later choices

**The candidate theorem holds** (`Trial/Power/PolicyModelBinding.lean`).  Let `ρ = 1`, let the form
be well-formed, and let the weights of the aggregate not be negative.

* `jointValue_fst_eq`: if every `eval g` reads the capability components only, these components do
  not depend on `path`.  Power is then a fixed function of the state.
* `bindingGainsNothing`: under the same hypothesis the aggregate under the rule of least value
  (`β_r = ∞`, any tie rule) is at every state at most the aggregate under every other policy model
  of the AI players on the same form.
* `bindingGainsNothing_of_ignoresMetrics`: the wording of the plan (`eval g` reads no metric).

"Binding" is thus any other policy model: a fixed policy at later states, another tie rule, a soft
rule.  The hypothesis of the first two statements is weaker than the plan's and covers the passive
and the adversarial basis of capability, as ruling 63 (c) asks.  No sign condition on the per-state
term is needed.  The proof is the backward induction of a Markov decision problem.

**It fails for the actual policy** (`Trial/Power/PolicyModelTree1.lean`).  Tree 1 of the note on
dynamic consistency, in the exact variant of `notes/design-examples.md`, Section 3 (d): the human
goes to `s1` or `s1p`, there the robot takes `toA` or `toB`; discounts 1/2, `ζ = 2`, `ξη = 1`,
`ρ = 1`, `β_r = ∞`, uniform ties.  The aggregate (a cost) at the root `s0`:

| power evaluated under | path generated by | aggregate | theorem |
|---|---|---|---|
| the rule | the rule | 47/36 ≈ 1.3056 | `agg_planned` |
| `toA` at `s1`, `toB` at `s1p` | the same bound policy | 1237/950 ≈ 1.3021 | `agg_bound_ab` |
| the same bound policy | the rule | 7327/5700 ≈ 1.2854 | `agg_evalBound_rule` |
| the adversary of each aim | the rule | 7469/5100 ≈ 1.4645 | `agg_adversary_rule` |

The first two rows refute the closed claim `BindingGainsNothingActual`
(`not_bindingGainsNothingActual`).  The third row separates the two parameters: with power evaluated
under the bound policy, the rule does better than the bound path, as the theorem says
(`agg_evalBound_rule_le`).  So what binding gains here is a change of the policy under which power
is evaluated, not a better path.

## 5. The model that might turn harmful (ruling 74 (c))

It is the switching basis; the sign-flip forms are not defined.  The AI players follow one policy
model and, at most once and for good, change to an alternative: a reference policy ("defunct") or
the adversary of the aim ("evil").  There are two Lean forms.

**A flag read from the state** (`Trial/Power/PolicyModelSwitch.lean`).
`PolicyModel.switching flag planned alt` lets `alt` act at the states whose flag is set and
`planned` elsewhere.  When the flag is set is left to the form.

* Proved: the laws (`PolicyModel.switching_isModel`, `PolicyModel.switching_readsFst`), so the
  joint induction and its uniqueness apply as they stand; `bindingGainsNothing_switching`.
* Proved: `jointValue_adversary_le`.  At every state, the adversary of an aim gives the least
  capability component of this aim over all policy models, if no weight of these components is
  negative.  The minimum is taken state by state; for AI players that do not observe the state it is
  only a lower bound (ruling 65).

**A change with a probability per unit of time** (`Trial/Power/PolicyModelChange.lean`).  Whether
the change has happened is part of the state of the computation of capability.  So each aim `g` has
two components: `(false, g)`, its capability while the change has not happened, and `(true, g)`, its
capability afterwards.  In `switchStaged G J w planned alt path`

* `planned g` acts in the component `(false, g)`, `alt g` in `(true, g)`;
* after a move, `(false, g)` goes on as itself with the weight `w.stay` and as `(true, g)` with the
  weight `w.leave`; `(true, g)` goes on as itself only, so there is no way back;
* power at a state of the path reads the components `(false, g)`, and the path law is that of
  `path`: the switching basis in capability, the planned basis in the aggregation (ruling 63).

`SwitchWeights.perTime` gives the weights for a rate of the change per unit of time.  By ruling 75
the change is drawn jointly with the wait: `stay` is the discount weight of the move at the sum of
the two rates, `leave` the rest of its discount weight.  Proved (`PolicyModelChange.lean`,
`PolicyModelChangeLaws.lean`, `PolicyModelChangeBinding.lean`):

* `switchStaged_existsUnique`: the joint induction has exactly one solution (D10);
* `switchValue_after`: if the alternative reads the capability components only, a component after
  the change is the capability under the alternative;
* `switchValue_never`: with probability 0 of a change it is the induction of Section 2;
* `bindingGainsNothing_change`: binding gains nothing if the models before and after the change
  read the capability components only, at any probability of the change;
* `switchValue_adversary_le`: if the policy before the change reads no metric, the adversary is the
  worst alternative; `switchValue_adversary_le_planned`: a possible change to it never raises
  capability.

**Binding can gain if the planned policy acts before the change**, which is the basis of ruling
69 (d).  The closed claims `BindingGainsNothingSwitching` (a flag that may never be set) and
`BindingGainsNothingChange` (both weights positive) are false.  Tree 1, with a change to the
adversary of each goal; the aggregate at `s0` (`Trial/Power/PolicyModelTree1Change.lean`):

| probability per period | the rule | bound: `toA`, `toB` |
|---|---|---|
| 0 | 47/36 ≈ 1.3056 | 1237/950 ≈ 1.3021 |
| 1/100 | 2819005/2157612 ≈ 1.3065 | 6180423/4740050 ≈ 1.3039 |
| 1/10 | 28105/21372 ≈ 1.3150 | 61413/46550 ≈ 1.3193 |

This binding gains at 1/100 per period and no longer at 1/10.

**The two forms agree on capability** (`Trial/Power/PolicyModelFlagForm.lean`).
`EventGameForm.withSwitchFlag G stayP` is the form whose states carry the flag; `stayP` is the
probability of no change during a move.  Proved:

* `EventGameForm.withSwitchFlag_flag_stays`: the flag, once set, stays;
* `switchValue_eq_flagForm`: the capability under `PolicyModel.switching` on this form is the
  component of `switchStaged` with the flag, if the models read the capability components only and
  the change is independent of the discounting given the move (exact for waits of fixed length).

The aggregates are not compared: on the flagged form the path law contains the changes.

`[open]`: a flagged form for random waits, whose waits would depend on the flag.

**The flagged form agrees with `RoundModel.withSwitch` of the Round domain**, for the forms and for
the laws of a round (`Trial/Power/PolicyModelRoundSwitch.lean`).  Both constructions
draw the flag at a landing, after the actions, and take the flag of the start state as given.  The
Round model draws it once per round, at the landing by chance.  So the variant that fits is
`roundStay p`: the probability of no change is `1 - p` at that landing and 1 at the sub-moves
before it, which take no time.

* Proved: `RoundModel.withSwitch_toGame`.  The form of `RoundModel.withSwitch M p` is
  `M.toGame.withSwitchFlag (roundStay p)` up to a relabelling of the states: equal draws, menus,
  waits, waypoints and ranks, and every landing has the same law.  The forms are not equal: in the
  Round model the players observe the flag.
* Proved: `RoundModel.withSwitch_lawAfter`.  After any list of moves, in particular after a round,
  the state and the flag have the same law on both, from both flags.
* Disproved: `SwitchAtEveryMoveAgrees` (`not_switchAtEveryMoveAgrees`), the same claim for a draw at
  every move.  The smallest example has no humans, one action and one round: for `p = 1/2` the flag
  is set after the round with probability 3/4 in place of 1/2.

`[open]`: the equality of the values, `switchValue` on `M.toGame` against the capability on
`RoundModel.withSwitch M p` under `RoundModel.switchPolicy`.

**Update of 2026-12-25: the values on the Round domain**, for policies of the states and `ρ = 1`
(`Trial/Power/PolicyModelRoundSwitchLevels.lean` and the files it imports).  For a model `M` of the
Round domain, the switching basis with a rate per unit of time (`SwitchWeights.perTime`, on the data
`RoundModel.powerData`) is the change drawn once per round with probability `p = 1 - sw.factor 1`
(`RoundModel.switchValue_perTime`).  Its values carry the five levels of the paper's metric
(`RoundModel.CarriesLevels`):

* C: the components, from both flags, are the capabilities on `RoundModel.withSwitch M p` under
  `RoundModel.switchPolicy` (`RoundModel.switchingValue_eq_cap` over every ordered field,
  `RoundModel.switchingValue_eq_paperC` for the paper's formula).  With the adversary of the aim as
  the alternative they are the least values over all alternatives
  (`RoundModel.switchingValue_adversary_isLeast`), as in `RoundGACObject.IsSwitchEvilOf`.
* I and P: the paper's functions of the components; for the change to a reference policy also the
  values on the model with the flag (`RoundModel.switchingValue_eq_paperPP`).
* T: along every list of states, from the components before the change
  (`RoundModel.switchingValue_eq_paperT`).
* L: the aggregate is `2^(−L)` for the *planned* basis of L (`RoundModel.switchingValue_eq_paperL`).
* Disproved: the same for L computed on the model with the flag, where the change is on the path
  too (`not_aggregateOnFlaggedModel`, `not_levelLOnFlaggedModel`).  In an example with two rounds
  the aggregate is 8/3 and the sum on the model with the flag is 13/6.
* `ρ ≠ 1`: C, I, P and T do not contain `ρ`.  Disproved for `ρ = 2`: that the square of the
  aggregate is `2^(−L)` (`not_aggregateGivesRhoTwo`).  A recursion in L alone does not exist for
  `ρ ≠ 1` (`present_of_next_iff`, `Trial/Power/CertEquivOrder.lean`).

## 6. Commitments

Decision 13 calls a commitment a state component that restricts availability (L3), a device apart
from policy models.  `EventGameForm.withCommitment G c allow`
(`Trial/Power/PolicyModelCommitForm.lean`) is this form: every mover observes the status `c x` of
the state, and only the actions that the status allows are on the menu.

* `EventGameForm.withCommitment_wf`: it is well-formed if the status always leaves an action.
* `jointValue_withCommitment`: the same policy models have the same value on both forms.  A
  commitment acts through the menus only.
* `commitmentGainsNothing_form` (on one form: `commitmentGainsNothing`,
  `Trial/Power/PolicyModelCommit.lean`): if power is evaluated under the *same* models that read the
  capability components only, a commitment gains nothing.
* `adversary_le_commitment`: a commitment binds the adversary too, so under the adversarial basis
  no capability falls (if no weight of the capability components is negative).
* Disproved: `CommitmentGainsNothingAdversary` (`not_commitmentGainsNothingAdversary`,
  `Trial/Power/PolicyModelTree1Commit.lean`).  On Tree 1, with the robot committed to `toA` at `s1`
  and `toB` at `s1p` and power evaluated under the adversary of each goal, the aggregate falls from
  7469/5100 ≈ 1.4645 to 1237/950 ≈ 1.3021 (`agg_commit_adversary`).

So the two devices differ: under the adversarial basis a resolution (another policy) gains nothing,
a commitment (fewer available actions) can gain.

## 7. The sentences of the plan

Task 3.6 and its amendments, sentence by sentence.

1. *Power under a policy model that depends on the metrics, by one backward induction.*  Stated as
   `jointStaged`; it solves its equations (`jointValue_eq`).  For `ρ = 1`.
2. *Two parameters are kept apart.*  They are `eval` and `path`.  Proved: `jointValue_fst_eq`; an
   example in which they differ: `agg_evalBound_rule`.
3. *Commitments are state components that restrict availability, a separate device.*  Stated as
   `EventGameForm.withCommitment`; proved: `commitmentGainsNothing_form`; the difference from a
   policy model: `not_commitmentGainsNothingAdversary`.
4. *Candidate theorem: binding gains nothing.*  Proved in the plan's wording
   (`bindingGainsNothing_of_ignoresMetrics`) and more generally (`bindingGainsNothing`).
5. *Tree 1 is the counterexample for the actual policy.*  Proved: `not_bindingGainsNothingActual`.
6. *EM-6: a rule is a total, single-valued map, and the tie rule is its parameter.*  Stated as
   `DecisionRule` and `TieRule`; the laws are proved for `leastRule t` (`leastRule_isRule`).
7. *EM-6: for `β_r = ∞` the uniform distribution on the optimal actions.*  Stated as
   `leastRule uniformTie`; proved: `uniformTie_isTie`, `leastRule_charges`.  With weights by volume
   (ruling 64): `volumeTie_isTie`; the limit of soft rules: `tendsto_softWeight` (Section 2).
8. *D10: the joint backward induction has one solution.*  Proved: `jointStaged_existsUnique`, and
   under the switching basis `switchStaged_existsUnique`.
9. *Ruling 74 (c): the harmful model is the switching basis and part of the task.*  Stated as
   `switchStaged` with `SwitchWeights.perTime`; proved: `switchValue_after`,
   `switchValue_eq_flagForm`, `bindingGainsNothing_change`, `not_bindingGainsNothingChange`.
   The agreement with `RoundModel.withSwitch` is proved for the forms and the laws of a round
   (`RoundModel.withSwitch_toGame`, `RoundModel.withSwitch_lawAfter`), and `[open]` for the values
   (Section 5).
   Update of 2026-12-25: proved for the values as well, for policies of the states and `ρ = 1`
   (`RoundModel.switchValue_perTime_paper`, `RoundModel.switchValue_perTime_paper_evil`), with the
   planned basis of L.
10. *Ruling 74 (c): the sign-flip forms are not defined.*  None is; there is nothing to prove.

## 8. Limits and points for review

1. A policy model reads the state of the draw.  For an AI player that does not observe the state
   this is an idealisation; the results on information states (ruling 65) are `[open]`.
2. Only `ρ = 1`.  For `ρ ≠ 1` the per-state term and the continuation would be combined by another
   map; the candidate theorem does not speak about that case.
3. Capability components are linear recursions (reach goals).  `F` is any function of them, so the
   paper's individual and aggregate power enter through it; no logarithm is taken.
4. `eval` is indexed by the aim, so that each human and goal can have its own adversary (ruling
   69 (b)).  Such a family is not one behaviour of the AI players.
5. A probability is asked of a policy model only at the draws of the form with a non-empty menu.
   The rate of a change and its factor function are given separately, as in `Discount`; that the
   weight of a change is not negative is a hypothesis of the theorems that need it.
6. `uniformTie` counts an action that is listed twice twice; the menus of a well-formed form have
   no repetition.
7. A `DecisionRule` reads the menu and the values of the actions.  An update of the agent's memory,
   which decision 13 allows where a rule needs it (design principle 8), is `[open]`.
