# The analyst's model and the AI players' models (plan tasks 8.1 to 8.4)

Status: 25 December 2026. Everything below that names a Lean theorem is proved in `Trial/Analyst/`;
[by hand] marks what is not. The statements on maps that commute hold over any semiring `K`
(Sections 1, 5 and 6), the bounds over any linearly ordered field (Sections 2, 6 and 7); the
examples are over ℚ, and real exponents need ℝ. A claims audit of the Sections 5 to 9 was made on
the same day, and its corrections are applied.

## 1. Interpretation maps and exactness

An interpretation map (`InterpMap`) sends the states, event types and actions of reality (the
analyst's model) to those of an AI player's model. It *commutes* with the open dynamics
(`InterpMap.CommutesOpen`) if draws, landings, terminal flags, waypoint flags and waiting times are
carried, and with the closed dynamics (`InterpMap.Commutes`) if, under given policies, the law of
one move is carried; the first implies the second when the believed policy is the image of the
policy in force (`InterpMap.CommutesOpen.commutes`).

If the map commutes, the law of the histories in the model is the image of that in reality
(`Commutes.pathLaw_eq`). If also the weights, the contributions, the factors and the values at
terminal states agree along the map, these agree at every state: every linear metric
(`Commutes.linValue_eq`), every capability (`Commutes.gac_eq`), the list of the capabilities of all
goals (`Commutes.capList_eq`), and so every power metric that is a function of this list, for
example the power count `∑_g v_g^ζ` (`Commutes.capCount_eq`). The goals are sets of states of the
model, read in reality through the map; a goal that tells apart two states with one image is not
covered.

This is the lumping relation that the library had: `linSolve_lump` in the core, and the lemmas on
maps of models that need not be bijections (`moveLaw_toFinsupp_map`, `gac_map`, `seqCap_map`,
`closeWith_map`). New are the structure, the two predicates, the path law along a map that forgets
states, and linear metrics without the hypothesis that the ranks agree.

*A law in the place of one state* **[Lean]** (`Trial/Analyst/VersionsLawReading.lean`). Each real
state may also stand for a law on model states. If the moves carry these laws along (`ReadsAsLaw`),
the value of the real state under given behaviour is the mean of the values of the model states
(`ReadsAsLaw.linValue_eq`). A model that tosses a coin before reality does is read so, but by no map
that keeps what the ends are worth (`EarlyCoin.no_map_fits`). This is about given behaviour only: a
player who sees the coin early can do better in the model, 1 against 1/2 in the example
(`EarlyCoin.best_bets`).

## 2. Misspecification

**The number.** Per state, `misPre` is the total variation distance between the image of the law of
the draws and the model's law; per event type, state and action, `misLand` is the same for the
landing states. Let the believed policy be the image of the policy in force. If at a state the
first is at most `ε₁`, and the second at most `ε₂` for the actions that the policy may take, the law
of one move is misspecified there by at most `ε = ε₁ + ε₂` (`Comparable.near_moveLaw`). The bounds
below ask for this at every state that is not terminal.

**The exact error.** The model's value minus the value of reality solves reality's own linear
system, with the one-step failure on the model's own values as constant (`linSolve_error`).

**The bounds.** Both models are well formed, terminal flags, waypoint flags and weights agree along
the map, the weights lie in `[0, q]` with `q ≤ 1`, the values at terminal states in `[0, 1]`, and
`n` is the rank of the state, an upper bound for the number of events to go:

* *Capability*: at most `b = q ε ∑_{i<n} (q (1 - ε))^i` (`gac_error_le`, `gac_error_le_move`).
  Attained for every `q`, `ε` and `n` (`chain_error`).
* *Capability, with a horizon*: at most `n q ε` (`gac_error_le_horizon`). At `q = 1` the example
  attains it to first order in `n ε` (`chain_error_ge`).
* *Capability, with discounting*: at most `q ε / (1 - q)`, for every `n` (`gac_error_le_disc`). The
  example attains it to first order in `ε` as `n` grows (`chain_error_disc`; the limit [by hand]).
* *Capability, for the integrand at hand*: at most `η ∑_{i<n} q^i`, if one step fails by at most
  `η` on the model's own values (`gac_error_le_integrand`). Not examined: whether it is attained.
* *Power count* of `N` goals with exponent `ζ`: at most `N (1 - (1 - b)^ζ)`, which is at most
  `N ζ b` (`capCount_error_le`, `capCount_error_le_mul`). The first form is attained at `q = 1`,
  `n = 1`, for every `N`, `ζ` and `ε` (`count_error`).

Without discounting `b = 1 - (1 - ε)^n`, the probability of at least one deviation in `n` events.
With `ε = 1/10` and `n = 3` the error is 271/1000 (linear bound 3/10); with `q = 9/10` it is
221949/1000000 (linear bounds 27/100 and 9/10).

**The variants of the number differ.** In `deadEnd_exact` the number per move is 1, its largest
value, and all capabilities are equal: the two landing states are worth the same for these goals.
The total variation number bounds the error for all goals at once; the number for the integrand
depends on the goal and on the model's own values.

**A number for each state** **[Lean]** (`Trial/Analyst/VersionsError*.lean`). Let each state `x` of
reality have a number `ε(x)` of its own. Then a capability errs by at most the mean, over the plays
of reality, of the sum of the numbers met (`gac_error_le_met_sum`); with weights by at most `q`
times the mean of the discounted sum up to the goal (`gac_error_le_met`). If the numbers belong to
the states of the model, the same holds with the plays of the model (`gac_error_le_met_model`). For
every linear metric the first form holds with the range of what one move can bring in the model as a
factor (`linValue_error_le_met`). A family of examples reaches the bound (`error_eq_sum`). A state
that is hardly ever met hardly counts: with the number 1 at a state that is met with the probability
1/100, the error and the bound are 1/100, while one number for all states gives 1 (`rare_danger`).
None of the three bounds is always the smallest (`expected_danger`).

**Real exponents** (`RealExp.lean`, over ℝ). If every capability is wrong by at most `b ≤ 1`, the
count of `N` goals is wrong by at most `N (1 - (1 - b)^ζ) ≤ N ζ b` for `ζ ≥ 1` (`capCountR_sub_le`,
`capCountR_sub_le_mul`), hence by at most `ζ n q ε` per goal (`capCountR_error_le`), and by at most
`N b^ζ` for `0 ≤ ζ ≤ 1` (`capCountR_sub_le_of_le_one`).

**Waiting weights that differ** **[Lean]** (`Trial/Analyst/VersionsWeightError.lean`). If the
weights of a real move and its image differ by at most `ε(x)` at the real state `x`
(`WeightGapAt`), and the contributions, continuation factors and terminal values agree along the
map, then every linear metric errs by at most `R` times the mean over the plays of reality of the
weighted sum of `ε` (`linValue_weight_error_le_met`), where `R` bounds one move's worth in the
model. The sum (`metSum`) charges each state at most once for a move that leaves it and weights
what follows by `w * κ` of that move. A uniform gap is the constant case
(`weightGap_iff_weightGapAt_const`), a smaller gap implies a larger one (`WeightGapAt.mono`,
`WeightGap.mono`), the mean move-law identity is `expect_moveLaw_map`, and `metSum_nonneg` gives
nonnegativity. `Trial/Analyst/VersionsWeightGac.lean` draws the capability and count corollaries:
under the same commuting map and unit weights at most one, a capability errs by at most the mean met
sum of the gaps with the factor killed on hits (`gac_weight_error_le_met`), or the plain mean sum
(`gac_weight_error_le_met_sum`), or `rank x * ε₀` for a uniform gap `ε₀`
(`gac_weight_error_le_rank`); for a finite list of goals and natural exponent `ζ`, the power count
errs by at most `ζ` times the plain sum of per-goal mean sums (`capCount_weight_error_le_met_sum`)
or by `ζ * N * rank x * ε₀` (`capCount_weight_error_le_rank`), with real exponent `ζ ≥ 1` giving
`N (1 - (1 - rank x * ε₀)^ζ)` (`capCountR_weight_error_le_rank`). The power-sum Lipschitz lemmas
are `abs_sum_pow_sub_le`, `abs_pow_sub_pow_le_mul` and `pow_sub_pow_le_nat_mul`.

**Sharpness of the unequal-weight bounds.** **Question:** are the linear, capability and
power-count bounds attained? **Answer:** a deterministic one-move, one-goal form with the identity
map, reality weight `1−ε` and model weight `1` gives exact witnesses, but not a universal
sharpness theorem. For every `ε ≥ 0`, the linear error equals its met-sum bound and both are `ε`;
for `0 ≤ ε ≤ 1` the capability met-sum bound is attained and the error equals the plain-sum and
rank expressions, also `ε`. *Names:* `linValue_weight_error_sharp`,
`linValue_weight_error_eq_met`, `gac_weight_error_eq_met`, `gac_weight_error_eq_met_sum`,
`gac_weight_error_eq_rank`.

For the one-goal natural power count at exponent one and `0 ≤ ε ≤ 1`, the met-sum bound and the
rank expression are attained, both equal to `ε`. At natural exponent two and `0 < ε ≤ 1`, the
error is `2ε − ε²`, strictly below the linearised rank bound `2ε`: non-attainment, not a
counterexample to the inequality. For real exponent `ζ ≥ 1` and `0 ≤ ε ≤ 1`, the real-count rank
bound is attained with common value `1 − (1 − ε)^ζ`. *Names:*
`capCount_weight_error_eq_met_sum_one`, `capCount_weight_error_eq_rank_one`,
`capCount_weight_error_lt_rank_two`, `capCountR_weight_error_eq_rank`.

**Measurable reality.** On measurable forms (`KernelForm`), if a measurable state map commutes
with the closed laws and carries flags, weights, terminal values and goals, then the linear metric
and goal-attainment capability at a state equal those at its image (`KCommutes.linValue_eq`,
`KCommutes.gac_eq`), with `measurableSet_hit` for the hit set and `measurable_move` for the
induced move map. This is the exactness half; unequal-weight error bounds on this layer remain
open.

**Scope.** These are one-move, one-goal witnesses. The finite natural-exponent constructions are
generic over the ordered scalar field; the real-exponent result is specialised to `ℝ`. They do
not give multi-move or multi-goal sharpness, a complete equality characterisation at natural
exponents greater than one, or unequal-weight error bounds on a measurable reality. The maps keep
the number of moves; a model with coarser steps needs the macro models of
`notes/two-level-models.md`.

## 3. Two AI players

`Trial/Analyst/TwoAI.lean`. The AI player `b` may speak, then the AI player `a` may take a short
cut, then the person `h` goes to the market or stays at home. The short cut breaks the bridge to
the market. The codes of both AI players are state components; `a` starts with "the short cut is
harmless". The principal of `a` gains from the short cut, the principal of `b` from silence.

* *One function.* `power` takes a model, plans and a state, and gives the power count of `h`.
* *Two values.* For the same plan (the short cut) at the same state it is 2 in the model of `a`,
  and 1 in the model of `b` and in reality, for every exponent `ζ ≥ 1` (`disagree`). The map of `b`
  commutes (`mapB_commutes`, `power_mapB`); the map of `a` fails at the short cut, with the number 1
  (`mapA_misLand`), and commutes with the model that `a` has after the message (`mapA_commutes`).
* *One message.* After "it breaks the bridge" `a` no longer takes the short cut
  (`message_changes`).
* *Two readings of "do not lower this person's power".* `keep`: no less than after doing nothing;
  `most`: no own action leaves more. `a` acts alike in both. `b` is silent under `keep` and speaks
  under `most` (`b_speaks`); the power of `h` in reality is 1 and 2 (`outcome`).

## 4. Decision 13 in this setting

Decision 13 evaluates power under a policy model of the AI players, a function of the power
metrics, actual or hypothetical. The results say four things about it.

* *The policy model is an argument of the shared function.* Two AI players that share the objective
  agree on it as a function only if they also mean the same policy model. By `power_act` the
  parameter of the example enters only through plans that take the short cut: under the passive
  policy model the power of `h` is 2 in both models and in reality, and the AI players do not
  disagree. In general the bound of Section 2 asks for the numbers per move only at moves to which
  the policy model gives a positive probability (`gac_error_le_move`); a misspecified move that it
  never makes does not show in the value.
* *"A function of the power metrics" leaves open whose metrics.* The actual policy of `a` is a
  function of the metrics in the model of `a`. `progB` uses this reading: `b` runs the program of
  `a` on the code of `a`. If `b` used its own metrics for `a`, it would predict that `a` avoids the
  short cut whatever is said, find the power 2 for each message, and stay silent under both
  readings of the rule; in reality the power would be 1 [by hand, from the definitions].
* *The state must keep what the policy model reads.* In a model without minds the policy model
  cannot depend on a message, so all messages have the same value (`power_tell` with the trivial
  mind). The backward induction that computes metric and policy together therefore runs, in the
  model of `b`, over states that contain the code of `a`.
* *The hypothetical policy models compare models as well.* A policy model that takes the short cut
  separates the two models (2 against 1), the passive one does not. Which policy models a modeller
  evaluates decides which misspecifications can be seen in the values.

The example has one message, sent before the only relevant action, and programs that are fixed; it
says nothing about equilibria or about messages that are sent strategically.

## 5. Several AI players inside one reality

`Several.lean`. A family of AI players (`Minds`) lives in one world: each has a sensor, a memory, an
update of the memory by its readings, and a procedure, a rule that reads its memory, the type of the
event and what the mover observes; a model code may be a part of the memory. A table says which AI
player, if any, moves for a mover, so no mover is claimed twice. All memories are in the state
(`Minds.form`). This is the form for one memory with the joint sensor and the joint memory, so it is
well formed and keeps the rank law if the world does.

* *Closing* a group (`close`) puts the procedures of its members at their moves. Closing first some
  and then others is closing at once (`close_close`).
* *Opening*. Closing changes the policy, not the form: the menus stay those of the world
  (`form_menuAt`). A model is *open* for a group if the policy at its moves is a free argument
  (`reopen`): one other action, or a hypothetical policy model. Closing the group again gives the
  closed model back (`close_reopen`).
* *The law of the world.* The histories of the world have the law that the world alone has under the
  behaviour in which each closed AI player acts on the memory that its own readings of the history
  give (`pathLawFrom_close`), if the policy of all others reads the world only, not the memories.
* *Seen from one AI player*, the others with their memories are a part of the world: a renaming of
  the states carries the closed reality to the model with this one mind over the world of the
  others (`split_bijective`, `split_commutesOpen`; `split_commutes` if all AI players are closed,
  this one moves for exactly one mover, and the policy of the others reads the world only). So the
  theorems on one memory (`withMind`, `mindPolicy`) apply.

## 6. Several levels

`Compose.lean`. Between reality and the model of an AI player there may be further levels, for
example a coarse level of the analyst.

* Interpretation maps compose, and the composition commutes if both do (`CommutesOpen.comp`,
  `Commutes.comp`).
* The numbers of Section 2 add: those of the composition are at most the sums of those of the two
  maps (`misPre_comp_le`, `misLand_comp_le`). The tolerances per event add as well (`near_comp`), so
  the bounds of Section 2 hold through several levels with the sum of the tolerances
  (`gac_error_le_comp`, `capCount_error_le_comp`). An exact level contributes 0
  (`Commutes.near_zero`). At one number of events, the bound for the sum of two tolerances is at
  most the sum of the two bounds (`errBound_add_le`).
* A lumped level of `SafeAgents/Levels/Hierarchy.lean` is an interpretation map that commutes, if a
  cell determines draws and landings up to cells, the flags and the waiting times
  (`lumpMap_commutesOpen`). The macro models of the same file are not covered: one move of theirs
  stands for several.

## 7. Maps that fit on a part of the states

`Partial.lean`. Let the map commute at the states of a set `U`, with weights, flags and values at
terminal states that agree there; of the other states nothing is known. Let play start in `U`, and
let `p` be the probability that it lands outside `U` at least once (`leave`, `leave_eq_pathLaw`; a
terminal state counts like any other).

* *Capability*: wrong by at most `p` (`gac_error_le_leave`), with weights and terminal values in
  `[0, 1]`. If the map fits on `U` only up to the tolerance `ε` per event: at most `n ε + p`
  (`ComparableOn.gac_error_le`).
* *Linear metric with scalar values*: at most `n η + R p`, if one step of reality on the values of
  the model fails by at most `η` within `U`, and the values differ by at most `R` outside `U`, for
  example the range of the metric (`linValue_error_le_leave`).
* *Power count* of `N` goals: `N (1 - (1 - b)^ζ)`, if each capability is wrong by at most `b`
  and `b ≤ 1` (`capCount_sub_le` for natural `ζ`, `capCountR_sub_le` for real `ζ ≥ 1`); `p` depends
  on the policy of each goal, so `b` is the largest.

The example of Section 9 attains the first bound.

## 8. Beliefs

`BeliefImage.lean`. Let the map commute, and let the sensor of the AI player read nothing of reality
but what the model contains (`ReadsImage`).

* From corresponding priors, after every sequence of readings, the image of the exact posterior in
  reality is the exact posterior in the model (`Commutes.isPosteriorOf`).
* For a memory and a question that the model contains, the beliefs attached to the memory are exact
  in the model if and only if they are exact in reality (`Commutes.isBeliefAt_iff`).
* So an AI player that knows the state of the model at the start, and filters by Bayes' rule in its
  own coarser model, has exact beliefs in reality about the state of the model that is the case
  (`CommutesOpen.filter_exact`; the believed behaviour is the image of the behaviour in force and
  reads the state only, not the memory).

*The hypothesis on the sensor is needed.* In `NoisySensor` the model leaves out the thermometer that
the sensor reads. The map commutes. After the reading "warm" it is warm with probability 3/4 in
reality, and no sensor of the model that gives this reading a positive probability yields 3/4
(`posterior_ne`): in the model a reading is a function of the move, and the error of the thermometer
is not in it.

## 9. An example for Sections 5 to 7

`SeveralEx.lean`. The AI player `a` clears a path; with probability 1/10 ice is left. The AI player
`b` may salt it, which removes ice with probability 3/4. Then a person walks and arrives if there is
no ice. `a` counts moves; `b` remembers whether it has seen ice, and its program salts on this
memory, or never.

* *Arriving in reality*: 39/40 if `b` salts on its memory, 9/10 if it never salts (`values`).
* *The model of `a`* has no ice and an idle `b`; it gives 1. It fits where there is no ice and `b`
  remembers none; play leaves these states with probability 1/10. The bound 1/10 (`errorA`) is
  attained if `b` never salts; if it salts, the error is 1/40.
* *The model of `b`* has its own memory, not that of `a`, and ice with probability 1/5; it gives
  19/20 if `b` salts on its memory. Its map is the exact renaming of Section 5 followed by a map
  with the tolerance 1/10 per event, so the bound for three events is 271/1000 (`errorB`); the error
  is 1/40, and 1/10 for a `b` that never salts [by hand].

## 10. Open

* Measurable reality for unequal waiting weights, and general multi-move/multi-goal sharpness; the one-move witnesses and their exact scope are in Section 2.
* For the partial map with a tolerance, the two parts of `n ε + p` are attained separately (the
  chain of Section 2 to first order, the example of Section 9), not shown to be attained together.
* The discounted form of `p` (leaving counts less the later it happens) and the form that counts
  leaving before the goal only are smaller; they follow from the same induction [by hand].
