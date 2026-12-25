# The analyst's model and the AI players' models (plan tasks 8.2 to 8.4)

Status: 25 December 2026. Everything below that names a Lean theorem is proved in `Trial/Analyst/`;
[by hand] marks what is not. `K` is any linearly ordered field in Section 2, any semiring in
Section 1, and ℚ in the examples.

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

**Scope.** `ζ` is a natural number; for real `ζ ≥ 1` the bound `N ζ b` follows from
`limitI_rpow_sub_le` [by hand]; for `ζ < 1` the count is not Lipschitz at 0, and `N b^ζ` bounds the
error [by hand]. The maps keep the number of moves; a model with coarser steps needs the macro
models of `notes/two-level-models.md`. Not covered: weights that differ along the map (a model with
other waiting times), maps defined on a part of the states only, and a measurable reality.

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
