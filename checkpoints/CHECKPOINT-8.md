# Checkpoint 8: the analyst, embedded AI players and several AI players

25 December 2026. *Status: the two mathematical criteria are met in the trial, and the claims audit
is done (Section 8).*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 8*". "Met (trial)" means: proved in
Lean, without `sorry`, with the standard axioms only, in `Trial/`.

| Criterion | State | Files in `Trial/Analyst/` |
|---|---|---|
| a misspecification bound (8.2) | met (trial), attained | `Misspec*.lean`, `Partial.lean` |
| an example with several AI players (8.3) | met (trial), twice | `TwoAI.lean`, `SeveralEx.lean` |
| a claims audit; this note | met | Section 8 |

## 2. Models of a reality, and their errors

An interpretation map says which state, event type and action of an AI player's model stands for
which of reality. If it commutes with the dynamics, the model gives the values of reality for path
laws, linear metrics, capabilities and the power count, for behaviours that correspond along the map
(`Interp.lean`).

Otherwise let `ε ≤ 1` bound the total variation distance between the law of one move, seen through
the map, and that of the model, at every state where play goes on. With `n` events to go, weights
in `[0, q]` with `q ≤ 1`, and `N` goals:

* *Capability*: wrong by at most `b = q ε ∑_{i<n} (q (1 - ε))^i`, which is at most `n q ε`, and at
  most `q ε / (1 - q)` if `q < 1` (`gac_error_le`). Attained for every `q`, `ε` and `n`
  (`chain_error`).
* *Power count*: `N (1 - (1 - b)^ζ)`, at most `N ζ b`, for natural `ζ` (`capCount_error_le`) and for
  real `ζ ≥ 1` (`capCountR_sub_le`); `N b^ζ` for `0 ≤ ζ ≤ 1` (`capCountR_sub_le_of_le_one`).
* *Several levels*: maps compose, and the tolerances add (`gac_error_le_comp`), for example from
  reality through a coarse level of the analyst to an AI player's model. A level that merges states
  with the same laws has a map that commutes (`lumpMap_commutesOpen`).
* *A model that fits on a part of the states only*: from a start in this part, at most `n ε + p`,
  where `p` is the probability that play leaves it (`ComparableOn.gac_error_le`). For `ε = 0` an
  example attains it.

## 3. AI players inside reality

A family of AI players, each with a sensor, a memory and a procedure that reads this memory, lives
in one world (`Several.lean`). All memories are in the state; closing puts the procedures at their
moves.

* The form is well formed and keeps the rank law. Closing in two steps is closing at once.
* If all who are not closed act on the world only, the histories of the world have the law of the
  world alone, with each AI player acting on what its readings have left in its memory
  (`pathLawFrom_close`).
* Seen from one AI player the others with their memories are a part of the world, up to a renaming
  of the states (`split_commutesOpen`). If all are closed and this one moves for exactly one mover,
  the closed model is the one of Stage 5 with one memory (`split_commutes`).
* The menus of a closed player stay in the model, so it can be opened again (`reopen`).
* *Beliefs.* If the map commutes, the sensor reads only what the model contains, the start is known
  and the believed behaviour is the image of the actual one, then Bayes' rule in the model gives
  exact beliefs in reality (`CommutesOpen.filter_exact`; after readings of probability 0 every
  belief counts as exact). A sensor that reads a noisy instrument which the model leaves out is a
  counterexample (`NoisySensor.posterior_ne`).

## 4. The two examples

* *One message* (`TwoAI.lean`): two AI players with different principals evaluate the same power
  count of one person. If the first one takes a short cut, the count is 2 in its own model, and 1 in
  the model of the second and in reality (`disagree`). A message makes the first model exact and
  changes what its holder does (`message_changes`). Two readings of "do not lower this person's
  power" stand side by side: under one the message is not sent, under the other it is (`b_speaks`).
* *The icy path* (`SeveralEx.lean`): one AI player clears a path, the other salts it if it remembers
  ice. The probability of arriving is 39/40 in reality, 1 in the model of the first (no ice) and
  19/20 in that of the second (ice twice as likely). The bounds are 1/10 and 271/1000. If the second
  AI player never salts, reality gives 9/10, and the bound 1/10 is attained.

## 5. What freezes with this stage, and the default used

* *Interpretation maps* (a part of decision 14; register HX-4). Default, for objection (ruling 117):
  `InterpMap`, three maps, of states, event types and actions, and nothing else. That a map commutes
  or fits on a part of the states is a predicate on it. Such a map keeps the number of moves; levels
  whose moves stand for several moves are related by macro models (`CHECKPOINT-6.md`).
* *Decision 13*, power under a policy model of the AI players, was looked at again (task 8.4;
  `notes/analyst.md`, Section 4). AI players that share a power metric agree on it only if they mean
  the same policy model, and a model must hold what the policy model reads. The decision does not
  say whose metrics a policy model is a function of. Used in the first example: those in the model
  of the AI player that acts.

## 6. Definitions to review, in plain words

They are listed in `notes/definitions-settled.md`, Sections 17 and 21.

* `InterpMap.Comparable`, `ComparableOn`: what must agree along a map before errors are compared;
  the second asks it on a set of states only, up to a tolerance per event.
* `Minds`: the family of AI players; a table says who, if anyone, moves for a mover.
* `Minds.close`, `Minds.reopen`: closing and opening change the policy, never the form.
* `EventGameForm.leave`: the probability that play lands outside a set of states at least once; an
  end outside counts, as the model may give it any value.
* `InterpMap.ReadsImage`: the sensor reads nothing of reality but what the model contains.

## 7. What is left

Weights that differ along the map (other waiting times); a measurable reality. Messages that are
sent strategically are motivation only (question C20). The review of the definitions, and the move
to the library.

## 8. Claims audit (rule 34)

One audit covers the Checkpoints 6, 7 and 8 (`CHECKPOINT-6.md`, Section 8); the Sections 1 to 4 of
`notes/analyst.md` were audited with Checkpoint 5. The corrections are applied with this note. The
gravest here: the bound for maps that fit on a part of the states was given without the condition
that play starts there, and is false without it. No error was found in a Lean statement. Not
audited: proofs, docstrings.
