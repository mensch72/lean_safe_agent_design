# Checkpoint 5: beliefs, assistance games and model codes

25 December 2026. *Status: complete. The three mathematical criteria are met in the trial, and the
claims audit is done (Section 9). Two points that earlier rulings had left to this stage are settled
with defaults, for objection (Section 4).*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 5*". "Met (trial)" means: proved in
Lean, without `sorry`, with the standard axioms only, in `Trial/`.

| Criterion | State | Files in `Trial/` |
|---|---|---|
| the filter theorem (5.1, 5.2) | met (trial) | `Mind/Belief*.lean`, `Mind/Inference*.lean` |
| the assistance-game example (5.3) | met (trial); the AI player sees the world | `CIRL/*.lean` |
| codes without universe problems (5.4) | met (trial); hypothesis repaired | `Mind/Code*.lean` |
| a claims audit; this note | met | Section 9 |

## 2. The filter theorem

An AI player perceives moves through a sensor only. Its filter predicts the next move with the model
and keeps what fits the reading. Theorem: the resulting belief is the conditional probability of the
present state given the readings. The model is well formed (so the number of events is bounded), all
behaviour is given, the start state is known; a prior over start states is a hidden first move.

* *Along histories.* Before it is normalised, the belief in a state is the probability that the
  first moves give these readings and end there (`fwd_eq_viewMass`, `BeliefPath.lean`).
* *For any memory with exact updates*, the meaning of a memory is the posterior of the state given
  this memory: `Filter.exact` (`BeliefExact.lean`), if behaviour reads the state only;
  `ownInput_bayes_isBeliefAt` (`InferenceBayes.lean`), if the AI player's rule reads its belief, its
  sensor shows it its own play, and the filter uses the action shown.
* *The own policy drops out* (`posterior_update`, `BeliefFactor.lean`), if the sensor shows the AI
  player its own play, its memory is written from the readings, its policy reads this memory and its
  information only, and the readings have positive probability under both policies compared.
* *Markov property.* If behaviour reads the past through the memory only, the future has the same
  law after two histories with the same end state and memory, in any model
  (`pathLawHist_eq_of_memAfter_eq`, `BeliefMarkov.lean`).

Nothing is said after readings of probability 0 (Section 4). If a memory can recur along a
history (not `MemTicks`), "given the memory" is a ratio of expected numbers of visits.

## 3. The assistance game

The AI player has a prior over finitely many utilities θ of the human and believes that the human
acts as θ says. It sees the world and every move, but not θ.

* *What it knows.* Reweighting each θ by the probability of the others' moves under θ gives, once
  normalised, the posterior given the memory, for every rule that reads this memory
  (`cirlStep_exact_rule`, `BeliefPost.lean`; well-formed model, the prior a probability).
* *The game as a problem on beliefs.* Reweight also by each θ's discount and stopping factor. The
  value of the problem in which this belief replaces θ is the mean of the values for each θ
  (`beliefValue_eq_mean`, `BeliefMean.lean`; bounded number of events, no negative data). Both
  beliefs are candidates; no preference is stated (ruling 54).
* *Example* (`Kitchen.lean`, `KitchenBelief.lean`): tea or coffee, hints, a bystander, an AI player
  that may ask and then fetches. Both theorems hold for any number of rounds and any rule on the
  menus (`posterior_rounds`, `reduction_rounds`). After a hint and a wait the two beliefs in tea and
  coffee are (1/4, 3/4) and (5/8, 3/8), as the coffee drinker is less patient (`example_numbers`).

## 4. Codes, and what freezes with this stage

A state holds a label, the *code*; a map gives each code its model (`CodeSpec`, `Code.lean`).

* *No universe problem.* States with codes, and maps from codes to models with such states, stay in
  Lean's lowest universe (two checks in `Code.lean`). Maps whose models have their own signature and
  states (`CodeSpec.Bundled`) are one level higher; no theorem is about them yet. Two examples have
  AI players with codes inside the world: `Embedded.lean`, `Trial/Analyst/TwoAI.lean`.
* *Finitely many beliefs and codes* can be reached, for every sensor and updating rule, if the
  number of events is bounded (`reachable_beliefs`, `reachable_codes`, `CodeFinite.lean`).
* *Inner models can be evaluated*, as when one AI player estimates how another estimates power. Each
  code has exactly one value if the references are well nested: no endless chain of codes, each held
  in a state that the model before reaches after at least one move (`innerValue_existsUnique`,
  `CodeInner.lean`; bounded number of events, legal policies). Any well-founded order that contains
  the references gives it (`innerValue_eq_innerBelow`); so does a deep cut-off (`innerValue_cut`).
* *A model that contains itself* is a fixed point, kept apart: one solution if the expected weight
  on inner values is at most `q < 1` (`fixedPoint_model_existsUnique`, finitely many codes); without
  this, none or every number may be one (`self_noSolution`, `self_everySolution`).

*What freezes:* the representation of codes, as above (no result asked for a change); decision 4,
exact beliefs in the finite layer (tested by Section 2; terminal hazards are not tested).

*Settled with defaults* (ruling 117; for objection, `notes/definitions-settled.md`, Section 18).

* *Codes* (register HX-4). Theorems that evaluate inner models assume that the references are well
  nested, counted after at least one move. A held model is read from its own start state. The other
  reading, from the state that holds it, stands beside it (`CodeSpec.atState`); for a model that
  contains itself the values can differ (`self_readings_differ`).
* *Readings of probability 0* (L9, open until this stage by ruling 79). A belief counts as exact if
  belief times total mass is the mass. At mass 0 every belief meets this, so the theorems hold for
  every convention there, and none is chosen.

## 5. Beside the criteria

* *Sharing (5.5).* AI players with one model and two priors agree after all shared data exactly if
  the priors are proportional on the hypotheses that the data leave possible, in two readings
  (`agree_iff_propOn`, `agree_iff_scaledOn`).
* *Power under uncertainty (5.6).* The mean over the hypotheses, or a model that hides the
  hypothesis from the person too. For the count of reach goals the second is at most the first
  (`hidden_powerCount_le`); after the logarithm neither order holds (`Landing.log_both_ways`).

## 6. The core, and what was false as first stated

The code of the core is the same as at its freeze (`8944f13`; `scripts/check_doc_only.py`). False:
that codes lie in a well-founded order if references count from the start state on (then there is no
code, `isEmpty_of_refersBelow`); that agreement after all data which both priors allow makes one
prior a multiple of the other (`not_AgreeScaledClaim`). Repairs: Sections 4 and 5.

## 7. Definitions to review, in plain words

They are listed in `notes/definitions-settled.md`, Sections 12 and 17. Not explained above:

* `Sensor`: what a player perceives of a move; the length of a wait is not perceived.
* `IsPosteriorOf`: belief times total mass is the mass; at mass 0 every belief qualifies.
* `UpdateRule`: any function from model, belief and reading to the next belief; Bayes is one.
* `UtilMeaning`: a reward for each move, a factor that can end the sum, a final value, the person's
  own discount. `Assist`: whose utility is unknown, and the AI player's prior, not the analyst's.
* `shownBy`, `toldBy`: a record that is shown; a message, read through a model of its sender.

## 8. What is left

The review of the definitions and the move to the library. 5.2: independence of the own policy from recall at the own
decision states alone, as decision 4 has it. 5.3: a world that the AI player does not see; optimal
rules. 5.5: AI players with different models; exchange both ways. 5.6: goals that are sequences.

## 9. Claims audit (rule 34)

About 525 claims (an estimate) in `mind.md`, `analyst.md`, `assistance-games.md`, the plan (5.1 to
5.6, 8.2 to 8.4), the list of definitions and the questions were compared with the Lean statements.

| Kind | wrong | too strong | hypothesis missing | out of date | incomplete | no state | all |
|---|---|---|---|---|---|---|---|
| Number | 11 | 4 | 10 | 9 | 10 | 7 | 51 |

The corrections are applied with this note. The gravest: the list of definitions explained model
codes as programs. No error was found in a Lean statement. Not audited: proofs, docstrings, values
computed outside the build.
