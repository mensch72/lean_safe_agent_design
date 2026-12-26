# Checkpoint 4: responsibility, steerability, ambiguity and groups

25 December 2026. *Status: complete. The four tasks that the plan names as criteria are proved in
the trial, task 4.2 for the variants 0 to 4 only (Section 8); the claims audit is done (Section 9).
Tasks 4.6 and 4.7 are no criteria; they have tested the two decisions that freeze here (Section 5).*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 4*". "Met (trial)" means: proved in
Lean, without `sorry`, with the standard axioms only, in `Trial/`; the meaning of many definitions
is listed for objection in `notes/definitions-settled.md`, Sections 3, 11, 15 and 16 (Section 8
names main ones that are missing there).

| Criterion | State | Where |
|---|---|---|
| 4.1, models read as trees of the responsibility library | met (trial) | `Resp/Unfold*.lean` in `SafeAgents/` and `Trial/` |
| 4.2, theorems of that library applied to models | met (trial) for the variants 0 to 4, the first step of the plan's default; for the second, the library's working main measure, no theorem is in the trial (question C4, open) | `Resp/Apply*.lean` in `SafeAgents/` and `Trial/` |
| 4.4, hidden moves within an event in any order | met (trial), in models whose events are simultaneous moves of a group, for the chain of waypoints and the linear metrics that read the model at its waypoints only; for all linear metrics the claim is false (Section 3) | `Trial/Models/Reorder*.lean` |
| 4.5, steerability, in the scope of rulings 51 and 52 | met (trial) | `Steer/*.lean` in `SafeAgents/` and `Trial/`; `notes/steerability.md` |
| A claims audit; this note | met | Section 9 |

Beside the criteria: 4.3, recall, is done in the trial (`Trial/Resp/Recall.lean`); so are 4.6,
ambiguity (`notes/ambiguity.md`), and 4.7, groups (`notes/groups.md`); 4.8, what changes when others
randomise, is answered by theorems of the responsibility library, recorded in decision 3 of the
plan.

## 2. Responsibility

**Reading a model as a tree.** Given a well-formed model, a start state, the players whose choices
are left open and a policy for each other player, the histories form a tree of the published
responsibility library. The decisions of the opened players are its decision nodes and the moves of
the ambiguity agent its ambiguity nodes; all else is chance. If no label (event type and information
state) recurs among the decisions of the opened players along a history, it is a well-formed tree
(`treeView_wf`). Conversely, a well-formed tree without branches of probability 0 and without
single-branch nodes is recovered, up to names, from the model made of it (`roundTrip_renaming`). The
tree says what the model says: the probability of every set of outcomes, for every pure profile of
the opened players, is that of the model (`like_treeView`, `range_like_treeView`), and so is the
probability of reaching each node (`nodeProb_treeView`).

**What then holds for models.** Each statement names its measure; none is chosen. The model is well
formed, and no label recurs in the sense above. For example:

* A group that makes no decision in a play bears no backward responsibility for it, under each of
  the variants 0 to 4 (`viewRb_eq_zero_of_no_decision`). Luck after the last decision does not count
  (`luck_variants`).
* Under the variants 2 and 4 every group has a plan with which it bears no backward responsibility,
  whatever the others do (`avoidable_quwods`, `avoidable_odquwns`). Under the variants 3 and 4 it
  bears none along a plan that is dominant, if it knows the history and the chance draw at each of
  its moves (`noBlame_of_dominant_odquws`, `noBlame_of_dominant_odquwns`).
* If nothing is uncertain but the choices of the opened players, take any play that ends in a set of
  outcomes which these choices can avoid. Under the variants 0 and 3 some group bears positive
  backward responsibility for it (`noVoid_clbodm`, `noVoid_odquws`); under the variant 1 all
  deciding players together bear exactly 1 (`viewRb_lbods_allAgents`).

**Two limits.** Ambiguity is resolved for each history, as in the library; a resolution for each
state does not give every likelihood (`not_PerDrawAttains`). Knowing the history alone is not the
library's "complete information": the chance draw of the move must be known too
(`not_CompleteInformationCounts`).

## 3. Hidden moves within an event

Take models in which every event is a simultaneous move of a group whose members see only the state
before the event (`GroupEvents`). The order in which the model writes their moves down is then a
matter of notation. It changes neither the law of the waypoints nor the capabilities that are read
from it, for any profile and any permutation within the events (`GroupEvents.waypointChain_eq`,
`GroupEvents.gac_eq`, `GroupEvents.capability_eq`); if the orders differ at finitely many
states only, the models are reorderings of each other (`GroupEvents.isModelReordering`). That every
linear metric stays the same is false, since such a metric may pay for a hidden move
(`PlayedForm.not_LinValueReorderInvariant`); those that read the model at its waypoints only do
(`GroupEvents.waypointValue_eq`). For responsibility no such claim is made: the variants 0 and 1
depend on the order (an inference from two values that the library proves, and a hand computation;
question C6).

## 4. Steerability

**One robot, and fleets.** The robot's possible behaviours are divided into cells `c`. Let `q(c)` be
the greatest probability with which the overseer can prevent `c`, and `p(c)` the greatest with which
it can bring `c` about. Then

`S_r = −ζ′ log₂ (1 + ∑_c (q(c)^(−1/ζ′) − 1))`, `S⁺_r = log₂ ∑_c p(c)^ζ′₊`.

All propositions of the steerability note in the chosen scope are proved, some with a repair
(Section 7).

*Which axioms force which form* (all in both directions):

| Form | Theorem |
|---|---|
| one robot's steerability from preference axioms (Proposition 1, Observation 1): `S_r`, or `∑_c log₂ q(c)`, its case `ζ′ = ∞`; `S⁺_r` with `0 < ζ′₊ < 1`, or with `ζ′₊ > 1` under the opposite preference axiom | `prop1b`; `prop1a`; `obs1_attForm` |
| F = `−(1/ξ) log₂ ∑ 2^(−ξ S_r)`, on all real values | `fleetSumForm_iff`, `fleet_iff`; its six axioms are independent (`sixAxioms_independent`) |
| F⁰ or the plain sum, on values at most 0 | `fleetZeroOrAdd_iff_increasing`; with aversion to inequality F⁰ only (`fleetZeroForm_iff`) |
| a weight for each robot, or for each kind of robot (Proposition 14) | `fleetWeightForm_iff`, `kindForm_iff` |
| a requirement `κ′ I_r` with `κ′ ≥ 0`, where `I_r` is the robot's power (Proposition 15) | `powerWeight_iff` |

*Goals over time.* A prevention goal names, event by event, what the robot must not do. Its value is
the probability of meeting it (`eventCap_eq_pathLaw`). The optimum is attained by an overseer whose
information shows the state, the number of completed events and the robot's moves in the event in
progress (`eventCapOpt_isGreatest`). Proposition 3 holds for a greedy overseer who has one plan for
each cell and keeps it until the tested event ends (`eventProp3a` to `eventProp3e`).

**Bridge to power.** Let the overseer choose a strategy once, with the cells of one robot as goals.
With one more goal, which always holds, this is a model of the Round domain. If the overseer plays a
best strategy for each cell, its individual power there orders robots as the attainment steerability
with `ζ′₊ = ζ` does (`overseerModel_paper`, for the metric of the EMPO paper with any `ζ > 0`). The
links of the note between steerability and human power (Theorem 1, Corollary 2, Propositions 10 to
13) are outside the scope and not in Lean.

## 5. The decisions that freeze with this stage

* *Decision 5, ambiguity:* the ambiguity agent chooses anew at each of its moves; ambiguity about
  whole trajectories is a hidden first move. Task 4.6 has tested the reduction: with fixed policies,
  and for each sure choice of the hidden move, it keeps every metric that is a function of the path
  law. It does not say which of three versions of the worst case a metric with many goals uses, nor
  what happens to responsibility; `notes/ambiguity.md` lists both.
* *Decision 9, groups:* each member's plan reads its own information only; information is shared by
  messages that are actions. Task 4.7 has tested it: both notions of strategy, with and without
  shared information, are definable on the core as it is, and the difference is characterised
  (`pooling_adds_nothing_iff`).

## 6. The changes of the core

None. The files of `SafeAgents/Core` have the same code as at the freeze (`8944f13`), compared
without comments and docstrings by `scripts/check_doc_only.py`; none was added or removed.

## 7. False as first stated, with the repair

* *The axioms (sP1) to (sP8) give F for the standard steerability.* No: its values are at most 0
  (`fleet_steerR_iff`), and there the mean form meets them all (`not_fleetNonposClaim`). Repair:
  (sP4′) in place of (sP4), and (sP5) for fleets of one size. This leaves F⁰ (`fleetZeroForm_iff`);
  without the aversion to inequality, (sP6), also the plain sum.
* *Proposition 14 with (sP8) as stated.* No weight is left (`kind_sP8_iff`). Repair: additivity up
  to a constant.
* *The last claim of Proposition 5, the form `log₂(1 − μ_r)`, with real values.* It needs the value
  −∞ (`prop5_no_real`).
* *The prevention capabilities of the joint cells in the shared-coin example are 1/2.* They are 1
  (`not_SharedCoinAllHalf`); the attainment capabilities are 1/2 (`sharedCoin_caps`).
* *Where every event has one move of the robot, goals event by event agree with goals by single
  moves.* Not if a form may end in the middle of an event (`not_agreeAllForms`); with that excluded
  they do (`eventCap_eq_prevCap`).
* *The greedy recursion read word for word is a lower bound.* It counts moves twice
  (`not_literalBound`).
* *An overseer who sees every state attains the optimum with a plan that reads the state only.* No
  (`not_attainedByState`): it must also know the robot's moves within the event in progress and the
  number of completed events.

## 8. What is left

* The move of the definitions to the library, once no row of `notes/definitions-settled.md` that
  they use is under objection. Not listed there yet, among others: `treeView`, `embed`,
  `blamedPlays`, the recall predicates of task 4.3 and `GroupEvents`.
* Task 4.2: the library's working main measure (question C4, open); the library's group recall
  derived from the predicates of task 4.3.
* Task 4.4: permutations of three or more hidden moves in models of another form; that the rounds of
  the library have the form `GroupEvents`; the comparison with GameTheory. Its time box is used up.
* Some axioms of the source follow from the others: (sI5′) in Proposition 1(b), (sI6) in Proposition
  1(a), and continuity in both and for F⁰ (`PrevAxioms.sI5'`, `AttAxioms.sI6`, `prev_continuous`,
  `attAxioms_iff_mono`, `fleetZeroOrAdd_iff_increasing`). Not examined: whether the remaining axioms
  of F⁰, and those of Propositions 1 and 14, are independent.

## 9. Claims audit (rule 34)

Two passes compared about 600 claims (an estimate) with the Lean statements cited for them, and the
119 entries of the verdict table in `notes/constrained-rules.md`. They cover this note, the notes on
steerability, ambiguity, groups, constrained rules and the bridge to the responsibility library, the
parts on Stage 4 of `plan.md`, `notes/questions.md` and `notes/definitions-settled.md`, and the
sentences of `notes/responsibility_theory.md` on the trial.

| Kind of finding | wrong | too strong | hypothesis missing | out of date | unclear or incomplete | status missing, style | all |
|---|---|---|---|---|---|---|---|
| Number | 14 | 15 | 30 | 10 | 18 | 4 | 91 |

All corrections are applied. The gravest: the least value over the resolutions of ambiguity was
claimed for every quantity linear in the path law, and holds for values collected move by move (task
4.6); two kinds of prevention goals were said to agree with one robot move per event, and need also
that every move into a terminal state is a waypoint move (ruling 52, question C31). No error was
found in a Lean statement. Not audited: proofs; the theorems of the responsibility library itself,
with the verdicts of question C8 that rest on them.
