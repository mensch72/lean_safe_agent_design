# Checkpoint 4: responsibility, steerability, ambiguity and groups

25 December 2026. *Status: draft. The four tasks that the plan names as criteria are proved in the
trial; the claims audit is still to do. Tasks 4.6 and 4.7 are no criteria, but the two decisions that
freeze here (Section 5) wait for their tests.*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 4*". "Met (trial)" means: proved in Lean,
without `sorry`, with the standard axioms only, in `Trial/`; the meaning of the definitions is listed
for objection in `notes/definitions-settled.md`, Sections 3, 11, 15 and 16.

| Criterion | State | Where |
|---|---|---|
| 4.1, models read as trees of the responsibility library | met (trial) | `Trial/Resp/Unfold*.lean` |
| 4.2, theorems of that library applied to models | met (trial), for the variants 0 to 4 | `Trial/Resp/Apply*.lean` |
| 4.4, hidden moves within an event in any order | met (trial), for the chain of waypoints and the metrics that read it | `Trial/Models/Reorder*.lean` |
| 4.5, steerability, in the scope of rulings 51 and 52 | met (trial) | `Trial/Steer/*.lean`; `notes/steerability.md` |
| A claims audit; this note | **to do**; draft | Section 8 |

Beside the criteria: 4.3, recall, is done in the trial (`Trial/Resp/Recall.lean`); so are 4.6,
ambiguity (`notes/ambiguity.md`), and 4.7, groups (`notes/groups.md`); 4.8, what changes
when others randomise, is answered by theorems of the responsibility library, recorded in decision 3 of
the plan.

## 2. Responsibility

**Reading a model as a tree.** Given a model, a start state and the players whose choices are left
open, the histories form a tree of the published responsibility library; all others are chance. If no
label (event type and information state) recurs along a history, it is a well-formed tree
(`treeView_wf`). Conversely, a tree without branches of probability 0 and without single-branch nodes is
recovered, up to names, from the model made of it (`roundTrip_renaming`). The tree says what the model
says: the probability of every set of outcomes, for every
pure profile of the opened players, is that of the model (`like_treeView`, `range_like_treeView`), and
so is the probability of reaching each node (`nodeProb_treeView`).

**What then holds for models.** Each statement names its measure; none is chosen. For example:

* A group that makes no decision in a play bears no backward responsibility for it, under each of the
  variants 0 to 4 (`viewRb_eq_zero_of_no_decision`). Luck after the last decision does not count
  (`luck_variants`).
* Under the variants 2 and 4 every group has a plan with which it bears no backward responsibility,
  whatever the others do (`avoidable_quwods`, `avoidable_odquwns`). Under the variants 3 and 4 it bears
  none along a plan that is dominant, if it knows the history at each of its moves
  (`noBlame_of_dominant_odquws`, `noBlame_of_dominant_odquwns`).
* If nothing is uncertain but the choices of the opened players, then under the variants 0 and 3 some
  group is responsible for every avoidable outcome (`noVoid_clbodm`, `noVoid_odquws`), and under the
  variant 1 all of them together bear exactly 1 (`viewRb_lbods_allAgents`).

**Two limits.** Ambiguity is resolved for each history, as in the library; a resolution for each state
does not give every likelihood (`not_PerDrawAttains`). Knowing the history alone is not the library's
"complete information": the chance draw of the move must be known too (`not_CompleteInformationCounts`).

## 3. Hidden moves within an event

If several players move in one event without seeing each other, the order in which the model writes
their moves down is a matter of notation. It changes neither the law of the waypoints nor the
capabilities that are read from it, for any profile and any permutation within finitely many events
(`GroupEvents.isModelReordering`, `GroupEvents.waypointChain_eq`, `GroupEvents.gac_eq`). For all linear
metrics the claim is false, since such a metric may pay for a hidden move
(`PlayedForm.not_LinValueReorderInvariant`). For responsibility no such claim is made: some measures do
depend on the order.

## 4. Steerability

**One robot, and fleets.** The robot's possible behaviours are divided into cells `c`. Let `q(c)`
be the greatest probability with which the overseer can prevent `c`, and `p(c)` the greatest with which
it can bring `c` about. Then

`S_r = −ζ′ log₂ (1 + ∑_c (q(c)^(−1/ζ′) − 1))`, `S⁺_r = log₂ ∑_c p(c)^ζ′₊`.

All propositions of the steerability note in the chosen scope are proved, some with a repair (Section 7).

*Which axioms force which form* (all in both directions):

| Form | Theorem |
|---|---|
| the two forms of one robot's steerability from preference axioms (Proposition 1) | `prop1a`, `prop1b`; `obs1_attForm` for `ζ′ > 1` |
| F = `−(1/ξ) log₂ ∑ 2^(−ξ S_r)`, on all real values | `fleetSumForm_iff`, `fleet_iff`; its six axioms are independent (`sixAxioms_independent`) |
| F⁰ or the plain sum, on values at most 0 | `fleetZeroOrAdd_iff_increasing`; with aversion to inequality F⁰ only (`fleetZeroForm_iff`) |
| a weight for each robot, or for each kind of robot (Proposition 14) | `fleetWeightForm_iff`, `kindForm_iff` |
| a requirement that grows with the robot's power (Proposition 15) | `powerWeight_iff` |

*Goals over time.* A prevention goal names, event by event, what the robot must not do. Its value is the
probability of meeting it (`eventCap_eq_pathLaw`), the optimum is attained by an overseer who sees the
robot's moves in the event in progress (`eventCapOpt_isGreatest`), and the bounds of Proposition 3 hold
for a greedy overseer with one plan per cell and event (`eventProp3a` to `eventProp3e`).

**Bridge to power.** The choice of one robot's behaviour is a model of the first domain, and the
overseer's individual power there orders robots as the attainment steerability does
(`overseerModel_paper`, for the metric of the EMPO paper with any `ζ > 0`). The links of the note
between steerability and human power (Theorem 1, Propositions 10 to 13) are outside the scope and not in
Lean.

## 5. The decisions that freeze with this stage

* *Decision 5, ambiguity:* the ambiguity agent chooses anew at each of its moves; ambiguity about whole
  trajectories is a hidden first move. Task 4.6 has tested the reduction: with fixed policies it keeps
  every metric that is a function of the path law. It does not say which of three versions of the worst
  case a metric with many goals uses, nor what happens to responsibility; `notes/ambiguity.md` lists
  both.
* *Decision 9, groups:* each member's plan reads its own information only; information is shared by
  messages that are actions. Task 4.7 has tested it: both notions of strategy, with and without
  shared information, are definable on the core as it is, and the difference is characterised
  (`pooling_adds_nothing_iff`).

## 6. The changes of the core

None. The files of `SafeAgents/Core` have the same code as at the freeze (`8944f13`), compared without
comments and docstrings by `scripts/check_doc_only.py`; none was added or removed.

## 7. False as first stated, with the repair

* *The axioms (sP1) to (sP8) give F for the standard steerability.* No: its values are at most 0
  (`not_FleetSteerRAllReals`), and there the mean form meets them all (`not_fleetNonposClaim`). Repair:
  (sP4′) in place of (sP4), which leaves F⁰ or the plain sum.
* *Proposition 14 with (sP8) as stated.* No weight is left (`kind_sP8_iff`). Repair: additivity up to a
  constant.
* *Proposition 5 with real values.* It needs the value −∞ (`prop5_no_real`).
* *The capabilities of the joint cells in the shared-coin example.* They are 1, not 1/2
  (`not_SharedCoinAllHalf`).
* *Goals event by event agree with goals by single moves.* Not if a form may end in the middle of an
  event (`not_agreeAllForms`); with that excluded they do (`eventCap_eq_prevCap`).
* *The greedy recursion read word for word is a lower bound.* It counts moves twice
  (`not_literalBound`).
* *An overseer who sees every state attains the optimum with a plan that reads the state only.* No
  (`not_attainedByState`): it must see the moves within the event as well.

## 8. What is left

* The claims audit of `notes/steerability.md`, of the parts on Stage 4 in `plan.md` and
  `notes/questions.md`, and of this note.
* The move of the definitions to the library, once no row of `notes/definitions-settled.md` that they
  use is under objection.
* Not examined: whether the axioms of F⁰, and those of Propositions 1 and 14, are independent.
